import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (lf 57349) (lf 12483674284) (lf 8191327264458147414166) (lf 9408965512754617893054)) (node (lf 1207006484530069517) (lf 32988906012708) (lf 123710025162959) (lf 3244351)) (node (lf 7822230218758660702340) (lf 17114325167) (lf 1908841) (lf 123157382692916)) (node (lf 15100813465) (lf 1695823) (lf 2023651) (lf 15100813465))) (node (node (lf 10000343173) (lf 15906218125) (lf 6376104027) (lf 3326217)) (node (lf 927837190414786694) (lf 12819161239) (lf 53332689952801) (lf 3244363)) (node (lf 14429642899) (lf 125908377182341) (lf 1941613) (lf 138552693194836)) (node (lf 99517413531813) (lf 16040714383) (lf 17114783975) (lf 99517413531813))) (node (node (lf 4764917767) (lf 16040452263) (lf 68725718556749) (lf 3178785)) (node (lf 10134659219) (lf 8254906427) (lf 15436906723) (lf 3228003)) (node (lf 7969822190145161576596) (lf 14564253893) (lf 7449927759) (lf 139654889193596)) (node (lf 11745435815) (lf 5704933395) (lf 17114816731) (lf 11745435815))) (node (node (lf 9740061023700435124228) (lf 1466419) (lf 14832804045) (lf 3195179)) (node (lf 10268876947) (lf 12685107381) (lf 9003074085041038983332) (lf 1245208)) (node (lf 990895282853200012) (lf 14631420108) (lf 60480387940400) (lf 990895282853200012)) (node (lf 468396903785332744) (lf 50583239688212) (lf 9335178535360133824700) (lf 468396903785332744)))) (node (node (node (lf 9798992004) (lf 7315267629) (lf 9076798001593970114710) (lf 17249042656)) (node (lf 11611021453) (lf 103916265447589) (lf 15101321423) (lf 3350935)) (node (lf 1252013892092182534) (lf 55531042086981) (lf 860263) (lf 139650057355316)) (node (lf 15100813457) (lf 6375989319) (lf 2056403) (lf 15100813457))) (node (node (lf 13221601413) (lf 3288719375) (lf 8255168603) (lf 3178773)) (node (lf 6493974569610265067656) (lf 1107986675349635222) (lf 53332622934048) (lf 3178833)) (node (lf 14429642887) (lf 1468229559387799623) (lf 8389501005) (lf 126458199326806)) (node (lf 125905424130181) (lf 6510223437) (lf 2023655) (lf 125905424130181))) (node (node (lf 11208302727) (lf 8781505959783715618958) (lf 123709890978005) (lf 3178789)) (node (lf 14161240211) (lf 12685107355) (lf 55531981545509) (lf 3285391)) (node (lf 155037179535378) (lf 15638143173) (lf 69826438291535) (lf 155037179535378)) (node (lf 15503532199) (lf 14430150867) (lf 68727731888189) (lf 15503532199))) (node (node (lf 92919001325703) (lf 1378133375302656018) (lf 53332690034775) (lf 3326251)) (node (lf 14295408787) (lf 139100905971885) (lf 56631493189671) (lf 126454038577176)) (node (lf 999887088542466190) (lf 7315529805) (lf 1007699) (lf 999887088542466190)) (node (lf 128105521160359) (lf 9002984002601856041108) (lf 69827176546398) (lf 128105521160359)))) (node (node (node (lf 4630585349) (lf 11879686309) (lf 123709622509721) (lf 3227907)) (node (lf 918828891648401540) (lf 9002857885867424759956) (lf 140202699579599) (lf 3293509)) (node (lf 10268893319) (lf 1459221259950268420) (lf 7047258153) (lf 1867876)) (node (lf 29139809902597) (lf 6375989263) (lf 1728691) (lf 29139809902597))) (node (node (lf 7231862348606289805445) (lf 4228243471) (lf 9224371956933029675162) (lf 3211543)) (node (lf 7674638256168252833928) (lf 12416622745) (lf 9445746397716005191888) (lf 3244381)) (node (lf 18143619768329) (lf 15503843527) (lf 13429788191944442740780) (lf 126458870415456)) (node (lf 125906229436549) (lf 14027448465) (lf 8389615707) (lf 125906229436549))) (node (node (lf 13356032135) (lf 3288719377) (lf 16980353243) (lf 3309861)) (node (lf 46730922074131) (lf 16845856923) (lf 468429893160960036) (lf 3342715)) (node (lf 1794203) (lf 1044953874094915720) (lf 131407143362735) (lf 1794203)) (node (lf 127005338427527) (lf 14430134419) (lf 68727664771132) (lf 127005338427527))) (node (node (lf 9731907717) (lf 1532083) (lf 69825498701903) (lf 3309875)) (node (lf 14295441557) (lf 1564735) (lf 468430992672604198) (lf 117659019165736)) (node (lf 999903581216882830) (lf 7315628109) (lf 679987) (lf 999903581216882830)) (node (lf 8560118005452542083208) (lf 52232641470535) (lf 572024230268092478) (lf 8560118005452542083208)))) (node (node (node (lf 4630683653) (lf 11611185293) (lf 14564368537) (lf 3326211)) (node (lf 113809185431687) (lf 12416606375) (lf 9371954918371161194702) (lf 3227975)) (node (lf 118207768879239) (lf 15369674949) (lf 128108608659625) (lf 117661971955796)) (node (lf 55528894275589) (lf 14027448463) (lf 16980549813) (lf 55528894275589))) (node (node (lf 2617319431) (lf 11879702671) (lf 68725718605909) (lf 3244315)) (node (lf 3422724115) (lf 4228358203) (lf 1859683) (lf 3211615)) (node (lf 17593863946248) (lf 15503777927) (lf 130307430383788) (lf 138553766936676)) (node (lf 56628003282983) (lf 15101206673) (lf 13946306041455445753914) (lf 56628003282983))) (node (node (lf 13745036271621) (lf 11215841098488869093392) (lf 139103322218701) (lf 3260711)) (node (lf 46732801155093) (lf 68723570810925) (lf 9003074085041039229092) (lf 117657408552976)) (node (lf 14832279693) (lf 745549) (lf 7449976881) (lf 14832279693)) (node (lf 26940786663461) (lf 51132995510293) (lf 9445872513900345131228) (lf 26940786663461))) (node (node (lf 92919001391241) (lf 33538661834789) (lf 12913288357932669026382) (lf 3277117)) (node (lf 12147925125) (lf 1564859) (lf 9076870068535266394278) (lf 138549740404776)) (node (lf 1319065) (lf 15906480325) (lf 2007267) (lf 1319065)) (node (lf 163831125229612) (lf 51682885648406) (lf 9445881521099734106302) (lf 163831125229612))))) (node (node (node (node (lf 155653) (lf 1417261) (lf 9076798002144061571222) (lf 141304359002337)) (node (lf 1207006484530044932) (lf 32988906012692) (lf 140202833862871) (lf 3277119)) (node (lf 1237015) (lf 2089151) (lf 7047274597) (lf 125356405981236)) (node (lf 15100813457) (lf 5436465223) (lf 2023635) (lf 15100813457))) (node (node (lf 11074084997) (lf 1433647) (lf 6241869907) (lf 3178765)) (node (lf 2951623176328392572936) (lf 855785096216887446) (lf 53332555735073) (lf 3260747)) (node (lf 1237127) (lf 1630279) (lf 8389501029) (lf 139652204838996)) (node (lf 125905692598437) (lf 8781650092566125265038) (lf 17114783959) (lf 125905692598437))) (node (node (lf 4765048839) (lf 12819226767) (lf 12839366271999406669900) (lf 3211553)) (node (lf 10403094675) (lf 3959840795) (lf 1876069) (lf 3309923)) (node (lf 7969822190145161576584) (lf 14564335815) (lf 7449927727) (lf 7969822190145161576584)) (node (lf 96218610196615) (lf 6107619411) (lf 17114816699) (lf 96218610196615))) (node (node (lf 84122371432583) (lf 3959857203) (lf 16980353237) (lf 3244331)) (node (lf 99516071190675) (lf 139100906021045) (lf 1892455) (lf 116558433779736)) (node (lf 990895282853150860) (lf 1679437) (lf 60480119504944) (lf 990895282853150860)) (node (lf 468400752277372936) (lf 9003002018649834406084) (lf 9445872510601273245884) (lf 468400752277372936)))) (node (node (node (lf 1089541) (lf 4094009381) (lf 123709622509781) (lf 3162371)) (node (lf 13758505101) (lf 101716973625493) (lf 17114603743) (lf 3178821)) (node (lf 1252047976952643590) (lf 55531042021381) (lf 7047274537) (lf 1736788)) (node (lf 1351717) (lf 7449731143) (lf 2056371) (lf 1351717))) (node (node (lf 11074183301) (lf 7449485359) (lf 4501428942933745877018) (lf 3227925)) (node (lf 7674566190327676371080) (lf 1107989974287171734) (lf 53332622835744) (lf 3211601)) (node (lf 1253401) (lf 1468220762757849094) (lf 8389500973) (lf 138552827412566)) (node (lf 99517413499013) (lf 6510223377) (lf 2023639) (lf 99517413499013))) (node (node (lf 13355786375) (lf 1450033) (lf 15101305051) (lf 3195173)) (node (lf 7748434236364146507923) (lf 16845873339) (lf 59930162274341) (lf 3252619)) (node (lf 155037179789339) (lf 1044953874766020804) (lf 69826438291503) (lf 155037179789339)) (node (lf 127004935774343) (lf 14698586323) (lf 68726792364093) (lf 127004935774343))) (node (node (lf 10268778631) (lf 1482931) (lf 69825498701915) (lf 3178801)) (node (lf 117110136283283) (lf 16980091061) (lf 61029808136231) (lf 138548666662936)) (node (lf 999903581619568790) (lf 6241755205) (lf 1007667) (lf 999903581619568790)) (node (lf 6789194545579406164104) (lf 9003002017000365523092) (lf 69827176546366) (lf 6789194545579406164104)))) (node (node (node (lf 2483134469) (lf 12685025453) (lf 14564384921) (lf 3252619)) (node (lf 1216014783430647814) (lf 9002839869819446395028) (lf 14967038159) (lf 3342661)) (node (lf 1253527) (lf 14295867589) (lf 7047258153) (lf 1884262)) (node (lf 55528894308389) (lf 14027448519) (lf 9224480056518695862450) (lf 55528894308389))) (node (node (lf 1105927) (lf 7449600047) (lf 1810525) (lf 3227927)) (node (lf 1204243) (lf 12416524441) (lf 8302034753247350751392) (lf 3277149)) (node (lf 18143619751945) (lf 13893165191) (lf 139104127590605) (lf 138553498501216)) (node (lf 810742502202318980) (lf 123709085573265) (lf 8389615675) (lf 810742502202318980))) (node (node (lf 7305658333200028598407) (lf 26941055115281) (lf 123709890928845) (lf 3326245)) (node (lf 46732801122323) (lf 9224227824150620029082) (lf 486445941139210276) (lf 98965710602256)) (node (lf 10805797013) (lf 1044953874766020744) (lf 140203773255855) (lf 10805797013)) (node (lf 15503515783) (lf 14698569875) (lf 563017030879117372) (lf 15503515783))) (node (node (lf 92919001325701) (lf 1466515) (lf 69825364451415) (lf 3326259)) (node (lf 99516071190661) (lf 174826577149998) (lf 495453140528185382) (lf 123156577386536)) (node (lf 1318945) (lf 14027432133) (lf 67076786634802) (lf 1318945)) (node (lf 8560118009301034123400) (lf 52232641470487) (lf 141304358887615) (lf 8560118009301034123400)))) (node (node (node (lf 4630814725) (lf 15906218149) (lf 15101272217) (lf 3350935)) (node (lf 11745239183) (lf 12819308711) (lf 1843297) (lf 3342663)) (node (lf 14429659287) (lf 14295801989) (lf 15638257833) (lf 123159530176596)) (node (lf 10773132750418941878276) (lf 14966972615) (lf 16443547861) (lf 10773132750418941878276))) (node (node (lf 4764803079) (lf 16040468655) (lf 53332555767885) (lf 3277083)) (node (lf 3422740499) (lf 4094124083) (lf 6913040483) (lf 3318163)) (node (lf 17593863929864) (lf 118211393151111) (lf 138554371571884) (lf 139653278580836)) (node (lf 56627600613383) (lf 1728595) (lf 17114833147) (lf 56627600613383))) (node (node (lf 22541666164741) (lf 97318524493969) (lf 15101305037) (lf 3309863)) (node (lf 46732801122309) (lf 1423171021246464044) (lf 8707908163813707907236) (lf 138548129792016)) (node (lf 846764701211852940) (lf 745551) (lf 7315529777) (lf 846764701211852940)) (node (lf 26940786663433) (lf 50583239802948) (lf 9445872513900345131196) (lf 26940786663433))) (node (node (lf 10268844169) (lf 33538661834773) (lf 12913288357382577635406) (lf 3309885)) (node (lf 14295408773) (lf 17114325179) (lf 9076843046387410583718) (lf 139649252048936)) (node (lf 1319057) (lf 13758931085) (lf 2007251) (lf 1319057)) (node (lf 1433773) (lf 47834259308566) (lf 9445881521099733975230) (lf 1433773))))) (node (node (node (node (lf 155655) (lf 3288703013) (lf 9076770979996205891734) (lf 17249059068)) (node (lf 9731940485) (lf 29140413874196) (lf 15101321431) (lf 3309887)) (node (lf 47830433718291) (lf 17114325167) (lf 7047274597) (lf 126455917625396)) (node (lf 10805780625) (lf 6376005711) (lf 2023603) (lf 10805780625))) (node (node (lf 13221568645) (lf 3288719399) (lf 8255152219) (lf 3260685)) (node (lf 2951695233922430500872) (lf 1107989974287270054) (lf 53332622934096) (lf 3293515)) (node (lf 14429642887) (lf 56630687948871) (lf 7315693645) (lf 123159664394326)) (node (lf 99517145063557) (lf 1712209) (lf 2089207) (lf 99517145063557))) (node (node (lf 2582715319200744800263) (lf 16040583343) (lf 12839492374438441861196) (lf 3244321)) (node (lf 14161191059) (lf 4501284810151336230938) (lf 59930162520133) (lf 3342691)) (node (lf 7969822190145161560200) (lf 14564253833) (lf 8523735119) (lf 7969822190145161560200)) (node (lf 127005338443943) (lf 5839151123) (lf 2072701) (lf 127005338443943))) (node (node (lf 92918464454791) (lf 3557187603) (lf 16980353229) (lf 3260715)) (node (lf 117108257235091) (lf 16980091067) (lf 61029942616135) (lf 123155503644696)) (node (lf 10403111055) (lf 5436448837) (lf 59380607877168) (lf 10403111055)) (node (lf 468400752277356552) (lf 8117540287063797563540) (lf 2089087) (lf 468400752277356552)))) (node (node (node (lf 1409359877) (lf 7315234853) (lf 14564384981) (lf 3187075)) (node (lf 112711552868493) (lf 6936804533563976614036) (lf 14967070935) (lf 3227973)) (node (lf 10268893331) (lf 1459221260487196741) (lf 7047274537) (lf 1753174)) (node (lf 29140078370853) (lf 5302181903) (lf 1859795) (lf 29140078370853))) (node (node (lf 13221666949) (lf 4228243495) (lf 14967070875) (lf 3293461)) (node (lf 7674638256168252850316) (lf 1107989973884518550) (lf 53332488618016) (lf 3227987)) (node (lf 18143619768341) (lf 1468229558850871302) (lf 68726792429645) (lf 139652339056726)) (node (lf 125906229502117) (lf 12396644407632502292496) (lf 2056315) (lf 125906229502117))) (node (node (lf 11208351879) (lf 26941189333009) (lf 139103053766869) (lf 3227941)) (node (lf 1220629) (lf 16845889723) (lf 486445941139456068) (lf 3187075)) (node (lf 1269907) (lf 972891882010476680) (lf 140203773452495) (lf 1269907)) (node (lf 11745419399) (lf 14295916691) (lf 68727664902236) (lf 11745419399))) (node (node (lf 11342520455) (lf 12550840499) (lf 53332690001999) (lf 3211569)) (node (lf 10268876933) (lf 16980091053) (lf 495453140528414790) (lf 139648178307096)) (node (lf 999903581619568782) (lf 7315497029) (lf 811091) (lf 999903581619568782)) (node (lf 8560118009301034123428) (lf 9003002018649834291348) (lf 69827176415294) (lf 8560118009301034123428)))) (node (node (node (lf 4630618117) (lf 15906250925) (lf 15101272277) (lf 3260675)) (node (lf 9731956871) (lf 9002857884217955877012) (lf 17114587351) (lf 3162439)) (node (lf 14429659287) (lf 15369609413) (lf 860201) (lf 2064508)) (node (lf 55528088969221) (lf 14966989007) (lf 16980549861) (lf 55528088969221))) (node (node (lf 1006706695) (lf 4058562945784431820814) (lf 53332555817045) (lf 3277079)) (node (lf 1543675923) (lf 101716973658265) (lf 9445746397716005191840) (lf 3293533)) (node (lf 17593863946260) (lf 15503909063) (lf 139104127590573) (lf 139653010145376)) (node (lf 1026915284316102788) (lf 15101206733) (lf 8523833435) (lf 1026915284316102788))) (node (node (lf 1122313) (lf 3288703017) (lf 139103322218709) (lf 3211559)) (node (lf 29138736029701) (lf 1548349) (lf 130307497435301) (lf 1179664)) (node (lf 10805797005) (lf 1044953874766004360) (lf 131407076245678) (lf 10805797005)) (node (lf 1035923583082487942) (lf 981902380739747986) (lf 68726725247036) (lf 1035923583082487942))) (node (node (lf 10268778629) (lf 12550824083) (lf 69825364418639) (lf 3178813)) (node (lf 117108257235077) (lf 174830805049402) (lf 131407143297191) (lf 125355600674856)) (node (lf 53328528744465) (lf 14832771277) (lf 2023669) (lf 53328528744465)) (node (lf 385069) (lf 52232641372183) (lf 140204578824383) (lf 385069)))) (node (node (node (lf 2508919334607006007301) (lf 12684992653) (lf 1008925627905638552) (lf 3178761)) (node (lf 13892722831) (lf 12416508055) (lf 53332690051153) (lf 3162443)) (node (lf 1237139) (lf 15369543813) (lf 15638241449) (lf 125358553464916)) (node (lf 10773348923201055662084) (lf 16040714439) (lf 16443547829) (lf 10773348923201055662084))) (node (node (lf 1543626759) (lf 12819226791) (lf 68725987057749) (lf 3293467)) (node (lf 5570224147) (lf 8254890043) (lf 194620404039779) (lf 3342687)) (node (lf 6789122479188201341064) (lf 127007486173319) (lf 1957999) (lf 138553901154406)) (node (lf 1324083581899038726) (lf 5839167571) (lf 16980599003) (lf 1324083581899038726))) (node (node (lf 22541666230281) (lf 97318390276241) (lf 16980386013) (lf 3326247)) (node (lf 10182836929063844724740) (lf 1423205656064114732) (lf 9003056068993060733092) (lf 139647641436176)) (node (lf 990879889287708812) (lf 181425459019852) (lf 60480388137040) (lf 990879889287708812)) (node (lf 26940786647049) (lf 50583239802900) (lf 9445872513900345000124) (lf 26940786647049))) (node (node (lf 11342585993) (lf 29140480991253) (lf 123710025195735) (lf 3326269)) (node (lf 14295670933) (lf 17114325179) (lf 9076870068535266164902) (lf 1474612)) (node (lf 1843361) (lf 15906480269) (lf 2007219) (lf 1843361)) (node (lf 1532077) (lf 51682885550102) (lf 9445881521099197104318) (lf 1532077))))) (node (node (node (node (lf 141838207991812) (lf 4094042157) (lf 9076798002144061472918) (lf 17249059040)) (node (lf 112709673787525) (lf 32988905898004) (lf 140202833862863) (lf 3326271)) (node (lf 47830433718279) (lf 1613893) (lf 57731273498665) (lf 138550545711156)) (node (lf 15100813465) (lf 7449747535) (lf 2056419) (lf 15100813465))) (node (node (lf 11074117765) (lf 4228259887) (lf 6376087635) (lf 3211535)) (node (lf 2951695242168969035784) (lf 1107989974287270038) (lf 436900847076114464) (lf 3342667)) (node (lf 1761431) (lf 56630687883271) (lf 7315693613) (lf 125358687682646)) (node (lf 125906229469349) (lf 6510223439) (lf 16577781975) (lf 125906229469349))) (node (node (lf 10134560903) (lf 16040452239) (lf 12839492372788973043788) (lf 3326241)) (node (lf 14161207443) (lf 12819341499) (lf 59930162520101) (lf 3309933)) (node (lf 155035032051730) (lf 14027366537) (lf 8523735087) (lf 155035032051730)) (node (lf 11342766215) (lf 12470404365078758055954) (lf 68727732019293) (lf 11342766215))) (node (node (lf 9731907719) (lf 3959840787) (lf 1826911) (lf 3309867)) (node (lf 12147925139) (lf 12685058221) (lf 61029808365639) (lf 125354526933016)) (node (lf 855771900466610318) (lf 6241787981) (lf 1007715) (lf 855771900466610318)) (node (lf 101716168335497) (lf 9003002018649834406036) (lf 69827243532351) (lf 101716168335497)))) (node (node (node (lf 2483101701) (lf 7315365933) (lf 15101272279) (lf 3195139)) (node (lf 13758472325) (lf 9002857885867424759972) (lf 17114587355) (lf 3260741)) (node (lf 118207768879251) (lf 1459212463857246212) (lf 860261) (lf 1835104)) (node (lf 55528357437477) (lf 7449862223) (lf 1859763) (lf 55528357437477))) (node (node (lf 13221798021) (lf 7449468967) (lf 14698569883) (lf 3326229)) (node (lf 7674638256168252850312) (lf 12416622761) (lf 141302345441489) (lf 3178845)) (node (lf 13745439023113) (lf 14430101703) (lf 68726792429613) (lf 125359358771296)) (node (lf 125905692565637) (lf 15101206735) (lf 8523849851) (lf 125905692565637))) (node (node (lf 11208417415) (lf 3288719401) (lf 14832853205) (lf 3260709)) (node (lf 29138736029715) (lf 12550824091) (lf 486445941139456036) (lf 3219847)) (node (lf 1532059) (lf 1044949476048404616) (lf 140203773452463) (lf 1532059)) (node (lf 15503581351) (lf 14698602707) (lf 68727664902204) (lf 15503581351))) (node (node (lf 92918464454789) (lf 12148170899) (lf 69825498701911) (lf 3162419)) (node (lf 12147957909) (lf 1135011022429913260) (lf 495453140528414758) (lf 1376296)) (node (lf 999903581619536014) (lf 5167947789) (lf 811059) (lf 999903581619536014)) (node (lf 8560081976655523119240) (lf 1761367) (lf 69826371108926) (lf 8560081976655523119240)))) (node (node (node (lf 2483200005) (lf 12684992677) (lf 123709622493337) (lf 3293443)) (node (lf 96216999387271) (lf 9002857885867424645268) (lf 17114587343) (lf 3211591)) (node (lf 10268893319) (lf 13758931077) (lf 15638257893) (lf 2080894)) (node (lf 55528894341157) (lf 16040730831) (lf 16980549845) (lf 55528894341157))) (node (node (lf 1543577607) (lf 12819243183) (lf 68725987057755) (lf 3326231)) (node (lf 1812111379) (lf 101716906541208) (lf 9445746396616225063072) (lf 3342685)) (node (lf 13745371906056) (lf 14430036103) (lf 139104127393965) (lf 126459138850916)) (node (lf 1368103) (lf 14027432081) (lf 8523833403) (lf 1368103))) (node (node (lf 22541666164743) (lf 3288670225) (lf 15101305045) (lf 3227943)) (node (lf 46730922074117) (lf 68723570860085) (lf 9003074085041039229124) (lf 116557896908816)) (node (lf 12684894363) (lf 647245) (lf 139654017433774) (lf 12684894363)) (node (lf 1384489) (lf 1744981) (lf 141304224653501) (lf 1384489))) (node (node (lf 11342520453) (lf 1482805) (lf 12913153249393756520526) (lf 3244349)) (node (lf 117110136316053) (lf 174830805049390) (lf 9076870068535266394310) (lf 126455112319016)) (node (lf 158336117121040) (lf 15906513101) (lf 2056437) (lf 158336117121040)) (node (lf 483375) (lf 51682885648454) (lf 9445881521099734106334) (lf 483375)))) (node (node (node (lf 9463472261) (lf 15906349229) (lf 1794139) (lf 3227913)) (node (lf 11745222791) (lf 12013854871) (lf 53332690051105) (lf 3195211)) (node (lf 14429642899) (lf 125907840311429) (lf 128108541542568) (lf 126458065109076)) (node (lf 10773348927599370608644) (lf 13893165199) (lf 16443416757) (lf 10773348927599370608644))) (node (node (lf 2617434119) (lf 11745419407) (lf 68725987057741) (lf 3326235)) (node (lf 3025491222364862709779) (lf 4228341811) (lf 15504023779) (lf 3162467)) (node (lf 7969714099905612644488) (lf 127008023044231) (lf 8523735143) (lf 139653412798566)) (node (lf 1324114368627269638) (lf 6107603027) (lf 16980598971) (lf 1324114368627269638))) (node (node (lf 9739988966106397196292) (lf 97318457409704) (lf 139103053717709) (lf 3162411)) (node (lf 10182981059645083369476) (lf 1423205656064065580) (lf 9003074083391570215076) (lf 98966247473176)) (node (lf 990895282853200020) (lf 1695949) (lf 60480388137008) (lf 990895282853200020)) (node (lf 468400752277372964) (lf 46734747664404) (lf 9445872513899808129212) (lf 468400752277372964))) (node (node (lf 11342651529) (lf 33538661720085) (lf 15101321435) (lf 3211583)) (node (lf 117110136283269) (lf 1564847) (lf 9076870067985174806694) (lf 116560312827956)) (node (lf 10805780625) (lf 8707854109071898083468) (lf 2056439) (lf 10805780625)) (node (lf 1532079) (lf 9076798002144061571270) (lf 9445881518900173848766) (lf 1532079))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d0e192846d07ed 0xa8e15185850555 0xa5a155c0d90269 0xb9c146c28d0afa) (w 0xa9a14bc0f90356 0x694146474584d6 0x16bc2f6474781f2 0x1d2e1de83f88e93)) (q (w 0x1d362e6856907b5 0xd3a3a7c5690bd9 0xdec04847518a36 0x178c2bb85de86f7) (w 0x178e06c82828bbf 0x136e26d857909c1 0x13e2270c2470141 0x17aa3a9c5850b1e))) (q (q (w 0x11fc1b047558a7e 0x15c41fc47578912 0xfb42bd83e48eb3 0xfb62c483e687cb) (w 0x17623adc5970bb2 0xf723aec5970b76 0x16bc2e8475f877a 0x43408880088ec3)) (q (w 0x10042c18406821b 0x1006240832f0223 0x50a203c6c90cb1 0xad437744818302) (w 0x196625d84ec856b 0x1a7a3b1c3bd07ed 0x16ec2ee47658d9e 0x16ec17485dc8ecf)))) (q (q (q (w 0x14242b147698c06 0x1db60c0870e8ed7 0xa8a3b7c33700a5 0xc0c15347718606) (w 0x147438847738b4a 0x106438547758dde 0x1de628e84d68eef 0x1b843bdc2b30ddd)) (q (w 0x169c0e484fa8efb 0x1c343778713066a 0x1dfc28d87128eff 0x1dcc38b477f8dde) (w 0x1e0e19a84048f03 0x17a23c2c5af0bd1 0x1e261fb87878ad2 0x1c3a3c5c31307c5))) (q (q (w 0x16bc2f5478d8836 0x1e4619b81108f1f 0x4223b3c6030ecd 0x161414847938c62) (w 0x1e5e0bc813c8f2b 0x5a23ccc31307c9 0x14842f0416982f2 0xad437e479b8866)) (q (w 0x1e7629f876a856b 0xd7433386bb0d49 0xcdc004479f83f2 0x7e430d86688f43) (w 0x1e8e2d282a68cd3 0xf7a3d2c1c70545 0x15bc26847a7877a 0xbac2cc85dc8f53))))) (q (q (q (q (w 0x18ce36586328f57 0x1eb6231859707cd 0x80231bc61b0c6d 0x15ec2ee47af8422) (w 0xcde19b84048f63 0x9cc3d9c14d0195 0x16a427e47b581d2 0x1ede175829089fb)) (q (w 0x1eda3dcc1c10545 0x1eee2cb80fd04d6 0x177a17dc2fb0401 0x121408847bd8a42) (w 0x1f062da85ec8f7f 0x1f0e2c185910551 0x7e23e2c57107bd 0x14fc2f746678cce))) (q (q (w 0x1f2622e87aa8f8f 0x1f2e25d853f09d9 0xaa23e6c30302dd 0x16643db47cf8b56) (w 0x11843cc47b784d6 0x1f4e03d813e8fa3 0x59c1cd842d0931 0xc6426e416782de)) (q (w 0x12662b88282885b 0x18423eac5bb0bed 0x1c33187d78d96 0x137410d853a8fb3) (w 0xba410047db89ae 0x1f5c35047dd85c6 0x1a823ebc35d000e 0x159c26747df8d96)))) (q (q (q (w 0x1f8e23783f68fc3 0x1f960a884510861 0x13623f3c53309ad 0xbb410047e98a66) (w 0xb41bf42e585ca 0x1fb60c984d08fd7 0x32a30cc61b0c31 0x15b4266461b84de)) (q (w 0x9c42c947ef87b6 0x1fce07387b68fe3 0x8023fac19303bd 0x3e43db47f784e2) (w 0xf7405b81468ff3 0x1fee2d785cc816f 0xf6a3fec5bd0b25 0x170c10047ff8ae2))) (q (q (w 0x20061d584aa8b87 0x18463098611000d 0x184e142857107b9 0x4e2401c14f02d5) (w 0xdb42e6480580ba 0x73c3fb82a6900f 0x202e135828e9013 0x7e20e2c1c50401)) (q (w 0x15ac14147d98fb2 0x198e33181f8901b 0x203e1ee85690b99 0xd72408c5670999) (w 0xb8410046a18d42 0x15a42e842e185ce 0x20560a884309027 0xa422e0c5c1091e)))))) (q (q (q (q (q (w 0x3641424817842e 0x206e13082949033 0x17b240ec53509b1 0x182c003481f8ad6) (w 0x11bc3b1460b8c1a 0x1d8e08183fc8c1b 0x13722fcc5bb0bf1 0x55c0b848218642)) (q (w 0x208e29185cc82af 0x4ea412c3030c01 0x5340af482781aa 0x20ae2b585d09053) (w 0x1ed23d9c0e90f65 0x72437747b5879a 0x20be1e48402905b 0xb3e16882cf0b25))) (q (q (w 0xb4629582d90b9d 0x1d961ae87650d71 0xb24177447b88f6 0xbbe11f80a08593) (w 0xfea418c07f0289 0x151c2f448338206 0x20de18383e4906b 0xa1441cc56f099d)) (q (w 0x20f62b684ec9077 0x26c057483f87f6 0x210e29f85e89083 0xffa422c54f0401) (w 0x1012423c3cf08fa 0x21262d5812107a2 0x1e02425c4bb09dd 0xe742ab47818206)))) (q (q (q (w 0x15242a5879e909b 0x213e25f84f88a97 0x17c2428c53f1095 0x159c27648538a7e) (w 0x215e1da84b690ab 0x148c2e7445988b2 0x14f419184fe90b3 0x217629184d290b7)) (q (w 0x860a180210281 0xa92124c09b0491 0x14f42f4485f839e 0x218e0a782d290c3) (w 0x1c7a205c40b105d 0x8dc3d7482f8a7e 0x12e02584fa8f5f 0x13ea432c53f0f09))) (q (q (w 0x186400348678b42 0x21a624181108c33 0xbea435c09b02dd 0x6c414942fb8602) (w 0x904152486d8b3a 0x1d1411e82a890df 0x16fc100823d84d6 0x16a43a248718afe)) (q (w 0x21d619183f690e7 0xa8a40bc8170525 0x157a43bc1b705e2 0x8fc0b748798a7e) (w 0x1d1243dc2ff0546 0x9c0b1487d85f6 0x220625d84f090ff 0x220e29085ad0bb5))))) (q (q (q (q (w 0xe8a43ec5a510f9 0x14fc27943a3813a 0x221e22a83e6910b 0x1a32444c2570da9) (w 0x1f7e188835d0fbe 0x1dca445c5230a52 0x17fa446c26b0226 0x6d22fec5fd0afe)) (q (w 0x13822ffc0270432 0xa41bd44e18742 0xbbe02682ee86f7 0x2232200c40f0801) (w 0x16643b4488d8562 0x1fa62ca87e88ed3 0x2072216c59b0859 0x166c410481d8b2a))) (q (q (w 0x20262d488089043 0x1a447c50310a1 0x183c00346178c2e 0x1e30a80068c1f) (w 0x7e230ac65f03f1 0x19940fc465f8cc2 0x1986338826883f3 0x9a2332c66f04d1)) (q (w 0x1a741ae42698ce6 0x19c634f835c8cdf 0xd72339c6a306b9 0x1a9c1ae469d8d4a) (w 0xf1e35683c686bb 0x12f234fc6c10979 0x1b0c25e46a38d8a 0x12f635f84bc8d4b)))) (q (q (q (w 0x1a522dcc6d10b71 0x1b3430a46958d9a 0x199636686648c2b 0x12f2337c6cd0cdd) (w 0x1b3c32544bd8d9a 0x183e367860e8c97 0x19c232fc6cf0cbd 0x1b2c30f46718d9e)) (q (w 0x18ae365862a8c3f 0x195a326c6cb0c99 0x1b2c34646578d96 0x1a6636586988d1b) (w 0x1a7a1e3c6cb078d 0x1b24327469f8d96 0x1a3e364868e8c9f 0x1a312c6c90c49))) (q (q (w 0x1b240fc40078d92 0x19ce364867283f3 0x18f2316c6bb0c59 0x1aec348463d8d76) (w 0x1a9e35d86b48d23 0x1a7230bc6bb0c2d 0x1a24343469d8d76 0x194e34486528d0f)) (q (w 0x197231fc6890c7d 0x1a24310465d8d12 0x18be344862e8c43 0x191a33ec6890cf9) (w 0x1a2413446478d12 0x1a2640482a284d3 0x20ea356c56f0509 0x64c26946b58326))))))) (q (q (q (q (q (q (w 0x64c3d482808d77 0x1b0618d80088d7f 0x11541f383e5079a 0x98c3ec46c38b2e) (w 0xa0c0c886c584ca 0x16a427d46c9850e 0x1772366c1c90d97 0x1b4629c86cf843e)) (q (w 0xf9c1f283790b12 0x11543adc75b0b2e 0x202617d87a28f53 0xa4a41dc53f0e09) (w 0x22462cc826b034a 0x176239cc50f0e71 0x1740f246d18da2 0x64c140489384ae))) (q (q (w 0x225e18383ea912b 0x226642c856b1129 0x16b427f853d0bd5 0xac147489b8b0e) (w 0x227e345830e913b 0x1732450c5ff02c5 0x1f5a451c4cf0ace 0x12b2452c3c1077e)) (q (w 0x86c29c48a78752 0x22ae3e282829153 0x1f62406c80d0ba1 0x17ea456c1b90376) (w 0x11ac3e048af8b76 0xe9c1d4835c8f83 0x22ce2da85e89163 0xa5429c858b0bc1)))) (q (q (q (w 0x58c2ff80890116 0x157245bc599116b 0x162420248b98a4a 0x22ce23588b29177) (w 0x22f600386350215 0x1e6e256879b0ac9 0x1772136c26d10c5 0x12942f684330b5a)) (q (w 0x157444185ea917f 0xea445283dc9107 0x10aa460c4a3074e 0x22c41df85b5016e) (w 0x2de0fc86690c76 0x16c02b81331181 0x12341e787e49183 0x47c06547e58b7a))) (q (q (w 0x53413783d10197 0xfc45e48c381ce 0x4e40f180d701a2 0x1b1c29848c58276) (w 0x11c41ae48c78d3a 0x22c425684ab0876 0x35c0c783109193 0xf6c2a3868d016e)) (q (w 0x1a840f285b707ba 0x23042f6874f0bde 0x128c25083a70752 0x1ffc16240b78f82) (w 0x142f68149093e 0x19a40df82df0b6e 0xd7431f865d0cfa 0x8343e085250996))))) (q (q (q (q (w 0x15ca16fc1e503c6 0x52416247ff898a 0xb1621a83da8293 0x232e21a846b0951) (w 0x14fc26481bf03bd 0x16b42af88350ae6 0xc442ef85dd0a42 0xf7c05d8433093a)) (q (w 0x1844068813507ba 0x1a3402d8057114a 0x2324350865d118a 0x20d646583a9074e) (w 0x12b42b284330f79 0xbd40fb82f6918b 0xbde264857285eb 0x158a464c53d0ac5))) (q (q (w 0x6dc29e81e31182 0x49c18182ad0c02 0x1c342d1849504d6 0x6ac14a48cd8b76) (w 0x26c004820101f2 0x5ac0b7814f012a 0x5ec461826b0606 0xeac36a8495024e)) (q (w 0x23342cc85bb0f36 0x233628a870b0e1a 0x132c2a288a507bd 0x23042b285630a4a) (w 0x78c00780570266 0x15c0df48a583be 0x14941ae82df0cba 0x1594238853f0a8e)))) (q (q (q (w 0x1f0405b88bf1106 0x22940db82ad05e2 0x1c5c2d5826b024e 0x171413b870d0e22) (w 0x20d446240b78b32 0x233430380b70e2e 0x1c2c2cc85150936 0xb7e21d88a6816f)) (q (w 0xfac45b822106f5 0x118c07e85e102c6 0x5cc0eb858b0b32 0x17fc14a437b8792) (w 0x166423180fd02c6 0xdee0b981d706f6 0x1b6423180fd116d 0x5cc0ba837b106b))) (q (q (w 0x10341f3437b83ae 0x166423180fd1107 0x1abc22348a58792 0x22fe21088a78cde) (w 0x1b52452c8a5016d 0x118c2f048c182f6 0x20d40bd86d8919b 0x181c46288358756)) (q (w 0xdec45281d70936 0x1e6a462c515016e 0x229446285bb106a 0x166428a81d706f6) (w 0x117c3c540b7816e 0x2de17580b686f7 0x1e2e04280710161 0xbca41ac5210ab9)))))) (q (q (q (q (q (w 0x2c2452c6870b6e 0x21403883610762 0x231423288b6918b 0x214438948b781f2) (w 0x1b5445b800903a6 0x16ac13582ad036e 0x214646187e5024e 0x233e04a80890151)) (q (w 0xbe4004820100ce 0x214436a88b705fe 0x75c38887e51186 0x2c2428c2570496) (w 0x1c41b083b7010e 0x10241e883cf0012 0x27411f81d509ea 0xab40b78601012a))) (q (q (w 0x168c09384950606 0x1b5438b85bb04d6 0x95c12581d710a2 0x95c46040878a2a) (w 0xe3c2ae4087810e 0x1c3404380b690a3 0x1034201408785d6 0x22de09380b78792)) (q (w 0x13323c8c1250f21 0x16bc42c48d18a46 0x235633a82da91a7 0x17542e682bd0c2a) (w 0x228a46bc523087a 0x1c2a46cc523087a 0x95438a871111ae 0x235e0438277049e)))) (q (q (q (w 0x16c415e866f11a9 0x17542e683a70752 0x2364291818f0aca 0x6ac01848db887a) (w 0x1c5446d87108357 0x21c46b870b04ee 0x49419b40878a2a 0xfa418d8009066f)) (q (w 0xf242cf80fd1186 0x44246bc5ab081a 0x16cc2e848db8926 0x237e2d1860091bb) (w 0x21e38688d7010d 0x235e2a181b909dd 0x2386113822b0bd5 0x238e113822b0bdd))) (q (q (w 0x134a472c26b0529 0x19bc35448e78032 0x169c19a83fe8d53 0xc3c30c869291d3) (w 0x18a406f48eb8032 0xbfc12440df8c16 0x23b618188ae8493 0x206e2b9818b1035)) (q (w 0x1fba477c4bb0ae5 0x17323f7c52d0612 0x10427848f19022 0x8ac112884a91e7) (w 0x16c06b813a91eb 0x23e625d84ce91ef 0xe2447dc38f09d9 0x23ce01f88f291fb))))) (q (q (q (q (w 0x239a47fc365061d 0xdc426948e7832a 0x49c156490186d6 0x2392482c5ab1207) (w 0x1772483c59905d6 0x1332484c2950b16 0x1664484490b86e2 0x243625d88f29213)) (q (w 0x15ca487c5210bb1 0x20442e74911898e 0x244e0e782ac9023 0x79248ac6090bf5) (w 0x1e0a48bc19500b6 0x23923c1c3c9081a 0xbc42f648a19142 0x246e2db85ea9233))) (q (q (w 0x180248ec5b10ba1 0x16ac19b491f8b0e 0x24860db81e0866f 0x1782491c3bf07b5) (w 0xf2447449258b7e 0xcd41a948e9881a 0x24a604280ac924f 0x24ae238846b0d39)) (q (w 0x24b6238846b0d41 0xd82162c3bf0589 0x1dca497c48d0926 0x148c2b24931824e) (w 0x24d619783609267 0x173218bc31706a9 0x16c42e643558b5a 0x24e619a8110926f)))) (q (q (q (w 0xcbe197849307fd 0xd2a49dc24b0f15 0x1752012c353004a 0x2274148493d85aa) (w 0x24fe1e88008913b 0x17f2498c26b1261 0xbfc42f49419192 0x3f4170829090bf)) (q (w 0x9be13782949287 0x1bd24a2c3970aad 0x23f42554947855e 0x2526021832a91fb) (w 0x1b1e18886910d8d 0x14b629683090e99 0x1d361c3838309d9 0x21400448fd91fa))) (q (q (w 0x2c605780b1012a 0x1be032806f0011 0x2aa4a5c3190369 0x1ac004415982b2) (w 0x1d40798144929b 0x253e22a83e4828b 0x12a4a8c5231021 0x143c37a404b8092)) (q (w 0x254e08183f88deb 0x252a4aac3ab0959 0x1a2c188494b8636 0x138430049578c16) (w 0x256640b81b489c3 0x5ba43cc50910f1 0x162c27040a18142 0x256e2cf829089c3)))))))) (q (q (q (q (q (q (q (w 0x257607080ed0011 0x22437c24510dd 0x252c1f2495f81ce 0x25860db82a29297) (w 0x17a24b1c0d907b9 0xf241f149658a8a 0x17ec43785c292cf 0xf8a437c2fb0bfa)) (q (w 0x252a4b4c4150632 0x3e4436494b882a 0x12ec28184ce92d7 0x257e07c895e92db) (w 0x109e210842707b9 0xf9a4b7c5af0ae5 0xf92016c3e3005a 0x13da4b8c0fb0636))) (q (q (w 0x16842a684f78662 0x25d61d784b292e7 0xfa62cd831907d1 0x233226ac4d507d5) (w 0x19340ce48cd8b2e 0x1f262dd87c892ef 0x221a4bcc31909b5 0x7c09f48878b2e)) (q (w 0x1f4a00fc0ed02c6 0x1e409e47d382fe 0xde429c407982fe 0x25ee092840882ff) (w 0x25f61d284670961 0x10341bdc59706f5 0x5d4400497f8792 0xcee19d84089303)))) (q (q (q (w 0x219a3d8c5890f61 0x219e19c84bf0396 0x1e46242840f0f21 0x1e3a4c1c3b50965) (w 0x17409d49858a7e 0x262618c83e4930f 0xf341f3498b81ee 0x263e110853a931b)) (q (w 0x13724c8c3cd07d1 0x12242594993897e 0x265e0458160932b 0x5024ccc17d0965) (w 0x62c26d499b81de 0x262e20c898a933b 0x259a4cfc43d07b5 0xf3c20149678632))) (q (q (w 0xf3c24684029343 0x264607289909347 0x45c4d2c06b0285 0x26a618182ac934f) (w 0x20924d5c5ab0559 0x26b62dd88258b4a 0x180c3ae49af8a7a 0x72415449b188aa)) (q (w 0x3dc2cf82929367 0x9ac2ce8292936b 0x26e603f8142936f 0x6fa4ddc1870279) (w 0x8640d949bd8cae 0x26a62d289a8937f 0x26da4e0c2af0521 0x9b24e1c2af034e))))) (q (q (q (q (w 0xcfc49f426d85fa 0xbf62d381110806 0xa9219fc23b0aad 0xef41fd493f8b52) (w 0xdc4210835c938b 0x1e0e2d38782938f 0x6f23f8c5a90fe1 0x272627684f1045e)) (q (w 0xe8a4e5c4bf0d99 0x4c425543a38762 0x8041728924939b 0x34c06d8618924b) (w 0xebc1da8360939f 0x274e163820093a3 0x27562ee85d9043e 0x259a362c6c50505))) (q (q (w 0xb642e849678b36 0x272e28c89ca93af 0x15524ecc20d0ba9 0xa024edc2470742) (w 0xcb24ecc2d913b2 0x205c43e49dd8706 0x1eee15787ba902f 0xa8a42fc5a910bd)) (q (w 0x73c42749df85fe 0x1e1e3c383f8909f 0x27861e4840d07d1 0x278e30085890811) (w 0x17a24f2c4671085 0x1d7a4f3c5af08de 0x1a409e49e9887a 0x14f42ae49eb822e)))) (q (q (q (w 0x166c18c83ea93db 0x1ef616a87bc93df 0x27c61be82210a71 0xacc418c41b1061) (w 0x27d603f813c93e7 0xb74188868f0cf1 0x27e62c483ea93ef 0x210241bc0cd106d)) (q (w 0xe5425b484184b6 0x111e1b38446896f 0x25e04b82ff02dd 0x218a427c5a9109d) (w 0x216c3c3486384e2 0xa94081858f07fa 0x216e23785a90546 0x220a440c5051101))) (q (q (w 0x220e23183c90b2e 0x259a4c7c37d131d 0x10644c84967881a 0x224615788909323) (w 0x24324fdc5051095 0x166c4b4490d8a0a 0x27ae15989ea92d3 0x1f2a361c4150d85)) (q (w 0x110429647cb8a06 0x250e2cf89428a5b 0x226a468c50f11a1 0x5ec058489b8afe) (w 0x21be2d2886e8163 0x1fba48ac5a11229 0x10ec1ae47ef8882 0x12ec3f649fd886a)))))) (q (q (q (q (q (w 0x24242c484d48fdb 0xbac23185dd0bbe 0x5fc1f544d581fa 0x24242ef85890436) (w 0x118c07e82eb0f56 0x14143f6417f8b2e 0x1fb64f881628a0b 0x23d40ef49f18bbe)) (q (w 0x27fe0cc828491eb 0x164a3eac6030fa9 0x16944764a018982 0x185c2a3866691db) (w 0x15ac13282630bd2 0x280e29384cb050a 0x1c1c375888d0e81 0x281608283f88e83))) (q (q (w 0x414503c3250fad 0x11e2504c74b07ee 0xf6a505c6710d72 0x255c506c35d0872) (w 0x201c1ed4a0f8c32 0x18a406e4a118882 0x8140cf4a138c16 0x43c0718140942b)) (q (w 0x167c4ac89b481c7 0x1f8442c410f81ee 0x12dc25a41418a46 0x8941178562896f) (w 0x21662b489648fc3 0x231a4acc0d90d69 0x8262ae85630412 0x274a4b2c26b1381)))) (q (q (q (w 0x5740af8243043a 0x211a0b4c16b02d2 0x17a210ec5a7066a 0xcb2121c5b508e6) (w 0x11d43cf48478d36 0x98c2f149c188e6 0x274e30188ec8bc7 0x285e2bc858d07d5)) (q (w 0x286625583670951 0x1aca50dc0e90011 0x13e2223c4470ce6 0x287625f81c90a32) (w 0x16fc15481c10401 0x187250fc57f0b16 0x2886030861d8c16 0x288e0ce86170ca1))) (q (q (w 0x289633186570379 0x17ba513c4750bdd 0x11441b04a2988de 0x15bc277445188ca) (w 0x16ac09084029457 0x64c1424a2d87a2 0x7cc01181ec945f 0x161428d84f89463)) (q (w 0x87c0b14a338b1e 0x1abc2214a358442 0x5c5114a378cde 0x1572511c2810506) (w 0x28e62a285e9070a 0x202a3c9c60f0f25 0x2d45094a3b855e 0x11b423486a0947b))))) (q (q (q (q (w 0x20240e087f6947f 0xac443647f78546 0xbec30040f381e6 0x21b62d489b29013) (w 0xc6c07a841907c9 0x29062d48a1c9367 0x1d22521c43d07b9 0x1a641964a4588de)) (q (w 0x5d44aa4a478d42 0x1aa635483ac92ab 0x50a295c52b0f3d 0x3344f74a498236) (w 0x44c0a149ef826a 0x211a525c41b00fe 0xc8c3b148478c32 0x16a427f8763855a))) (q (q (w 0x293e1e28572949b 0x43a528c0ed0279 0xfea087c26b0562 0x44c2404a538f26) (w 0x10cc1ed44818836 0x82c10784ce94ab 0x29660c881e494af 0x17a52dc1030559)) (q (w 0x10e42e6461d8c3a 0x16141474a5d8b62 0x34c3c9428f8aea 0x29861f8857294bf) (w 0x173a531c5430f3d 0x11bc2524a658b5e 0x22ae06c88aa94cf 0x29a629385250f3d)))) (q (q (q (w 0x17a2535c2630501 0x7822a4c4710a92 0x4743d94a6d89d6 0x4da3d9c3cd04e6) (w 0x1342537c10501a2 0x22020cac1950616 0xfda440c1bb064e 0x5da538c38310b2)) (q (w 0x792539c35d0c8e 0x19fc1794a758266 0x1741d64a778cbe 0x29e611681e2875b) (w 0x17324b3c46312cd 0xa1253dc5b10842 0x10dc4584a7d8eb2 0x186253fc4a90956))) (q (q (w 0x173a540c105020e 0x1d12541c5b305ae 0x81c3cf4745855e 0x19cc3598444950b) (w 0x2a2620a84b2950f 0x1592545c36b150d 0xd9c2ae4a8d86ce 0x2a3e29485cd06cf)) (q (w 0x102a548c5230ab9 0x1572205c5ab024e 0x1d52549c8b10a52 0x27123aac53f10aa) (w 0xef45084855921a 0x2a560db84f2921b 0x13ba54bc45707c9 0x14fc4218a998ace))))))) (q (q (q (q (q (q (w 0x185433a82dc9537 0x8b411984ee953b 0x15c0838136953f 0x2a8e02181e29543) (w 0x158a552c32d0076 0x28f2553c38f070a 0x1d2c1fb8aa98082 0x122c4e94aab877a)) (q (w 0x186419383fa93a7 0x14a42b24aad9502 0xc442108922955f 0x752491c69306ba) (w 0xc0c0b7804d047e 0x10aa558c17d1352 0x242c1ed42c38586 0xc44506490b8612))) (q (q (w 0x10942b94a0d8d26 0x282419288fa9567 0x2ac62458ab091f7 0xfdc55ac38b0f09) (w 0xc9c42a4ab788ea 0x184447d86a090ab 0x1adc22248fb877a 0xfec1fb8a81084e)) (q (w 0xef41ee83df06d6 0x2aee1ad84449573 0x18641fd80571545 0x10e448e4abd9502) (w 0xbac22e88a0923b 0xe244234abf8b32 0x1c5a560c0d101ae 0x95c0f184eb0be2)))) (q (q (q (w 0x1c3c2cc82eb0ece 0x17c609d81770e2a 0xbac3b388530e2d 0x17b438b48538b32) (w 0x214e429870e9587 0x1b6c1dc851f069d 0x15402e88530e66 0x15cc33082bf0be2)) (q (w 0x10d42128439060e 0x9dc1ee83df0866 0xc8c3a581050986 0xef425d83f709c6) (w 0x109440d84d08be3 0x198236dc0cd07b2 0x26a2161c56b0586 0x1c5c135818b1242))) (q (q (w 0x15cc2da881b91ca 0x166417586db0586 0xef43a5810304ee 0xb0c2b946db819a) (w 0x1b6c38a84390b62 0x23ec32185f1025e 0x654485860f0c2e 0x41413b83bd0976)) (q (w 0x1782161c74b020e 0x166438b85bb106a 0x238c53c45f185d6 0x12ac2db82f30262) (w 0x11142f885e90bde 0x1c5a2f8c5c50866 0x17c2321c70f13a6 0x2a0435b83dd06d6))))) (q (q (q (q (w 0xe0c1ad860f0cfe 0xf7c18588470716 0xb0c3a58105020e 0x1c522f8c3bd07ee) (w 0xe0c1c585f11522 0xfdc1ef830b108e 0x1d2c0838105077a 0x8940df45f18586)) (q (w 0x241a36dc1e103ca 0x195436d818b019a 0x4bc08280d70c1e 0x1d2c08382c30be2) (w 0x1704045836090a7 0x116c1b0492182c6 0x10cc253870f0896 0xb84472857b1242))) (q (q (w 0x9ac46089a9039e 0x1e1438986d50e2e 0xe0c1c5838d0146 0x1fbc42380830702) (w 0x62c0c788530e2a 0x182c32a86230db6 0x35c096812f0c1e 0x41c16185f1019a)) (q (w 0x1d2c1fb8103020a 0x127c5394083877a 0xfec09a805d0712 0x109c47d810514de) (w 0x654440808307ba 0xb0e1de84bb1216 0xaec321891d0e29 0x10a423985730cc2)))) (q (q (q (w 0x34447d861708d2 0x22040ca890b0586 0x20c13b83bd0976 0x1abc1c4866e8587) (w 0xdac21384451572 0xe361de83dd07be 0x11b409a8a8113f9 0x17c61de83dd093e)) (q (w 0x2a0430c8057026d 0x198623a86428c47 0x1a5c1fd80050659 0xd743388a810c46) (w 0x3e403881aa8d5f 0x53c0048201010a 0x13411f82ef029a 0x5f40b7816b055a))) (q (q (w 0xfec38b81030606 0x1c3c1c0838908ea 0x17c4357826b0b52 0xc1c21384670e26) (w 0xef41ee83df06d6 0x1361de83df0616 0xfec0d5c04303c1 0x1b6a11fc10700ae)) (q (w 0x183c1fd8655025e 0x35c1de823f1582 0x199446a46af81a2 0x13242e985730576) (w 0x108421483db0996 0x214e12b81768ccb 0x2a0455e81dd0272 0x1fbc06b835d0c8e)))))) (q (q (q (q (q (w 0x344357818f0cca 0x63e1de8277009a 0x78c1dc893b0011 0x6dc0e982ef029a) (w 0xc0c156816f02d6 0x1c5c081812f02fa 0xe041c4847507f6 0x119c1de870f031e)) (q (w 0x1c4c2d4826b009a 0x132c1aa8914831f 0x10f438b83db0606 0x1c540c7849b08de) (w 0x119c1de8713120e 0x134357818b019a 0x13637780830586 0x20e2e28243150d))) (q (q (w 0x63e00480670161 0x27f42f488a50bdd 0x13ac4d487170106 0x6c0f081b70372) (w 0x40c19289570022 0xdac1fb8107020a 0x1d2c1de83dd07be 0xd5608289568587)) (q (w 0x1abe1b58665820e 0x78428b81b709f5 0x12fc35780110036 0xfdc19187130b52) (w 0xb0a46ac711077a 0xf741ef88d504d6 0x17a2161c74b077a 0x1c52472c5e10b5a)))) (q (q (q (w 0x26a438b82c30f0a 0x6c0f081b709d6 0x9ac46a89570022 0x1d2c08381050206) (w 0xf741ef836b07ee 0x9ac4d442c3877a 0x23ee2d985ce91ab 0x239429083670105)) (q (w 0x63a041c43313fa 0x11741dc815f029a 0x28c38786d51182 0x255c1b2836f094e) (w 0x92c049808307b6 0x7940dc84eb064a 0x6c440d81e10db6 0x40c48382eb0316))) (q (q (w 0x183c32a86270e96 0x1c442ce83bd07ee 0x1c3c55887168107 0xd941b684a70ff6) (w 0xc94507844107b6 0x24e1de83f709c6 0x67c0f181f5037d 0x1c52051c6db142a)) (q (w 0x40c041826b0126 0x185c32880a30e96 0x2a0413b860f0caa 0x33406b812d025e) (w 0x41c082804d0586 0x191c42940838e96 0x2ac438b847506ba 0x138c24f870f04d6))))) (q (q (q (q (w 0x4400d81e50206 0x2a841b5835511ee 0xf7402683df084e 0x1c5a049c083077a) (w 0x19c423a818f91aa 0x40c04986db0caa 0x4400d81e1036e 0x2a841ee836b06aa)) (q (w 0xf7c0268083084e 0x16c3ef4093877a 0x24c1fd81370712 0xf741ef842706d6) (w 0x24e041804d077a 0x11d427981b7031d 0x18640818923071e 0x195430b86510146))) (q (q (w 0x41c06b80d10c1e 0x28e1fa812f04ee 0x2410080970121 0x9c10c814d029e) (w 0xbac0b1890702be 0x246387871502fa 0x28c1b184410876 0x33404184670866)) (q (w 0x25e02680930206 0x1c3c38b826b1561 0x24422e87148147 0x11e43fd80918e1e) (w 0x1ae408180cd08ce 0xdb425681070c1e 0xd5c1ac836306ca 0xef404b83db0cca)))) (q (q (q (w 0x34406b8083009a 0x8fa04bc093025a 0x194c55e8619142a 0x241c0d88008825f) (w 0x24438a811d0246 0xd741b184410123 0x4bc06684670e22 0x9dc02680d701a2)) (q (w 0xef404b83fb0712 0x27f404980830842 0x4bc04183fb0712 0x24c06b80d1012e) (w 0x63e1de8277009a 0xd8c1b687fb0121 0x246233847306ba 0x24423c83591245))) (q (q (w 0x20c1fd8389019a 0x34404b812f0d7a 0xf6c13b809301ae 0x13438883bd031e) (w 0x16ec4f686008123 0x81c0f2419f8b4a 0x17542d982db0416 0x9dc0cf87151422)) (q (w 0xf6c1b6836508ce 0x7d609984ac833f 0xc9c11f8a151549 0x19d433c860b0c9e) (w 0x67a11fc12f0d36 0xd940fa823f0606 0xfec1c4871706ba 0x35c0688097025e))))))))) (q (q (q (q (q (q (q (q (w 0xf6c13b804d0126 0x11a423783bd031e 0x255a026c0910106 0x444ab408386d6) (w 0xe2400887de8123 0x4ea049c3fb026e 0xf742f8849f0022 0x24a04bc3bd07be)) (q (w 0xf7c1b5874b084e 0x1bba097c3bd07ba 0x295c16e404d809a 0x1bf40c9828704c6) (w 0x109442384bb0ae6 0x185c33d844506b6 0x67e2e58286831f 0x7d637e89590326))) (q (q (w 0xf7c1b58107031e 0xfdc31186b707ba 0x1abc3a58105077a 0xef41ee83df0e96) (w 0x1c044e98708831f 0x13ac2f7423f8e0e 0x15ac1788ac28587 0x1bf440c82a30ee2)) (q (w 0x4400d81e1036e 0x40c1de83df031e 0x36437e418f8e96 0x4ac02682b7031e) (w 0x1e141c5879e831f 0x2a841aa809286cf 0xef40fa83dc8127 0x7d6026818f071a)))) (q (q (q (w 0xf7c1b584270125 0x63c0fa83bd07ba 0x16bc486835c8127 0x1bf20fac47308ea) (w 0x24c06c8355809a 0xadc4e087808127 0x13b436d436f8256 0x1e7c32f838f0caa)) (q (w 0x129e0f081e5044a 0x984131820706dd 0x8941aa8819050e 0xdac00d81e103ca) (w 0x16c1ee83df026e 0xef40c7809301ae 0x273436d4093809a 0x27f432a8a090706))) (q (q (w 0xc2c0c98a810c1e 0xfdc3a58107020a 0xf7421d843507be 0x2a720c7c3bd01b2) (w 0x7941318207044a 0x6c40c828703c2 0x10f40c780910cca 0x3641ee83df0876)) (q (w 0x1d2c08281070dfa 0x36404b418f877a 0x134049818f06aa 0xd9a049c6ef009b) (w 0x63e3c287490466 0x99425d896f0719 0x4dc01d8619065a 0x1a84540869907f6))))) (q (q (q (q (w 0xf741b5847506ba 0x3641ef830b084e 0x1a1c1794355877a 0x29321b3c23306ba) (w 0x12ec00486e903a6 0x2afc2b980f90972 0x9ac0be80b30176 0x90c178853d0f26)) (q (w 0x1b7c37286eb0bda 0xdbe26183f70082 0x1ac2ff826f0011 0xbac00f813f02c6) (w 0x1e340c380ef0b32 0x1bf400fc70f0e2a 0xef4212843906de 0x10cc3a581030126))) (q (q (w 0x22137c30b0986 0x60420d8021134e 0xac443940218562 0x1e4c05980210e62) (w 0xe2c1928a2705e2 0xdac0818093150e 0x1d2c1de83f70082 0x23bc19640218616)) (q (w 0x1a8430c86990176 0x1e142d7838b06ba 0x8437e436f8082 0x24c13786e106de) (w 0x1d2c1fb83dd06d6 0x861de83df0616 0x1bb437586030f91 0x7a137c6df0dca)))) (q (q (q (w 0x9bc26184330206 0x12dc22c8360803f 0x1c2420d8603030e 0x9bc00f87010e0e) (w 0x1d2c049841f0872 0xc142fc401f8866 0x1b82137c5a10a9e 0x2a2c1ee436f8126)) (q (w 0x21f222cc3bd07be 0x1c5438b82b10ed2 0x604158899a896f 0x12da25cc1030836) (w 0xdbc3a584330206 0x1c3c1de802107ba 0x28a11fc021047e 0x1d2a051c10309c6))) (q (q (w 0x276c30044b78972 0x17c618184b982de 0x2a4225bc4b70df9 0x28c52383830716) (w 0xdbc11f84b70e02 0xf741b58021003e 0xf7c3a583f70082 0x139c2b9401f877a)) (q (w 0xd6c2128243065a 0x1a3434a86b1088a 0x255c18880bb0d16 0xef41fb804106d6) (w 0x29b452340218e96 0xe2c3ef80110036 0x1eda051c4390f0a 0x1c4a11fc0ef0562)))))) (q (q (q (q (q (w 0xaa417885a90586 0x6dc158826b0546 0xef41fb81030dfa 0x4400d82c383c2) (w 0xdac051874b0042 0x1d2c1de83f70082 0xac413588168043 0x1c4438b859d01de)) (q (w 0x8408180a38dfa 0x1d2c1de83dd07be 0x7e049801f0dc2 0x8632886910621) (w 0x1e7a196c23f0e29 0x198a212c3250372 0x10f419644b7937a 0x8fc3a045f98dfa))) (q (q (w 0x7c2fc836e847f 0x1f1a00fc3bd07ba 0x1b822fcca9b10ee 0x74c27d432d865a) (w 0x16b448c82a68bff 0x5c161460f8afe 0x10451e874b001a 0x1b843a583bd07ee)) (q (w 0x792161c093003e 0x14a311c00d002e 0x95c36a809500c6 0x7840a681b70012) (w 0x3400b862302d2 0x6042458aab0016 0x33438786e10e2e 0xfdc19181030866)))) (q (q (q (w 0x24c161874b077a 0x1572311c277003e 0x1e4a313c3830716 0x1d2c1de83f70082) (w 0x93612686628c9f 0xf6c1fb80191551 0x24c329c3bd0e96 0x188c13b8655803e)) (q (w 0x199606d8a5e8c47 0xa1a311c6230df9 0x137233cc18d040e 0x165418384bf0a2e) (w 0x14fc12187de8d0f 0x1a1c3894695864a 0x62c0c987110d2a 0xfdc3278265050a))) (q (q (w 0xef41ee83df06d6 0x1a560c989568d0f 0x198c32b88430db5 0x15ac1318207044a) (w 0xa1414381e503c2 0xf7c34381910022 0x1d2c1de83f70082 0x10404986230cca)) (q (w 0x1a1e3a583bd07ee 0x193a357c0db0f25 0x64c185828504ca 0x193a358c3bd07be) (w 0x63a3a0c0d301b6 0xa0c38a843905ae 0x6440c6864f04ca 0xf741ef836b07ee))))) (q (q (q (q (w 0xb640c747c9877a 0xa1c13187150872 0xdac1fb87c9050a 0x63e1de83dd07be) (w 0xb720a1c41b0285 0x19d436d84eb0f0a 0x19e433186150cae 0x7840f28263044a)) (q (w 0x6440088285050e 0xf7c3a583f70082 0x19940c744eb877a 0x1d2c1de83f70082) (w 0x1f2604a8052831f 0x24c343818f0c45 0xcb619686fc831f 0x198c21286570db5))) (q (q (w 0x1d0c3ef468783c2 0x16dc15c85ec8e87 0x99414189f7102f 0xf7c0c8818d0c9e) (w 0xf7421e86b10876 0x13ac32746b1877a 0x1994358828504ca 0x1d2c1de83f70082)) (q (w 0x63e0c780930586 0xb0e1b581910d29 0x1ad452b85cb05b9 0xdac308867712ae) (w 0xfdc02083dd07be 0x15bc143874b077a 0xb72275c28504c6 0x185434386750872)))) (q (q (q (w 0x7840f28679044a 0xa1c13184eb0022 0xf7c1b582c3050a 0xef41fb804107ba) (w 0x1a3c18842c38e96 0x13ae1b584450d66 0x12f2327c69d0d49 0xc443ef868b064a)) (q (w 0xdac27585c90ae6 0x19d6321871489d7 0x64c1de84eb0872 0xc13282850506) (w 0xfdc1ee83df0586 0x63e0c7801f077a 0x198a161c5a50559 0x1a8234ac255049e))) (q (q (w 0x932358c4410872 0x1174387424d84a6 0x89430e81e084a7 0x9363088663049a) (w 0x2aea30ec2d714d5 0x9340ef46b386ae 0x13a40ef481b915a 0xb742dc82070ae6)) (q (w 0x184433b881b05b2 0x2d404986ae89d3 0xef41fb8041031e 0x2d43c9418f8e96) (w 0x131e263855c8b73 0xf7a0c7c18f0c45 0x1752041c3dd0106 0x283c1ed862386da))))))) (q (q (q (q (q (q (w 0x173233bc6110d62 0x24452c46af8ad6 0x1d0c352485392ae 0x19f416e82bd0ae6) (w 0xa143498691031a 0xc13283110506 0x98c1128686857b 0x64433c828503c2)) (q (w 0xaf44ab809110a6 0xef41fb804107b2 0xaf621d84350e96 0x19e61fb80410cc9) (w 0xef415e874107bd 0x255c1b284a4857b 0xf741ed80b501b6 0xef41fb8041057a))) (q (q (w 0xaf6049818f0e96 0x273c1c183651419 0xf741ed84a501b6 0xfdc02082bd087a) (w 0xaf60c783bd0e96 0xaf43a1c0930659 0x1952429c18f087a 0x1f8215ec853057a)) (q (w 0x93434d87f513ba 0x186430b881b0cce 0xc2c107826504c6 0xf7c35a8285050e) (w 0x1d2c02087410326 0xaf41de809307ee 0x194a15ec743049b 0x63c04982bd087a)))) (q (q (q (w 0x6aa00fc24d003e 0xdc0f0418f8076 0x63e0c783fb007e 0x6ae54383711519) (w 0x1cd2126c9d30dd9 0x9c4df42bd91da 0x17840b1858709be 0x10840d540278b2a)) (q (w 0x180c38741ab954e 0x26b438b46538e2e 0x1c54104853d08ce 0x9a104c43b093a) (w 0x8041b0853508ca 0x53c12383a105ca 0x5e40b5816f02a2 0x26b42f986e10226))) (q (q (w 0x119c38b871111da 0xf6c06683070e2a 0x11b4234820907ba 0x7c04983bd0cea) (w 0x11d422c402784ee 0x9c00f846f08e6 0x11d423987de8413 0x1e344ba445981b6)) (q (w 0x119c22c836306c2 0x1166237870f0302 0x2c449480630011 0xd8436a83b3013a) (w 0x6ac1b1824b04ae 0x53422c83db150e 0x604089816902a2 0xef438786e104a6))))) (q (q (q (q (w 0x11d4239846f08ce 0x7c0498209019a 0x1862013c715004e 0xa1418589c704ca) (w 0x64c1ee83df0d6a 0x6ae1c48a5280c7 0xa14031830b04ca 0x18e0c983bd07be)) (q (w 0x149c104c2631035 0x12ec4b684290ae6 0xfec1c4884706ba 0x34c06d83090f26) (w 0x64c0c78063139e 0x28fc2224253877a 0x94c1ed89010842 0x34c4e786110d6e))) (q (q (w 0x64c0c7806301b6 0x7c04983bd004e 0x94e1328956804f 0x6e423c854b09e5) (w 0x19c43cf869f0d72 0x1a4c18843b38d42 0x12f40dc84f2888b 0x111433483110d16)) (q (w 0x13ac2b983b3071e 0xa0c0c682d70b92 0x110421e8253050a 0xef41ef842707ba) (w 0xc44346869484a7 0xfec01b803f03c6 0xece13187df0712 0x13cc18886910d49)))) (q (q (q (w 0x15cc1fd838f007e 0xa0c2e484eb0fbe 0x110421e82530766 0xef41ef842707ba) (w 0x89434384a684a7 0x7942b7826305b2 0x44142828703c2 0x110412980010322)) (q (w 0xef41ee83df084e 0x174c1b6895684a7 0x63c13d856b07b2 0x34c06d83bd04fa) (w 0x18440d586b08767 0x34c06d83bd031e 0x9f41d983db0357 0x17521d9c253077a))) (q (q (w 0x13a4423444584fe 0x19dc1fd827f05ae 0xc441ab83590f26 0x36c4e7869303ea) (w 0x94c1de83b301a6 0x15cc2d9869488b3 0xc44345868d097a 0xdc01f81e309e6)) (q (w 0x282c1c4838f07f6 0x247431183bd01b6 0x11640c7827f0ec2 0x94c1de83b307b2) (w 0x129e049801f004e 0x11a42ea836d0fbd 0x63c13f84a708da 0x94c06d83d908b2)))))) (q (q (q (q (q (w 0xef4049801f004e 0xe2408483fa88b3 0x273c003835d0c6a 0x1e06980db077a) (w 0x1a7c0dd83271109 0x1ae423c85af0ae6 0x10f41de86b10ce2 0x522084c4410842)) (q (w 0x1a0431c866305ea 0x93c2e385730d3e 0xfc0f184f30aba 0xe3c23a83fb006e) (w 0x1c0848389070a 0x11040d5818d04fe 0xecc22c83db0842 0x7c049825301a6))) (q (q (w 0x822084c3bd004e 0x12ec4b685730a5e 0xd6c21483fb108e 0x36c06980070f26) (w 0x64c3f7818f00c6 0x7c04983bd0212 0xd5c1884027804e 0x1ccc32982bc80c7)) (q (w 0x24e233846d08ea 0x1bf4370888d0e2d 0x16842a787d48213 0x6ae29a81b28293) (w 0xac4051896b0219 0x13438886e104d6 0x28e0eb80270dfa 0x15417f896103c1)))) (q (q (q (w 0xa4409e818b05c2 0x1c3c0c080ef136e 0x3cc08680a308de 0x1b8400f826b0562) (w 0x1bf4388859d009a 0xa8a051c1d7004e 0xe2450540f38246 0x295c16d41bb87f6)) (q (w 0x109447a879e8413 0x1754265852f04a7 0x12ec2b985b30412 0x2d405c83fb148e) (w 0x18ac33e80dd000a 0xc2c1848a3f06ba 0xef42368469133e 0x75c00f804d004e))) (q (q (w 0x109447a42bd8146 0xe241298a4685eb 0x14bc0c78a3d07f6 0x17442ea85b30996) (w 0x134013801f123a 0xf6c18587ef03ae 0x822129c0a3077a 0x2e450943578b66)) (q (w 0x132c262818f0ae6 0x17321adc42914f6 0x1324265867b06ae 0x16e406e818f0c5a) (w 0x282c1c483fb016a 0x9c026825306b6 0x1fbc15e81d7003e 0x28c1de83db0616))))) (q (q (q (q (w 0x37405c857284a7 0x7d43fd862f098a 0xf6c18582530b5e 0x134013801f077a) (w 0x94e3af80a303ae 0x94c1ec89510145 0xef405a81ba857b 0x10f4220801f0842)) (q (w 0x131a0ddc1d704a6 0x18a43378385071e 0x133426981bb01ba 0x108415e85cb11ce) (w 0x9c0518441003e 0x94c1ec81d7009a 0x8bc116878e8377 0x16bc47081df057b))) (q (q (w 0x15cc25d8a4686af 0x1405a80b907f6 0x12ec36d40b58b5e 0x40068017032a) (w 0x197431780b501ba 0xef40dd847503ea 0x28c220801f0842 0x94c0eb804d004e)) (q (w 0x99c17a8666801b 0x133c2e3852f0ae6 0x171c3ff40178976 0x1340138108816b) (w 0x132c00b40b983ae 0x2ec10483fb0b9e 0x5e25d857304ce 0x6fc02f825703bd)))) (q (q (q (w 0x15cc26483570db6 0x5c52383fb0176 0x1634e85af000a 0x15cc2e782bb04d1) (w 0x18640c784c90996 0x1974310867d000a 0x2e423a85af03ea 0x110400683df0616)) (q (w 0x7c1de82530842 0x28c0eb804d004e 0x362b585ce800b 0x75c02680270659) (w 0x28d429c4005800a 0x5e0b185e106fa 0x9ac301876910dd 0x166400b401f8562))) (q (q (w 0x66a00bc2eb0b76 0x148c46c85d50416 0x136181893e804f 0x1b8202fc32307f5) (w 0x9a051c6fd12c6 0x9e29188d9088a 0x29ec505838510a1 0x2ee3f780b98a46)) (q (w 0xc2451f864d004d 0xef44cf89e90616 0x1c5405d8715000a 0x2ee1918832804f) (w 0x163c290893d0529 0xc1c3ba84dd09b6 0x69c38a80cd07b6 0x28c2ce80050dde)))))))) (q (q (q (q (q (q (q (w 0x1d7c0138711077a 0x37618187f6804f 0xc0c3b9858b0bf5 0x18243be85a50226) (w 0x4ac00284670936 0x1e4270816e831f 0x27ac08983030ee6 0x20c438740798b4a)) (q (w 0x1bbc06681958eda 0x9c38b818f000a 0x9c09580050efa 0x3343db40278ebe) (w 0x1d7c15783bd0146 0xef405180050dde 0x5e403c4027804e 0x1c5c00286ef019a))) (q (q (w 0x119c002877d0ebe 0x17ea013c0270256 0x1e520c7c5a505f6 0x23cc4e4419b8aea) (w 0x6fe04280308377 0xdba0efc56b0501 0x264a104c2b1055e 0x36438042538a32)) (q (w 0x840ce42698dca 0x2417087468043 0x48c08e81c10577 0x16941818773054a) (w 0x70c0f842f584d6 0x1c0c06c86e6865b 0xe9412588c886af 0x146c3a88a3109fa)))) (q (q (q (w 0x71c152435b8392 0x28ec0d082fb0012 0x9ac17587f30ff2 0xdba1bec5990b4a) (w 0x10a610483b385ea 0x10f4214812b047d 0x172c2af423f804e 0x106c4e884b28853)) (q (w 0x94a0b4c16902a2 0x1cc222cc59d034e 0xa940db81c909e6 0x282c1818389071e) (w 0x9c21084410b4a 0x14379820904d6 0xdf439944a7847e 0x143798209094e))) (q (q (w 0xe244e2437d847e 0x10843b981031416 0x9ac10480270882 0x7c1b7423f847e) (w 0xbd200fc0050df2 0x26ea00fc01f0412 0x8fc00f42f580fe 0x119c013843306fa)) (q (w 0xb9412d80a8803f 0x2140ae816302ca 0x7e00f86fc8153 0x43400480690285) (w 0x61c15980e101da 0x9c21e870e821b 0x45e08b87a48287 0x1b820b2c0d90dc1))))) (q (q (q (q (w 0x25e00f8165012e 0xdac2108093150d 0x25c13483bd07be 0x50c00f8277004e) (w 0x5e403c86ee8127 0x53c10040798ef6 0xb940b1815f0112 0x241818116812f)) (q (w 0x1e407080ed0dde 0x24c00280798ef6 0x273c1ef409388ce 0x282c23c836b0d7a) (w 0x7a426d41178842 0x9840c587731352 0x14842e58283050e 0xe1405c855d0e22))) (q (q (w 0x126c2108a0b071e 0x1b8406c83df060e 0xdbc049801f077a 0xfec08180270882) (w 0x11045058389077a 0x24c24d80270842 0x834324819c8173 0x6c2e7860b0996)) (q (w 0x22ac14182870ad6 0x1406c8107020a 0x29410382dc8287 0x19f4323817704c6) (w 0x1adc09d8285050e 0x1acc008801b002a 0x45c1ef83850722 0xef406c838d0002)))) (q (q (q (w 0x24c24d801f004e 0x5412686ea802b 0x19d200ac0930172 0x119c03c401f8936) (w 0x28ea00ac015000a 0x802013c59d034e 0x1c5a03cc2ff05f2 0xecc37e4015802a)) (q (w 0x2e610486fc8127 0xef405140938126 0x6c50440a384ee 0x9840e488190e26) (w 0x41c1ef87810ee2 0x1b8406c874b0206 0x10ec21a836f077a 0x45e00a80930146))) (q (q (w 0x146c1858a090e25 0x1b52104c3bd0eea 0x15403e813b02ea 0xc1c191820906a2) (w 0x36408383df07ee 0x10ec08b877d0e96 0x141de80a3086a 0xfbc20e836f002a)) (q (w 0x24e049849b07ae 0x27d2051c0050ddd 0x1d7c06684a902e6 0x1df43a581030146) (w 0x1b5208bc12b000a 0x614255823f8756 0x8540f5418582e6 0xaa42be85e10436)))))) (q (q (q (q (q (w 0x3b40708009038e 0x61403f82ed027a 0x16ec3a5810301ba 0x10f437787150b4a) (w 0x143be81170866 0x24e00a80930256 0x376247849706c1 0x27e0e1809f00a5)) (q (w 0x1d2a08bc2170bbd 0x9ac3c04185802a 0x61605c81850dfa 0xbd20e1c53306c1) (w 0x24c387410d821a 0xa142e482f683d7 0x6c275424d8506 0x9361418285049a))) (q (q (w 0xd3c4ed84af0bf9 0x5bc0f3882d06a2 0x5f424583031352 0x9843c083070412) (w 0x1421c86e1049a 0xdac02083230126 0x1d2c08183df07ba 0xdbc0b283bd002a)) (q (w 0x7ac00f818503d6 0x5600a83bd07ee 0x7e02080d90cc9 0x1dec525409387ee) (w 0x7ac00281870dde 0x21b200ac717002a 0x163c366418584d6 0xd720c3c51b10da)))) (q (q (q (w 0x232c50c8a810706 0x11bc09680d70956 0x1f8c237874b0dc2 0x1c520f3c3bd002a) (w 0x1b400441eb8f6e 0x1fe40738351049b 0x1437087150412 0x126c20e81eb060e)) (q (w 0x10419183d707de 0x27a4237874b0fc6 0xf7421a83df06d6 0x2e400a83bd03ce) (w 0xaea0f3c6fd0146 0xcc0c2885f023a 0x9ac55686190e26 0x1b840fa80d101ae))) (q (q (w 0x61600a80a3077a 0x80400481230479 0x57c0d0814f029a 0x57e146819b0e8e) (w 0x270438982671559 0x88c42f80b50a5e 0x57c16a82e10b9e 0xef44e187110616)) (q (w 0x57e13584330b5e 0xb8410081a1051d 0xaa415182ff05f2 0x3e400481c70246) (w 0x5f4135815f01ce 0xf740fa870f0dc2 0x28c1de818507be 0x542d7890d03ce))))) (q (q (q (q (w 0x220afc0b90dfa 0xa8c0c2c123023a 0x25943ee81c105fe 0x3ca0fac5991122) (w 0x30c0b540f3838e 0x1e407980090182 0x9ac51d889d0342 0x16640fa817d05d6)) (q (w 0x79c051870f0e2a 0x2e437e815f08ce 0x15cc27386a482bf 0x205c47d82bf016a) (w 0xd9a05ac5af0bd2 0xef41fb85e90716 0x17a41c5869d016a 0x110421c83df07ee))) (q (q (w 0xef42d787490ebe 0xb840cd41e7802a 0x40c15187450382 0x7ac3a4874b05e2) (w 0xb4c100419b819a 0xa8c00481c10186 0x68403c8a1f01e6 0x16641358a3b113a)) (q (w 0x1e43dc40f383ea 0x40c07982e90fba 0x66c0f387150e96 0x2e605180150172) (w 0x652079c6fd02be 0x28c077801508de 0x1bf40798005056a 0x17aa051c6fd0172)))) (q (q (q (w 0x68403c40b98a8e 0x3ce0d3899281df 0x2a1c0afc5b51085 0x213450e4195864a) (w 0x1e5a0cdc5a91396 0x1fc08983df019a 0xf7a0f3c2b3077a 0x79c05183bd02ca)) (q (w 0x334219816882cb 0x44c0c083df07b6 0xef40b2836f0de6 0x542378467000a) (w 0x1e4401820082cb 0x6041598a4a82d3 0x79e00a846f0e1e 0x11bc23a84731515))) (q (q (w 0x151c2af41eb802a 0x2704104c8e103eb 0x50c16c82d70b96 0x11bc3708355025e) (w 0x79c2d783d9121a 0x50e00a80a302ca 0x1d7c3fd80db1115 0x59423a84730286)) (q (w 0x5920a1c0a3002a 0xd6a0a1c14303d6 0xfec004832300ee 0x28ca0f5c103023a) (w 0x21ec4368187109a 0x215437481c903d6 0x179400380330fbe 0x594183847508e6))))))) (q (q (q (q (q (q (w 0x1b943af817d01b6 0x79c0a183bd12c6 0x28c233801508de 0x14fc52086e8800f) (w 0xdb41ab855d0a7a 0x1d7c003830906ca 0x258c00a816504ee 0x79c1de80a30286)) (q (w 0xef44b180050efa 0x1437780a30286 0x36c30886b0800f 0x50e1ef83db01a6) (w 0x1a7433f80b505e5 0x16bc48684390ce2 0x1e141c581430466 0x2d61de83f70082))) (q (q (w 0x205c06980db0fb1 0x2d43b083dd13ae 0xfdc3c280410466 0xef42d787490e96) (w 0x2d600380a3002a 0xef43a5809307bd 0x432049c0070146 0x1c3a581030566)) (q (w 0x280c313884681a7 0x1c4c4e587110616 0x28c00a86e1020a 0xef41fb80410646) (w 0x540ca810d8e96 0xfdc24d836b07b2 0x8b44524143877a 0xc9454d884306ba)))) (q (q (q (w 0xf6400a810d0f8e 0xef41fb809306d6 0x1c0a1410d800e 0x24e0698093016a) (w 0xc8c15981870e25 0x1d2c08183f70bf2 0xacc0038015077a 0x1c3c21a810c802b)) (q (w 0x1a8200ac093002a 0x2d60de80938cae 0x258c00386790e95 0x28c00a83bd07ba) (w 0x672002c0050dde 0x26a2003c2830416 0x13e200ac1350206 0x263c01840a3909a))) (q (q (w 0x4360d1881c81a7 0x50e10085c304d9 0x8020b2c065119d 0x14f427c41878a6a) (w 0x68e036832c832b 0x14aa0b2c25d02c9 0xe1c2af41e78a52 0x154c30041eb8aca)) (q (w 0x9a613e84d084cf 0x9b60f98331067d 0x14740d4831d09b5 0x34e0d4831d01a6) (w 0x9f62ba858109b9 0x1e7a146c03909e1 0x1292147c4410872 0xbfc15642b59162))))) (q (q (q (q (w 0xbd60e4819b0577 0x158a17bc327140d 0x6c1ef42f98756 0x1d4a184c2850106) (w 0xcb649f8271108a 0xbd21aac51d10cd 0x16454042f58b52 0x82e1058a9c80b3)) (q (w 0xc9c41f43578572 0xb942ee435b820e 0xfe408185f886cb 0xdbe0ba880486cf) (w 0x1a521bec175130d 0xe0e36d81e50cae 0x1c4a1c5c2410545 0x16f41b0438d9086))) (q (q (w 0x1ef435a43918da2 0x85c0d943b3850e 0x59e1238166842f 0x13721ecc07514a1) (w 0x6ae2ca84d70356 0x107618e81b109b9 0x13e2210c5150de9 0x6a4129443b8a9e)) (q (w 0x14240024253863a 0x11e605184fa863b 0x13ea198c33109f9 0xa643a9820102ce) (w 0x994041416784e2 0xa6628a80048107 0x2902253c5090e6d 0x1c4c0e489cb04da)))) (q (q (q (w 0x1df428785090e22 0x1bbc28086e100fe 0x9b62f280050a2a 0x914097827314b5) (w 0x94c2d483390012 0x20b44e58a410336 0x142438887130b2a 0x1bf413680d90a1e)) (q (w 0x179400285150dde 0x8040e2843a825f 0xc543f3426d8b42 0x164c1e983610877) (w 0x4344b9826d04ea 0x168425f82530012 0x1c44389859506aa 0x1c5c2dd850f0a12))) (q (q (w 0x140428a86ef025e 0x154427c412f800a 0x16fc1b08201038a 0x17720e2c57f0b7a) (w 0x1664079830714aa 0x69c3f4881d038a 0x1c4438982eb097e 0x145428785090dde)) (q (w 0x1428083bd025e 0x13642eb802681e7 0x1c4438981a7097e 0xa64377850f0a12) (w 0x1404079812f0b32 0x218c10040f3800a 0x71628388f8825f 0x244a13ac3b10155)))))) (q (q (q (w 0x8e412f435580f2 0x1e434442398156 0x1e42c7816684bf 0x2314080416784be) (w 0x8840b080c302a2 0x30e0bd8537042a 0x4ba0c3c5bf030d 0x4be2f0853500f2)) (q (w 0xb921e9c0570271 0x177a257c9f104de 0x61e17285dd030e 0x207215dc1cf0575) (w 0x298a08bc535022e 0x22c1bf44bd8a82 0x14cc18a8465076e 0x6360c68280898b))) (q (w 0x45c0c3816706a9 0x59e2d484bf0b2a 0xf5215dc5a90575 0x1fc416980c9085e) (w 0xc984e2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,6980034645),(3,722987208043732520057752944644),(6,68726724984883),(10,9408641209587156066324),(11,77078356079875580388180116),(15,382845004546236437),(16,30225949706237499448532996),(18,1044953874766020741),(19,125906699329705),(22,9003002018649834406021),(37,9076843046387410083975),(38,1148544910921973926),(44,15089828479207433445385),(47,109407246106646),(49,1459221260151595012),(55,92918531629193),(60,1564844),(65,247613700556247612757293187076),(67,8412530502476195242009),(72,3689691126247949672454),(73,162184005533772),(75,9335043388883304874129),(79,7305698876042572267655),(80,549707644132965457773498335366),(81,628947897455209185316324098214),(84,5131994374424177701526197203173509),(88,936845489315389576),(90,27203708975703518253211654),(91,1108007568553975958),(92,69827176153135),(93,109411541114962),(97,42041642842531727217266784847470436497),(100,5071206585475893846513996392792251),(101,7933045805483725848723),(105,9298190430382947631237),(110,17114587340),(111,3099287203109908037636),(113,65289927187903518518485139),(119,105015508541605),(121,16979255381),(132,8456142872),(134,9335097462319832473769),(135,8412674663849263308932),(136,999917878962077846),(139,77380587552798587014054061),(151,76473782561666368001245358),(160,563007134804443172),(161,1148521271220617388),(162,7969822201690503454853),(164,9408979015306290380975),(171,8191210156570895892622),(172,66800826099900788803485832),(175,69825901346907),(178,779215655006249095),(179,348491351847931261391477028048373305049238),(180,999894786331902102),(191,1153060608130326709),(194,1237124),(195,9445872510600803483822),(198,270245118056177705),(199,1153061709118423212),(202,9076843046387410321519),(205,1144041314314469545),(207,4612176961917619044372),(209,8560118008751278293127),(213,626467786025566774630070681732),(221,88859885128367218314510359),(223,7231862348606625349765),(225,1139541013222342862),(226,486445391383175204),(239,67623992074276),(243,4612176960270029504558),(245,59380607868976),(250,572016533283668015),(252,220455974060076),(260,572024230133956655),(261,558479892791279653),(267,851279296895164548),(270,1040455223679320279),(284,515036557656672795763162579080),(286,1107986675551035542),(287,9664471121),(289,69826371084375),(292,1071953480082833553),(294,92918531563652),(297,1099005318040723589),(303,127005942448278),(307,77078245480477032680243375),(308,31435797993673398306627605),(310,77077581330138582339649705),(311,1153061709319823535),(314,7637672702180257267848),(318,1112516666678870180),(326,3837386691973973352455),(327,37782363340203724858834988),(331,101167217877125),(332,5839167529),(337,104465954029718),(341,382835107532316694),(346,1837521980590096474),(349,127005539819670),(350,69827377356839),(353,1148522370530853014),(354,53332421550148),(356,1135011022027194523),(359,9076897086833086128283),(360,68727664451629),(367,53332018831392),(368,12685058222),(370,16980091054),(375,113260906021007),(378,9371986446864402948246),(379,31133160660864922755940356),(380,495453140125351953),(381,17114325164),(382,8523395679932774531204),(388,247613700556247612207537471494),(395,8560262142083711697029),(398,6912925781),(406,77077581330118790996132006),(407,1108004270019068111),(408,1071984270166843558),(411,118761685926023),(413,74357129229057803783684231),(415,139654017433777),(427,558480992504234021),(429,4058752127208035393543),(430,224306412503116),(434,9445872513900345000110),(435,55615273643698656666902610),(439,436871705521209361),(445,1139529467276443853),(446,436871705521192977),(449,31435834707002716082733062),(453,1076464776895651990),(454,126452361019486),(456,77380587606841232383918284),(465,1071978770998018193),(470,831924723608170158328480210953),(473,5192923322689463487414233655967764),(483,14647120165776485146642),(489,184665178586136583),(492,828750302635278469),(498,990910679573102740),(500,1031443076219551892),(502,9261364524272049627284),(512,123709488226454),(515,3285287),(517,123709958054101),(526,9003056068993060610181),(528,15302197353),(530,2089311044680134223620899460161575),(531,52232909922324),(532,4612181471567244927024),(534,1044961022799683748),(541,9335151507164830122189),(546,4612172457768235868181),(547,37480131907821365780660300),(552,16980353230),(556,1040457421158785193),(572,76775866388575340004229286),(573,4649007398023202455628),(576,123707407409288),(588,45633759518740),(595,126459138875492),(599,633902378470208091528285651092),(603,3763397025106856566790),(604,631424986976103888759909777558),(606,4095641104608263618604),(610,139103590523025),(618,9445872510600803426485),(635,9076870068535266394319),(638,1071984270166769830),(642,463926291520200745),(662,68726255427661),(676,572024229798355023),(736,140202498285778),(737,140204578291884),(751,1153060608667254972),(753,382838957635182617),(760,77078245480481431733141654),(766,1153061708313116862),(767,9076843046387410583687),(773,213856219611140),(774,572010484829167686),(775,9261094285200233324638),(776,218254266122244),(777,414377898519330836),(778,213858904293420),(779,222652312633348),(780,224851335888900),(781,7748447747163028619411),(782,68723436593188),(783,3252489),(786,3285261),(793,3252503),(795,3350807),(798,3318043),(799,3350811),(801,16979574880),(805,3219749),(807,3763586205431351590988),(809,141304223744096),(811,3252519),(812,495453140528439366),(814,3350823),(815,216057927548972),(816,1139463488658923599),(817,217707194990636),(819,222105241501740),(820,224854020571180),(823,213861052039244),(824,216060075294796),(825,220458121805900),(830,3350845),(836,1040435979876663446),(838,3252549),(839,3285317),(840,3318085),(842,217707195015209),(844,3252551),(846,222657145061452),(848,217709342736460),(849,224307217989731),(850,222108194734179),(851,3318109),(852,3542180230654153293840),(854,54429382639636),(855,68726725247027),(858,3984965149811403989012),(861,3984965149812410720297),(863,3837377668281373466665),(864,117111210000518),(865,1139534415078260870),(866,18135842856281024290144260),(867,1643868844672458756),(868,18135842856281025699545094),(869,1044962122311188646),(870,1044962122311188649),(871,77380587633871627382128813),(872,77380587633871626778149068),(877,88859885123832280323784710),(924,138553766936681),(932,69827377741886),(933,51682885672982),(934,468430992672694351),(935,69825297276990),(937,1071984270166614182),(938,572014334193483838),(939,15101321420),(940,51682885394454),(941,77380587534779240031101076),(942,9445881522748330311893),(944,69827377725500),(945,74356280566222827522080855),(946,192970331111500),(947,9408979022453115945148),(949,60480052396080),(951,7932847631706153353351),(953,140200082030742),(954,15637184552),(955,14563876948),(956,9003074083391570215081),(957,12416393256),(959,124251659747368),(960,101167016165399),(961,127008023158934),(962,69827377872990),(963,572017632124526614),(964,572017632124526662),(965,936845490254913669),(967,69827377872958),(968,15101255815),(972,990910679573176468),(973,5132068673494926748087891515539488),(974,69825901232176),(975,3320765255823988736044),(976,118210855846020),(977,1148522370933604502),(979,47834460618772),(980,77380587534781988810170516),(981,1153060609606779061),(982,1139529467276443796),(983,105015844151461),(984,1153060607593439420),(985,1745043),(986,14295416979),(989,139102516584617),(991,1013428677844189334),(992,69825498669118),(993,116010826121366),(994,46733808001044),(995,69825901346878),(996,7305658333200229924999),(997,69825901404230),(998,1148539961508806798),(999,968375086901149846),(1000,118761551667348),(1001,972861642219094161),(1003,3320765255821304053764),(1005,76171329691790631067287748),(1006,139100905971886),(1007,3689754181594427990020),(1008,57179973738535),(1009,572010484829143110),(1010,16980336855),(1013,71334740861516985945653381),(1014,8744783632612264771732),(1018,3837377660034230853670),(1021,69827377856604),(1022,76473634987712128990462130),(1024,53332622442513),(1027,563017029805252677),(1028,9408965512754617893036),(1029,1098981675520925860),(1030,563000534983155732),(1031,563009333223923732),(1032,4612172464368527114300),(1033,68725651431484),(1034,1126021967399051474),(1035,69825297096763),(1036,382835108740366361),(1039,69825297104947),(1040,8560320698775009263749),(1041,68727664844892),(1042,140204511707358),(1043,238708374114467845),(1044,990895282853150867),(1045,68725651243059),(1046,15503515688),(1047,1035944471051493460),(1049,83018967040070),(1050,130299510718544),(1051,990910679572062229),(1052,486445941139071012),(1053,1035926878865449012),(1054,495453140528291910),(1055,4058752127208035762198),(1056,7674633757517434462344),(1057,69827176489054),(1059,3763487110841554223108),(1060,118761685827731),(1061,495453140528439334),(1062,139654017376430),(1063,1071984270167023791),(1067,9445746396616225038496),(1068,69825297277007),(1069,69822476674246443893792855),(1070,563007134804508708),(1071,127005942497455),(1072,131400163344478),(1074,69827377815646),(1076,9408852906269715513494),(1077,8191210148874247389329),(1080,9335183005970720981142),(1081,1040435979876737174),(1082,109407715909714),(1084,69826236964912),(1087,8117414159882596286597),(1088,463926292795170823),(1089,139102651064468),(1091,9335065929974743187604),(1092,9664077865),(1095,69825901404198),(1097,468396903651024913),(1098,454896551270432809),(1099,9003002017000365129797),(1100,563005482785480745),(1101,9261305965378909757502),(1102,9002857885867424759941),(1103,1747442840008957956),(1104,604183656060397776692957151380),(1105,4612172464368527310884),(1107,4575211414528975290444),(1108,130307430383781),(1109,382843355748802585),(1110,31131979875570177766735876),(1111,9445881522749001416894),(1112,224306882363473),(1113,69826371133531),(1114,42041784839208411259169566986350002321),(1115,135254830145749),(1116,495453140394049613),(1117,9261373529272213880982),(1118,387322213545590788),(1119,4575220423377497473100),(1120,1318928),(1121,14429888659),(1123,37480722248671019093557292),(1125,572010485097603104),(1126,1139548160517644476),(1128,68726255534148),(1129,69827377799228),(1131,468430992672415785),(1133,972895730905170070),(1134,68725651243067),(1135,9408965508355497582782),(1136,69827176046639),(1137,69825296998447),(1140,127008492937429),(1141,3099395315889445421062),(1144,4612172464368527310916),(1150,3837386691975785865248),(1151,1459212464192790532),(1152,468429892825489444),(1153,1108003718585270438),(1154,118210252128422),(1156,77380587498732848476881044),(1159,9445872513900345000045),(1160,4501496501875354517541),(1162,77078319285472674971369662),(1163,3837377657284981891077),(1164,105011884277854),(1165,69826370846779),(1167,9408947493957323702462),(1170,9335151509363248971948),(1171,8560329700476840444040),(1173,1824027674583752780),(1174,1783495277937418316),(1175,14967038156),(1176,140202162454709),(1177,563007134804607024),(1178,119861197504711),(1179,68726725247067),(1180,1040453574210543766),(1183,1040435979876712614),(1184,77380661294717436913385520),(1185,959367887847833774),(1186,139654017458350),(1187,1026922432013565992),(1188,1468220762757849127),(1189,68010194880076613185478804),(1190,84122438541444),(1191,9335065929974743072916),(1193,83019436843090),(1194,53332488167441),(1197,7859159753297432559764),(1198,10268876934),(1199,12147925126),(1203,139103590605013),(1204,1031448024491663570),(1205,1031425481885761669),(1206,59380540940324),(1208,120960776315013),(1209,1148545463832297679),(1211,14647165178680061501444),(1212,1062977070777933988),(1213,9076798001593970114695),(1214,9445746396616224137297),(1215,139102651064525),(1216,53332622385169),(1217,8302034753247350726816),(1218,69827377815614),(1220,1031445275444158612),(1221,1031445275242569881),(1222,9003002018649833898131),(1223,16913375373),(1224,125908376821907),(1226,8302025743848535875744),(1227,8117490733720645353617),(1228,1013431976714764496),(1230,1062977070777794597),(1232,9076798003793396162710),(1233,1108005919353659542),(1234,7969822190145161576583),(1236,140199679279254),(1237,968378385436033174),(1238,140204713033950),(1239,140204712902767),(1240,1148557009039925461),(1241,120960574496901),(1242,7859141737249454194841),(1243,1031425481885646996),(1244,7969822195093433688214),(1248,38386900045993434027507756),(1249,125906229469332),(1250,47834460635158),(1252,88859885128367218314510342),(1253,127008962560169),(1256,15101280465),(1257,17114833121),(1258,77380587633871626241040558),(1260,563000534513369133),(1261,16040902799),(1263,101166815166614),(1264,125908511531156),(1265,631423777755100336306609701014),(1266,122604070322279),(1267,572025879535558743),(1268,563003285574426644),(1271,69219120699712123953160214),(1273,1013402835629580436),(1276,9261364524271848161428),(1277,60480052568102),(1278,1837521980522930254),(1279,454892702778163205),(1280,75566940623003356736667826),(1282,423386199231766547),(1291,1022438075987951764),(1292,53332622811168),(1293,117107988676740),(1296,1475820599486753849348),(1297,247606143699950350403966746630),(1298,2140029502325107515398),(1300,572017632325853246),(1301,495453140528029734),(1302,122060287959187),(1303,454892702778335252),(1306,1067474069577007252),(1307,3542193746401240399948),(1308,572024230133956687),(1309,1098981675319500964),(1312,130857387729065),(1313,563003285440184340),(1314,572025878663061566),(1316,7969961814928219381896),(1318,589329282504707858800415850583),(1319,549493036447842323),(1323,468429893160902701),(1326,68726725238869),(1328,4501446958981254275122),(1330,69827377856572),(1331,572010485164728400),(1332,4021845121114304888878),(1336,572008835561693263),(1338,31433842382078812805603349),(1339,34638508965932),(1340,3837206520499544596488),(1341,68726725271643),(1342,3468379728164451172372),(1343,1837537373954228256),(1344,1842020078028251140),(1345,68726724976693),(1346,27203708975711765798461486),(1348,8302034753247149424800),(1351,563017031013433421),(1353,123315045782163743333630029),(1354,752161617890566214),(1355,1013428677709955220),(1356,554003234286264358),(1357,572014334193680422),(1358,558479892791279660),(1359,468430992672546863),(1360,391835709247488007),(1361,3837242549296160636935),(1363,57180980633648),(1366,123616465476733266517180420),(1367,563007133395296304),(1369,441403896880578610),(1370,572025878461669447),(1371,572025877991931983)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x135210ec40f0439 0x167420e42d38b3a 0xf562d2880886ab 0x50a20ec46d0cc1) (w 0x1dc069414385c2 0x61e2ca818681a7 0x29c2217c58b0c1d 0x165409744c7870a)) (q (w 0x5fe169817e825f 0x592048c03b0121 0xb94097416582f6 0x2a60bd80a8825f) (w 0x526457814913a9 0xb4e2bf858b0559 0xd4c27e83990aad 0xce40e58053013e))) (q (q (w 0x27e107855e80a7 0x5a603c886b02d1 0xa120b5c15102d5 0xbac45a41cb8322) (w 0x125c18282668733 0x9d604e827484cf 0x2652264c87509f5 0x163c15344d3875e)) (q (w 0xce400444d58b02 0xab417885ee89b7 0x13ec27e858f0a7a 0x1f8c1fc83230206) (w 0xfda270c46f0b52 0x143c25344e589ca 0x161c2bc85dc894f 0x13a6122819a89cf)))) (q (q (q (w 0x270a275c5090e09 0x64c1d944f1819a 0x141e13282848767 0x253a295c10707f1) (w 0x10b420a81ab0056 0xae25f85170632 0x1f220d5c59110bd 0xce4091852f80ce)) (q (w 0x1b3c3ae454b83a6 0x45a2bac5970b76 0x1c4412f84bf0a2e 0x145409a81030766) (w 0x22c208bc6fd056e 0x216c38b45798c32 0x61c0e7826f05fe 0x145423183b30e22))) (q (q (w 0x3cc38586fd056e 0x11a42bc41878dde 0x12a4256805b020a 0x10cc550813b026a) (w 0x15e6079870a84df 0xd841f5834912e5 0x170400480fb005a 0x74c46685370c0e)) (q (w 0xbb42c5859104e6 0x1a2426a82a70546 0xd262cb82b70b52 0x126c1a483030c0d) (w 0x61c137857909ab 0x9be37781350206 0x3cc385846309a9 0xb940d583ea89ab))))) (q (q (q (q (w 0x21407d81630636 0x1354091811d0012 0x1b5438584630b2e 0x5d40b980f3056e) (w 0xe0c13182848357 0x74c19c852e8707 0x61c0d5826e89ab 0x118c08b41878dc2)) (q (w 0x45e37780f30e16 0x1b0c3da80fb0011 0x6ae30386dd09aa 0x6ac3b383030691) (w 0xdfa0d5c4630b2e 0xd842908313011a 0x12cc26986b508fe 0xee40c185150e22))) (q (q (w 0x1b5412f84150056 0xadc0d585e50c0e 0x236079870b08c6 0x6ae0c9802b0e21) (w 0x23416a82870e1e 0x40c079805d0e16 0x61c37781170276 0x1ad2046c1350dfa)) (q (w 0x64436d41178a26 0x14540d5838284df 0x2a840c3870b0e1e 0x23409880f309c6) (w 0x1fac1b041ab8dfa 0x534061809d0202 0x5840b180ab02a2 0x1e2a061c2ed0112)))) (q (q (q (w 0x47400480850472 0x1174061825f0246 0x3cc38d86d70772 0x119c53e40c382e6) (w 0xee438884b30326 0x1b5422a84150056 0x3ec0b141018e1e 0x4040614085810a)) (q (w 0x2340b982b7030e 0x6ac09b805d00aa 0xfe41dd837a8187 0xee425984670eae) (w 0x1c043698455082a 0x4dc02e80c30dfe 0x5cc07981870356 0x10b2046c6ef011a))) (q (q (w 0x1b82061c4bf0a2e 0xcfc0f7408d811a 0x58611b82008203 0x13e436682bb1099) (w 0x16a42ee84e70b16 0xb426d41878392 0x163c2c882730d9a 0x178401489f8805b)) (q (w 0x5f407d87ed02c6 0x3ec054402988aa 0x7bc10a88cc8153 0x9c4142826d0316) (w 0x16ec0e482610b1e 0x20820d5c1c91352 0x1d8a11cc4bf0352 0xbc429e84fd0ea6)))))) (q (q (q (q (q (w 0x13842b4874f0bd2 0x1e6a176c5a908de 0x143c125825d047e 0x62c086871103de) (w 0x163c138828504da 0x40c02a89a904c2 0x1c5c2dd81350276 0x6aa086c1c905da)) (q (w 0x2a20d5c7b500de 0x48c08e800900de 0x1b5423181ab0153 0x3cc385810d02ea) (w 0x4360e482ed0e2e 0xb942a7825b0491 0x98400a81750daa 0x1c5c08682d50506))) (q (q (w 0x72437e870f05da 0x165c3854015811a 0x560798015021b 0x1b340c5839d0201) (w 0x9842c78753050a 0xdb44e041018392 0x207c05c84d1099e 0x6ae2b5856f04f2)) (q (w 0x40402580770011 0x12e2d4858f04e6 0x226a080c4e91481 0x98c0d540a38146) (w 0x28a0d5c287050a 0xa412640a38b0e 0x178410a81ef0f6a 0x3cc38584550392)))) (q (q (q (w 0x4dc08386c4842b 0x7bc2b580550172 0x85416a82130506 0x6ac0c581990146) (w 0xbc403c850f0406 0xbd415682bb0e22 0x274c02581c90b52 0x107401d88468097)) (q (w 0x15c4132875907f6 0x8e401482d50506 0x47409b80090016 0x190c02581030246) (w 0x3cc385849b09c6 0x43400a808d0dfa 0x56046851b01e6 0x522014c01109a1))) (q (q (w 0x16ec2d086030916 0x48c03680528097 0x98c14140538a36 0x5600a86e0811b) (w 0x24940a789970a71 0x28e12e825b0402 0xd92086c0e91051 0x1ea20a4c59708c6)) (q (w 0x10544c4414f882a 0x33422a814f0357 0x118c3ad41ef802a 0x1b341a083ea842b) (w 0x146c2c38589047f 0xeec02f86cc8493 0xd741f58a171502 0x92436883630626))))) (q (q (q (q (w 0x118c2cb82150a36 0x61c0ab816680bf 0x66c0808185048e 0x17c28c82391482) (w 0x11cc23a81ef08c6 0x179406683ef08ce 0x17e2cb801501aa 0x162c2d688611499)) (q (w 0x4062d689190b0e 0x1e220a7c0cd029d 0x272c52083230a7a 0x146c1dd84c882af) (w 0x1b441bc83eb142e 0x59e2cb84630bb2 0x16a40e4810102ae 0x17e02f8015019a))) (q (q (w 0x1c3c00a802b029d 0x53e079870b00be 0x404176851902cd 0x55e23785a90392) (w 0x5220b3c015019a 0x11bc080885b05fe 0xfac08e86c0830f 0x73c0a48589085e)) (q (w 0x165c237818703a6 0xadc066814988c6 0x1c2c0a7801500be 0x14c361405f81e6) (w 0x14e2f280cd082a 0x1eb419c858d0d99 0x53e20a851b0d86 0x17c2f280530c0d)))) (q (q (q (w 0x20cc3e14053802a 0x138c01981d3108e 0x33436140338776 0xd841c08032830f) (w 0x221c18983cb030e 0x354066841507ca 0x1794303845d019e 0x14c02f82b7002a)) (q (w 0x1ea2019c0f30e16 0x1bfa015c4150056 0x33401580f3029e 0x3cc01986ff002a) (w 0x3cc0b386fe8057 0xadc0a440538066 0x54066805300bf 0xac38080f30dfe))) (q (q (w 0x41c1e9402b8066 0x1bfc066814e80a7 0x48c3e1414981e6 0x1054361888703a6) (w 0x181c0a48167856e 0x1bfc2f28015019a 0xae015803301e6 0x2052019c1cf0201)) (q (w 0x40623185bd0796 0x54066814f02cd 0x164411f802c8293 0x72428d89a90b1e) (w 0x53e0a4870e805b 0x12c0be8595095d 0x1c8c38d860308ba 0xac06680f3029e))))))) (q (q (q (q (q (q (w 0xac38b404b802a 0xeec05d86cc8057 0x2418d83eb142e 0x146c016811d0246) (w 0xb606684630b2e 0xfaa05dc85f012d 0xa8c2c881d30d82 0x118c2cb87b50f46)) (q (w 0x164405d414f8606 0xdbc1f586d51182 0x165c00486ef0636 0x40c08e812308c6) (w 0x33401682b7029e 0x15e401580150096 0xb61e183f88057 0x5f4269404b88e6))) (q (q (w 0x52437240bb86c2 0x526079802b0dc6 0x54066815700bd 0x181c01580f30dc6) (w 0xac37681490936 0x17e0bd8096802b 0x2aa015c02b0dc1 0xe5c1b040ab812a)) (q (w 0x20e444a414986e6 0x33444b414f8326 0x165c1d986bf02af 0x1afc41b828682cf) (w 0x99447541878326 0xf2c1f141d3850e 0x6720f7c597089a 0x55c35d42158026)))) (q (q (q (w 0x8fe18386ba82af 0x43c4a7802f1369 0x3dc20b826b0562 0x43e20c837a805f) (w 0x13fa123c5e50c85 0x7462a881d1067a 0x92620a83af0961 0x93620a83b50961)) (q (w 0x70e4d884870385 0xf9c09f83cd1299 0x1bf212dc4191366 0x7644fd425d82fe) (w 0x3c412d41c5838a 0x1ddc1f441d982f2 0xb540a7871084b7 0x1bbc37e85210842))) (q (q (w 0x1bec0b38708829f 0x43c00a426d8e76 0xd8442186f7021f 0xb540b3871084f3) (w 0xd84087883a82cf 0x11bc2f4827902ce 0x16242d685bd04da 0x165c0a7875d0bb2)) (q (w 0x712087c42105aa 0x43a0a7c8790a7e 0x59c37e410f85d6 0x1b442c484210dde) (w 0x43c175859706be 0x55c1d9410f88c6 0x14842c4825d0b2e 0x1c442cb85df0bba))))) (q (q (q (q (w 0x108408786ef08c6 0x55e06e818e821f 0x55a0b3c2eb0df9 0x1d7429985750b76) (w 0x55e08784630e2e 0x1f1c42182c105e5 0x7162d6890e831f 0x976421856906cd)) (q (w 0x9dc00a82b70e26 0x762136c5150bca 0x766089859708c6 0x55c377846f04da) (w 0x1f4c1dd895284db 0x59a12dc77704b6 0x95c2b2426d84da 0xd8215dc3ab04f3))) (q (q (w 0x145c27b41d183a2 0x17a41b087130a7a 0x15fc2d685bd1086 0x177c2ee84e70a66) (w 0x1c4a160c4a90866 0x16fc42182010066 0x177c2ee85350b5a 0x96a019c46f0b2e)) (q (w 0x1b5403d809d02b2 0x12941b083a50756 0xcc219844d08be 0x11bc160817301e6) (w 0x16b41c640338b2e 0x118c0bf85dd002a 0x11bc2f285970066 0x56087815704da)))) (q (q (q (w 0x1a0a019c41907d1 0x71443c407b83f2 0x54387410f9086 0x6f42038682802b) (w 0x1f1c193822d031e 0x55e29f87cb13f6 0x5e23180fd002d 0x22820acc901114d)) (q (w 0x165c0b386fd01fa 0x74c35f417f88c6 0x2a020e2c193112a 0xc9432c41d380b6) (w 0x3f41cc425b8a82 0x245a136c4630b2e 0x14144b688ff0ab6 0x5fc01581930e26))) (q (q (w 0x12943458173002e 0x1714453866f0952 0x1bbc303842101e6 0x764370849b002a) (w 0x5cc00b802a8583 0xe9c12d84ab0e26 0x9844758a2e85d7 0xadc38987810a0a)) (q (w 0x41407986fd0056 0x200446042ed8dc2 0x104176801702e6 0xb041e183f707f2) (w 0x181c37782eb0bca 0x10840ec849b002a 0x5640c9817e802f 0xea450c84a502e6)))))) (q (q (q (q (q (w 0x181c175801706b2 0x1bbc0ec80f30b8a 0x1c44210849b002a 0x233416a81c4802f) (w 0x1c4c4b688810a42 0x9b40bf802b0326 0x229c4aa86d51182 0x1b84234846d01e6)) (q (w 0x5c2e286070b76 0x54377842103b2 0x26bc2ae41598936 0x181c0ac83a90a4a) (w 0x5400b84670842 0x63a00bc7110936 0x56654d87c7045a 0x125c04e88c10f99))) (q (q (w 0x181c36a84c506c2 0x107c1e183f90206 0x17141d383ab088e 0xf920bfc49b01e6) (w 0x9b620c818f81e2 0x5c254817f0955 0x27ba0bfc49b002a 0xe8a160c3bb07e6)) (q (w 0xc8c02f80af0476 0x4e41fd80cd00aa 0x26b202fc09d026a 0x17c081816f0be6) (w 0x13141b0809d0582 0x12b436a88c1074a 0x229c231810112aa 0x11a40ec86070dc2)))) (q (q (q (w 0x17140bf846708da 0x5c24d801501e6 0x14f44d6860680bf 0xea425683710aba) (w 0x5402f8a1908ce 0x17e37785150936 0xc6420c8463031d 0x154c097409d802e)) (q (w 0x4041b085bb135a 0x1314303846301ba 0x27437081750daa 0x17c00b849b002a) (w 0x5e28a86ee802b 0x90a02fc3cb06c1 0x10644dc409d8a7e 0x540bc82b30226))) (q (q (w 0x15741b888a682ff 0x3540678618831f 0x63e0c784ac8477 0xd3a159c17f0dc1) (w 0x13b2160c51d0632 0x2882175c56d07e2 0x4d409c83c501aa 0xbb61fe832707f2)) (q (w 0x210405882e50145 0x1ed436a806f0582 0x10cc2cb83231182 0x24c0dd406f8206) (w 0x1bc1fb856d0786 0xe941d383ab05da 0x75c25584a91432 0x1be37e82b3002a))))) (q (q (q (q (w 0x14fc33f82430ce1 0x1bc389409382b2 0xa2037c17f0056 0x6ea014c8270332) (w 0xfd4540800f0d5a 0x63a0ccc1350276 0x6620c7c46908da 0x33c55641998cba)) (q (w 0x63a0ccc19901aa 0xbac0cc84691162 0x3cc2e289ad0a7a 0xacc233801503ae) (w 0x1bc23786fd0e2e 0x1eec0bf802b0e26 0x374080406f802a 0x210413383b706c2))) (q (q (w 0x14e206ec07d0b76 0x24058837702ca 0x3ec07488cd0146 0x37404b812f05ca) (w 0x169423186d500fa 0x5cc00a85970b76 0x25e159806f02ea 0x1a0c01f84070379)) (q (w 0x56454d878711c6 0x181c231853f021e 0x126c2cb80970e2e 0x12e204bc01503ae) (w 0xc0c23186d50152 0x1c5c0b985bb0b4a 0x1c4a051c46708de 0x5401580a3012e)))) (q (q (q (w 0xacc037817502fe 0xd42037c0150f76 0x1fc4c8831909b6 0x1c4a04bc2390832) (w 0x142437440a38a12 0x12a450c88a68153 0x376051806e8163 0x1f72080c50f0e21)) (q (w 0xabc51d81ed046e 0xabc135893f01de 0x14042cb81d90056 0x5406e81c900de) (w 0x25c0d3802a802b 0x95403d406f8186 0x43c0ac81b90b6e 0x1ea203dca9b1086))) (q (q (w 0x1c3a04bc0f7082e 0xafc53040dd802a 0x109404985b71236 0x212c12185270a4a) (w 0x194c29f814f0f96 0x792077c25b0976 0x19c410686ab075a 0x158c1b484c7118e)) (q (w 0x4be29f824310f2 0x1bf20acc3cb0b81 0x1c441d986e1012e 0x115428487a9019a) (w 0x71437e4097882a 0x1094017891b0572 0x22043e5884b0486 0x14fc0a785270a4a)))))))) (q (q (q (q (q (q (q (w 0x25c32986e10e22 0x1bbc284801501e6 0x54123402f81ba 0x43c4be8562812f) (w 0xfd403d410f8a7e 0x212c08781db026e 0x25c38b853f0f96 0x142422a86ef0b2e)) (q (w 0xbc20a87a9019a 0x1c42017c71101ba 0x142400a802f01de 0x119c03d402f8dde) (w 0x14fc2ae83a50962 0x9b4370407b8e2e 0xd82077c4550632 0xc640f781c30492))) (q (q (w 0x165c2ec8533082a 0x1ec22a89690b12 0x14242cb85d90a42 0x11544b48589082a) (w 0xd8c192809280f7 0x134c233836107ee 0x1b541dc81830966 0x1ec329812f04ae)) (q (w 0x142400a85c501de 0x105418c81ef0986 0xbc22a89690776 0xbe38986ef01ba) (w 0x119c124824d0721 0x165c04b871702ae 0x54387845503ae 0x149405a407b8e22)))) (q (q (q (w 0x2662049c55d0fc2 0xc9c20a8093074a 0x1f2c425824308ce 0x1ec329853f02ae) (w 0x1c3c388845504b6 0xbc0eb8015094e 0x1ee07f8008802b 0x24e083832707f9)) (q (w 0x2ea04bc3c51409 0x25a40f7858d0876 0x165c20a83190a3a 0xbc00a80dd08aa) (w 0x76401540158e26 0x22a414a402f802a 0x7443ee40b58bc2 0xf2c18980b50d86))) (q (q (w 0x160c2c485910b1a 0x11542cb8887129e 0xbc00a80fd082a 0xce41a540b581ba) (w 0x7bc075800913a2 0x37422a84151296 0x1bc29a802f0362 0x30c18c851709ae)) (q (w 0x165c00a80b5097e 0xbe1ce8554802b 0xb4c204824109ea 0x16942fd85fd0b12) (w 0x120c20783fe80df 0x2ee28684ec816b 0x157a06ec49907b9 0x1c32077c5230a22))))) (q (q (q (q (w 0x4be385810f802a 0x13fa0a7c0370275 0x55e2d383ff0b1a 0x22ea05ac5a30169) (w 0x15142f741658afe 0x113c0ac417f88e2 0x17842dd860682b3 0xb640c641838bbe)) (q (w 0x63e21b835c831b 0x32e1e882730195 0x22e20ccc0050e19 0x12f42ae41bd8752) (w 0x3cc00a871a8387 0x7461b88a36838b 0x17520ecc76508ed 0xc1c26583e50866))) (q (q (w 0x7be22d898283b7 0x168c1cf83a113c5 0xf041ee423782de 0x90633e82dc8473) (w 0x114c42b424393fa 0x13bc4a484ec848f 0x93621b89368493 0x12d212ac43d101d)) (q (w 0x49c4d442b38892 0xf0c239852a857f 0x36406784430c2e 0x5a2160c6a701aa) (w 0x35c30b4169824e 0x49c3c140d181a2 0xc6e2d7882285db 0x92635086990491)))) (q (q (q (w 0x77a19ec523022d 0x65e16882d9032e 0xfea0efc417152d 0x8c1a7433f8ad2) (w 0x135c10d83770366 0x3dc4ad40238fb6 0x2ae03380aa81ef 0x12b20d9c82b1129)) (q (w 0x1a34187421b887e 0x11842278360861f 0xd2625f86ca8683 0x58a0d5c4570355) (w 0x26820aec15d0592 0xc840df42c988fa 0x77e07881de837f 0xa1a190c4571511))) (q (q (w 0x4fa1acc207040a 0x1514147435f81da 0x19c4496815e86c7 0x9220afc6970d32) (w 0x1012124c2df11fa 0x25fc05b848d126a 0x2205bc1270792 0xbf408fc125023e)) (q (w 0x21e4102896c85fb 0x3a41f542058a4e 0xd1e1a383e486cb 0x10221b3c4bb11a1) (w 0x1efa14fc591053e 0x1d44a6436d881e 0x926465824886e3 0x5a2047c08f06fd)))))) (q (q (q (q (q (w 0x484154416982f6 0xd921b9c5ab04e6 0xd962cd8319079a 0x1e14119881705e5) (w 0x1a7434285af0bda 0x2b604a80ac86f7 0x155a092c1250675 0x84c0b0433b848a)) (q (w 0x6dc0ca4161858e 0x240a0cac1e30abe 0x4442c88323152a 0x6ea109c1270806) (w 0x6ee1fe83f70ada 0xe0e1ef85710509 0xe362d483390bfd 0xa6c17d833b09f1))) (q (q (w 0x9ac2d480c90522 0xa4414e861a8723 0x914156429d84d6 0x9162d481cf109e) (w 0xab41ce82c70721 0x9ac25f85a90d96 0xf342c481fd0b3a 0xe4606380c507a2)) (q (w 0x9ac163829b0521 0x13641bc853a8537 0xb8c14482c789ba 0x167425f80c910e6) (w 0xf441e6858903fa 0xe4427c40c7818e 0x16a406280c70536 0x11e2063c59d097e)))) (q (q (q (w 0x9ac06385930b86 0x7fc2ce85a9097e 0xa2c16340c983fa 0x32414e80c110e6) (w 0xb3c2df82cb059a 0x16a40fe80c70b26 0x31e2ce826b097e 0x136410f80e70529)) (q (w 0x12fc0e78201035a 0x326063859d04d6 0xab42c985f50675 0x167413580c1018a) (w 0x32427c86cb073a 0xa52060c5a9097e 0x16740d684d9043e 0x80408e8244818b))) (q (q (w 0x12fc06380c1018a 0x12fc1c640c184d6 0x12fc1aa80c10012 0x3161e787fc8183) (w 0x16740d8831f09bd 0x30628b80c0818f 0x22064c45f0bc1 0x1eba072c0e501ea)) (q (w 0x3ac03d411d84e2 0x1d24119878480f7 0x73e242840a81d7 0x3220fec5950875) (w 0x125c11b40c98b2e 0x3ee07d81be83ff 0x1cf20dfc0cf0a0d 0x2444e242018a12))))) (q (q (q (q (w 0xef41ee836b026e 0xe243ef40918f4e 0x2714048874b0006 0x1bac06c87068123) (w 0x263c51a815c843f 0x5e00b800482bb 0xce4051423793e6 0x1e9c004830706a2)) (q (w 0x8dc06680e101da 0x1fc20d80050a02 0x8020c0c181002e 0x1407987390182) (w 0x9c64d482f4846f 0x414130c30904c2 0xc8c1fd8103020e 0x1c1c10f89cb0392))) (q (q (w 0x1ce410084c3046e 0x3cc1de80050dd6 0x41441682608403 0x1b840488103020e) (w 0x1e9c1ee836b0872 0x87e26181d7077a 0x40c12289a90335 0xc8c00483fb04e6)) (q (w 0x12fc4e581c9071a 0xef410f80cd01a6 0x60410080050a02 0x1405180f3002e) (w 0x12051c0050202 0xc8c4e540d38202 0x66e0698017138a 0xf74213836b0121)))) (q (q (q (w 0x66c27584f10f4e 0x5c1de80050e96 0x24606984c30146 0x270c17081a312bd) (w 0x13ac0d38027055e 0x10cc51a419b8a02 0xf6c29d817d019a 0x136418383150f4e)) (q (w 0x68e2ce81a708b2 0x220e4c1c904e1 0x7242be827304a6 0x40c0cd84bf071a) (w 0x5c00285010122 0x68a048c0d30146 0xef405486df097e 0x60407980050a02))) (q (q (w 0x24406980a3002e 0x2462728784802f 0x1c32051c64f0ae5 0x34e38580a9802e) (w 0x1c7a074c0e91319 0x7620c0c0f3002a 0x604394419b884e 0x68e1c48ab48303)) (q (w 0x7261c383850f09 0x806116823309e5 0xd7a10fc47f0565 0x112c218407580ea) (w 0x11244b4423382a2 0x104c49c42378796 0x1862122c495022a 0xc6401142538322))))))) (q (q (q (q (q (q (w 0x8e2cd84bf0186 0x46608c84131349 0x4ea130c26b0f9d 0x86a0e9c13503a6) (w 0x11b4234835d1162 0x11bc075421b94fe 0x9ce2d188b684e3 0xc5a144c66f113d)) (q (w 0x49c037428b80ee 0x32e0a680ca80df 0x17320a6c17d0641 0xa6e21f84a506d2) (w 0x532011c5170045 0xdac403414d8916 0x6600c8288853b 0x22159c0d913d1))) (q (q (w 0x11fc11942c78f22 0xb2e16b88dc8467 0x6ca166c4570969 0x8fc1f241b38866) (w 0x4fa11fc4330b96 0x1e6203ac075129a 0x464004413f88a6 0x2da071c14501c6)) (q (w 0x99452740b7881a 0x144024834c8233 0xcd4093836c8093 0x51606c861280a3) (w 0xb3e29083071339 0x1e7a09fc415027d 0x83414342e39506 0xc2616c8a6505eb)))) (q (q (q (w 0x2da0e2c1c50e49 0x33c51140b78b56 0x123c0b543158506 0x214086800882d7) (w 0x1ad4066823e810b 0x22086c1931146 0x61a074c97101d2 0x21c37e41878366)) (q (w 0x3cc4f48714810f 0xb6234802c8367 0xd4a11fc52311e1 0x5261a884fd0292) (w 0x502171c2d105c5 0x506291881103b6 0x5b20edc8bf0955 0x50a0b6c09b060a))) (q (q (w 0x56e0b6815b0112 0x522182c9d10049 0x1b52023c047009e 0x3cc386404f9126) (w 0x15140f341498e16 0x113422f8360862f 0xce644e86fc863f 0xf8219dc57713f1)) (q (w 0x30437e43558996 0x3f607e86fc8183 0x54e0b8815302dd 0x268c1b0893511b5) (w 0xdb6547835c86bf 0xe162a388e10ac5 0xb5c13188d30629 0x97218ac5af05a2))))) (q (q (q (q (w 0x83443c425d8a12 0xb9e17386fc841b 0x1bf20d0c1a10df9 0xa5c37e42938526) (w 0xa4614886fc852f 0x1bf214ac2950df9 0x39c37e40f981f2 0x3fe07f86fc81cf)) (q (w 0x1bf21c3c5990df9 0x167437e43898b3e 0x6960d286fc8723 0x1bf2157c2af0df9) (w 0x9ac37e42b18562 0x69e0d386fc84d7 0x1bf20d6c1ad0df9 0x9dc15b41b18362))) (q (q (w 0xba617486fc856f 0x1bf21ccc7ab0df9 0xb8437e439f9016 0x8f611e86fc85c3) (w 0x1bf21d0c8c30df9 0x250c37e43a39212 0xebe4a386fc875b 0x1bf21d9c9310df9)) (q (w 0x25ac37e43b59316 0xf364db86fc8773 0x1bf21e7c8710df9 0x9c37e41438286) (w 0xae13b802a804f 0x85a07bc0f70df9 0x31c37e421784ee 0x1ee03d86fc818f)))) (q (q (q (w 0x1bf20aec27702b9 0x9dc011426184c2 0x38e07186fc8047 0x27fa0adc15b0df9) (w 0x206213bc30b0f8a 0x4400783df0ae2 0x297410482e28023 0x14b42d785231472)) (q (w 0x224c0bb42e38a1e 0xf4e23083608617 0x2a120e5c0d50395 0x157c53d82b911c2) (w 0x1e143c78a651472 0x249a1edc5af151e 0x11bc54d43e7881e 0x55c150860087d3))) (q (q (w 0xffc2c481110a9a 0xb820abc3350b4e 0x137a0adc15b02da 0xf942c680f5042e) (w 0x25c450d40f587c6 0x184450c86a082db 0x4ba10bc0d5025a 0x73c39542a187de)) (q (w 0x4ba1f1c7210e66 0x1c6a1f2c70b039e 0xf8c1f28725016e 0xf96150871487c7) (w 0x3cc38a43e387c6 0x7540f4828a87d7 0xcd42c889ab054e 0x100c00489d106c2)))))) (q (q (q (q (q (w 0x100451689a10222 0x16ac093840f0f22 0x1c540a4870f090a 0xbc411183e307ae) (w 0xce078803283d3 0x6bc26f82210061 0x1f8c0ef870e835f 0xc8c1dd87170e1a)) (q (w 0x166c2c681af07aa 0xccc1cd80e50012 0xdc418c834d073a 0x10642c483c91322) (w 0xc6413683cb07a6 0x6be1c9836081cb 0x1dac29f85f70e2d 0x1dd438986091112))) (q (q (w 0xe942c485830986 0xe541d8839713a2 0x166c18c858d0fb6 0xdd41b083930046) (w 0xc6413680e50796 0xd441bb81ae8047 0xc642cd851d0ef2 0xdc41e5858d0832)) (q (w 0x6ba0efc0e51322 0x6be2c6835103fa 0xc7c1bb80f50191 0xf2c2c4859b06c2) (w 0x166c07a85e08193 0x1b6207ac58908c6 0x148400a86f104f2 0x140406483b101ea)))) (q (q (q (w 0x106418c8023035e 0x3941d283710792 0x8e0ef89910796 0x1cc439a88890f39) (w 0x299c38b40c98de6 0x1c3421983a50192 0x1c3400a86088193 0xd4428b80c90bee)) (q (w 0xe5c1d88393072a 0x8c1da837506c2 0xdc407289d103be 0x160c2c483cb0792) (w 0xcc20c89910632 0x125c2c0891e8047 0x32614d837a8067 0x8ea072c46f10c9))) (q (q (w 0xfda07ac1d300a6 0x11b42a08325107a 0x74e1d88360835f 0x77e237853f0f0d) (w 0x28920d6c1ad0529 0x4541af42218086 0x67c0a241158826 0x1f8454c419f81b2)) (q (w 0x84a136c53f070a 0x252454c42138b56 0x197c2f587550d2e 0x89454c42799236) (w 0x484204428b91c2 0x92218fc5ab07a2 0x36c13b42498a7e 0x73417f89aa81b7))))) (q (q (q (q (w 0x9c37742778252 0x1c8c079872c804f 0x2d619a80b485ff 0xc961bc83770699) (w 0x1bba0d3c1a70ddd 0x7c4377406980d2 0xcce15c891a83e3 0x2a74142856f14ad)) (q (w 0x7a405c420b8416 0x96e281825a869b 0xfaa14fc585053d 0x105412342b38566) (w 0x55e2488156848f 0x38a1afc50b11ad 0x5ec04240e38826 0x8ae115828a810b))) (q (q (w 0x56a145c547062d 0x35c008415b82f6 0x35e08681868023 0x1bba086c1a10ddd) (w 0x147437741878a32 0xc5e28d86ee8343 0x1bba03ec07d0ddd 0x1cc377407f80fe)) (q (w 0x19603286ee80e7 0x1bba036c06d0ddd 0xabc37741a5834a 0x7060e086ee855f) (w 0x1bba0d4c1a90ddd 0x71c377407780ee 0x7b60f686ee838f 0x7520f9c1f30ddd)))) (q (q (q (w 0x75c0da41d583ae 0xdc60eb851e836b 0x13ea0ebc1d7056d 0x71c00442b7905a) (w 0x9ac15880f686ef 0xade2d482b681ef 0x29da1bcc59b09bd 0x3c14243938612)) (q (w 0x20a1cac0d5026e 0xdac18840838ae2 0x1fc0f8431187be 0xe2414a43978ef6) (w 0x34411c86168737 0x12741c2879e81a3 0x8e62d7843f08e2 0x7521cec4850e31))) (q (q (w 0x285c1bc4095812a 0xfbc015818083ab 0x35e29180d686f3 0x144c06b80b70e65) (w 0xb5430385de876b 0xa1c21985210e66 0x3640a28117067a 0xed208bc5e50326)) (q (w 0x45e08b871b081a 0x82448082c10ccd 0xc6c46982d7067a 0x1ccc2d78523032e) (w 0x144c08b8725038a 0x10409b41178326 0xd044b841978076 0x32e0658074876b))))))))) (q (q (q (q (q (q (q (q (w 0x33406c89e10e35 0x12fc0d488208797 0x4740f941a9830e 0xf3208ec2a30552) (w 0x8bc3fa43cd834e 0x232077c24f01de 0x94c1ae408d85ae 0x8be0f385290c3a)) (q (w 0x94e41681870691 0x7b208ec11d03e1 0x24a0b0c2a502c2 0x26c04a41ed88de) (w 0x87c2448360812b 0x7c620a82cc8137 0x87e21982e50bc1 0x1a603480730011))) (q (q (w 0x17c2039c10d073d 0x982086c5a5092a 0x4a615781c70252 0xe1c15782e900e5) (w 0x6660cc870a80e7 0x1be24a830300dd 0xd82130c2af0765 0xb820b5c1ff02d6)) (q (w 0xb3601381610382 0xf82170c4231565 0x3640a28255059e 0x1dec52442cf887a) (w 0x22c04c836085d3 0x70a045c0ad015e 0x26621b843f0b96 0x104c03f817905d1)))) (q (q (q (w 0x2be304806e815b 0xc41bb876f0011 0xf7c183815302aa 0x2cc0df83c10316) (w 0x1540088037117a 0x276c155813b02e2 0x16ec086882502e6 0x1bc18181270c12)) (q (w 0xfbc37080d9092a 0x7bc0b54031815a 0x120c0be8303024e 0xc63858031081e) (w 0xa8c1ec80e106ed 0x1dec1818113027a 0x1b82037c17900fe 0x129c38a806f059e))) (q (q (w 0x6640a4870f0a02 0xc6385803101a6 0x5e4071406f84c2 0xe3c41a81828167) (w 0x38e219843508f6 0xb32037c06f0331 0xabc13581a1034e 0x10f44098a4282a7)) (q (w 0x129c2d2815282ab 0x74a018c06f0062 0xc74392406f876e 0x16409d41538e62) (w 0x38c2564059826a 0xafa071c2df0956 0xc5c41682b70b1e 0xcb20b5c031066a))))) (q (q (q (q (w 0xe5c0f9821105f6 0x20b418b807f0ef6 0x40438a82cf0dc2 0x5ac38781990292) (w 0x220b5c031062e 0x21a418283d1008e 0x103c10e8335016a 0xc418b816b01a6)) (q (w 0x5ae06c8254816b 0x1de03680770011 0x9ac157882d0099 0x2ba026c0b50062) (w 0x13438540b58b8a 0xc041c583d4809b 0xbc14f417183f6 0x5c415187a311be))) (q (q (w 0x14f4109841303ae 0x125409388250606 0x1c4c02685150b76 0x1c32017c0f30e1a) (w 0x13414c802f015e 0xc7c1a28a2c805f 0x2be03880670012 0x5bc169809505dd)) (q (w 0xc0c093810d03fe 0x134241817d012b 0x2a401740f3805e 0x2a6122802f81e6) (w 0xcd420485910ee5 0xbc24a81270b42 0xbe02680a903ae 0x2a625f851703f9)))) (q (q (q (w 0x134079c2990e19 0x1794084402f805e 0xb12084c02f0256 0x83c46385310d8e) (w 0x4363b5855f074e 0x2ac095c0710011 0x2ae0a1808904ea 0x2304262836104ce)) (q (w 0x1f941d283ab0daa 0x168c2f280e30742 0x21c1c385bb0a2a 0xbc0b3804d07de) (w 0x99c1d880aa81c7 0x1f942dd84c506c2 0x5cc0ba86d50742 0xfbc04385a301c6))) (q (q (w 0xbc02681090dc2 0x1e844bd402f8e1e 0xbc38a40ab8012 0x21fc14a402f816a) (w 0xb9c0d640b581f2 0x55c1b040e38722 0x42620781ef043a 0xbc24180950099)) (q (w 0xbc2418108812b 0x3cc017817d012a 0x3d410d402f809a 0x123c0a8815a809b) (w 0xbe017870a812b 0x3ce21e835504a9 0x3d62e8820f0b99 0x42651b89d90f3d)))))) (q (q (q (q (q (w 0xba0a8c1db0959 0xd1a0abc49504e6 0xd2c023837502da 0x103419a878306a2) (w 0x124c0b440478626 0x14cc29a87e506c2 0x5a61998a9c82b7 0x5b614183570509)) (q (w 0x1f220b7c08d0725 0x1c52032c065038e 0x5c6385870f087a 0xd8a0d6c2510ac5) (w 0xb6433141bf8a8e 0xed400441c385ae 0x16ac3d98337065e 0xd820e9c40d0792))) (q (q (w 0x76e20784010592 0x7ce0dc822b03c5 0x7ee29f89e50425 0x7f636a888905f1) (w 0x29da0ffc2c10d49 0x83e239874901d6 0xfb2108c01b0511 0x152c04242138aee)) (q (w 0x91601682b4810b 0x13e20a6c9d10299 0x61e25f882d030e 0x5e43d980690279) (w 0x1a6078877b0226 0x184209ec54d0661 0x1abc19f81cb020e 0xb2c33181e70b9a)))) (q (q (q (w 0x946234804d093e 0x196004812300c9 0x95639182b30e69 0x10fc24f809705ed) (w 0x99e22288a284c3 0x9ce23384a11281 0x17a204fc207013d 0x61a103c54508e2)) (q (w 0x29e405c41878b52 0x124c092429f849e 0x6060c0873c824b 0xa1a151c0510e25) (w 0x13ba106c359041a 0x15bc13184ed0442 0xa92110c1690506 0x27c10642a58382))) (q (q (w 0x8360b486c8813f 0x184204fc53f013d 0x29da137c65704de 0x2344c283090402) (w 0x83c08383148557 0x12e2d782d10096 0x78a006c00d0505 0x41e2d788e1057a)) (q (w 0x74654181d10595 0xad638b81570e19 0xaf639281570e69 0xafe16c82f50019) (w 0xb06099812d0089 0x22f2129c33504a5 0xa0c1438265001e 0x42c1ca42c5806e))))) (q (q (q (q (w 0xb3645885648593 0xdac4aa42cf94d2 0x29a416784cd04b2 0x197c33686690f3e) (w 0xb3c17987c0859f 0x2a7433f82830ade 0x15ac13182070cbe 0x53c09a42cf8506)) (q (w 0xa064888280829f 0x6b2134c56f04d1 0xc08541ad8756 0x19ec16e828285a7) (w 0x2e43e0869d0ad6 0xa2173c1f702fe 0x15ac2b785e90942 0x53c030402993fe))) (q (q (w 0x24b4250861f0276 0xa0c12088b080c3 0x1842f4856b0b6a 0xb9c11385630052) (w 0x151c0d681bd03ee 0xfc01e82348053 0xe401a8234807b 0x5442ad803d0272)) (q (w 0x158c1148044806b 0x4cc09684a10fc2 0x8ec34c8329006a 0x159c1ae86a1099a) (w 0x2e43e085ef0032 0x3642a381bd02fe 0x179c16080b0806b 0x9a416e83290502)))) (q (q (q (w 0x19ec11d8699078e 0x1a741ae86a10032 0xe9c45980cf01b2 0x8c4113855f0ac6) (w 0x6f40148035045a 0x1dfa00cc54703ee 0xd63898029897e 0xb3c27e853d02d1)) (q (w 0xc5c01a8711105a 0xad43868713066a 0x364441870a806b 0x1c543868035019a) (w 0xd4c1e88076806b 0x8744e8848507fe 0xcd418b85a7081e 0x6401487108073))) (q (q (w 0xad401c870f006a 0xf9a00cc7130e1a 0x1cbc18b821d13a2 0xb22014c1870e4e) (w 0xd9400440358006 0x94c08040398352 0xfe2b5816c807b 0x124c246804706c1)) (q (w 0xf400c404591d2 0xe200cc70d0e26 0x1c5201cc4bf071a 0xd0200cc01906f2) (w 0xc5c25f803912e6 0x25cc2a680328073 0xf60ac814c8067 0x2412023c3170089))))))) (q (q (q (q (q (q (w 0x20b415b858f00f2 0x1c4c19a83170406 0xac38640198032 0x1c5400c802b8302) (w 0x98c10382428033 0x9d203bc2870ad6 0x2be1b0892f015e 0xdfc0c983070705)) (q (w 0x2a423285370e22 0x97c0378089015e 0x1b5409387e51182 0x75c38580d906fa) (w 0x224028870e8113 0x1c5400c871305da 0x95c1d580a68033 0x512028c05d02ea))) (q (q (w 0x1de06c828500ee 0x6638a80190055 0x14fc284809f0441 0x8040cb832a8057) (w 0xea41d382e702be 0x142404f802b04da 0x29e06c870a8113 0xad405b80190112)) (q (w 0xfac09740898e1a 0x1c32044c08907de 0x1c2c054c015016e 0x7740868282815f) (w 0x92416f813b0ade 0x64c06c853f0a1a 0xea408640b18322 0x14340b4824f04da)))) (q (q (q (w 0x127c42141018a7e 0x40414180dd0ad6 0x1dc0c981910162 0x2bc03bc0d9013e) (w 0x6404483ef0a1a 0x143403b8718815f 0x210c0dc803e80ef 0x2745148097042e)) (q (w 0x7b41f481df035e 0x14fc286807708de 0xfbc05782b4807f 0x1dc01f82fe80ef) (w 0x6404480a9005e 0x20c0038818807f 0x2f4188400781b2 0x1944305869101a2))) (q (q (w 0x1e06c80070c92 0x159c3a683690335 0xd3413681f50bde 0x14fc015822b03d2) (w 0x1c2c06c850907de 0x5c150402b816e 0xac03bc1c50e1a 0x1a4403182788057)) (q (w 0xd32031c66714ee 0x832041c1b91532 0x14fc000805b03e6 0x22aa044c50d013e) (w 0x20a031c16900c6 0x18a041c53f0a1a 0x22404181690bc6 0x143406c853f013e))))) (q (q (q (q (w 0xfbc01580b70e16 0x98c105406380ee 0x18c0c98a2f050e 0x1dc05b870b01b2) (w 0xad4015850d0106 0x9e2015c07707de 0x18e29f87c7154e 0x1a03bc3cb0e5d)) (q (w 0x4d409d8011006e 0xfc015400781b2 0x91c04d40198032 0xae302841503e2) (w 0x22a00cc0190e29 0xfe3c5800900ce 0x1c4c18b80450e19 0xa2c11c87fa808b))) (q (q (w 0x2263c787490f82 0x53c09a863305a5 0x6b4250892d00c2 0x151c1c28a8f0f0a) (w 0x2342d7808914ee 0x11c442c40618612 0x3cc14e801b0fbe 0x5ac0cf83bf07c2)) (q (w 0x1143858a43087a 0x1c2a00dc0190b5e 0x6c06c808b808a 0x234c4bb861c8037) (w 0x12c1bd8a770d42 0x16bc14d82d1040e 0x11bc3a4816f01aa 0x6e00c801b04e2)))) (q (q (q (w 0x16410d404b856a 0xb5404286d502ea 0x1c441a08523001a 0x1c5c01c83030066) (w 0x23040ae400d862e 0x241a18981011e 0x24541c682b708ce 0xc4c3e8833b142e)) (q (w 0xc0c09e834106c2 0x20b43d9871702b2 0x126c2e2800d019a 0x6c0258713062e) (w 0xbc391400d8032 0x12c159800d0073 0x5641b0400d8036 0x6844bc401b8066))) (q (q (w 0x3428480608067 0xec09c404b8032 0x9b410084a10082 0x18440ce861d14ee) (w 0x24ac49685230ca2 0x210c1688a8f07b6 0x16bc284853f130a 0x3402580d5019e)) (q (w 0x1d8201dc2b50032 0x18441ae81c3086e 0xa6c0b780d50476 0x9c423780970e92) (w 0x1062d781ed0a92 0x13bc25482250851 0x19a44e4854307ea 0xa1c14282d90ade)))))) (q (q (q (q (q (w 0x53c32e8a81001e 0x142410d81350276 0x10fc0c7400f811a 0x10ac04b81468097) (w 0x16623483c30b62 0x12c02c81e70599 0x185431e866b04b2 0xa0a030c6690cce)) (q (w 0x128c04c87e11456 0x23e2a1808d0a12 0xe5409b80bf1441 0x13cc27783f50ade) (w 0x5d425082eb0fc2 0x266284854306b6 0x2c36a87b300c9 0x25c0dd86110646))) (q (q (w 0x196c31d814b0132 0xe434e86730d42 0xd6c0ba81af0566 0xca005c5090a86) (w 0xc3400e87110316 0x1484312868f0102 0x208c31d86390c22 0x16404b81310b9a)) (q (w 0x2c234802d0b62 0xd6c15980410072 0x5d4030808f0a86 0x3c28481af011a) (w 0x14a41d4855c8017 0x6bc03085430016 0x3c0ba808d0a12 0xafc00c800d0076)))) (q (q (q (w 0x15b4146400b8032 0x8ec5568139064e 0x354284821b1502 0x9841fe400f819e) (w 0xbda00ec02d093e 0xd6c41f823b1526 0xb406780d50a12 0x1752019c00f025a)) (q (w 0x150c03081e705b2 0xb400e82cb0066 0x3540078175025a 0x14240d780190016) (w 0x1c2a005c00d0076 0x28e41048045051e 0xafc2d782c50b96 0x3600c8037062a))) (q (q (w 0x3428780070115 0x1c32006c13b026a 0x1c389870b0f06 0x4d4081800d0636) (w 0xc1417e40078032 0x1e00382b4801b 0x15840528215033d 0x8c421384770392)) (q (w 0x151c05c81770f0a 0x197c35e864511c2 0x18c431b86330c96 0x36c00881370216) (w 0xafc2d780030002 0x11041f04001811a 0xe041a7819b060e 0x88c4268557128a))))) (q (q (q (q (w 0x14f43c7878502de 0xc5c15a80290bca 0xe0411180a08007 0x764178816f08ce) (w 0x6fc220878f0f0a 0x1f404682bf0872 0xad4171800300da 0x14a4010400f8e26)) (q (w 0x3c3fd814507c2 0xc02a81370206 0x1c4c385800105c6 0xad400c82bf008a) (w 0x600381730016 0xe39481cf0e3d 0x1cc439280470e35 0x103c1ce800c800f))) (q (q (w 0x360e7821d066a 0x84c02f823306c1 0x115c20a813f09a6 0x3438c800f82fa) (w 0x2c0038003062e 0x600080cd01b2 0x192c31b80350339 0x15bc34b869b050a)) (q (w 0x68c0cb8a9f0656 0x261415f82ab02de 0x142429f83db0a46 0x73c03b4003856a) (w 0xf6c29180a70e1a 0x6400580030a7e 0x615a80010a12 0x1c3c0be802b01a5)))) (q (q (q (w 0xe1f785c50bca 0x5c01c803d0e2d 0x2c00080030e1e 0x8ec1b640018032) (w 0x1e066800e8007 0x5f409381ef03b5 0x1c342d5840f090a 0x2f415580a28017)) (q (w 0x184409a832b04ca 0x11ac49684a10d32 0x16c02b8785151e 0x29dc0838547070a) (w 0x145404682bf0112 0x362d78207067a 0x222008c1d30e19 0x14840ea401d94ee))) (q (q (w 0x187454184330316 0x29c00640218596 0x6400080110e1e 0x16c137400b8016) (w 0x261435181190c2e 0x5bc33386690cc6 0xb44550808d0a2a 0x2a3c354400d8b5e)) (q (w 0x151c1c2847500ba 0x83c00680eb053e 0x16bc1688515011a 0x145406b8007001b) (w 0x32003c4150936 0x83c084400d867a 0xb5c13d89011472 0x64c07785230636)))))))) (q (q (q (q (q (q (q (w 0x145400b849b1132 0x652008c5af05a2 0x12fc28b817704ae 0xa2c02b80530b52) (w 0x1e3c3208611105e 0x83c53b86150cc6 0xa628a80170936 0xae23a8859156d)) (q (w 0x14a404e81ff05c1 0x98c1658a8303a2 0xce01580170936 0x151c02b8a8f0fad) (w 0xcc1078029053e 0x35406780110e3a 0x145400b849b001a 0x1c01585af05a2))) (q (q (w 0x14c13f830a800f 0x79c320861114ca 0xb4428a86150cc6 0x33c06a802b0b5e) (w 0x151c02b80028023 0xe1078011053e 0x6400080070015 0xc640108002800f)) (q (w 0xb4428a81170e5e 0xa6438d802b0b5e 0x2a8a001c00d019a 0xb41fe822f0ab2) (w 0x25c09681331506 0x11bc522816f003a 0xc026827113ce 0xac2d782d10a2a)))) (q (q (q (w 0x400c800b000e 0xc3a003c2b50007 0x70c13380d506d6 0x3bc291833d10ba) (w 0x2e28a88990326 0x360c6856b05a1 0xaa2008c03d0e75 0x119c1fc810303ae)) (q (w 0xeec024817d0642 0x25a407485830b22 0x8dc2cd89d108ae 0x105406b80110632) (w 0x5c01c80010a2a 0x4600c8003000e 0xfa00ec02f04a9 0x29d4143402180de))) (q (q (w 0x203409682448053 0x6bc04986190096 0x62c0c880c30e26 0x92c13980970052) (w 0x145418187b30042 0x5d436a817302b2 0x17143048711009a 0x741eb800b0e1e)) (q (w 0xc00380110e2e 0x79a014c0190002 0x12c31d85cd00b2 0x15bc1af866903f2) (w 0x14540d7800d0ad6 0x22b434a81e28057 0x145409b81050c22 0x22c455740339542))))) (q (q (q (q (w 0xf1405f403586ba 0xd431f86190296 0xcc0ee8131005a 0x6bc01581cb050a) (w 0xff423682508057 0x93c45684b70086 0x4b409981e503c2 0xb606a80cf04fe)) (q (w 0x145c00d84610109 0x5d436a87130606 0x3428a8aa10056 0x134388802d009a) (w 0xb5c16a87170a2a 0x2c3878029001a 0xc008801d07ae 0x600c8001000e))) (q (q (w 0xe09385ab03b5 0x1b82003c3bd0121 0x44c08e40018002 0x1fc3bd85a9105a) (w 0x2005c001062e 0x7c3a5400d80d2 0x46306846f0366 0xc4391831d0e7d)) (q (w 0x1c7a00cc00b001a 0x1c0cc40118022 0x2c008846f0e16 0x1202003c019001a) (w 0x1c387800d80fe 0x972003c0010ef6 0x64000877b08de 0x2e003800b0302)))) (q (q (q (w 0x1c54005800d0389 0x1c34000877b000e 0x1c0568000800f 0x46c0bc80ca800f) (w 0x1c52006c0010017 0x9dc52183dd043e 0xc942bd85910776 0x1e84035833702ca)) (q (w 0x46c07080ed12ba 0x33400085ab022a 0x1c3c0e9870b001a 0x2a006c0010826) (w 0x2e000800d0822 0x2c07080ed058d 0x1c34005c001001a 0x44c3d98074801b))) (q (q (w 0x40bc80f10eee 0x2c0cc800d000a 0x582000c0070a2a 0x69c18c81a104fa) (w 0x401382af04d6 0x1e4b38714800b 0x1e003810f0e29 0x2e00081b101f5)) (q (w 0xf3403d81c70009 0x6aa002c001055e 0x1b82006c00101fa 0x4c06f40118046) (w 0x224c1be8053020a 0x40ba836f00a2 0x3f44f0870c8027 0x48c16140198002)))))) (q (q (q (q (q (w 0x6e000826b039a 0x6c00480710015 0x1b5438b87b30286 0x1c3c009807901ca) (w 0x3f40718713001a 0x1413580c107ae 0x400380190022 0x2ca002c0050a2a)) (q (w 0x124c05540078002 0x15fc29980f906c2 0xe640c187b10746 0xe441d087e502ce) (w 0x140a486070002 0x15fc49780aa8017 0x1ec429981b10742 0x181c0c1800b0bba))) (q (q (w 0x59c00283910292 0x19c095400b8002 0x460008292801b 0xa42009c001052d) (w 0x414a40198002 0x7600080fc8037 0xb6a00fc00101fd 0x41c340238002)) (q (w 0xae00083888053 0x9aa016c0010721 0x40d840318002 0xd600081668067) (w 0xe8201bc0010479 0x4043403b8002 0xfe00083ac807b 0xce2020c001075d)))) (q (q (q (w 0x41dc40438002 0x11e00083ce808b 0x302024c001018d 0x4073404b8002) (w 0x14600082b0809b 0x692029c00101f1 0x415740558002 0x9e000802680af)) (q (w 0x3da02cc0010799 0x4039405b8002 0x17e000839a80bb 0x2d2030c0010251) (w 0x404a40658002 0x8e33d80228003 0xc4022804d0011 0x116030805700b2))) (q (q (w 0xb54025815502a5 0x15c02c80cd004e 0x1140028148804f 0x166002870a809b) (w 0x11402680270e29 0x11400280d300b2 0x163402487a0804f 0x100c0888a2d0a66)) (q (w 0x49c2d5840f0006 0x103c0fd4003890a 0xcc029801a808b 0x66200dc031005a) (w 0x141f787130a1a 0x492019c0270096 0x176c22880090b12 0xd40ad800b0036))))) (q (q (q (q (w 0x181c2d5802d0076 0xae449580228017 0x21943b080f5151e 0x1c540b885af130a) (w 0x1c3c29f81fd0016 0x143438685e5000a 0x2e013804b0e26 0x16bc4c282f10089)) (q (w 0x143400580030e2a 0x9c02587130e1a 0xcc002802f0e2e 0x7c02a80108007) (w 0x4c03c40058056 0x49c01d82a70012 0x18402b85ab0062 0x1c370400b807a))) (q (q (w 0x1c3c00586e100a2 0x277a003c70d0006 0x2e01f80570382 0x1c2c00380150e29) (w 0x4e00383eb0023 0x28e4469824d0191 0x148c2d7846f0a1e 0x7e00187108037)) (q (w 0x1e00980070036 0x1600281850015 0x3a003c0070e1d 0xc4002400b803a) (w 0x1c72002c0030082 0x3e00380170016 0xdcc023882d1401 0x10c00483d10242)))) (q (q (q (w 0x16ac02b806100ba 0x2600180290062 0x241728127006d 0x2638a85ab00ae) (w 0x6d2009c01707c9 0x58c032805f0432 0x6e001801d0056 0x66015801d0031)) (q (w 0x18a004c0090e19 0x34156888905e2 0xd4c0128849023e 0xc4003840f13a2) (w 0x1c5401480c50b56 0x1c342d580310a22 0x1304102849b0106 0x6dc19184e306e2))) (q (q (w 0xc003801f111e 0x2429f84bb0176 0x1c38682a3003e 0x14fc15180068013) (w 0x7c291850f07b6 0x1a004c70d0012 0x1c72006c0090026 0x240038017000a)) (q (w 0x3c00440058006 0xc400c400f8006 0x299416a80d300ae 0x1c1f780050a46) (w 0x1b82002c00d0012 0x13a009c70b00b6 0x6c02f81890316 0x34c0188007003a))))))) (q (q (q (w 0x1c00b83ef0026 0x10cc46982d50a2a 0x24002800f0636 0xc041524005801a) (w 0x1e2d280570062 0x1c02b8031007d 0x1438b4007805e 0x96c108896c8013)) (q (w 0x22006c52306ce 0x3e28a8007800e 0x50200bc03d0579 0x7416a86e10eee) (w 0xc388800f0026 0x1c3401c80150e2a 0x4e002800902ae 0x1c0018005002e))) (q (q (w 0xb5421980848007 0x34408823f0e26 0x7ac48b83a90512 0x5ec010824b1266) (w 0x1b5400e80010f66 0xaec12680130e2e 0x3c01c801f0a46 0x443878005000e)) (w 0x1401c800b0006 0xbc004400187ae 0x2 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h28 h32 h33 h44 h56 h58 h59 h60 h64 h78 h79 h91 h96 h100 h120 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u53 := (R (R Z4073 u32 32) u96 96)
  have u117 := (R (R Z4074 u32 32) u96 96)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2218,Z3263⟩,⟨(R (R Z271 u5 5) u14 14),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2413,Z3609⟩,⟨Z509,(R u91 Z1597 91),Z2647,Z4041⟩,⟨(R u79 Z810 79),Z1958,(R u121 Z2936 121),(R u79 Z810 79)⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1112 85),(R u37 Z2278 37),Z3359⟩,⟨(R Z349 u69 69),(R u91 Z1384 91),Z2444,Z3665⟩,⟨(R u91 Z554 91),Z1758,Z2753,Z4122⟩,⟨Z920,(R u101 Z2000 101),(R u121 Z3036 121),Z920⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1168 85),Z2346,Z3469⟩,⟨(R u65 Z434 65),(R u21 Z1462 21),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3769⟩,⟨Z614,(R u100 Z1846 100),(R u56 Z2812 56),Z4167⟩,⟨(R u91 Z967 91),(R u57 Z2074 57),(R u121 Z3143 121),(R u91 Z967 91)⟩⟩,⟨⟨(R Z164 u36 36),Z1235,(R u78 Z2373 78),Z3519⟩,⟨(R u78 Z486 78),(R u78 Z1532 78),Z2593,(R (R Z3925 u32 32) u96 96)⟩,⟨(R u78 Z721 78),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R (R u56 Z2883 56) u64 64) u184 184),(R u78 Z721 78)⟩,⟨(R (R Z1013 u28 28) u148 148),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3209,(R (R Z1013 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u21 Z1080 21),Z2222,(R (R (R Z3316 u96 96) u120 120) u124 124)⟩,⟨(R u78 Z287 78),Z1325,(R u79 Z2417 79),Z3613⟩,⟨(R (R Z533 u15 15) u27 27),Z1729,(R u60 (R u56 Z2652 56) 60),Z4049⟩,⟨(R u78 Z818 78),(R u37 Z1969 37),(R u121 Z2940 121),(R u78 Z818 78)⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1132 21),(R u37 Z2290 37),Z3412⟩,⟨Z400,(R u91 Z1391 91),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3689⟩,⟨(R u91 Z558 91),(R (R Z1786 u33 33) u36 36),(R u56 Z2767 56),Z4126⟩,⟨Z925,(R u56 Z2025 56),(R u121 (R u91 Z3040 91) 121),Z925⟩⟩,⟨⟨(R u65 Z117 65),Z1180,Z2356,Z3488⟩,⟨(R u65 Z450 65),(R u85 Z1481 85),Z2551,Z3823⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u100 Z1858 100),Z2823,(R (R (R Z640 u5 5) u14 14) u15 15)⟩,⟨(R u91 Z971 91),(R u121 Z2093 121),Z3168,(R u91 Z971 91)⟩⟩,⟨⟨Z175,(R (R Z1256 u17 17) u27 27),Z2383,Z3525⟩,⟨(R u78 Z492 78),Z1544,Z2610,Z3933⟩,⟨(R u79 Z772 79),(R u37 Z1908 37),(R u57 Z2924 57),(R u79 Z772 79)⟩,⟨Z1024,Z2167,(R (R (R Z3232 u59 59) u64 64) u191 191),Z1024⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1103 85),Z2256,Z3321⟩,⟨(R Z296 u69 69),Z1337,Z2425,Z3639⟩,⟨(R u79 Z543 79),(R (R Z1735 u33 33) u36 36),(R u56 Z2660 56),(R (R Z4071 u32 32) u96 96)⟩,⟨Z897,(R u37 Z1973 37),(R u121 Z2944 121),Z897⟩⟩,⟨⟨Z87,(R u21 Z1143 21),Z2325,Z3424⟩,⟨Z405,(R u91 Z1423 91),Z2482,Z3745⟩,⟨Z570,(R u100 Z1797 100),(R Z2778 u53 53),Z4134⟩,⟨Z929,(R u100 Z2044 100),(R u57 Z3111 57),Z929⟩⟩,⟨⟨(R u65 Z130 65),(R u56 Z1192 56),(R u78 Z2365 78),Z3495⟩,⟨Z463,(R u85 Z1493 85),(R (R Z2565 u58 58) u178 178),Z3872⟩,⟨(R u79 (R u78 Z648 78) 79),(R u100 Z1868 100),Z2851,(R u79 (R u78 Z648 78) 79)⟩,⟨Z981,(R u121 Z2106 121),(R (R (R Z3181 u58 58) u64 64) u190 190),Z981⟩⟩,⟨⟨(R u100 Z180 100),(R u121 (R u91 Z1274 91) 121),Z2390,Z3560⟩,⟨(R u78 Z498 78),Z1553,(R (R Z2618 u59 59) u179 179),Z4024⟩,⟨(R u79 Z776 79),(R u37 Z1913 37),(R u57 Z2928 57),(R u79 Z776 79)⟩,⟨Z1039,Z2181,(R (R Z3237 u59 59) u191 191),Z1039⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1108 85),(R u100 Z2264 100),Z3327⟩,⟨Z333,(R u91 Z1369 91),Z2429,Z3645⟩,⟨Z547,(R u100 Z1752 100),Z2677,Z4114⟩,⟨Z903,(R u101 Z1988 101),(R u121 Z2979 121),Z903⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1158 85),Z2335,Z3445⟩,⟨(R u1 Z414 1),(R u21 Z1449 21),Z2488,Z3752⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u100 Z1801 100),(R (R Z2802 u117 117) u120 120),Z4146⟩,⟨Z943,(R u100 Z2055 100),(R Z3129 u53 53),Z943⟩⟩,⟨⟨Z152,(R Z1203 u32 32),Z2369,Z3503⟩,⟨Z475,Z1518,Z2589,Z3908⟩,⟨(R u78 Z715 78),(R u37 Z1875 37),(R u56 Z2863 56),(R u78 Z715 78)⟩,⟨Z990,Z2135,Z3205,Z990⟩⟩,⟨⟨Z184,Z1293,(R Z2406 u15 15),Z3602⟩,⟨(R u78 Z502 78),(R u91 (R u79 Z1591 79) 91),Z2642,Z4032⟩,⟨(R u79 (R u78 Z804 78) 79),(R u101 Z1937 101),(R u121 Z2932 121),(R u79 (R u78 Z804 78) 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3259,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1076,Z2219,Z3293⟩,⟨(R (R Z272 u5 5) u14 14),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2414,Z3610⟩,⟨Z512,(R u91 (R u79 Z1598 79) 91),(R u56 Z2648 56),Z4042⟩,⟨(R u79 Z812 79),(R u37 Z1959 37),(R u121 Z2937 121),(R u79 Z812 79)⟩⟩,⟨⟨(R u65 Z64 65),Z1129,(R u37 Z2281 37),Z3372⟩,⟨(R Z375 u136 136),(R u91 Z1388 91),Z2450,Z3666⟩,⟨(R u91 (R u79 Z555 79) 91),Z1765,(R u56 Z2764 56),Z4123⟩,⟨Z922,Z2009,(R u121 Z3037 121),Z922⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1169 85),(R Z2351 u14 14),Z3470⟩,⟨(R u65 Z437 65),(R u21 Z1464 21),Z2541,Z3773⟩,⟨Z616,(R u100 Z1849 100),(R u56 Z2813 56),Z616⟩,⟨Z968,(R u57 Z2076 57),(R u121 Z3144 121),Z968⟩⟩,⟨⟨Z172,(R u57 Z1242 57),(R u78 Z2374 78),Z3521⟩,⟨Z488,Z1533,Z2594,Z3929⟩,⟨(R u78 Z723 78),Z1905,(R (R (R u56 Z2884 56) u64 64) u184 184),(R u78 Z723 78)⟩,⟨(R (R Z1014 u28 28) u148 148),Z2164,Z3210,(R (R Z1014 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1081 21),Z2250,Z3317⟩,⟨(R u78 Z288 78),Z1328,(R u79 Z2418 79),Z3632⟩,⟨(R (R Z538 u15 15) u27 27),Z1732,(R u56 Z2654 56),(R (R Z4068 u32 32) u96 96)⟩,⟨Z883,(R u37 Z1970 37),(R u121 Z2941 121),Z883⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1133 21),(R Z2299 u173 173),Z3415⟩,⟨Z401,(R u91 Z1392 91),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3690⟩,⟨Z565,(R (R Z1787 u33 33) u36 36),(R u56 Z2768 56),Z4131⟩,⟨Z926,(R u56 Z2031 56),(R u121 (R u91 Z3041 91) 121),Z926⟩⟩,⟨⟨(R u65 Z118 65),Z1182,(R u78 Z2359 78),Z3489⟩,⟨Z455,(R u85 Z1482 85),Z2560,Z3854⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u100 Z1865 100),Z2824,(R (R (R Z642 u5 5) u14 14) u15 15)⟩,⟨Z972,(R u121 Z2096 121),Z3178,Z972⟩⟩,⟨⟨(R u100 Z176 100),(R u121 (R u91 Z1265 91) 121),Z2385,Z3545⟩,⟨Z495,(R u78 Z1545 78),Z2613,Z3938⟩,⟨(R u79 Z773 79),(R u37 Z1910 37),(R u57 Z2925 57),(R u79 Z773 79)⟩,⟨Z1036,Z2168,(R (R (R Z3233 u59 59) u64 64) u191 191),Z1036⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u85 Z1104 85),(R u100 Z2258 100),Z3322⟩,⟨(R (R Z326 u5 5) u15 15),Z1338,(R u79 Z2426 79),Z3641⟩,⟨(R u91 (R u79 Z544 79) 91),(R u100 Z1749 100),(R u60 Z2662 60),(R (R Z4072 u32 32) u96 96)⟩,⟨Z898,(R u101 Z1985 101),(R u121 Z2945 121),Z898⟩⟩,⟨⟨Z88,(R u21 Z1144 21),Z2329,Z3425⟩,⟨Z406,(R u91 Z1428 91),Z2483,Z3746⟩,⟨Z576,(R u100 Z1798 100),Z2796,Z4139⟩,⟨(R Z930 u81 81),Z2046,(R u57 Z3112 57),(R Z930 u81 81)⟩⟩,⟨⟨Z139,Z1194,Z2366,Z3496⟩,⟨Z469,Z1496,(R (R Z2567 u58 58) u178 178),Z3901⟩,⟨(R u78 Z698 78),(R u100 Z1869 100),Z2852,(R u78 Z698 78)⟩,⟨(R u91 Z982 91),(R u121 Z2109 121),(R (R Z3183 u58 58) u190 190),(R u91 Z982 91)⟩⟩,⟨⟨Z181,(R u121 (R u91 Z1277 91) 121),Z2394,Z3561⟩,⟨Z499,(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R Z2619 u59 59) u179 179),Z4025⟩,⟨Z777,(R u101 Z1932 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z777⟩,⟨Z1040,Z2183,Z3246,Z1040⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1109 85),(R u100 Z2267 100),Z3328⟩,⟨(R u79 Z334 79),(R u91 Z1372 91),Z2435,Z3651⟩,⟨(R u91 Z548 91),(R u100 Z1753 100),(R u100 Z2683 100),Z4115⟩,⟨(R Z904 u17 17),(R u101 Z1995 101),(R u121 Z2980 121),(R Z904 u17 17)⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1159 85),Z2340,Z3446⟩,⟨(R u1 Z420 1),(R u21 Z1452 21),(R u57 Z2490 57),Z3756⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1809,(R (R Z2803 u117 117) u120 120),Z4147⟩,⟨Z946,Z2064,(R u121 Z3132 121),Z946⟩⟩,⟨⟨Z155,Z1214,(R u78 Z2370 78),Z3505⟩,⟨Z479,(R (R Z1521 u14 14) u32 32),Z2590,Z3916⟩,⟨(R u78 Z718 78),(R u37 Z1879 37),(R u56 Z2875 56),(R u78 Z718 78)⟩,⟨Z995,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3206,Z995⟩⟩,⟨⟨(R u100 Z185 100),Z1294,(R Z2408 u15 15),Z3603⟩,⟨(R u78 Z503 78),(R u91 Z1592 91),Z2644,Z4033⟩,⟨(R u79 (R u78 Z805 78) 79),(R u101 Z1938 101),(R u121 Z2933 121),(R u79 (R u78 Z805 78) 79)⟩,⟨(R u85 Z1060 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3260,(R u85 Z1060 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1077 21),Z2220,(R (R (R Z3312 u96 96) u120 120) u124 124)⟩,⟨(R u78 Z284 78),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u79 Z2415 79),Z3611⟩,⟨Z516,(R u79 Z1599 79),(R u60 Z2649 60),Z4043⟩,⟨(R u78 Z814 78),(R u37 Z1960 37),(R u121 Z2938 121),(R u78 Z814 78)⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1130 21),(R u37 Z2284 37),Z3376⟩,⟨(R Z376 u136 136),(R u91 Z1389 91),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3668⟩,⟨(R u79 Z556 79),Z1782,(R u56 Z2765 56),Z4124⟩,⟨Z923,Z2011,(R u121 (R u91 Z3038 91) 121),Z923⟩⟩,⟨⟨(R Z113 u131 131),(R u85 Z1170 85),(R Z2353 u14 14),Z3471⟩,⟨(R u65 Z441 65),(R Z1470 u157 157),Z2547,Z3774⟩,⟨Z617,(R u100 Z1853 100),(R u56 Z2814 56),Z617⟩,⟨Z969,(R u57 Z2080 57),Z3158,Z969⟩⟩,⟨⟨Z173,(R u57 Z1245 57),(R u78 Z2375 78),Z3522⟩,⟨Z489,(R u78 Z1536 78),Z2600,Z3931⟩,⟨(R u79 Z761 79),(R u37 Z1906 37),(R (R (R u56 Z2885 56) u64 64) u184 184),(R u79 Z761 79)⟩,⟨(R (R Z1015 u28 28) u148 148),Z2165,Z3211,(R (R Z1015 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1083 21),(R u100 Z2251 100),Z3318⟩,⟨Z289,Z1335,(R u79 Z2421 79),Z3635⟩,⟨(R u79 Z539 79),(R (R Z1733 u33 33) u36 36),(R u60 Z2656 60),(R (R Z4069 u32 32) u96 96)⟩,⟨Z894,(R u37 Z1971 37),(R u121 Z2942 121),Z894⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1140 21),(R u101 Z2317 101),Z3418⟩,⟨Z403,(R u91 Z1393 91),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3701⟩,⟨Z566,(R (R Z1788 u33 33) u36 36),Z2770,Z4132⟩,⟨Z927,(R Z2033 u36 36),Z3105,Z927⟩⟩,⟨⟨(R u65 Z126 65),Z1188,Z2361,Z3491⟩,⟨Z459,(R u85 Z1488 85),(R (R Z2562 u58 58) u178 178),Z3866⟩,⟨(R u79 (R u78 Z645 78) 79),(R u100 Z1866 100),Z2849,(R u79 (R u78 Z645 78) 79)⟩,⟨(R u91 Z979 91),(R u121 Z2100 121),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u91 Z979 91)⟩⟩,⟨⟨(R u100 Z177 100),(R u121 Z1268 121),Z2387,Z3546⟩,⟨(R u78 Z496 78),(R u78 Z1546 78),(R (R Z2615 u59 59) u179 179),Z3939⟩,⟨(R u79 Z774 79),(R u37 Z1911 37),(R u57 Z2926 57),(R u79 Z774 79)⟩,⟨Z1037,Z2169,(R (R (R Z3234 u59 59) u64 64) u191 191),Z1037⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u85 Z1106 85),(R u100 Z2260 100),Z3323⟩,⟨(R u79 Z331 79),Z1339,(R u79 Z2427 79),Z3642⟩,⟨(R u79 Z545 79),(R u100 Z1750 100),(R u60 (R u56 Z2665 56) 60),(R (R Z4077 u32 32) u96 96)⟩,⟨Z899,(R u101 Z1986 101),(R u121 Z2977 121),Z899⟩⟩,⟨⟨(R u1 Z89 1),(R Z1154 u151 151),Z2330,Z3427⟩,⟨(R u1 Z408 1),Z1434,Z2484,Z3747⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u100 Z1799 100),Z2797,Z4140⟩,⟨(R Z932 u81 81),(R u100 Z2048 100),(R u57 Z3117 57),(R Z932 u81 81)⟩⟩,⟨⟨Z141,(R u56 Z1195 56),Z2367,Z3500⟩,⟨Z473,Z1500,Z2586,(R (R Z3903 u32 32) u96 96)⟩,⟨(R u78 Z699 78),(R u100 Z1870 100),(R (R Z2855 u117 117) u120 120),(R u78 Z699 78)⟩,⟨(R Z985 u81 81),(R Z2112 u97 97),(R (R (R Z3184 u58 58) u64 64) u190 190),(R Z985 u81 81)⟩⟩,⟨⟨(R u100 Z182 100),(R u121 Z1280 121),Z2399,Z3598⟩,⟨Z500,(R (R (R Z1576 u15 15) u27 27) u32 32),Z2639,Z4026⟩,⟨Z795,(R u101 Z1933 101),(R u121 Z2930 121),Z795⟩,⟨(R u21 Z1044 21),Z2188,Z3252,(R u21 Z1044 21)⟩⟩⟩,⟨⟨⟨(R Z61 u130 130),(R u85 Z1110 85),(R Z2272 u124 124),Z3351⟩,⟨(R u79 Z335 79),(R u91 Z1375 91),Z2437,Z3661⟩,⟨(R u91 (R u79 Z550 79) 91),(R u100 Z1754 100),(R u100 Z2689 100),Z4116⟩,⟨(R Z906 u17 17),(R u101 Z1996 101),(R u121 Z2981 121),(R Z906 u17 17)⟩⟩,⟨⟨(R u1 Z99 1),(R u85 Z1166 85),Z2341,Z3447⟩,⟨(R u1 Z421 1),(R u21 Z1456 21),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3757⟩,⟨Z612,Z1810,Z2806,Z4152⟩,⟨(R (R Z957 u17 17) u27 27),(R u57 Z2067 57),(R u121 Z3137 121),(R (R Z957 u17 17) u27 27)⟩⟩,⟨⟨Z158,Z1220,(R u78 Z2371 78),Z3506⟩,⟨(R Z480 u14 14),(R (R Z1524 u14 14) u32 32),Z2591,Z3917⟩,⟨(R u78 Z719 78),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R (R u56 Z2880 56) u64 64) u184 184),(R u78 Z719 78)⟩,⟨Z1001,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3207,Z1001⟩⟩,⟨⟨(R u100 Z186 100),Z1296,Z2409,Z3604⟩,⟨(R u78 Z504 78),(R u79 Z1595 79),Z2645,(R (R Z4035 u32 32) u96 96)⟩,⟨(R u79 (R u78 Z807 78) 79),(R u101 Z1941 101),(R u121 Z2934 121),(R u79 (R u78 Z807 78) 79)⟩,⟨(R u85 Z1062 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3261,(R u85 Z1062 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u21 Z1078 21),Z2221,(R (R (R Z3315 u96 96) u120 120) u124 124)⟩,⟨Z286,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2416,Z3612⟩,⟨Z521,Z1712,Z2651,Z4048⟩,⟨(R u78 Z816 78),(R u37 Z1961 37),(R u121 Z2939 121),(R u78 Z816 78)⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1131 21),(R u37 Z2287 37),Z3384⟩,⟨(R Z379 u136 136),(R u91 Z1390 91),(R (R Z2457 u44 44) u176 176),Z3670⟩,⟨(R u91 (R u79 Z557 79) 91),Z1785,(R u56 Z2766 56),Z4125⟩,⟨Z924,(R u56 Z2019 56),(R u121 Z3039 121),Z924⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1171 85),(R Z2354 u14 14),Z3475⟩,⟨(R u65 Z447 65),(R u85 Z1475 85),Z2548,Z3816⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u100 Z1857 100),(R u56 Z2815 56),(R (R (R Z639 u5 5) u14 14) u15 15)⟩,⟨(R u91 Z970 91),(R Z2086 u33 33),Z3166,(R u91 Z970 91)⟩⟩,⟨⟨(R u100 Z174 100),(R u57 Z1254 57),Z2382,Z3524⟩,⟨(R u78 Z491 78),(R u78 Z1543 78),Z2606,Z3932⟩,⟨(R u79 Z771 79),(R u37 Z1907 37),(R u57 Z2923 57),(R u79 Z771 79)⟩,⟨Z1023,Z2166,Z3227,Z1023⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u21 Z1085 21),(R u100 Z2254 100),Z3319⟩,⟨(R u78 Z291 78),Z1336,(R u79 Z2424 79),Z3637⟩,⟨Z542,(R (R Z1734 u33 33) u36 36),(R u60 (R u56 Z2658 56) 60),(R (R Z4070 u32 32) u96 96)⟩,⟨Z896,(R u37 Z1972 37),(R u121 Z2943 121),Z896⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1142 21),(R u101 Z2320 101),Z3420⟩,⟨Z404,(R u91 Z1422 91),Z2478,Z3742⟩,⟨Z567,(R u100 Z1796 100),Z2771,Z4133⟩,⟨Z928,(R u100 Z2042 100),(R u57 Z3106 57),Z928⟩⟩,⟨⟨(R u65 Z128 65),(R u56 Z1189 56),(R u78 Z2362 78),Z3493⟩,⟨Z462,(R u85 Z1490 85),(R (R Z2563 u58 58) u178 178),Z3868⟩,⟨(R u79 (R u78 Z647 78) 79),(R u100 Z1867 100),Z2850,(R u79 (R u78 Z647 78) 79)⟩,⟨(R u91 Z980 91),(R u121 Z2102 121),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u91 Z980 91)⟩⟩,⟨⟨Z179,(R u121 Z1271 121),Z2388,Z3553⟩,⟨(R u78 Z497 78),(R Z1548 u96 96),(R (R Z2616 u59 59) u179 179),(R (R Z4019 u32 32) u96 96)⟩,⟨(R u79 Z775 79),(R u37 Z1912 37),(R u57 Z2927 57),(R u79 Z775 79)⟩,⟨Z1038,Z2170,(R (R (R Z3236 u59 59) u64 64) u191 191),Z1038⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1107 85),Z2262,Z3325⟩,⟨Z332,Z1340,(R u79 Z2428 79),Z3644⟩,⟨(R u91 Z546 91),(R u100 Z1751 100),(R u100 Z2676 100),(R (R Z4078 u32 32) u96 96)⟩,⟨Z901,(R u101 Z1987 101),(R u121 Z2978 121),Z901⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1157 85),Z2332,Z3430⟩,⟨(R u1 Z411 1),(R (R Z1446 u96 96) u124 124),Z2487,Z3749⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u100 Z1800 100),Z2799,Z4141⟩,⟨Z936,(R u100 Z2050 100),(R u57 Z3118 57),Z936⟩⟩,⟨⟨Z149,(R u56 Z1201 56),(R u78 Z2368 78),Z3501⟩,⟨Z474,Z1507,Z2588,Z3907⟩,⟨(R u78 Z700 78),(R u37 Z1873 37),(R (R Z2856 u117 117) u120 120),(R u78 Z700 78)⟩,⟨Z989,Z2117,Z3199,Z989⟩⟩,⟨⟨(R u100 Z183 100),Z1288,(R Z2404 u15 15),Z3601⟩,⟨Z501,(R (R (R Z1578 u15 15) u27 27) u32 32),Z2641,Z4027⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R u101 Z1934 101),(R u121 Z2931 121),(R (R (R Z801 u14 14) u15 15) u32 32)⟩,⟨(R u21 Z1050 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3258,(R u21 Z1050 21)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u85 Z1111 85),Z2276,Z3353⟩,⟨(R u79 Z343 79),(R u91 Z1381 91),Z2439,Z3663⟩,⟨(R u79 Z551 79),Z1757,(R (R Z2695 u120 120) u124 124),Z4117⟩,⟨(R Z908 u17 17),(R u101 Z1997 101),(R u121 Z2982 121),(R Z908 u17 17)⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1167 85),Z2343,Z3449⟩,⟨(R Z429 u137 137),(R u21 Z1458 21),(R u121 Z2516 121),Z3765⟩,⟨Z613,Z1811,(R u56 Z2811 56),Z4153⟩,⟨(R (R Z962 u17 17) u27 27),(R u57 Z2070 57),(R u121 Z3138 121),(R (R Z962 u17 17) u27 27)⟩⟩,⟨⟨(R Z163 u36 36),(R (R Z1230 u96 96) u120 120),Z2372,Z3517⟩,⟨(R Z484 u14 14),(R (R Z1526 u14 14) u32 32),Z2592,Z3923⟩,⟨(R u78 Z720 78),(R u101 Z1889 101),(R (R (R u56 Z2881 56) u64 64) u184 184),(R u78 Z720 78)⟩,⟨(R (R Z1011 u28 28) u148 148),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3208,(R (R Z1011 u28 28) u148 148)⟩⟩,⟨⟨(R u100 Z187 100),Z1305,(R u79 Z2412 79),Z3608⟩,⟨Z505,(R u91 (R u79 Z1596 79) 91),Z2646,Z4039⟩,⟨(R u79 Z808 79),Z1957,(R u121 Z2935 121),(R u79 Z808 79)⟩,⟨(R u85 Z1066 85),Z2217,Z3262,(R u85 Z1066 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
