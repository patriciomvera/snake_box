import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s2749052 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17047576702) (lf 57349) (lf 57349)) (lf 10994736881380318609442) (lf 14832771277) (lf 8389492796)) (node (lf 11342651529) (lf 12953460881) (lf 135254830145734) (lf 3326245)) (node (lf 119309428007061) (lf 139100906021045) (lf 53332622934096) (lf 3309933)) (node (lf 55528088969221) (lf 1459212463857246212) (lf 15906676941) (lf 139649252048936))) (node (node (lf 2483200005) (lf 12685025453) (lf 4058707078566841466894) (lf 8523726910)) (node (lf 927837190414786694) (lf 6936804533563976614036) (lf 53332555817045) (lf 3178813)) (node (lf 12684845197) (lf 1432179870104240174) (lf 59380608049188) (lf 13087408144)) (node (lf 1026919682631073957) (lf 15503777927) (lf 16040911023) (lf 125357211287616))) (node (node (lf 2617368583) (lf 11879702695) (lf 1712335) (lf 17249050817)) (node (lf 1543675923) (lf 12416622745) (lf 1135030266232520908) (lf 3162439)) (node (lf 999903581619568782) (lf 17114325179) (lf 131407143297191) (lf 117657945423896)) (node (lf 1384489) (lf 14564335753) (lf 1153052362329948336) (lf 15033172052))) (node (node (lf 22541666230281) (lf 35737416572945) (lf 696339) (lf 3227913)) (node (lf 12147925139) (lf 9224227824150620029082) (lf 15101321431) (lf 3342673)) (node (lf 15101075617) (lf 106115691323553) (lf 1908965) (lf 15435874339)) (node (lf 97318121808009) (lf 1679555) (lf 16443547829) (lf 15033262176)))) (node (node (node (lf 286739) (lf 1925295) (lf 13758931085) (lf 141304224768189)) (node (lf 11611021453) (lf 12148170899) (lf 15101272217) (lf 3309863)) (node (lf 972878685320454292) (lf 139101174472885) (lf 141302345490649) (lf 3244399)) (node (lf 88255274414894044026257412) (lf 15369543813) (lf 15906480301) (lf 117659824472116))) (node (node (lf 13221568645) (lf 15906218149) (lf 14966972615) (lf 9445881521099734106334)) (node (lf 2951623176328392572936) (lf 9002857884217955877012) (lf 68725987057749) (lf 3309885)) (node (lf 990879889287708812) (lf 1432213954964701230) (lf 9003074085041039229124) (lf 125353990062096)) (node (lf 56628003282983) (lf 8486466157489704943750) (lf 140203773452495) (lf 138551351017536))) (node (node (lf 11208302727) (lf 16040452263) (lf 15101206733) (lf 3162371)) (node (lf 97866870849683) (lf 106115288703129) (lf 53332690001999) (lf 3342663)) (node (lf 53328528744465) (lf 17114325167) (lf 9076870068535266164902) (lf 10201423896)) (node (lf 57727649128457) (lf 1044949476048404616) (lf 2056437) (lf 1925204))) (node (node (lf 9731907719) (lf 11879702697) (lf 6241820741) (lf 3326223)) (node (lf 12147925125) (lf 68723570860085) (lf 140202699612375) (lf 3342675)) (node (lf 12953329809) (lf 7121298999747529801888) (lf 893035) (lf 17046683683)) (node (lf 8560081976655523119240) (lf 1794243) (lf 16577781975) (lf 126459138850916)))) (node (node (node (lf 1597575) (lf 3288703013) (lf 1695823) (lf 9445872513900345131196)) (node (lf 13758734477) (lf 1482805) (lf 761947) (lf 3244331)) (node (lf 1269907) (lf 12685058221) (lf 9445746397716005191840) (lf 3252619)) (node (lf 99517145063557) (lf 56630687948871) (lf 9298226494919463764140) (lf 12080472116))) (node (node (lf 13221666949) (lf 8707709976289488437388) (lf 14966972559) (lf 9445881518900173848766)) (node (lf 97316511015049) (lf 104465954128038) (lf 12839492372788973043788) (lf 3326271)) (node (lf 990895282853150860) (lf 12953575599) (lf 9003074083391570215076) (lf 138548129792016)) (node (lf 11745435815) (lf 15638077639) (lf 16040960177) (lf 15033983072))) (node (node (lf 891803995215036551) (lf 8781505959783715618958) (lf 123709085556881) (lf 3252619)) (node (lf 46732801122323) (lf 1531963) (lf 69825364418639) (lf 3260747)) (node (lf 1319057) (lf 35738356162593) (lf 7047274537) (lf 11274616867)) (node (lf 468400752277372936) (lf 647245) (lf 2023651) (lf 125358687682646))) (node (node (lf 84122371432581) (lf 106114751766697) (lf 50583239688212) (lf 3162391)) (node (lf 1253401) (lf 68723570810925) (lf 14967038159) (lf 3342685)) (node (lf 123708011454609) (lf 9445602264933327044768) (lf 1925347) (lf 11274977320)) (node (lf 385069) (lf 5436448837) (lf 16980599003) (lf 139653278580836)))) (node (node (node (lf 1409359877) (lf 7315234853) (lf 6375989319) (lf 9445872510601273245884)) (node (lf 11745239183) (lf 3557064724) (lf 14832853147) (lf 3178801)) (node (lf 14698373275) (lf 9298023808194401697964) (lf 15504023779) (lf 9663963152)) (node (lf 125906229502117) (lf 14430101703) (lf 13503516619794991923246) (lf 13087801408))) (node (node (lf 1543577607) (lf 7449485359) (lf 53331750412305) (lf 141304359002305)) (node (lf 7674638256168252850316) (lf 135252682408102) (lf 139103322218701) (lf 3227973)) (node (lf 14966841487) (lf 140200686117039) (lf 60480119693350) (lf 98966247473176)) (node (lf 11745419399) (lf 14564335813) (lf 17248690353) (lf 1925315))) (node (node (lf 22541666164743) (lf 35737416622097) (lf 1712273) (lf 3326211)) (node (lf 46732801122309) (lf 12819325083) (lf 140202833862875) (lf 3211601)) (node (lf 12953329817) (lf 35738289045536) (lf 128108608659625) (lf 688163)) (node (lf 101716705222823) (lf 876623) (lf 1859763) (lf 138552827412566))) (node (node (lf 11342520453) (lf 11879686289) (lf 1108007568621101254) (lf 3178789)) (node (lf 17593863946260) (lf 106115557187765) (lf 1843297) (lf 3318163)) (node (lf 29140078370853) (lf 1859779) (lf 68726792429613) (lf 126455112319016)) (node (lf 385059) (lf 7315497029) (lf 16846119099) (lf 139653412798566))))) (node (node (node (node (node (lf 155653) (lf 139654889193596) (lf 155653) (lf 155653)) (lf 1433773) (lf 15906513101) (lf 8389361724)) (node (lf 1207006484530044932) (lf 7084346957107568115856) (lf 15101272279) (lf 3211559)) (node (lf 119309428007049) (lf 16980091067) (lf 53332622934048) (lf 3342701)) (node (lf 55528894341157) (lf 1459221259950268420) (lf 15906676909) (lf 105565196386356))) (node (node (lf 4630683653) (lf 15906250925) (lf 14027448519) (lf 8523595838)) (node (lf 1187857) (lf 9002857885867424759972) (lf 68725987057755) (lf 3195197)) (node (lf 14832328845) (lf 11732696719620923932718) (lf 57181383196708) (lf 9664364560)) (node (lf 1026915284316102788) (lf 127008023109831) (lf 17114718415) (lf 126456722931776))) (node (node (lf 2617434119) (lf 12819243183) (lf 14027448465) (lf 141304224555201)) (node (lf 172051) (lf 12953526441) (lf 1826911) (lf 3211591)) (node (lf 122058542678158) (lf 1564847) (lf 9076870068535266394310) (lf 123155503644696)) (node (lf 26940786663461) (lf 15638143113) (lf 1153052362061512880) (lf 15301640276))) (node (node (lf 9739988966106397196292) (lf 11215841098488869093392) (lf 745559) (lf 3293449)) (node (lf 10268876933) (lf 1548349) (lf 140202833862863) (lf 3162451)) (node (lf 10805780625) (lf 106115557171377) (lf 15638241449) (lf 876579)) (node (lf 101716168319113) (lf 1925325) (lf 17114783975) (lf 15772418144)))) (node (node (node (lf 1161947396767268868) (lf 1925307) (lf 15906611405) (lf 141304224719069)) (node (lf 13758505101) (lf 1532083) (lf 123159866687640) (lf 3326247)) (node (lf 972878684850651272) (lf 12953559213) (lf 141302345474265) (lf 3285391)) (node (lf 99517413531813) (lf 125907840311429) (lf 139104127590605) (lf 123157382692916))) (node (node (lf 11074117765) (lf 12684992653) (lf 16040714439) (lf 9445881521099734106302)) (node (lf 2951695242168969052172) (lf 9002857885867424645268) (lf 68725987057741) (lf 3326269)) (node (lf 990895282853200020) (lf 12953575611) (lf 9003074085041039229092) (lf 126453501706256)) (node (lf 56627600613383) (lf 14564253893) (lf 140203773452463) (lf 139650862661696))) (node (node (lf 13355786375) (lf 12819226767) (lf 1712333) (lf 3187075)) (node (lf 1220629) (lf 101716973658265) (lf 69825498701911) (lf 3162443)) (node (lf 53330676293657) (lf 1581121) (lf 1908841) (lf 15771828248)) (node (lf 216195324652584968) (lf 1044953874094915720) (lf 2007267) (lf 16912449620))) (node (node (lf 92919001325703) (lf 106114751783057) (lf 6241820693) (lf 3178773)) (node (lf 47830433718291) (lf 35738221977645) (lf 14967070935) (lf 3178845)) (node (lf 15100813457) (lf 9445602264933595545776) (lf 909419) (lf 98967321215016)) (node (lf 8560118005452542083208) (lf 1925339) (lf 2023655) (lf 15301697636)))) (node (node (node (lf 1597587) (lf 4094042157) (lf 5436465223) (lf 9445872513900345000124)) (node (lf 918828891648401540) (lf 33538661720085) (lf 778331) (lf 3260715)) (node (lf 1532059) (lf 139100905971885) (lf 9445746397716005126304) (lf 3187075)) (node (lf 125906229469349) (lf 56630687883271) (lf 1957999) (lf 15772057652))) (node (node (lf 13221798021) (lf 1433647) (lf 16040714383) (lf 9408965512754617893054)) (node (lf 6493974569610265067656) (lf 1107989974287270054) (lf 139103322218715) (lf 3350935)) (node (lf 14966595739) (lf 1581247) (lf 9003074085041038983332) (lf 139647641436176)) (node (lf 127005338443943) (lf 15638143175) (lf 17248936113) (lf 15302418532))) (node (node (lf 1122313) (lf 1450033) (lf 14027432081) (lf 3260675)) (node (lf 29138736029701) (lf 4228358203) (lf 12913153249393756520526) (lf 3293515)) (node (lf 1581217) (lf 35738221944865) (lf 7047258153) (lf 12080021539)) (node (lf 468400752277356552) (lf 745549) (lf 2023603) (lf 126458199326806))) (node (node (lf 9731907717) (lf 11879686313) (lf 1761367) (lf 3227927)) (node (lf 18143619768341) (lf 11658630518499585720364) (lf 17114587351) (lf 3162463)) (node (lf 303139) (lf 9445602263833815416992) (lf 2056427) (lf 117659019165736)) (node (lf 368675) (lf 6241787981) (lf 16980598971) (lf 15435915366)))) (node (node (node (lf 2483101701) (lf 4094009357) (lf 7449731143) (lf 2089087)) (node (lf 13892722831) (lf 32988905898004) (lf 14967070875) (lf 3211569)) (node (lf 12550627475) (lf 1564735) (lf 1876069) (lf 92368640737296)) (node (lf 125905692565637) (lf 15503843527) (lf 13503584176538449985582) (lf 12885590080))) (node (node (lf 2617319431) (lf 4228243495) (lf 53331750395921) (lf 17249067233)) (node (lf 7674638256168252850312) (lf 135252682358950) (lf 15101305037) (lf 3260741)) (node (lf 104464343318670) (lf 17114341567) (lf 57181517430822) (lf 105563317338136)) (node (lf 15503581351) (lf 14027366537) (lf 1153052362330144976) (lf 16913031292))) (node (node (lf 13745036271621) (lf 35737416605737) (lf 15101206673) (lf 3350935)) (node (lf 10182981059645083369476) (lf 16845889723) (lf 15101321435) (lf 3244369)) (node (lf 15100813465) (lf 35738154827808) (lf 1908967) (lf 14362001443)) (node (lf 97318121824393) (lf 876635) (lf 1126035163149254834) (lf 139652339056726))) (node (node (lf 92919001391241) (lf 106114751733905) (lf 122060287959238) (lf 3195173)) (node (lf 13745371906056) (lf 12953559227) (lf 53332690051153) (lf 3178861)) (node (lf 55528357437477) (lf 1613893) (lf 13429720636300764741676) (lf 11275165736)) (node (lf 483375) (lf 7315628109) (lf 2072701) (lf 16912449643))))) (node (node (node (node (lf 286725) (lf 1532077) (lf 14832738501) (lf 68726725247036)) (node (lf 9731940485) (lf 1482931) (lf 123709622509721) (lf 3227943)) (node (lf 828750302635262088) (lf 106115557138605) (lf 53332622835744) (lf 3162479)) (node (lf 55528894275589) (lf 15369609413) (lf 16980484301) (lf 13087703092))) (node (node (lf 4630814725) (lf 12684992677) (lf 14966989007) (lf 69826371108926)) (node (lf 44533509398537) (lf 9002857885867424759956) (lf 68725718605909) (lf 3244349)) (node (lf 14832607373) (lf 1432213955031851066) (lf 59380406452260) (lf 117657408552976)) (node (lf 1026919682631049348) (lf 118211393151111) (lf 17114718383) (lf 12885778496))) (node (node (lf 4764917767) (lf 12819226791) (lf 15101206735) (lf 17248821441)) (node (lf 188435) (lf 12953526425) (lf 53332690034775) (lf 3227975)) (node (lf 1318945) (lf 17114325167) (lf 9076870068535266394278) (lf 125354526933016)) (node (lf 26940786663433) (lf 1044953874766020804) (lf 1153051262549885104) (lf 15435874388))) (node (node (lf 9740061023700435124228) (lf 11215908654132681342992) (lf 712723) (lf 3178765)) (node (lf 12147957909) (lf 35738222026805) (lf 15101321423) (lf 3195219)) (node (lf 12953329817) (lf 141300197728433) (lf 1908905) (lf 1925155)) (node (lf 128105521225897) (lf 1695939) (lf 17114783959) (lf 138553498501216)))) (node (node (node (lf 1106053) (lf 128655344124076) (lf 15906480269) (lf 141304224653533)) (node (lf 11610988677) (lf 1466515) (lf 1794139) (lf 3162411)) (node (lf 972878685320454280) (lf 139101174472877) (lf 9445746397716005191888) (lf 3309935)) (node (lf 95119098552453) (lf 1026932878448541828) (lf 139104127590573) (lf 125356405981236))) (node (node (lf 13221601413) (lf 15906349229) (lf 13893165199) (lf 9445881521099733975230)) (node (lf 2951695242168969052168) (lf 16577454265) (lf 68725718556749) (lf 3211583)) (node (lf 990895282853200012) (lf 12953575611) (lf 8707908163813707907236) (lf 9664552976)) (node (lf 10846892702916925472774) (lf 15637995717) (lf 9372022478413690945710) (lf 1597524))) (node (node (lf 11208351879) (lf 16040583343) (lf 14027432081) (lf 3195139)) (node (lf 29138736029715) (lf 106115288604825) (lf 69825498701903) (lf 3195211)) (node (lf 53330676293649) (lf 35738356260913) (lf 7047274597) (lf 138548666662936)) (node (lf 468400752277372964) (lf 1044953874766020744) (lf 2007219) (lf 17046683732))) (node (node (lf 10268778631) (lf 12953460911) (lf 5704818709) (lf 3195157)) (node (lf 47830433718279) (lf 68723839311925) (lf 17114587355) (lf 3277149)) (node (lf 15101075617) (lf 9445602264933595545760) (lf 1941739) (lf 105564391079976)) (node (lf 8560118009301034123400) (lf 1053962173398220994) (lf 2023639) (lf 15772450916)))) (node (node (node (lf 106662426886276) (lf 7315267629) (lf 6376005711) (lf 9445872513899808129212)) (node (lf 1216014783430647814) (lf 4026966052) (lf 14967087323) (lf 3309867)) (node (lf 1794203) (lf 16980091061) (lf 9445746397715736690848) (lf 3219847)) (node (lf 125905424130181) (lf 1468220762757849094) (lf 69826438291535) (lf 138550545711156))) (node (node (lf 7231862348606289805445) (lf 3288719399) (lf 8781650092566125265038) (lf 17249067261)) (node (lf 7674566190327676371080) (lf 135252682408114) (lf 15101305051) (lf 3178821)) (node (lf 14966595727) (lf 17114341567) (lf 1892455) (lf 10200834072)) (node (lf 11342766215) (lf 14564253833) (lf 17248886961) (lf 15436636262))) (node (node (lf 13745036271623) (lf 35737416622121) (lf 1843409) (lf 3293443)) (node (lf 46730922074117) (lf 12819341499) (lf 12913288357382577635406) (lf 3342667)) (node (lf 1843361) (lf 35738289143856) (lf 15638257893) (lf 12885426211)) (node (lf 97318121824421) (lf 876621) (lf 2056419) (lf 14362173526))) (node (node (lf 92919001325701) (lf 106114751766673) (lf 51682885550102) (lf 3277079)) (node (lf 13745439023113) (lf 11658900736126696767532) (lf 17114587343) (lf 3211615)) (node (lf 319523) (lf 1614019) (lf 1941613) (lf 123156577386536)) (node (lf 483373) (lf 7315529805) (lf 17114816731) (lf 15772467302)))) (node (node (node (lf 4630585349) (lf 7315365933) (lf 7449862223) (lf 69826438225983)) (node (lf 11745222791) (lf 101716973625493) (lf 1126021967399051418) (lf 3260721)) (node (lf 10403094669) (lf 69823350956091) (lf 59930162274341) (lf 98965710602256)) (node (lf 125906229436549) (lf 15503909063) (lf 17114718439) (lf 117660629778496))) (node (node (lf 4764803079) (lf 7449468967) (lf 1513254010252525584) (lf 17249067201)) (node (lf 7674638256168252833928) (lf 12953526453) (lf 16980386013) (lf 3293509)) (node (lf 122056529363086) (lf 1564859) (lf 495453140528185382) (lf 13087473688)) (node (lf 15503515783) (lf 14564237449) (lf 1153052362330144944) (lf 17047249022))) (node (node (lf 22541129293829) (lf 26941055115281) (lf 712789) (lf 3178761)) (node (lf 10268876947) (lf 12550824091) (lf 123710025162959) (lf 3260753)) (node (lf 12953329809) (lf 106115691389105) (lf 15638257833) (lf 15033172003)) (node (lf 128104984289447) (lf 1486246157188972620) (lf 16980549861) (lf 125359358771296))) (node (node (lf 10268844169) (lf 12953460905) (lf 135254830153943) (lf 3227941)) (node (lf 17593863946248) (lf 139101174472891) (lf 53332690051105) (lf 3195245)) (node (lf 29139809902597) (lf 55531042086981) (lf 13429788191944845393964) (lf 15771959336)) (node (lf 876591) (lf 6241755149) (lf 68726792364093) (lf 16913358972))))) (node (node (node (node (lf 286727) (lf 1925293) (lf 15906480325) (lf 141304224768237)) (node (lf 95117487743109) (lf 12550840499) (lf 14564384921) (lf 3260711)) (node (lf 972865490711117960) (lf 12953559221) (lf 53332488618016) (lf 3211631)) (node (lf 88255274378863047984037892) (lf 13758931077) (lf 16980484269) (lf 12080283700))) (node (node (lf 11074084997) (lf 11611185293) (lf 16040730831) (lf 141304358756543)) (node (lf 1771031555610981269512) (lf 9002839869819446395028) (lf 53332555767885) (lf 3277117)) (node (lf 846764701211852940) (lf 1432213955031851054) (lf 486445941139210276) (lf 123154966773776)) (node (lf 1368103) (lf 127008023044231) (lf 16040714415) (lf 15772155968))) (node (node (lf 4765048839) (lf 11745419407) (lf 14027448465) (lf 1157564759124213952)) (node (lf 10403094675) (lf 12416524441) (lf 69825498701915) (lf 3293511)) (node (lf 35736342700049) (lf 2089151) (lf 9076843046387410583718) (lf 126454038577176)) (node (lf 26940786647049) (lf 972891882010476680) (lf 2023669) (lf 876628))) (node (node (lf 84122371432583) (lf 106114751783081) (lf 1522266157846528018) (lf 3260685)) (node (lf 99516071190661) (lf 68723839311931) (lf 17114603743) (lf 3277139)) (node (lf 15100813465) (lf 141300197695665) (lf 1925227) (lf 16912449571)) (node (lf 8560118009301034123428) (lf 1925327) (lf 2089207) (lf 139653010145376)))) (node (node (node (lf 1597573) (lf 1417261) (lf 8707854109071898083468) (lf 9445872513900345131228)) (node (lf 13758472325) (lf 12550824083) (lf 6376104027) (lf 3195179)) (node (lf 7969822190145161560200) (lf 16980123837) (lf 8302034753247350751392) (lf 3342703)) (node (lf 125905692598437) (lf 1630279) (lf 130307497500845) (lf 126455917625396))) (node (node (lf 11074183301) (lf 15906218125) (lf 16040845519) (lf 9445881521099197104318)) (node (lf 2951695242168969035784) (lf 16577454247) (lf 12839366271999406669900) (lf 3277119)) (node (lf 990895282450497676) (lf 140200686117051) (lf 9003056068993060733092) (lf 15771762704)) (node (lf 10847144907794593103878) (lf 14564335815) (lf 17248936173) (lf 14362894422))) (node (node (lf 13356032135) (lf 16040452239) (lf 15101206733) (lf 3227907)) (node (lf 46730922074131) (lf 864792845361676440) (lf 69825364451415) (lf 3244363)) (node (lf 1319065) (lf 35738356260897) (lf 57731273498665) (lf 139648178307096)) (node (lf 468396903785332744) (lf 1044953874766004360) (lf 2056439) (lf 123159664394326))) (node (node (lf 11342520455) (lf 11879702673) (lf 51132995510293) (lf 3277077)) (node (lf 1252047976952643590) (lf 68723839311917) (lf 140202699579599) (lf 3293533)) (node (lf 123708011454617) (lf 9445602264933595480224) (lf 1958123) (lf 13087604776)) (node (lf 8560118009301034107016) (lf 1679437) (lf 17114833147) (lf 138553766936676)))) (node (node (node (lf 1089541) (lf 4094009381) (lf 7449747535) (lf 9335178535360133824700)) (node (lf 9731956871) (lf 4026966036) (lf 16846135515) (lf 3326251)) (node (lf 14698111123) (lf 16980091053) (lf 9445746396616225063072) (lf 83572547584016)) (node (lf 99517413499013) (lf 1468229558850871302) (lf 69826438291503) (lf 139650057355316))) (node (node (lf 1105927) (lf 4228259887) (lf 1712209) (lf 141304359002337)) (node (lf 7674638247921714299016) (lf 135252279705766) (lf 16980353243) (lf 3195205)) (node (lf 14966546575) (lf 12953575599) (lf 60480119693382) (lf 92369177608216)) (node (lf 15503532199) (lf 15637995657) (lf 15638077617) (lf 1597547))) (node (node (lf 22541129293831) (lf 26941189333009) (lf 15101206673) (lf 3318163)) (node (lf 46732801155093) (lf 12685107355) (lf 123710025195735) (lf 3178833)) (node (lf 10805780625) (lf 35738289143840) (lf 15638257893) (lf 1597475)) (node (lf 101716168335525) (lf 745551) (lf 2056371) (lf 15772336214))) (node (node (lf 10268778629) (lf 12953460909) (lf 122610110881991) (lf 3293463)) (node (lf 18143619751945) (lf 11658900734477227950124) (lf 9371954918371161194702) (lf 3293535)) (node (lf 1351717) (lf 1630403) (lf 68726792429645) (lf 125355600674856)) (node (lf 876589) (lf 6241755205) (lf 17114816699) (lf 138553901154406)))) (node (node (node (lf 1409392645) (lf 11879686309) (lf 7449731087) (lf 8523726942)) (node (lf 13892968591) (lf 103915996881045) (lf 1810525) (lf 3326257)) (node (lf 14832328853) (lf 69823350956079) (lf 59380608049220) (lf 105562780467216)) (node (lf 810742502202318980) (lf 14430036103) (lf 16040911055) (lf 123158187999296))) (node (node (lf 1543626759) (lf 7449600047) (lf 15101206735) (lf 17249050849)) (node (lf 1204243) (lf 12416622761) (lf 16980353229) (lf 3342661)) (node (lf 122058542678170) (lf 17114325179) (lf 60480052314150) (lf 10201235480)) (node (lf 1035923583082487942) (lf 15638143185) (lf 1071986469257216176) (lf 14362001492))) (node (node (lf 22541666164741) (lf 35737416605713) (lf 745557) (lf 3211529)) (node (lf 99516071190675) (lf 16845856923) (lf 140202833862871) (lf 3293521)) (node (lf 15100813457) (lf 141300197744825) (lf 15638257833) (lf 15301640227)) (node (lf 101716705222821) (lf 1695949) (lf 16980549813) (lf 126458870415456))) (node (node (lf 11342585993) (lf 11879653521) (lf 135254427492550) (lf 3309861)) (node (lf 17593863929864) (lf 12685107381) (lf 53332689952801) (lf 3244397)) (node (lf 55528894308389) (lf 55531042021381) (lf 16980484325) (lf 138549740404776)) (node (lf 876603) (lf 14027432133) (lf 8389492828) (lf 17046683755))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xac615885d30571 0xaaa15cc0d701f1 0xc44150c2a10b9a 0xad2402c0e9032e) (w 0x89c0934807850a 0xce41064809844a 0x1024049432f865e 0x18642e486148127)) (q (w 0x185606b82968813 0x186618382c90549 0x14b629685cb0a65 0x1512299c24f0141) (w 0xfb2405c5d30bb2 0x11f2406c4e509b6 0x384093480f8bca 0xe6423d48118222))) (q (q (w 0x1a1a40ac4dd1027 0x15fc3e146878e16 0x173c30748178f96 0xcb419b820c9033) (w 0x17bc31c8612865b 0x207638a86cc9037 0x207e18485df1035 0x1f02410c3490419)) (q (w 0x121c3e748238912 0xe7c02848258912 0x209e1a382b080a3 0x20a62f383470569) (w 0x11fa415c57f0a51 0x138423e482d873a 0x20c62658504905f 0x832419c5ef0c21)))) (q (q (q (w 0x20d60c581930fda 0x4ea41bc39f08f5 0x174c1524839829e 0x20f607281049077) (w 0x39441fc14f0209 0x210e138820c9083 0x412422c27d06e5 0x53c09e484782ca)) (q (w 0x212e22a85169093 0x1022426c31b06b1 0x195c33b484f8afe 0x19de2ef87868caf) (w 0xf7434a86f90da5 0x6d415b48518402 0x107e20f861e90a7 0xad242ac39f0029))) (q (q (w 0xc2430948578636 0xb8c30948598bbe 0x196c34b485b893e 0x179c15a46978402) (w 0x217e14682b490bb 0x218618a85df0c25 0x203a431c5f30419 0x1c44339486589e6)) (q (w 0x219e07287868ce7 0x21a61e583ff0799 0x1022435c21f0419 0x21be25f886d8b0a) (w 0x322438c39f08fd 0x52439c28d0222 0x17ac2a44875851a 0x21e618a82a490ef))))) (q (q (q (q (w 0x83243dc1b10561 0x12a43a6433f867e 0x21fe19982b490fb 0x11ea42ac37710a9) (w 0x17c424e488189c2 0x1a5634a82009107 0xada442c42b0b59 0x6dc2f583a110ea)) (q (w 0x125420283ec90eb 0x10a628a85170852 0x1272443c5cd0c1d 0x9cc2e24117822e) (w 0x39408748898b0e 0x17b415b488b82ca 0xa142ef8878911b 0x594187837290f3))) (q (q (w 0x125e24b85da911f 0xf3a448c07d020d 0x43a449c43700a6 0x984391410f81c6) (w 0x13de24d84f6912b 0x1c1a44bc5f90bb5 0x166444cc3dd103a 0x73244ec31f1137)) (q (w 0x17bc314489f82ee 0x228e388864e9143 0x832452c00b0d22 0x1b3a453c3010626) (w 0x228e1ee800b1146 0x1b3a454c5750c01 0x53428348ab8e22 0x45425b849c915b)))) (q (q (q (w 0x22c62c58528915f 0xc0e18183170419 0x32232cc65b0cb1 0x1c4c365465b8512) (w 0x199604183dd0cca 0xa9419e82250419 0x22ce1428807054e 0x21e245ac28b0bb5)) (q (w 0x5fc0e648b781c2 0x22ee145820c9173 0x176a45ec0e910f1 0xcac1b648bf8be2) (w 0x108c2c483ec9183 0x230e1bb85c30b7a 0x23162e182230b75 0x832463c5bb0b22))) (q (q (w 0xbb41ad48c98bee 0xdc4185832c9197 0x233e0a988cd86e6 0x17fa468c4370a0d) (w 0x193c00548d38aea 0x9041b7464f8ca2 0x100c2c84651848a 0x4fa46ac5bd0b86)) (q (w 0xb8c30148d78226 0x236e03080fc91b3 0x16fa46ec2ed0c05 0xfe42ff48df8aea) (w 0x6ec45d82b491c3 0x2396065847091c7 0x802473c2850545 0x23743b548a5914a)))))) (q (q (q (q (q (w 0x1a4410048e98eda 0x1b3e36783dc8d23 0x83217cc2f90419 0x127217fc31105fe) (w 0x17d427688eb822a 0x23be0a880bc91db 0xa62478c2250549 0x22411848f381ae)) (q (w 0x23de042813091eb 0x2a47cc58d0a55 0xda2324c64b0c92 0xcd4315464b8666) (w 0x23262b988c891f7 0x140a47ec17311e5 0x4541f648ff8986 0x240e14582e09203))) (q (q (w 0x19e2482c5ef0c55 0xd1c31949078e26 0x242e06980fe9213 0x237a486c0890171) (w 0x9e405c48df84a6 0x24461a08632921f 0x4ea489c1450a09 0x53c08449158222)) (q (w 0x2466063813c922f 0xb7616f82dd0bb5 0xb7e1ee881d0de9 0xb5c18c481d89aa) (w 0x24462fb891085af 0xd6a48dc2470141 0xc1417c491d84c2 0x4fc216890085f3)))) (q (q (q (w 0x20361bb880d0286 0xf3a480c4e10a1d 0x100c2de491f80ee 0x87c15144038b86) (w 0x248611186110bae 0xf1a491c0990175 0x4c2492c48308aa 0x16ac10649278112)) (q (w 0x624483868c9253 0x135c23c49078402 0x24b62f6847e9257 0x24be18487fd05f1) (w 0xbee17d830b0419 0x1ada498c4e70c59 0x24ce36c86b78e2a 0x81414381a30545))) (q (q (w 0x24de02782b6926b 0x24e62ca859710a1 0x6fa49dc5190a89 0xadc15a8937048a) (w 0xbec460493d88fe 0x233413b826d041a 0x12e422485169183 0xdcc13b832c919b)) (q (w 0x138428a493f86da 0x111426e85149283 0x43e03b810e9287 0x9424a2c1a7056d) (w 0x6ec15942518132 0x252624f8602928f 0x8324a5c4bd0c25 0x44c170494d8656))))) (q (q (q (q (w 0x25462bf8610929f 0x21aa4a9c6110ff9 0xaac143886b8486 0x50a155c373054a) (w 0x1964005409d813a 0x255626f847a8cb3 0x14642aa85e90a8d 0x256613682f892af)) (q (w 0xada4adc049056d 0xcc417c495d837a 0x50a4afc37306e2 0x25c05d49618132) (w 0xcfe1a2833e92c7 0x25962f0819d054d 0xada4b3c5930c55 0x25a61428807048a))) (q (q (w 0xa9a4b5c5eb100d 0x137c40748f191e2 0x25be18d82b092db 0x91c0a14971834e) (w 0xac24b9c3430562 0xcfc40349758482 0x25e6015813092ef 0x25da459c9691165)) (q (w 0x179c40349778bce 0x26c21a497b866a 0x25fe464862a92fb 0x2606024804d0165) (w 0x260e18682fd0419 0x150a4c2c5d70c55 0x25d41b849878a32 0xccc15849758662)))) (q (q (q (w 0x18b42d288c89313 0x22ac35c498b8c62 0x20a2455c38307ba 0x20844c5498d850a) (w 0x20862f1859d1222 0x25664af8959127d 0x183c4afc5d50a61 0x8341a0862c931f)) (q (w 0x15b430849919192 0xdb415282ab0bae 0x173c31842ab8612 0x89c0d1462f8c5e) (w 0x10cc29946318056 0xb601680928a67 0x16b2049c04d1235 0xddc1d445ad8ade))) (q (q (w 0xe361ba838c8753 0x164240ac4831029 0x15bc44245918ada 0x246e15e897a910b) (w 0x18624bdc2c11319 0x15a42be461981ca 0x15ee2b4857a8afb 0x6ba0d6c1750359)) (q (w 0x15ac2cd41af82ea 0x16662b585988b37 0x6220c3c173030d 0xb24445418982e6) (w 0x23e62ee88f89117 0x24824c7c5dd131d 0xdd421449218626 0x238e2f588e28853))))))) (q (q (q (q (q (q (w 0x2032461c2071185 0xddc43a480d82aa 0x107e268841e90eb 0x2a49cc56b1271) (w 0x193400546558caa 0x2e329800a8c9b 0x802329c68d0401 0x1a4c100468d8d1e)) (q (w 0x1a3e36583dc8403 0xf72349c6cd07b9 0x1b4c1ee46cb8da2 0xf7636a83dc8d9b) (w 0x119a368c6e708cd 0x1b9423346d38dd2 0x119e37184668dab 0x1b02338c7130ce1))) (q (q (w 0x1c4c37946c18e26 0x1b9638987048dc7 0x1a3a329c7130ca5 0x1c4c233468f8e26) (w 0x19b638a866c88cf 0x1a8a33dc7150cf5 0x1c5437e46a38e2a 0x193638a864c8dcf)) (q (w 0x1a4a346c7150d19 0x1c5436a46938e2a 0x198638886608dab 0x1a1233ec7110cf9) (w 0x1c4435c46858e22 0x1b1638886c48d73 0x199a35dc70b0d75 0x1c2c34e46678e16)))) (q (q (q (w 0x1b7638586dc8d3b 0x802005c70b0015 0x1c2c36542018e16 0x198e37c86628d97) (w 0x1b1a35ec6f90d79 0x1be436f46c78df2 0x1ba637c86ee8dbf 0x1952377c6f90ded)) (q (w 0x1be436646558df2 0x1ac635986b08d9b 0x1a02334c6b30cd1 0x1acc34546818d66) (w 0x1aae35986aa8d17 0x5234fc6b30d3d 0xf9400a46b38f72 0xdd61ba801487cb))) (q (q (w 0x52379c7570029 0xddc00a46f78f6e 0xde61bc801486ef 0x521f0c3e10029) (w 0x1dbc00a43e987d2 0x1bf63d980148df3 0x52382c7ad0029 0x1eec00a470b8f32)) (q (w 0x1c4e3de80148e23 0x5238ac7af0029 0x1cf400a47578f6a 0x1dbe3d880148e7b) (w 0x523c2c7850029 0x4c1f640158e42 0x3e00783ec8027 0x2482008c01107d9))))) (q (q (q (q (w 0x238c15843ed8bbe 0x1e662f6893c8e43 0xa523d6c17f0531 0x9c0d147af82fe) (w 0xf3a3d8c2a711e2 0x1ece2b084550712 0x1ed60db85eb0a8d 0x1ede2c0844f0b75)) (q (w 0xf323dcc33f10b9 0x21423ddc4550aca 0x148c2b4821507f2 0x111428647bd8a42) (w 0x24860db854491c7 0xdb413582751299 0xcc41b8493d86e6 0x24f44c1826b129b))) (q (q (w 0x17b44c082b6927b 0x26562c986209327 0xa1c4cbc02f0545 0xfb4121820d126a) (w 0xaae155837306da 0x228a1b9c6310261 0x148a451c46108be 0x32c150893582ee)) (q (w 0x88c431499988e2 0x2292431c4090c26 0x18b20d4c1a90356 0x177c15548a58bde) (w 0x8a40d142ab8612 0x175c15182a5005e 0x7324cdc4090c26 0x267e0bb899d834e)))) (q (q (q (w 0x268632986a105ed 0x9ae13a826b0419 0x120213ac0890419 0x12fc09649a3873a) (w 0x25c03480b2934b 0x26a62638622934f 0x3ba4d5c0e10e09 0x253a005c00b0cea)) (q (w 0x9ac2f98287850e 0x5ec4d049ad86de 0x5d40b981cc935f 0x17c427588ae9363) (w 0x384088865a915f 0x26d604286fd1367 0x35406780430015 0x26c407f80fd03a2))) (q (q (w 0xa1415e887e936f 0x514325487f8bda 0x128426385029373 0x26f64a281cc9377) (w 0x17944dfc4f31149 0x270e2f288a49383 0xc9619281fb064d 0x18ca193c2bd11cd)) (q (w 0x5dc15449c589e6 0xa144e4c0cb138f 0x13cc19d89c29397 0x6041c049cd8c72) (w 0x26f24e7c51f0a42 0xa1415e88e702ee 0x54438f49bd8bda 0x274e10e89a093a3)))))) (q (q (q (q (q (w 0x1c2a4eac40b0c25 0x275e00780110026 0x2f209bc1370171 0x258a4ecc08500e6) (w 0x25c028496380d2 0xcec1b749db80d2 0xda24efc63913bb 0xaf415a49e1857a)) (q (w 0x279643f87a093c7 0x1d7a4dcc2bd1371 0x27a60b989e78a42 0x141a4f5c15313a1) (w 0x18043fd49ed8952 0xccc1b849ef8ad2 0x27ce35082f293e3 0x4c40cb840b0461))) (q (q (w 0x26d4106800f01d2 0x26408a81130dfa 0x50c09f80970136 0x1fda4dac9b30fda) (w 0x27d61c7839d0a6e 0x207434a82d30c41 0x13c423d49f78d9a 0x8dc11c862093f3)) (q (w 0x8dc11c862493f7 0x144044898093fb 0x1c4c1968069012e 0x190422c89d9135a) (w 0x26cc18a88010e66 0x280631c883293ff 0x27644d989630e15 0x280e43f871f08b2)))) (q (q (q (w 0x5240a5814504a6 0x1bec22f868e940b 0x140c1fa84150afa 0x1c42503c5690a0e) (w 0x26cc22c89d912c6 0x28145034a098e62 0x161c1964a05842a 0x19042e0856d140f)) (q (w 0x277c4ff4a0b88b2 0x51450149df862a 0x17024ffc1490296 0x3fa501c6210b26) (w 0x5dc0e382a90196 0x7fc0fe87bd050a 0x271a506c6d90d26 0x196402181cf050a))) (q (q (w 0x1e9406580cf07ba 0x18413080ff01fa 0xaa24e3ca0d087a 0x10c0e74a0d850a) (w 0x271a507c05901fa 0x27a418a887f08be 0x281428f837f06fa 0x141c28184150bbe)) (q (w 0x2822508c25313fe 0x2772504c1450292 0x12024eec63d02a6 0x166c4fa8a138bda) (w 0x1b5c34986e51376 0x98412a843d0db2 0x130c20a887f0f52 0x1fec50485070a06))))) (q (q (q (q (w 0x281428f837d1422 0x1b9c34d49f584a6 0xfd4502c2650afa 0x1bec2be4a11842a) (w 0x17c0e74a158d1e 0x28562b48a14942f 0x1c8c18d89951415 0x277c184864106de)) (q (w 0x1e6a505c149028a 0x28245058a198296 0x286e10a8a149417 0x187a50ec177039d) (w 0x194c34c4a1f8b32 0x94c5054a2184ca 0x1a3c36b4a0b93ea 0x8542be46d7887a))) (q (q (w 0xe0432c86be9447 0xaf41524a258046 0x19ac06d4a27850a 0x32c5134a298c92) (w 0x1b9c51189ce9457 0x28b621e86d90d6e 0x6ec128c34304a1 0x1f1410685a1145f)) (q (w 0x147a518c7230f92 0x28b4519c3f107ea 0x28b4130879a945b 0x18d44504a2d882a) (w 0x28de1a388a4946b 0x28e62f687cd0c6a 0x28b251dc02301fd 0x140c28389f510fe)))) (q (q (q (w 0x6ec45349f59416 0x28b631a89c29417 0x282e4008a0b0ff1 0x28f62b78249114d) (w 0xcd41b583051315 0xf72182c63d057a 0x15a42bb82650d3e 0x13342ff89fb0426)) (q (w 0x278234fc603098e 0x28fe19989e1860e 0x11644ec80970e15 0x1eac1a389b30286) (w 0x52c0a28a3f0e3e 0x6040e74a418292 0x29162b485fe9487 0x52c0a4869f1481))) (q (q (w 0x1b5a34fc4c304a6 0x131c2838415148a 0x1662523c5ff0aee 0x10c02289f70a76) (w 0x3f406780ef000e 0x27ec523806101fe 0x1b2c33a86030426 0x15dc26386cd0e1a)) (q (w 0x291428384150bfe 0x3bc00080da93ef 0x1a3c365866b0cea 0x18407f80fd0182) (w 0x10545228291148e 0x17fc2bb84c70a0e 0x5cc0e7467593ee 0x84c30249f782ea)))))))) (q (q (q (q (q (q (q (w 0x147a524c579148f 0x180a525c57706fa 0x117c40e4a4d85ce 0x10545228a4b149f) (w 0x15dc2ff4a518a0e 0x24ce499843c94a7 0x294c52284931039 0x1a7c28384150cea)) (q (w 0x21fc3aa469f93ea 0x188c4fe82d31442 0x13cc3d54a558c06 0x5145208a3f14af) (w 0x29661298a418296 0x52c0a48a551481 0x2914524869f0a06 0x14ea34fc25313ea))) (q (q (w 0x16407749f5808a 0x8e411a85389483 0x1ccc0ae89de9493 0x35407f49df9006) (w 0xdf44514a5580be 0x24bc1504a5b88e2 0x107429b492f857a 0x1afc1c04a5d8832)) (q (w 0x28ee02f8a3a94bf 0x3fc07e80c10cb1 0x289a530c1c70302 0x68a513c5df0612) (w 0x10c4fa4a63805e 0x1794279862c93eb 0x1ea43d585ef068e 0x604011852294cb)))) (q (q (q (w 0x299e1f883808047 0x170a534c4f31005 0x298450b4a6b8b3a 0x285e37d87030c92) (w 0x1e9c2ef88a70551 0x24be142892f0f52 0xaf42ef830911cd 0x29b63fd87a514c3)) (q (w 0x24be07f80cb125d 0x29be1eb83d30879 0x29c62d283451209 0x36a539c33506d5) (w 0x1a6c3368693094e 0x3fc11980c104ca 0x604536892f01fa 0xa440bb8211038e))) (q (q (w 0x7d41fd8a148cdb 0x149a53ac7bd0a42 0x12c253bc3f707f6 0x193c3768a79819e) (w 0x148253dc6cf0d96 0x19b453eca771436 0x19b6266848f09fa 0xfc05483fd0cc9)) (q (w 0x5dc0c08a6d0016 0x3fc4fb8a7d0182 0x19b4030825d01fa 0x13f427d848f099a) (w 0x124406184668ccb 0x9d44c0446b88d6 0x2834074870b0372 0x1c7c2ef83151366))))) (q (q (q (q (w 0xaec15e87a90f4e 0xb44311831b100e 0x5cc1088a6d1442 0xa142f6825302ee) (w 0x854502449193fa 0x26062f682ba8cdb 0x19b429049f7850a 0x5140a4849114ee)) (q (w 0x11ac34c449193fa 0x8440e3826501fe 0x27f4508852113fa 0xc54506466d8a0a) (w 0x25a415e87a90bbe 0x3fc06585ed125e 0xc6c311492f80c2 0x73c0d382bb140b))) (q (q (w 0x19b4030892f02ee 0x17b414286650922 0x1aec1c044918d3e 0x147a332c4b10dda) (w 0x1aee4e7866d88de 0xaa4497c5d70c25 0x29b61fd8a1a939f 0x147c129846f1461)) (q (w 0xc041ab861d0a72 0x32c50682e30626 0x5dc0e381c301fe 0x14842ef82610296) (w 0x1a7c24784cd14da 0x1a5c38141c38922 0x187a180c5691446 0x1afc35d4a318ad6)))) (q (q (q (w 0xd5c18e83010d2e 0x3fc0658a0d05c6 0x9540bb8173038e 0x52c28283f304b6) (w 0xc744d446bf9462 0x29f6290830114da 0x29f453fc4170c3d 0x3bc07c4a7d87e6)) (q (w 0x19c435e838108de 0x148c51186fb0e02 0x29f4002800913d2 0x14141f986bf141e) (w 0x52c34f85df0386 0x26248825b04aa 0x70e36786b90d75 0x3fc0e184a70f95))) (q (q (w 0x13345368521038e 0x19c63fd814b091e 0x147a536c31d0c45 0x1f2c2378a6d0602) (w 0xfcc53e81c701fe 0x243b386710a0a 0x96c12a814b0d3e 0x19043d540098922)) (q (w 0x18f440144918c6a 0xa82338c4910f52 0x2992540c2bd060e 0x273a541c67110fe) (w 0x167431749cf8bbe 0x200c3fb8a69150b 0x11be2378664950f 0xaa2332c0091505)))))) (q (q (q (q (q (w 0x16fa541c5df062a 0x16742ad8a8988b2 0x2a0c40187310fee 0x2a0e14282530aea) (w 0x156c545c39d0a85 0x28e43e54a8d8b3a 0x19b60658a830cda 0x28e64018347150d)) (q (w 0x1adc3738a230d75 0x271235bc43d0db2 0xa1415d8a0b147a 0x18241ab831b0bda) (w 0x18262ef8a0d05c6 0xaec5058a3d1209 0x273c17183570636 0x27d42f68a39050a))) (q (q (w 0x29a433646bb8016 0x32c00589f50c12 0x1a7c24f86bb0182 0x6040bb82610012) (w 0x3f407f80c10196 0x1826332814b038e 0x1412336c48f14e9 0x3e453b866d0d6e)) (q (w 0x285c3748a788cdb 0x11bc2938a230e02 0x17c0e2866d07ae 0x29dc50780fd01f2) (w 0x11be22c83c887af 0x283c336c0c50015 0x52c130825507ae 0x1ade51d852287af)))) (q (q (q (w 0x52c34f860907ae 0x18d44df43d78cca 0x15d430746098bca 0x27a42ef86350bde) (w 0x241eb87670ed2 0x3ea004c69f093e 0x1a64233846b018a 0x128c254814904ca)) (q (w 0x287a1ebc21113f6 0x99405484fb0872 0x1b94333869d0106 0xfc4fa866b0cde) (w 0x3fc0608a2901b6 0x71c0c083d701fa 0x27ec25584a90422 0xc6c4f0879a8107))) (q (q (w 0x94c0a284fd0c46 0x1adc51440a98952 0x283c07e80ff0182 0x133453f850487af) (w 0x19962b4852088d7 0x199e2bc82130c01 0x1a64132806107ad 0x1994054846b0d1e)) (q (w 0x12ac25482910106 0x20e33389fb0946 0x30406d84670cd5 0x604054c0fd01fe) (w 0xc741ab40db838e 0x148442885fd04cb 0x52c23580db0cca 0x12ac25482910106))))) (q (q (q (q (w 0x296433389fb0946 0x278a041c4a90eb2 0x20c05440db850a 0x71c25484a30522) (w 0x30451440838302 0xf5e0de87c48153 0x19b2233c03306e9 0x52c50784a90eb2)) (q (w 0x28a2335c14b0d6e 0x3f407c805f0186 0x12a43ac82910cd6 0x24041814b141e) (w 0x21fc3cd40838d3e 0x2425480830187 0x12a43e140098d3e 0x161c0d140838012))) (q (q (w 0x25c37e466b8812 0x14c0a889d90176 0x19b605f80cf01fe 0x16450789c901fd) (w 0x2c22c866c8cdf 0x23ba336ca550ebe 0x32c15484590c62 0x19b407e80f900a6)) (q (w 0x70413087290cde 0x1fbc18a85df04a6 0x22f4335466d850a 0x1e8415e8a610c82) (w 0xc5424f81c10cda 0x26b2335c7c30fde 0xc543208409140e 0x52c0a487a10e52)))) (q (q (q (w 0x20c3f7866b028a 0x20e00487ed093e 0x283a335c021039d 0x1a4432a867d0312) (w 0xc54337466d8d2a 0x29343f785df0016 0x1fac14880c50cda 0xa140a58a550ebe)) (q (w 0xf24019838c8cdf 0x14ec3f4855b073a 0xfbc2ef83150552 0x293421e83950fde) (w 0x196433686db0d92 0x71406580cf0c9e 0x3f407c805300b2 0x1fac14882850cde))) (q (q (w 0x96c12a82610ebe 0x52c52a8415086e 0x52c28185070f86 0x4c00886fc838b) (w 0x854523466d801e 0x20c0e289e48cdf 0x11ac19440098012 0x26c4428868d0d5a)) (q (w 0x20e1ad835905a6 0x18ca0e2c5e51345 0x7140df46998b3a 0x71614282bb07ae) (w 0x106429d87cd0bca 0x7121ebc4c3103a 0x7163e685e509e6 0x141436b84130a76))))))) (q (q (q (q (q (q (w 0x8ec0e8806107ae 0x7040418233063e 0xd6c17783590636 0x20e25584a30f8e) (w 0x5ec1ebc21d0a41 0xb4c4d889a08d3b 0xd6c34e835906b6 0x60402f81d28d3f)) (q (w 0x123c53785048d6f 0xfcc26a85048d77 0x1ba435d84b107a2 0x1a9c35486e30dba) (w 0x74403082f70d42 0xa440f8831f0476 0x1a7c1ad835905a6 0x20e14880830f8e))) (q (q (w 0xb4c4d8869d1341 0x11a428f469d8952 0x11a6148869d0ad2 0x1a762f786350c25) (w 0x1184324469f8bbe 0xbdc4db86a100b2 0x26c4148846903e2 0x1adc1ad835905a6)) (q (w 0x20e00480830952 0x3f407f80430151 0x1f2a054c9b103a2 0x1adc05446bb8bbe) (w 0x26de2f680da935b 0x30a4dfc17703a5 0x16742a440c38106 0x25c38249c98bca)))) (q (q (q (w 0x18f41b749cf9366 0x2ec4ec89ce93c3 0x4c24f1c4590502 0x704506863113a2) (w 0x1ea418a85df093e 0x2a4e8c0610952 0x274406580f908c2 0x27463aa805f00b2)) (q (w 0x272e07f89cb03a5 0x1ea42ef831513a2 0x9d24e8c4a90012 0xda405e83310656) (w 0x1cc40b484590502 0x177c4de42758ffa 0x14c03082bd04ea 0x26fc5404275860e))) (q (q (w 0x9d44dfc0ff0196 0x12a4041800913a2 0x9b410640838186 0x14c4f187228187) (w 0x274643f8a1884eb 0xdcc50649e38106 0xe342da83c886e7 0x2ec120808b10c6)) (q (w 0xe7c22c8051016a 0x3a4385809700d2 0x26cc2ef831506e6 0x5143d3871f0f52) (w 0x2822028c1490296 0x28260a487310502 0xc1c4ef8a0506dd 0x15b42c385f30186))))) (q (q (q (q (w 0xc1c320840910c2 0xc1c504881b028a 0x14450485df0292 0x20c27e89e30952) (w 0x1c8a041c1c1093e 0x1adc054806102a2 0x273c0a144fd8522 0xc6c1b9872301d2)) (q (w 0x2a403084fd0986 0xd6435b850305c6 0x704148879b06b6 0x275a27ec0830012) (w 0x1a643e2481b8f4e 0xc7c11d85390f9a 0x10f436c868d047e 0xc6c52984c3082a))) (q (q (w 0x1841ac85070a06 0xd6c17782e7135a 0x1aec3ac87c70f36 0xa4427e85c70b92) (w 0x9d227ec0830012 0x2a4030872302d2 0x13f400482910d6e 0x33c32786da8153)) (q (w 0x1640308a5b087a 0x9d446c89ca84eb 0x105452a8a4b148a 0xd6c35182f689fb) (w 0x7fc0fb87a50db2 0x7de0308275087a 0xb8c1ad83150f51 0x295414881f71396)))) (q (q (q (w 0x140c20a84fd1466 0x240fbc9b10a0e 0x228a0ffc0a90106 0x9d407e81d10086) (w 0x13f620a8a55148a 0x744169823b135d 0x9d41ad835903a6 0x105427e87fb0f52)) (q (w 0x295428385031466 0x7fc351c5df1362 0x2a404180090522 0x26b618489bc83ff) (w 0x105452a82750ff6 0x141c2818a3309fa 0x26bc2ef87fa935f 0x105427e89bf04ea))) (q (q (w 0x295428385031466 0x2a404180091362 0x7fe4e880a983fe 0x3a413ac9db0e15) (w 0x9e42e049af9366 0x16b41068647137b 0x27dc29a8343068e 0x69c16881fb035e)) (q (w 0x1a9434181cd05e6 0x19342ba821d0a3a 0x11842ff86030c9e 0x3dc52d84710822) (w 0x1e943aa829100b2 0x3de35b85fb0f4e 0x26cc098808504e9 0x7440d389af11b2)))))) (q (q (q (q (q (w 0x13e4028845901ee 0x52c38f81450382 0x133431140518292 0x7fc43f805084eb) (w 0x14604180090152 0xc7c11d85390389 0xc6c3468233047e 0xd6c1ac8a4d05de)) (q (w 0x1e6c52289b10382 0x294c21e86d90012 0x20c2838503082a 0x19cc07740a980c2) (w 0xd64526823b0d22 0x7440218a451362 0x71607e80ff0182 0x2a40e9817b0f36))) (q (q (w 0x24ca054c0830012 0x274a0ffca6707e2 0x73433285270476 0x2682293c2d31362) (w 0x10f426a83d5063e 0x1a9c37186dd14de 0x149c0bd82f70d42 0x7fc16984151362)) (q (w 0xd6417189cb00c2 0x105435b829106b6 0x1e6c35d85070a06 0x21fc05480830012) (w 0xa4435181f68153 0xc4c2c3883283ef 0x240fb41ff8bbe 0x26b2054c0a90106)))) (q (q (q (w 0x21fc05444d58bbe 0x5dc20280348153 0x734385881b00a6 0x126408f812303a2) (w 0x4fc0d3804d0136 0x26cc1a389f70286 0x1c7c0a28a570f56 0x26f2293c1490296)) (q (w 0xd0c310820d0b26 0x69c4fb831b067a 0x191c2ff81d10aea 0x186c3d385fb01ee) (w 0x26c19e814281ef 0x9bc40d820d09e2 0x27fc25f84b704f2 0x1e6c22c80f70f52))) (q (q (w 0x1c7c3d3814509f2 0x2429381490296 0x14605480510106 0x20e04d84470171) (w 0x111c2cf83a30869 0x142054c4f10136 0x5444da405190fe 0x262c2d9863281ef)) (q (w 0x3dc13c826f1192 0x130c0e280610e52 0xb8c25482ef0a06 0x52c1ad83590636) (w 0x1fbc07bc7c30bca 0x52c1ad82e30d3e 0x17340d382ba838b 0x149e18d89cb03a2))))) (q (q (q (q (w 0x1fba2d9c01306ed 0x140c26180f7145a 0xd6418d81c5093e 0x1443d080090296) (w 0x73410b890681ef 0x149c15d805f034e 0x1fc418f85ed050a 0xd6418d82d301ee)) (q (w 0x1e840a5835b05c6 0x1d7c3f580090522 0xfd42ff40f780a2 0x262c13b836e838b) (w 0x149e31e833b02a6 0x199636687010af5 0x180c2ff81c5043a 0x1f0c4dd84a90a0e))) (q (q (w 0x246c3f887eb08d6 0x1a8e38785988ce7 0x1aee04485870461 0x135633984d50fdd) (w 0x11644ec89630df9 0x1ca44d982810ce7 0x13540a281490db3 0x26004805101ee)) (q (w 0x17a4028c4f30901 0x17fc2ba85c481ef 0x13e42fd84a90c8e 0xc540a8837289ab) (w 0x32c26a87ef0bbe 0x1ca422c80f701fe 0x70412981c904c2 0x1fa41ce87a10f86)))) (q (q (q (w 0x3de2a9854b0aa2 0x229a1b9c4a90a05 0x18d434f8905048a 0x120426183730fde) (w 0x17a43f689c90b3a 0x141c1fa8850848b 0x12a4177846b0bfe 0x17cc4a744d59376)) (q (w 0x2684107820d0dbb 0xb8c3af87eb0fda 0xaec0dd84d50fde 0xc7418f835b050a) (w 0x9143f883590636 0x152c14887c301ee 0xe742f4875f0fd6 0x154c3d085510fd2))) (q (q (w 0x54433940f78012 0x135647f8480848b 0xe7407b849f0bd2 0x242a985510fd2) (w 0x19ce1a589e481ef 0x1b8e1b78a070b89 0x242a9867301ed 0x52436c87a081ef)) (q (w 0x154c07b81450296 0x16742a240098012 0x169445340f78ab6 0x19ce34f86351142) (w 0x1a52132c2e704c9 0x214236cc25504b6 0x23661ac82ef063e 0x1b3413286d906b6))))))))) (q (q (q (q (q (q (q (q (w 0x241e25584a308d6 0x154c28286bf14f9 0x3fa35fc25b04aa 0x286c29081c70386) (w 0x1afc24784cd0aa6 0xc7c1ac41c3920e 0x294c33a88d88d7f 0x1f543ad8603149a)) (q (w 0x140c2638507082a 0x236600487d10aa6 0x241e2d081bb0a89 0x12a43ec83150d3d) (w 0x294433987d88d3f 0x179c34f85030986 0x1f442a987d70c36 0x11a2339c0090f7e))) (q (q (w 0x70c1ad8359063e 0x12a425387d90bbe 0x70e2a987d50eb6 0x28cc13084150dad) (w 0x70c0fb85030a0e 0x1efc33987db1376 0x1f442a9879d0faa 0xcfc45241c38012)) (q (w 0x7fc2f386350fae 0x7fa234c7d90c6a 0x294423446738c6a 0x140c261861b0f7e) (w 0x1f442a981c3093e 0xc544e344698012 0x1efc52a81f71466 0x236426387d90bbe)))) (q (q (q (w 0x141c20a84690fb6 0x1e740e1849f0a06 0x243e885530eb6 0x7de12989dc8387) (w 0x11a624f869f0f7d 0x1a7e129830713b9 0xcd418282771315 0x1efa182c63d0bce)) (q (w 0x294c34f84fd89fa 0x154c3ad85030a0e 0x1c52234c7d108d2 0x1f5c009800f0022) (w 0xc1424a84f50d3f 0xc2440f8a010816 0x11a623487d90bbe 0x13f240fc4a90f7d))) (q (q (w 0x140c283867514a6 0x11a43ed875b103e 0x243e885530386 0xaf4199836a88d3) (w 0x13f41f68a6289fb 0xc2415e8a2714c2 0x70c23487d90c82 0x26e20e1c0090382)) (q (w 0x5243928281060e 0x240e1814b0f3a 0x70e35783288013 0x268a194c5d50c65) (w 0x17b443843ed8bd2 0x7fc19f862c88d3 0x214227ec5ef0c6a 0x17cc30b467594da))))) (q (q (q (q (w 0x86c01f80a6903f 0x9b4197897e807f 0xdba053c63d04ee 0x1b8a46cc28102ba) (w 0x1904140845902ba 0x156c2ce84028dc7 0x18f42ce80a71267 0x156c1ce83cc92ff)) (q (w 0x26be04280b8935b 0x140a4dac5f30c21 0x9344c849b9882a 0x22860ff89c31142) (w 0x119a4c8c5a10a91 0x17542a149bd8022 0x131c36649bf8c52 0x131c36749c7899a))) (q (q (w 0xe6c2a449c9899a 0x13cc3e649cb8b3e 0x13ac278881a939f 0x274e21d850693a3) (w 0x9dc06149d7894e 0x15cc31488008187 0xe7c2d949db8ade 0x9bc05c45b38732)) (q (w 0x277e177835a93bb 0xf2a4f1c39d08f5 0xf12434c869071a 0xf12014c3cd0052) (w 0x265c15249e5871a 0x27de2c98538932f 0x18aa4ffc38d078d 0x26405c4a078b4a)))) (q (q (q (w 0xd0c4a34a0984de 0x282e5248358928f 0xe52507ca5d0a09 0x1af43804a17808e) (w 0x141a50cc57b0706 0x104c29b49b99372 0x283e5078413882e 0xd6a383c7070b35)) (q (w 0x17945464a1b84be 0xdfc06a8470943f 0x28e617686009447 0x145251dc0e50549) (w 0x282523c4e5087e 0x28609f813d0496 0x183a525c5e71209 0x30c4a64a518afe))) (q (q (w 0x296649f82fd1306 0x257252ec1110df1 0x1674053495d8bd6 0x12144174a638bc6) (w 0x299e2c085c4905f 0x260c1b585b11401 0x24122d8c9050b4a 0x190452c4a018c72)) (q (w 0x29be03886f894b3 0xe0a47fc14511fd 0x2f21c1c6490d6a 0x6642954a758112) (w 0x12a43014a778b06 0x37407186f894f3 0x2a0628c852a94fb 0xac2541c0e10df1)))))) (q (q (q (q (q (w 0x107c2104a87834e 0x108622a85c4883f 0x259249ec1711279 0x3a4541496581d2) (w 0xbbc337835a9507 0x120c22a8514951b 0x5b4548c4e1151f 0x16943174a938c8a)) (q (w 0x93e1278142952b 0x2a5e22a84830a19 0x1a6254cc45b0a25 0xe6c2a146998bc6) (w 0x27e04f81429537 0x2a762f1859d0c51 0x18ba54fc5e91515 0x1022550c5a309c6))) (q (q (w 0x2040854aa3861e 0x20b62f4882c954b 0x18ba04fc4e5013d 0x2792553c5a309ea) (w 0x120c2c280298052 0x143a4f2c42108aa 0x140a554c15508aa 0x55c4484aab8296)) (q (w 0x2abe1308358955b 0x11ea558c16d0a25 0x15fc29543a5874a 0x14460aa85109567) (w 0x294255ac32d06d1 0x120c41b4a518bba 0x11242874ab789c2 0x2aee26f8a8e9573)))) (q (q (q (w 0x171255ec4550a25 0x18407f4abf84fa 0x2b0e06f865a9583 0x26d2562c4df0a19) (w 0x156c2dd49b58afe 0x2b2612185c0958f 0x143a565c0770f65 0x17744a84acd89ca)) (q (w 0x1094213862e92a3 0x2b4604083cc959f 0x2b4e2f4839d0a91 0x2b5625d81550a1d) (w 0x1ec256bc2ed0529 0x22c05e47b18102 0xc544274ad988a6 0x17bc18a895095b7))) (q (q (w 0x171421385bc95bb 0x179431a8a7095bf 0x228631a88a094e3 0x224e07f88930a0d) (w 0x11f2570c1770a59 0xa3415b4ae389d6 0x2b9e22a83ce95cb 0x422574c06d0219)) (q (w 0xd1c15d4aeb82ce 0x2bbe31f884e95db 0x183a578c2c514b1 0x17742f7857f0c6a) (w 0x2bd62f3890895e7 0xada57bc3350561 0x17b423e4af9836e 0x2bf624f861695f7))))) (q (q (q (q (w 0x2bfe14285e1054d 0x42a580c0810219 0x122457547b18f62 0x2c1634281ae9607) (w 0x2bb2113c227033d 0x64c57f4aed8bce 0xbb41ab4b07857e 0x3c00987049613)) (q (w 0xa1a585c7c90022 0x232417f82878682 0x2c3613c826f041a 0x2c3e06e80e30e09) (w 0x16f2421c2671085 0x102418185a104d2 0x2c4e2f582b29623 0xf3c215804b0751))) (q (q (w 0x178c2a1404b878a 0x22d62f588b48857 0x15262ce85e30a91 0x6b2019c033033d) (w 0x2c5629b853b047a 0x25f258bc5190f69 0x1904204497d8886 0xc0c40f4b19861e)) (q (w 0x4c39e481f841a 0x2c6e3a5800f0022 0x832525c33f1495 0xbc43014b1d85aa) (w 0x2c8603e8104963f 0x1d7a2acc559162d 0x15442a68751160e 0xffe1ff85be960f)))) (q (q (q (w 0x1d6a58bc0e90de5 0x156c3ac879908ba 0x1e6616082850aca 0x1d6422e84870eb5) (w 0xdec49247998f32 0x73c1c7875d00a6 0x1d443b0853b0012 0x1d7c29185650ab6)) (q (w 0x5d422e875b0ac2 0xe52492c54b02e6 0x14ec2ca868f08c6 0x156c36087610a72) (w 0x148c2bb83810d6a 0x5d42b0875f13d2 0x1d8c0b98007000a 0x1e6439a89250a96))) (q (q (w 0x122c23980088d83 0xf1c2e0863b0eba 0x14ec1bd8593071e 0x1d8429185750a72) (w 0x156c22c875f13d2 0x98402987190ac2 0x3c44d881cf04a6 0x1d8e2a5817302ea)) (q (w 0x18c2cd86e50cb9 0x14e429d82610836 0x156c3b089b1039e 0x5cc003800502ea) (w 0x1da43b1854b03f2 0x15943a846e58d82 0x1d52372c6e50ec7 0x1b043b486e51236))))))) (q (q (q (q (q (q (w 0x1b96426885c8d83 0x18c2be86e70cbd 0x1d7c4f4852307f2 0x26c40e782610ac2) (w 0x5cc003800502ea 0x15943a886c103e6 0x18643aa40058a96 0x1d9c2ef8285000a)) (q (w 0x1d82002c7350d82 0x156c0ff8a4b13ee 0x152c3b281750c6a 0x10f20ffc6c10ece) (w 0x1c043b086df141e 0x52c282857d0ab6 0x5d40e7806103e6 0x244a0f9c54b02e6))) (q (q (w 0x7e43b28a591422 0x1d5415e87550ece 0x132c03083f903e6 0x26c40e785230a42) (w 0x1da42b0875f0012 0x15943a8800503fe 0x1b042a5817302ea 0x1d844fb85c0800b)) (q (w 0x1d7c290855b0aea 0x152c0b981750ac2 0x26c412984550c7e 0x1d7436087670a96) (w 0x251a002c763000a 0xbfc15041f38bd6 0x197e199875483ff 0xadc0da80e1162d)))) (q (q (q (w 0xbfa360c2bf050a 0x1b042e382a30eca 0x79a3b1c2bf050a 0x1d8c0d882b10486) (w 0xac23b1c2bf000a 0x1bca3ccc1b10686 0xac417081b5018e 0x62c3cc820d067a)) (q (w 0x173c3b1802f053e 0xafc14287650d82 0x31e22e8758805f 0x25a214fc19103fd) (w 0xa7a170c5ed057e 0xafc170802f0eca 0x7fa14fc0c70eb6 0x32416c820d0316))) (q (q (w 0xb84403829f0de6 0x31c3ad85ed10a6 0xbc15f82850eca 0x7fe0dd893a805f) (w 0x1d6a14fca890e31 0x25a42f682e1818e 0x1d7c2ba85208d83 0x168422c81ff0b7e)) (q (w 0x26c412982610e32 0x255a379c5eb02e6 0x154c3af8763873a 0x1d4400281bb0de6) (w 0x1b0415e8755005e 0x1b1438446f38eb6 0x14e420d859b072a 0x1c0ba861b0a76))))) (q (q (q (q (w 0xbc3a8855103f2 0x191c2bf838c800f 0xf242418031080e 0x11642df85c3079a) (w 0x14c1c785930e32 0x14ec29c825304c2 0x5cc0ba89b1039e 0x1400385510eaa)) (q (w 0x1d6c0178751057a 0x1b0406386f30ec2 0x1bcc003876083f3 0xf342418646800f) (w 0x164c38c84590b86 0x94c1308053071e 0x26c40e7853b0a72 0xe363aa817302ea))) (q (q (w 0x26c41298261053d 0x1d4400280090afe 0x1cd415e8755005e 0x15fc4f3429f8582) (w 0x18fc0b985bb0aea 0x1c1c6829f0eba 0x1bcc3b081f9160e 0x1d4436082bd0eb6)) (q (w 0x1c6422c8005005e 0x26c429c82610b26 0x2c1c15e875502ea 0x1b040fc86f30ec2) (w 0x1e063802f0ea2 0x119c1c288bf0025 0x7e62bf852b0a52 0x164c30f84c30901)))) (q (q (q (w 0xe7450f85430ed2 0x154c3af85190bd6 0x1d4417085510ec2 0x197a14fc005005e) (w 0x4140b1871904c2 0x14c4d8880701ca 0xa7c0b98175039e 0xb86160802f0ea2)) (q (w 0xb842e382850c31 0x191c2bf875e871b 0xf342ba84890a42 0x1c6422c85c30b7e) (w 0x164c1c6875504c2 0x1d8429d8539071e 0x1417085e70bd6 0x73c02989b104a6))) (q (q (w 0x1d4414f817302ea 0x132c30f42e1805e 0x197e28c8a1e871b 0xcae106832b01b5) (w 0xf3428784d70b65 0x1d74241816b0f66 0x17fc24f87590952 0x27a42bf85810ece)) (q (w 0x143b2857508b2 0x1cd4030871900a6 0x5cc0ba81cf05c2 0x1d6c0178751053e) (w 0x7e432346c1818e 0x167c4ab8483037a 0xe7428c89ad143e 0x14e43b041f98bda)))))) (q (q (q (q (q (w 0x17142df859303f2 0x94c3b2817508b2 0xc9c0cc832a83f3 0x1d942f081f905f2) (w 0xa7c0038005050a 0x120c1e740078bda 0x148c3ae837b08ae 0x1b04003875f0012)) (q (w 0x18438c80c70eb6 0x73c02982e10e6a 0x140b981751362 0x1614f802f0ea2) (w 0xe3c1ce853b0ec1 0xbe0cc88f8800f 0x7e62ce85e31209 0x2a2a14fc2e30c2d))) (q (q (w 0x1b2c36842e18a32 0xc9e0a2835885f3 0x11f2195c5510a71 0x120c23d46c18906) (w 0x6ce0d989908da3 0x140a379c1591569 0x3cc23a47098292 0x1c660b489e081e7)) (q (w 0x1d4a3aac18d03dd 0x212a3aec00511fa 0x1d7e31f81670912 0x16944c14765897a) (w 0x1da61a786228ecf 0x140a258c3f30961 0x132c55547998ed2 0x7fe2f581fe8f67)))) (q (q (q (w 0x1d82425c14b06b5 0x153429d4761905a 0x109e21385ac909b 0x1712429c8fd0eb1) (w 0x20b245fc585089e 0xc3c43748fd890e 0x15661ce85589227 0x1d6c24388530e69)) (q (w 0x214e0028753018e 0x1cd639a875d0eb1 0x214c3acc2c71549 0x5cc14c80cb0e6a) (w 0x1d82002c0050ea6 0x214c063875b0aa2 0x11fa002c0050ea2 0x31c3ad8175000e))) (q (q (w 0x1d6c2f6800510a6 0x18d40fc4005818e 0x31e3208912800f 0x27d20b9c54d0a71) (w 0x17744da41758a9a 0x1cd62448aca83f3 0x6ca3a8c63515b9 0x153429041b38aba)) (q (w 0x1d6e2568a528ea7 0x13f23aec2bd12b1 0x178c4bf44fd8bce 0x214e2ef899a8ec3) (w 0x16c2489c6431279 0x18fc4f245b18c72 0x24ee2ae8b10924b 0x294a3b0c3e30ec1))))) (q (q (q (q (w 0x12b40e2493d87e6 0x22862f288a0928f 0xc61e5803110d1 0x1fa62a885530fd1) (w 0x255e25084a707b9 0x2b6a4acc17f0a45 0x4c4de497f897a 0x25662a689589323)) (q (w 0x73a4cdc1850531 0xe0a4d6c1ab00b2 0x18ec54c4383800a 0x161c13c85c49363) (w 0x17c425b8860936b 0x26f6203840890c3 0x19b24f0c5e7146d 0x179c2ed466d8fda))) (q (q (w 0xb2c51d49e58bde 0x3f40608a2493cf 0x141a4f4c00501fe 0x8440c449f7893e) (w 0x24a62b789289423 0x4400780130029 0x12f430b4a258e5e 0x113c25d8512946f)) (q (w 0x10fc27185129477 0x286e0a38a1a89c7 0x4ac125822b1639 0x8ae09f88490252) (w 0x92e2f4839d1255 0x2126006806913fd 0x27821cbc6c9072d 0xfcc28146378c6e)))) (q (q (q (w 0x1449c43f38a0a 0x6a600281a89257 0x19223dec0050f79 0x143264649800a) (w 0x228e00288a28c9b 0x193a32cc0050cb1 0x1432a464f800a 0x1a5600286948cab)) (q (w 0x1a4234bc0050d2d 0x143294691800a 0x1a36002868c8ca7 0x296a100c0050401) (w 0x140054939800a 0x19d600286748017 0x1b62428c00510a1 0x1451046d9800a))) (q (q (w 0x268600289a093ff 0x28a2510c00514f5 0x141804a29800a 0x1ac0da81ec800b) (w 0x12c436586ec80d7 0xb862ab82e08603 0x12c636b825f10a1 0x1dca376c80b056d)) (q (w 0x16fa529c7d102fe 0x197252cc229043e 0x1a140d6465d8c92 0x443b74a5b8d22) (w 0x29ee3f18013001e 0x2a262c2844b0b75 0x2a2e25f84b71635 0x4c254cc57f0b89)))))))) (q (q (q (q (q (q (q (w 0x26f2099c12f0266 0x1d9c50049bd880a 0x221e2eb88868ecf 0x12ba555c2c112d1) (w 0x70a375c68f0dd6 0xafc47341c38402 0x22462438890956b 0x132626484c50d9d)) (q (w 0x22ea565c2390b31 0x1ee615887b90362 0x1df245dc5eb15f1 0x11542dd4adb84fa) (w 0x1ff256ec56d0ade 0x15b424f84a90812 0x2c1e265862295f3 0x1512588c2810e5d))) (q (q (w 0x3943a54b178aaa 0x171c2e98996963b 0x2c8e0bf866c932f 0x2c8a592c0dd0211) (w 0xf8c2e682990a56 0x15c42b683eb07ce 0x2b6e2a88ada9647 0x141a588c0611621)) (q (w 0xc1c58d8af90292 0xeec53d87c91116 0xcc21b8add0772 0x81c294852b0b76) (w 0x28942b8856d0ade 0xf8c1f583e70502 0x28ac23843b98ac2 0xdec01987c90952)))) (q (q (q (w 0x29ec3fe85290a56 0x191432085b506ca 0x15c42b682070772 0xd961f183eb07ce) (w 0x3ea1dcc5610a51 0x121c23e43bb81ae 0x52434f874b1117 0x140428384c30996)) (q (w 0x2b7421b8a7b0952 0xf8c2b785610b76 0x28ae2b683eb07ce 0x200256ec1a70565) (w 0x15bc2b9862b1456 0x14b41bd84709457 0x2b740e681770526 0xd9c53d84a90c06))) (q (q (w 0x1ff451586450b6a 0x17842ee87930f92 0x2b6c1b285c70b9a 0xf8c1298281144a) (w 0xccc2b683eb07ce 0x1df21b2c7ed0efa 0xc1c15143679622 0x28ae4cb81a2944b)) (q (w 0x28924cbc307132d 0x36c2e389970346 0x146c1998207050a 0x2a1c0e641a386ca) (w 0x5fc2a7833304a6 0x68c3c9877d06ca 0xb141b38b1a8347 0xf8c129817f03a6))))) (q (q (q (q (w 0x1df42a783eb07ce 0x1e4a1b2c3650346 0x9f40d18365057a 0xd962f1862a8347) (w 0x1f5c1b3c45d0f91 0x15bc2b88a9f07cf 0x265e0d187f507d7 0x265c0d1855b0fe9)) (q (w 0x265e00487928347 0xaea1cbc659072d 0x5dc2954a258bd6 0x15c44904adb91e6) (w 0x14a2490c5eb0ade 0x81c019c52b0066 0x412588c5710ada 0x217c3594b2781c6))) (q (q (w 0x28062f18a0090bf 0x15bc2b984c31211 0x38c06e83769213 0xfaa594c163020e) (w 0x20d429543eb8ab6 0x15b410582090fda 0x28dc3fe48358ae2 0x1cba595c79305da)) (q (w 0x2cbe0a68b2d84fe 0x2cc60d187a70fc6 0x279c3fe82ed0f25 0x15cc0a3874b146e) (w 0xb8c2e985c70ada 0x68c3d3825306b2 0x279c58387e293cf 0x2cb41aa85ed0fae)))) (q (q (q (w 0x279e0d187a704a6 0x2cb2599c2c70561 0x1e9c599874b028e 0x94c1ad831b0346) (w 0x1eca596c1a30f4e 0x28dc30b87e3093e 0x15b42b982ed0ffa 0xafc1584b3585c6)) (q (w 0x1d2c5968b350f26 0x1f5c4f3831b1666 0x171c0d187a70bda 0x2cb6040883c93cf) (w 0x279e4f385e71001 0xb259ac1770529 0x127c065813104fe 0x1ff418c8603052e))) (q (q (w 0x2cd4295852d0bba 0x82c103835b028a 0x1e9c12985710ada 0x42a016c2910346) (w 0x35c3a5820b890e 0xdec24f84710196 0x14a430b81df03c2 0x1ff43e485dd0a56)) (q (w 0x1f5c01682e305da 0x15c42b6857306ce 0xf3a016c1a30f4e 0x1d2c24380810b72) (w 0x1ff430887c901ae 0x15cc171856d05da 0x77e1bd81a30f4e 0x2043a5814b1125)))))) (q (q (q (q (q (w 0x5d445141e1879e 0x1d2c0a580f9141e 0x16e40f084870633 0xdec1bf837d03be) (w 0xfac3fa854d0ace 0x185c24f86110f92 0xbb43fe8a370fc6 0x1e9c2b982e30ada)) (q (w 0xa4c23841df8346 0x185c24f81df0a46 0x1fb42a6856d0ae6 0x1ff417183eb0fea) (w 0x68c3d387c905da 0x121c18c87e283bf 0x68c3d385670906 0x7861f587f50a9a))) (q (q (w 0xd3c13a88651001 0x1fd40d187a7141e 0x117c50a427587d6 0x9d431f87e28633) (w 0xfec20481e10632 0xa4c0c28471093e 0x15342b685230a3e 0xbac17183eb0fea)) (q (w 0x1e9c3e482ed0ffa 0x18fc20441858346 0x14da0f0c56d097a 0x5344dd838f1256) (w 0x16e43978801078a 0x15b4204827f0c6a 0x1fd42a681a30f4e 0x9d61be837b07d6)))) (q (q (q (w 0x16ec39784371159 0x1e9c2b6856f04fe 0x127c30583198346 0xc6c15d427584ea) (w 0x121c3a5814b06b2 0x6140f087e304ea 0x1ff43e481df0b9a 0xb8c17582ed05ca)) (q (w 0x68c3d389e704a6 0x1d2a016c02d0fda 0x77e18d814b1666 0x1f8c0f0c4e10d81) (w 0xb41aa835b03be 0x68c3d389e704a6 0x178441a402d87ce 0xb2c59641df8fda))) (q (q (w 0xafc14282b684eb 0xb6016879313ce 0x2ad2165c21707ad 0x1e9c129835b05c6) (w 0xbac34b43678346 0x1f41e643d785ca 0x1b062f681e08c17 0x48409d48358fc6)) (q (w 0x20d641a83e690cb 0x68444880cb1645 0xa143c982cf1622 0x81c4c082b10b9a) (w 0xe7c35941a18efa 0x121c06e80e3125a 0x52c3a588911127 0x5440d0831b06b2))))) (q (q (q (q (w 0xa0c41a87a704a6 0x8240d18207005a 0x121c305402d87ce 0x18e32e80628343) (w 0xd62305c4130dad 0xd1c315465d8296 0x22b62b785730bce 0x37c0738ae90d65)) (q (w 0x28de33e869093cf 0x24c2591c4a50bfd 0xa8a498c5e7068e 0x1d2a151c5c70ba6) (w 0x120c24387e30296 0x1e9c1298359165b 0xedc5944b338346 0x52c3a5846908fe))) (q (q (w 0x17b459989410fc6 0x81c2db85b50506 0xd640a2802d0412 0x11a60d187a704a6) (w 0x15cc17182ed12a5 0x32c44845b78ada 0xb3c2db8941852e 0xaec2e682850f26)) (q (w 0x11a418d896f02a2 0x82410382830b6a 0x17b40d187a7005a 0xa145958b3088d3) (w 0x1e9c2b685730b9a 0xd5415b82e30346 0x11a40f2896f06b2 0x68c3d3802d04a6)))) (q (q (q (w 0x1f5a016c3e70bda 0x15843f641e588ba 0x6fa234c29502fe 0x11fa0edc04903b6) (w 0x75429545b5809e 0xb42b8856d03ba 0x254e27084788b6f 0x1eec1418849037d)) (q (w 0x81c28d884d071e 0x69c3fa81a307c6 0x8241f5802d03b6 0xe3c29d428388aa) (w 0xa0c3f68561079a 0xb40ed81a708aa 0xa0e1f587f50412 0x1ff4176885706a9))) (q (q (w 0x1e4c2e385cd0bba 0x1fb40ef81d90b6e 0x152c2a8854d0efa 0x1fd401682530506) (w 0xa0e0d187a707d6 0x1f8c141848307cd 0x68c46e87a68507 0xf8e14187c90952)) (q (w 0x17843be889f0a55 0x94c2b8856d03be 0x212628d802d034e 0x1ff42ee85b71621) (w 0x1584424879307c6 0x21261768a7887c7 0x16dc3c985dd0ffa 0xf8c2a8877d03be))))))) (q (q (q (q (q (q (w 0xfac3fa851b0ac2 0x68c3d382830f92 0x1f240c281e487c7 0xc620c2c3e30fda) (w 0xa0c3e485b915f2 0x61418cc37b0792 0xe3c10481db05c6 0xfac3fa87ed109a)) (q (w 0x6161f1802d034e 0x94c0c28b2f06b5 0x7740d187a70506 0x69c12988b90efa) (w 0xf8c3f6854d005a 0x1d2a0c2c3eb0fea 0xa0c0a2814b04ea 0xc6213ac1a30f4e))) (q (q (w 0x21341c7820903b6 0xfac3fa83e30fda 0xc6601681dd034e 0x2cb43fe85df06cd) (w 0x11744cc87d70952 0x8240ed80310632 0x1534426838f0f92 0x1fb40d187a70506)) (q (w 0x69c1f587f507c6 0x6143c982a103ba 0xc601681d903aa 0xc4171827506b5) (w 0x1e4c0d187a704a6 0xb0441e4031830a 0x1e9c0a2814b0e96 0xfac01681db0346)))) (q (q (q (w 0x187428141d58412 0x1a5c38789570b36 0xd6c1ac823f05a6 0x1df40e6817b03aa) (w 0x159c0c287930062 0x14e420d87c904a6 0x1e9c141854d109a 0x1fd41f187ed0346)) (q (w 0xb601681a707d6 0x24aa018c14b1639 0x132c28041858946 0x15cc2f388fa8347) (w 0x15942de41d58ade 0x75631e81d483b7 0x1f5a0eec55b0b79 0x141426184cb08f6))) (q (q (w 0xefc22c872f0292 0x170421b85bd0762 0x9d6016856d0ade 0x1e9c0ea88010fc6) (w 0x15b42b785c108aa 0x1402141c74b005a 0x159c4e486cf0946 0xd9e25487c88633)) (q (w 0x1cbc0a483b18a0e 0xb42df843708b2 0x19143f1856d0ade 0xefe3d386410ffa) (w 0x1aca1f1c6590da5 0x187a1f5c0bf012e 0xe022dbc4cd0b2a 0x1ae4479829901a6))))) (q (q (q (q (w 0x128c38445b982fe 0xc644e486cf087a 0x1d4c2bb85b90db6 0x16dc2b3817f12b2) (w 0xc663d381d51002 0xaf406d8a2b0545 0x2426586230636 0x1fd418c8793060e)) (q (w 0x15942ad87ed0efa 0x1f8c3fe83bf0ac2 0x200414186450c82 0x1d2c10387a703aa) (w 0x69c5218a2883ab 0x194c37d420786e6 0x5ec12d81d28507 0xc660a583b08547))) (q (q (w 0xec621b84550fc6 0x15b42b785650b7e 0xfac32c43bf805a 0x14c02f80590176) (w 0x27a44ac43eb805a 0x52c07e81751092 0x24241038aec8b73 0x16e43c985e7050a)) (q (w 0x3f407f81750182 0x81e3f685510296 0x180c26282ed132d 0x18436b84a30a06) (w 0x1fb449e8a0f040e 0xc6421b85bf0ac2 0x15b42b3856f0aa2 0x1412103c14b005a)))) (q (q (q (w 0x156c2df84371212 0x191c10387f50bc6 0x15b42b784f90296 0x1df42fd834b005a) (w 0x1b640e84207877e 0x8c2b386550352 0x3fc15181750182 0x35c14d402381fa)) (q (w 0xaea151c2ed02fe 0x82418d8ab7037e 0x130c57d42098bda 0x1e4c14282090c46) (w 0x1df424187c90546 0x148a104c3e70e96 0x2132151c18106fe 0x1f8a18cc1ab0726))) (q (q (w 0x15842ad87ed0412 0x115431d85bf1002 0x15bc1df82070fc6 0x7543a5802d0ada) (w 0x1f8c22d872e840f 0x1702104c14b028e 0xb42b6856f0762 0x81e3a581d5040e)) (q (w 0x1b840a889d907d5 0x8c030872f087a 0x132c536850507e6 0x1fd42b087ed141e) (w 0x15bc01685bf0ab6 0x1f22011c14b0ada 0x243c9817f11e6 0x16fc2b087ed0046)))))) (q (q (q (q (w 0x1df4016856d0ade 0x1f8c0ea86351002 0x1d2c10387fd0c7e 0x7c1fe8a208047) (w 0x2bc0e880ff0082 0x13341308061015a 0x141c282872f091e 0x159c011843708b2)) (q (w 0x52c31a88010efa 0x1ff431f87e303aa 0x1f5a00fc74b040e 0x1fd421b8a9f1062) (w 0x7c2a585510b7e 0xb42b8856d0ade 0x52c31a88010efa 0x1ff431f87e303aa))) (q (q (w 0x170200fc74b040e 0x15b42b7801f08aa 0x9d44ed4023805a 0x127c261860f0b8e) (w 0x8c3f185070a0a 0x7c2e084370412 0xb42b6856f0ae6 0x81c3fe874b03aa)) (q (w 0x28840ba81de803f 0x159c06b80d50f26 0x3f407f87c9094e 0x15bc2b88a9f0fea) (w 0x193c06280f88047 0x123c2b389c91442 0x129c3e44041899a 0x8c02d80550082)))) (q (w 0x123c26684cb0fae 0x116428385050e5e 0x15bc2b285bf086e 0x18d4400802d0ada) (w 0x1ff431f87e30296 0x754103801f03b6 0x1d2c016856d0ade 0x3f)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,37480722140567033904218156),(3,140204712976574),(4,8412530502476195242009),(5,387322213545590788),(7,1053962173398220933),(8,1053962173398220935),(9,1053962173398220947),(10,657604719426961424),(15,1925272),(20,8560316189677488537798),(22,1925297),(23,9335097462319832539309),(24,8670784948096169680929),(25,604186074354943536044875022504),(31,151043193563002863555249766407),(37,72241878047170970334658756),(40,140204243083462),(49,885524789128048197636),(53,8560118009301034016903),(65,932341890627543180),(73,113260906021007),(78,999903582626250887),(79,1013423728363954336),(80,8191282198221545406598),(83,9408947493957793226929),(84,127008023109777),(97,128655813984433),(99,16980222145),(109,135252883783861),(121,3468379737510098706453),(123,1148553160413692070),(135,972878685320454277),(139,1126021967399051411),(153,1004423675800354956),(155,67405289081771745413832844),(185,60480052568102),(186,56631627014151),(194,2576175538225075449395465706487852),(195,10773348923201055662084),(196,10773348927599370608644),(208,8560257638483614703761),(209,572010485164728400),(212,262474420308376188456381071364),(214,1324083581899038726),(215,1324114368627269638),(217,1108012515215138985),(225,4649056922773817245740),(226,68725651415117),(238,1153052362330136752),(240,16510623959),(242,15772336213),(249,127005942497455),(251,140200686092337),(252,1153060608197230779),(255,1071984270167023791),(256,1806001728584532012),(261,968375085223280776),(275,810740302977540228),(277,70730351792704423048978580),(290,1026917481862799460),(293,1040455223679320279),(295,1076482369484349600),(296,1071953480082833553),(306,572025876515348512),(309,1053948428160475281),(321,1643872141999194156),(323,1148555356550946997),(335,9335178535360133824573),(336,846777897163456660),(337,468429892288323589),(341,5192923326925279062998908862267552),(344,12752191654),(348,382835107532316694),(357,57181383139373),(363,9298023808193998979227),(366,1108019663919866011),(367,1580821749363753036),(368,1108016365720871127),(380,32039855021076693526347794),(381,128655814009006),(383,128655545508014),(384,307041169708493863709477290060),(385,139103925936302),(386,140202632290485),(396,463926292795170823),(402,174830805057599),(403,88515048620080),(404,9408947493957323702462),(405,60480052076582),(406,128655814025388),(407,1148546560793501868),(415,140203437580460),(434,9445881521099197178046),(435,129201005666397),(441,563003286044188704),(442,108311694327940),(443,109411205955716),(444,124804368744580),(449,3689691126247949647876),(454,69826371133527),(459,3763487110841554223108),(466,999917878962151559),(468,1035945575865442438),(476,1099008066820260036),(477,382835107062530056),(491,15089914069593136472110),(494,1837526928123871308),(496,112709740839044),(497,3320801289016369528836),(498,113809252466820),(500,120406322233476),(502,15503966423),(505,53332622811168),(511,8781713156154913759408),(513,1153052362061488304),(516,1153060608667254972),(521,57181517520975),(527,38387453479846891496267846),(528,1153051262550024368),(531,1144045712428376238),(532,633896030576569881606447734944),(533,9408911461862038323398),(563,108312969494662),(564,1058474009563668521),(565,69825498570784),(567,1044943978355630216),(584,141304223744064),(587,9076897086833824587954),(600,2150158271677774314968939657306158),(612,14610298741271156154444),(618,9076766467043145515040),(625,9445881507354093674656),(635,9371954918370892693659),(638,1148557008905683125),(648,1153045214564942040),(659,1148553159809441980),(662,1062977070777794724),(665,131401304367238),(676,1148545463832068262),(684,127008962699433),(701,1639370194458083372),(702,1639378441399271468),(712,1135037413527748780),(716,1648378493358686254),(717,1648386740299874350),(726,1144045712428351662),(728,631425893670531656723845333176),(729,8634058129426028748932),(730,1108004270018715783),(731,69825901371471),(772,140204712845502),(773,32040371606475249795301392),(778,46733271146521),(780,1098984424098644121),(791,1153061708313116862),(792,125355601207437),(795,140204712927454),(804,213856219611140),(805,869298094524989600),(806,216055242866692),(807,218254266122244),(808,9445602263833211363488),(809,1751958533056086060),(810,222652312633348),(811,3318039),(812,224851335888900),(813,99516138291347),(814,436884902143983641),(815,140203236565207),(816,3252489),(817,3318025),(818,32947139744651717431099436),(819,68726255132717),(820,3350799),(821,3837107435808439205893),(822,1026940575633997924),(823,68725651152941),(824,141295700901952),(825,140204712566957),(826,2576128491365168170659189591752748),(827,139104663273524),(829,3219749),(830,3252517),(832,3350821),(834,3252519),(835,3285287),(837,3350823),(838,1769972931565568044),(839,1751958535203831884),(840,1783483730447679532),(841,1769972933713313868),(842,1819512527466643500),(843,1842030525603495980),(844,1148555359436914878),(846,1148557009576755388),(847,981902380337037398),(849,1837529677708247086),(853,3350845),(856,3350847),(857,129202415255684),(859,3837377657284981891077),(861,9334899274795613192337),(862,3318085),(863,571992890025566240),(864,1843415),(866,3252551),(867,3318087),(869,1806001730732277836),(870,1824016129241759820),(872,123709958054086),(874,1769964137351905298),(875,3911115112128344326160),(876,14905446628855839596585),(878,1139515171947372722),(879,3318097),(881,9335106471166140186769),(882,9408668237784204836896),(883,3219821),(884,3318109),(885,32040076413534074370113612),(886,9076870068535266050214),(887,3318111),(889,70729281737446155435212953),(891,80273342496875),(892,756685010740740136),(894,1026900988382969956),(898,80273342496852),(899,1765480330611507246),(901,864771401797632064),(904,1134987379439861884),(905,1143994578694602878),(906,963850593599782998),(908,9408708776786176376977),(912,1053969319149895852),(922,125909182128261),(926,684627416702812184),(936,140204712960181),(937,59380540940324),(938,70124486732196270763475077),(939,1035908187637710950),(940,118758598451348),(941,68726255427661),(942,1153050160420790432),(943,139103322210457),(944,140203236368577),(945,127008962699430),(946,16980385945),(947,77078356160948071067795645),(948,572008834085134369),(951,1008886589873487968),(962,810728206269186100),(972,4685909895569302102077),(982,55528894308372),(983,55529364168745),(984,604183655912805809705442287764),(985,4685909894469454929945),(986,1044962122311188649),(987,9445804950009323200717),(988,9408893424370630099113),(989,1013428676703101064),(990,257522056869069612493459275812),(1012,126459138875433),(1026,101167217877125),(1027,135252682408117),(1028,779213455983067284),(1029,1071984270166614182),(1030,1053966021554659518),(1031,140202632478935),(1032,846776246486589580),(1033,122060287959247),(1034,15101255887),(1035,130300450209876),(1036,9445872512251077689564),(1037,981897982156210240),(1038,38085074455495893823635532),(1039,76473561164711435246616748),(1040,9445881512302634320044),(1041,119307280056404),(1042,119307280056406),(1043,17114267814),(1044,17114267826),(1045,9335151507164830122180),(1046,15503917271),(1047,135255031472281),(1049,9445881522748867313852),(1050,1925216),(1051,122060287959175),(1052,104463940657294),(1053,9113790554088039424148),(1055,101165338624136),(1056,101167217713288),(1057,1053948428160475305),(1058,9445602263833815359648),(1059,869295893421129864),(1060,563003285440045109),(1061,436884902009765913),(1062,56631627399206),(1063,1153060608197492924),(1064,32039854985043497118449708),(1065,633901773084911518939671339176),(1066,118210855846020),(1067,135252279705663),(1068,9445872513898734166197),(1069,9445872513900343959613),(1070,140200484733106),(1071,9076856534643485229188),(1072,140754468692149),(1073,633901773675270397285614624942),(1074,855787843787800717),(1075,84122639433780),(1076,8560316189676816892036),(1077,1053947328648847525),(1078,1153060607593390268),(1079,140754468577468),(1080,135254427492487),(1081,1212563),(1082,1040440927678963844),(1083,1071984270166769830),(1084,139100570427540),(1085,104465954103465),(1086,9297843613625530097688),(1087,14429986997),(1088,123709555400902),(1089,1139532766281162906),(1090,1144045712428294318),(1091,1153060608667254963),(1092,9445872504002324045993),(1093,135254830145689),(1094,118209849475238),(1095,9445872482560236716185),(1096,968361891083747473),(1097,129207045922965),(1098,648564530192195625),(1099,9076897086833690108082),(1100,1652879343401680972),(1101,33551602663466231273193518),(1102,2576140874392781259207890914779199),(1104,9408979016955356438709),(1105,3911092592480805240836),(1106,9445881522749001416894),(1107,1139539361270243502),(1108,15905824828),(1109,32040223973969267557703684),(1110,17181958379),(1111,16980336855),(1112,76473561146694288360972484),(1113,9076897091229387759764),(1114,1126034062765211835),(1115,139100570427539),(1116,3837377660034230853670),(1117,127005942497449),(1118,139100570427525),(1119,9445872504003465158832),(1120,1153050160420815008),(1121,77380034150470326601253037),(1122,1153052362061512877),(1123,633901471222454571343560704204),(1124,140204578291884),(1125,562985691106377760),(1126,9445872500154570481824),(1127,1153050160420815024),(1128,114905475416096),(1129,15905824860),(1130,633901471222454571343560442028),(1131,122058542899360),(1132,1153027620231151761),(1133,184665178586136593),(1134,68725651284021),(1135,1071984268622536753),(1136,68725651382341),(1137,9445746397716005191887),(1138,81919790981188),(1139,1098981675520925860),(1140,7084360464604760604712),(1141,137453853442267),(1142,17114562779),(1143,936845489248239752),(1144,9002839869819446468756),(1145,46732801245209),(1146,8707709976289488437393),(1147,8117414157133011886213),(1148,9335097462319832473764),(1150,15503909017),(1151,122606351818844),(1152,8302025743849005645984),(1153,1126004373065261210),(1154,9445881522749001547966),(1155,1108013067185963183),(1156,140204243247199),(1157,238708374114467845),(1158,7674638263316085088398),(1159,7674624745369370738828),(1160,1148553160883421371),(1161,9335106467317849456785),(1162,104464343261326),(1163,118759605084308),(1164,999887088206897294),(1165,17114341557),(1166,292766963879641105),(1167,8560262142083107856517),(1168,129208187412649),(1169,7674638264415596716168),(1170,76473118406819921060741296),(1171,8117414164280642797713),(1172,1148549312122667180),(1173,38387490413869084560539692),(1174,14497276102),(1175,9445872510600199241907),(1176,140754603163873),(1177,1153061707843215536),(1178,90716689440836),(1179,1107994922089595015),(1180,262473817100029646078455365636),(1181,77380587570815734638149801),(1183,9445786914167585177760),(1184,7932820611757857275957),(1185,9445746394417134690464),(1186,135252279705639),(1187,68725181653069),(1188,14832083004),(1189,9445872513900345041084),(1190,9445602261634255282336),(1191,1126004373065261234),(1192,1153060609606852796),(1193,1108009217888542918),(1194,1148541614534877382),(1195,15053020599040051159118),(1196,463926291520200745),(1197,1107986675349397639),(1198,127005942497415),(1199,9261364533069014925476),(1200,999903582626250897),(1201,936845490254913671),(1202,1031425481885761669),(1203,9445881521099733713007),(1204,135252279730351),(1205,127006345199797),(1206,140202833805527),(1208,12348547111),(1209,122058140147872),(1210,1153027619828392096),(1211,1148546560189440172),(1212,8117414159882596286597),(1213,17114243225),(1214,1071978770998018193),(1215,1153060608197533877),(1216,118210252128422),(1217,1139539361538744494),(1218,9445881518900173586611),(1219,9076870068535266418886),(1220,12953518246),(1221,9445881518899099844780),(1222,17114267829),(1223,77380587570812985120686244),(1224,8634058124478226407589),(1225,532369834048249402894339637383),(1226,16040058942),(1229,55528894136325),(1230,752158315597078564),(1231,752191854459879465),(1232,37480611392548597437677612),(1233,135255434182871),(1234,9334975842585475760268),(1235,792721505079361671),(1236,69825498669118),(1237,815233455163998292),(1238,3837386660635610390535),(1239,7674638256168252850309),(1240,9408852909568585629841),(1241,1482899),(1242,9445872504002324045969),(1243,118210453553333),(1244,53332488609824),(1245,572010485097603104),(1246,1153060606586691772),(1247,633902378211985201893505482950),(1248,1153061709319692478),(1249,9445881522747390746814),(1250,9408965512754617835710),(1251,14942434715138039472204),(1252,14610393321811267543116),(1253,1108013067185807526),(1254,140204712845505),(1255,122609975935060),(1256,1004420928095387712),(1257,436899746557460497),(1258,77380587633871627382005948),(1259,436895898266763281),(1260,936845490254913669),(1262,7674633752568625479820),(1263,562985690770808864),(1264,140754603188446),(1265,127008492945623),(1266,1148557009576804530),(1267,71032361724561154517442709),(1269,10805051408),(1270,563003285440167968),(1271,16912310332),(1272,1153027619828400288),(1273,14314961665113761153068),(1274,57181517045767),(1275,121502545084448),(1276,118761685901510),(1277,8523227183),(1278,69825296998447),(1279,32038895664264827462058000),(1280,9408979019154983493822),(1281,9445795929612371353662),(1282,12818833502),(1283,9445881521099733713071),(1284,936844940499099788),(1285,3837386673831494934560),(1286,1098981675319459988),(1287,468430992605569056),(1288,10773348927599706152964),(1289,14899929286),(1290,4575283472122610548780),(1291,1468220762757849127),(1292,4021840609817492029444),(1293,292766964148019217),(1294,743151115872550920),(1295,140203236540631),(1296,20605184100368234123130370946324545540),(1297,454914145603756037),(1298,127006345150630),(1299,139101174407316),(1300,3099287203109908037636),(1302,1148557008100319422),(1303,1071983716719779985),(1304,8523702366),(1305,57181383303245),(1306,1148557009711120606),(1307,1319612968828518444),(1308,68726725025845),(1309,1153045214564819104),(1310,1139542110049312935),(1311,106115020226720),(1312,84023517487858735846146057),(1314,8389484636),(1315,1153045214162182304),(1316,57181517258799),(1317,9445881522748464644268),(1318,68725651284027),(1319,38085074455493694733271116),(1320,1153060609606852828),(1321,8412679160296561352741),(1322,382828510462550021),(1323,1004420927289540672),(1324,1071984268623061157),(1325,32038674249289998237229062),(1326,756689958543065128),(1327,1837514832556367876),(1328,139101174407332),(1329,1148546563343655089),(1330,9445701345220748083264),(1331,9445777926760882086064),(1332,1135029716073300092),(1333,9445881511203122577584),(1334,69825297129531),(1335,50780529785106249844572200),(1336,140204712845487),(1337,9445881489759759958192),(1338,7674638263316085088392),(1339,9003056068993060610221),(1340,68725986992188),(1341,1008926177124515936),(1342,756688860038086696),(1343,69825297260623),(1344,9003074085041173471396),(1345,815243901531111464),(1346,1153061707843354814),(1347,12752191527),(1348,1153060608801571021),(1349,1139532215585275928),(1350,563000535318634528),(1351,1153045214564901024),(1352,140752589611168),(1353,15101255873),(1354,1153061707239112879),(1355,1153045214564942039),(1356,9445872504003733618864),(1357,9076870068535266394319),(1358,1153061709118496990),(1359,1071984270166999255),(1360,1153061707440578750),(1361,1153060608667254977),(1362,972878685924434068),(1363,140754602811582),(1364,123709958095064),(1365,135252078354585),(1366,118757524668561),(1367,292768063391268881),(1368,9445746397716005126337),(1369,9335151507164830122148),(1370,1098981675319500964),(1372,8302034753247350726816),(1373,1153061707440644256),(1374,1153045214564941984),(1375,9445795942808658911401),(1376,184665178586120209),(1377,99516138332307),(1378,77380661308244735987212496),(1379,1153052362330136784),(1380,9445804952206936891567),(1381,1648378493358686257),(1382,8302025743848535875744),(1383,1153061706366836926),(1384,8560262142083242205337),(1385,1071984270166909094),(1386,1013431976446263501),(1387,68723839246372),(1388,923334691372802184),(1389,604186074354943536038498705433),(1390,1107989974287269927),(1391,1153051262549876912),(1392,1062977070777794597),(1393,135254628827351),(1394,135252279607443),(1395,1044958823105200264),(1396,972878685320454279),(1397,1013428675763445908),(1398,17114218662),(1399,1139536614907412668),(1400,1139539361538506905),(1401,140204712960220),(1402,140204511707358),(1403,140200686059686),(1405,14899937495),(1406,9335178535360133562461),(1407,1031425481885646996),(1408,972878685924491417),(1409,123707407409300),(1410,1787985130246430726),(1411,69825498636350),(1412,562985691710398496),(1413,119860593524820),(1414,1148546559988080785),(1415,84122639843412),(1416,9003069581441411481768),(1417,1040435979876712614),(1418,10847153946332009660422),(1419,9076870067985376362662),(1420,139104060408001),(1421,981897982155882520),(1423,68725651185709),(1424,828750302635262097),(1425,68726725238869),(1426,972878685320454291),(1427,828750302635163781),(1428,7969889740290744451206)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749052,get4 s2749052 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749052 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2402011c31d0c41 0x17a417040418906 0x2be22b850e815b 0x75607580ed0cb1) (w 0x201a0edc2e90c01 0x2a7c3fa41df857e 0x8264568800840f 0x27c213ac14b1611)) (q (w 0x179c48442e18586 0xa5a1d8c4cb1002 0xc7434a43bf85c6 0xc1c1b443e7863e) (w 0x2a8a1fec31b07d7 0x6b2262c643097a 0xf0c42045238d16 0x279c3d843c3803e))) (q (q (w 0xa1416085610786 0x53439743c3803e 0x20d421b84590a0a 0x16fc0a783c28acf) (w 0xb42b6856f0ace 0x177c00f88350996 0x20d440084f90c8e 0x159c2e043c38696)) (q (w 0x15b42b783c30b73 0x20d440084cb005a 0xb41fe86228787 0x1e9c0ac801f0592) (w 0x2004265801f0786 0x159c2df43c3906a 0x1ae61a7829487fb 0xbac3e489bb1429)))) (q (q (q (w 0x96c00246cf906a 0x1ae450786cf06b6 0x1d4c1fc8a6d063e 0x15843f6895902fe) (w 0x159c2df855b0fea 0x15b42b7802d0996 0x20d42658623106a 0xf0c3c988010bf6)) (q (w 0x191c2dc40058efa 0xb42b6856f000a 0x20d440084cb09f2 0x15941fe40058696) (w 0xf0e016856d0ade 0x200400288350996 0x194c35082f4800b 0x1ff41b3860285eb))) (q (q (w 0xda41b882e30c82 0x7c1628835005a 0xff632087fc86cf 0x7c0ac833306cd) (w 0x2c42002c0050f4e 0x11a42df43678bba 0xb42b6856f0ace 0x1ff417688350762)) (q (w 0x186c104877d0c6a 0x1400f897b0f26 0x20d41d883c30f4e 0x186c104863d0f4e) (w 0x12ac4e94005800a 0x8ec11f85388413 0x1c44d986b28787 0xc4082872f0092))))) (q (q (q (q (w 0x20d400f8145029a 0x11a643c87fc8063 0xadc18d803106ad 0x7c14282c1100e) (w 0x16e600287d70bda 0x1acc06580750415 0xac414681b5052e 0x191a105c2c7056a)) (q (w 0x15b42b785bd06ce 0x158441a84f9005a 0x16e43c9817f0fda 0x1e4c14a87a70efa) (w 0x15cc4e287a70b72 0x143eb85ed0ade 0x17b400f820b0636 0x16e43c980050fae))) (q (q (w 0x1a62105c7a70636 0x250400f436789e6 0x1cbc0a280050fae 0x82c41a8357029a) (w 0x82e3d385b90f26 0x14ac24383ad08fd 0x5dc0bf87ed0a62 0x7c2b8856d052a)) (q (w 0x1e4c2e680050fae 0x17b416289b7056a 0x82c00287d7003e 0x5141f543ad8efa) (w 0xfae00f82c9005a 0x1f242e084a907f9 0xfac2818505086e 0x20d4016856d0ade)))) (q (q (q (w 0xff618d83ac87d7 0xfae105831b07d5 0x1d414b80cb108d 0x17b415881b510be) (w 0xb3400287d70636 0x1e4c105801f07fa 0x121c55243eb87d6 0x14c6243810887fb)) (q (w 0xeb419a86231001 0x217a1d6c3eb0416 0xb3415881b501c6 0xfae19985ed003e) (w 0x6d442f8075108d 0x7c16685ed0562 0x143eb83eb0666 0x11a203ac20b075a))) (q (q (w 0xc428184a901ca 0xa1416087c9056e 0xc641a801f0bda 0x5140a688910e5d) (w 0x1e4a105c835003e 0xc600287d70062 0x28521d6c893003d 0x1fd40bf8753141e)) (q (w 0x185c2ee88fd0fda 0x140c1f9849f0942 0x7c2b685730416 0xbac17180050fae) (w 0x1d43e482ed0ffa 0x1f5c1d68031106a 0xc63d3877d000a 0x82e00283ad0fad)))))) (q (q (q (q (q (w 0x82c00f84870eb1 0xc601880050fae 0xb416281530c95 0xc403a82e3003e) (w 0x1d621b83c68063 0x82e0a984871601 0x7c1d6c48715f5 0xc426180050fae)) (q (w 0xc60a68aae800b 0x159a1f5c5dd0a55 0x16fc54f87d70762 0x15bc3be85510fea) (w 0x152c01685710ada 0x1f5a234c835000a 0x1acc1d880dd07fa 0x1cbc0ca814d0a0a))) (q (q (w 0x20421b845903de 0x1fd42a687ed0b7e 0x15bc163892100d6 0x152c00f802d0ada) (w 0xb62348835000a 0x81a035c0d90c9d 0x152c2b8856f0aa2 0xb341054005800a)) (q (w 0x79400f80050efa 0x163e4802d0f4e 0x7e02c80ed01f5 0x74a016c4e70c6d) (w 0x91c0df41e5804a 0xd1c103c143009a 0x252a105c15515da 0x82a1d8c63f062a)))) (q (q (q (w 0x106c30f420b89ce 0xd1c31d862e87fb 0x1a234c59d09ce 0x28cc2834567868e) (w 0x18022b7c9570adb 0x12ec40d45718af2 0x12f455e4573896a 0x25fa2dcc16d0c86)) (q (w 0xa14576462f8c7e 0x192e4ab85028c6f 0x1eaa31bc6370f55 0x1427e46b393c2) (w 0x73c50881d08d73 0xe0e00e83828d9f 0x149e293830b1315 0xa6a369c63913c1))) (q (q (w 0xaea0c1c2eb0306 0xdbc2e788630ca2 0x142ee86430c26 0x1ac635883208ca3) (w 0x15c2370c1bd1449 0xb044b5470985de 0x1d2e22a83c48e5f 0x15842e247598ab6)) (q (w 0xb0443c477d8afe 0x6240e6479381ca 0x1ec61628af68f4f 0x7923e4cb050d21) (w 0xcd415a41e5803a 0x6f42a347d7858a 0x1f8e50282b4837b 0xcb415a47ed8b9e))))) (q (q (q (q (w 0x6433547f5800a 0x6401081d28cd7 0x86160874c8033 0x1a423fec7930e9d) (w 0x17fc3fd480184ae 0xbac14d481b8ad2 0x8540e9483182f2 0x19442ee892e906b)) (q (w 0x14162893e8ca3 0x2bc20b7c64302de 0xc3c0b7483d800a 0x2106169862282df) (w 0x15542ce85190855 0x1f5e2f387d6908f 0xcfa42fc0051495 0x974400433f800a))) (q (q (w 0x8d403181ce84bb 0x18e327869104ba 0x73211ac2e90529 0xa82031c1a900c6) (w 0x18d44f0425d8592 0x50c21986328593 0x20060aa8abc8867 0x218e31f86410f3d)) (q (w 0xd92113c02b044d 0xfe42bd48918b3a 0x14642ce8b169127 0x13f43ff489f8bc6) (w 0x22b631f878a89fb 0x1d0a27ec00509f9 0x175429448fb92f6 0x1cec4bd87aa9203)))) (q (q (q (w 0x24862aa85289213 0x2482497c2190399 0x1419749218a32 0x836002820c865f) (w 0xcb2214c0050851 0x14390432d800a 0x22ce00288b28e43 0x2352467c005119d)) (q (w 0x1418148d5800a 0xbfe00282fe8607 0x203217dc00505f5 0x14463480d800a) (w 0x20860028820918f 0x21aa3aec0050eb9 0x144c1486b800a 0x229e00288a6927b))) (q (q (w 0x3a49fc00512ed 0x14155400f800a 0x9ae002826a8557 0x4a008c0050021) (w 0x143714013800a 0x228600288a08dc7 0x16c2053c005014d 0x1406145b1800a)) (q (w 0x25060028a628187 0x16ca460c0051181 0x1448945b3800a 0x210e00288429227) (w 0x2c3249dc0051275 0x1440f494b800a 0x8ae002822a903f 0x2642379c0050de5))))))) (q (q (q (q (q (q (w 0x143b3496f800a 0x1600287b88ecf 0x1f9a3dcc6450eb9 0x1e1247dc78b11f6) (w 0x8ec3104977801e 0x194c4f9497f847a 0xa7e14f835a9307 0x6ec13785a104a1)) (q (w 0x4c008875684a3 0xd1c5894991801e 0xb8613e82e0932f 0x25da3dcc1610f71) (w 0x14aa4bbc0130022 0xd1c00249998b06 0x262e19f898a936f 0x4c37c49c58bce))) (q (q (w 0x210c4a649d3801e 0xbf642282fd127a 0xd241dc5c71075 0x15941e44843810a) (w 0xb941758694929b 0x1d0c06b878a93b7 0x122404087ba93cf 0x27a631f85128f77)) (q (w 0x10824f9c1550a25 0x12dc53d4a2b8aca 0xc0c2c3886f0812 0xd1431a833f0b46) (w 0x292e17588509487 0x27610683490139 0x832531c05501f9 0x83254fc26904e6)))) (q (q (q (w 0x4c409580890226 0x64c55a4aa38606 0xcf41064aa58bc2 0x5b417e4aaf8686) (w 0x9c40024ab58586 0x1d2002c33506d6 0x164c29b407580a6 0x2bc62d285c0956f)) (q (w 0x102257bc4590e39 0x4441154af9844a 0x384074873c8457 0x2c1608887849603) (w 0x2c2622a85650b85 0x22ea4e9c01113a5 0x17643da4b0d850a 0x832588c55f1176))) (q (q (w 0x190c55a4b178362 0x33c06a8658956b 0x846108835a963b 0x3fa1d8c5df0761) (w 0x2b2c1aa4b2b8296 0x11142894b2d8c42 0x19144604b2f8c7e 0x2abc46b820c9183)) (q (w 0x2cce4fd83549663 0xc82460c1551181 0x2c42190c68d0d5a 0xcf4435487590ea) (w 0xa5c10b818690d7 0x2cd6061836e9623 0x69c0db85390fe5 0xe1c1e34b378ad6))))) (q (q (q (q (w 0x8744c143c78892 0x23e259cc23f1307 0x16842a24b3b831e 0x8344648286967b) (w 0x2cfe2728b2e850f 0x8325a0c63f14a1 0xbfc1504b438b1a 0x12ec0094b4581ca)) (q (w 0xec32a4b47896a 0x2d2e25e85109693 0x2d362c083850a59 0x2d3e25984b912ed) (w 0x10f2599c31f1665 0x24dc1bb4b51829a 0x12b42528850926f 0xa0e141857a96a7))) (q (q (w 0xaea1a0c34111ad 0x112c2e248d78686 0xa2c494880a96ab 0xbac0c349299626) (w 0x8325abc2970532 0xaec2ec828b167a 0x183a59ec5eb155e 0x17742c583851202)) (q (w 0x1616180049203 0xa5a5acc1110259 0xcb41b6485b90b6 0x21160a9884496b7) (w 0x17bc315842f1149 0x236e0a488da914b 0x21da5aec1491581 0x161c1974b5f8b3e)))) (q (q (q (w 0x1c2c3833e96c3 0x2d962cf85c296c7 0x2d9e1b7894f0185 0x412593c077164d) (w 0x2d842de4b6980da 0x2d864a0859d000e 0x2dae1c4819d0a5d 0x30c1c28adf12dd)) (q (w 0x25be29585290be2 0x2b7e3ba85530fb9 0x25ba559c5dd1565 0x17744a881f90baa) (w 0x16ac500496f8afe 0x2db62a987449403 0x2dbe3c685530ed5 0x25d25b8c32d0e41))) (q (q (w 0x17cc481497582b2 0xcbc50049038226 0x25ba500c93d061a 0x11543be496f8ac2) (w 0x211616188448efb 0x2d7a0fcc1f90185 0x222459e4b5f8736 0xe14458488988aa)) (q (w 0x2d962208b649163 0x832586c2bf1619 0x9bc4914b738b0e 0x2dd626d800e9247) (w 0x1272376c5eb0dd9 0x2a6a08cc5c90232 0x169442f4a9b8b3e 0x14825bbc303062e)))))) (q (q (q (q (q (w 0x2abc543454f8a9e 0x87c2954a87839a 0x12dc30b4b798066 0x2abc0a14b7b8be2) (w 0x2a062aa8a8096fb 0x1c825bfc4430169 0x10e42824b81955e 0x1840a380fe9707)) (q (w 0x2d0e2f98b42970b 0x10225c3c05901f9 0x2d0e18186131686 0x23e246bc1bb11ad) (w 0x2d0a47cc58d15f2 0x16ac0ff4af9897a 0x1134045840e8b57 0x2e262c58385097e))) (q (q (w 0x23da5c5c1790529 0x17ac46b48f781c6 0x92e241824a91af 0x2d7a5a6c5611699) (w 0x18fc45f4b5f8ab6 0x2dae2f08b6a917f 0x241a3bec63f0ef9 0x156c54d49078bd6)) (q (w 0x228627988a09537 0xa1a5c6c5e90901 0xb0c17e428785fe 0x2d8631e8b6085fb) (w 0x2d0a5bbc63516ed 0x177457c4b438bba 0x24963be892495f3 0x149a3f6c5d70fd9)))) (q (q (q (w 0x18e400245278676 0xe0e01e8382800b 0x8aa5b8c2c516e1 0x18f4293422b81ba) (w 0xc5425e88528a4f 0x2e3e0ad8a4690a7 0x184c20485f316e5 0x169c2e14b918606)) (q (w 0x9341274b938882 0x173c2eb82ba849f 0x2e5e2ea8616972b 0x15844154b99893e) (w 0x2abc4b08b309057 0x27564ea883292c3 0xa625cdc115027d 0x26c5bf4b9d82fa))) (q (q (w 0x1ddc2a6877896ff 0x15443ef4b9f8fd2 0x2db439b4ba18eea 0x18d45bb895096db) (w 0x10fc5664ba38bde 0x17442ec82b4959b 0x2a041128032974b 0x15343c74ba78a32)) (q (w 0xc6c3124ba98f1a 0x23442e24bab8576 0x1d1a5d6c35b04a6 0x21e25d7c7450a9a) (w 0x172c30948799602 0x11ac44e4bb18baa 0xd6244ec6230c3e 0xf9c1ab4bb387ce))))) (q (q (q (q (w 0x6be01d81ae976b 0x2bba5dbc5f10c1d 0x2bbe2aa857f174e 0x1ace26184cb0d65) (w 0x170a0b4c16913e1 0x1b8c140893d0b42 0x2e9e2b387cc93e3 0x132c53686d91765)) (q (w 0x11743e38ba70caa 0x20c402f80eb1767 0x2ee600f80ff01f2 0x1c7422c89b51701) (w 0x1dc45dc855b16ba 0x26d622e834b059e 0x27c2359c6b30a05 0x1b4c3998bb98ab6))) (q (q (w 0x141c26184cb086e 0x1ace3598b5d0a06 0x2e0428c855711f1 0x1e0c16787ad0f42) (w 0x1ccc22c8bb891f3 0x1c8a5dcc333000e 0x10dc22e855b13e2 0x2d745dc84cb0a0a)) (q (w 0x26d4359849f11f2 0x1e6a359c45d0ee2 0x26d60a588f988ba 0xc3c1b7890304d5) (w 0x11744f8c3330e46 0x2e44136836e9773 0x2ee44da4bbb861e 0x1ace3598149028a)))) (q (q (q (w 0x1e1c3cd88311765 0x3ac07f805f003e 0x1b6200fc45d01f2 0x11743b84bb985ca) (w 0x1acc320801f177b 0x7c32089b4803f 0x117439f401f8d66 0x1afa00fc01f0d67)) (q (w 0x18fc3e049b584aa 0x2f060f98302977f 0x13945e1c09b0285 0x12cc25c8b0a978b) (w 0x1f0c2ee8aee978f 0x1dc43c384bd0f5a 0x2bbe22e87c108ba 0x26c0a184250175))) (q (q (w 0x7e00f8aee9793 0x2222121c2430419 0x8a40f34889836e 0x175c1b0832d0c22) (w 0x6dc16188bb0562 0xc7c525422985fa 0x118c311829708d6 0xd862658a6d07e6)) (q (w 0x2784261885b0a05 0x52c1b087cd0bde 0x1f1c3c387c10f36 0x52c1b0485b88ba) (w 0x11743e387c1174e 0x132c518836093c3 0xfcc231889c86c3 0x1e2c3cb814b0996)))))))) (q (q (q (q (q (q (q (w 0x14d431a89e10f22 0x202c15d489d90b6 0x188c30f831b0b26 0x1244405c5eb0996) (w 0x216c44e879f036e 0x2bb43e64491803e 0x1f043cd814b06c2 0x117424885cd0cee)) (q (w 0x2af21b0c01f036e 0x2222248cb0b09b6 0xf41cb46778c7e 0xd8433b801e872f) (w 0x24ec2c2849086c3 0x19de0aa8bc70c7e 0xd8242dc9db052d 0x8a21b0c01f0abe))) (q (q (w 0xb0c45d83bf0b9a 0x280400242298c82 0x1e2c4058796800b 0x1455a81b70452) (w 0x1600f83610abe 0x1aca00fc2590cb9 0x157c4054005800a 0x84414d4229836e)) (q (w 0x175c512421185d6 0x6ec5c84361940a 0x55459f8676877f 0x221c5e0455f88ba) (w 0x2cfc248858510de 0x12f40aa855f059e 0x2e02248c45d0f82 0xefc1b08613062e)))) (q (q (q (w 0x2abc4a743618996 0xc0c2048587041a 0xd842e485cd03e6 0x140c24f8229059e) (w 0x1244265879b0296 0x11745df41f388ba 0x106c1cb41f383e6 0x34c07a84750c3e)) (q (w 0x2eca07ac4cb019a 0x3f40768b81041e 0x1e6c3b8814b01ea 0x11740f98229059e) (w 0x1406680d30a6a 0x103454d8b0a81eb 0x2ec409581310936 0x12f40b684c50b72))) (q (q (w 0x154c29041f3861e 0x17ec2ba881702fe 0x5244f8422988ba 0x2c6424f8503028a) (w 0x132c42287710452 0x17ac18781f30f82 0x3d400280cb08ba 0x2e1a002c0f50c82)) (q (w 0x143c340f581da 0xc7436c400588ba 0x21ba0f9c35b06ae 0x54c5dd422996ee) (w 0x2e9a1b0c6410666 0x1e1a002c00508ba 0x1439f439788ba 0x544551400588ba))))) (q (q (q (q (w 0x2d604b80b4877f 0x1a8a20dc15b0a1d 0x56441e44918d2e 0x16e613080188abf) (w 0xac233bc5dd1501 0x25140b946a3837e 0x4ec27b81429017 0x1d9a27bc0991792)) (q (w 0x2942197c30d065e 0x136454e47678be2 0x211619d8aa6907b 0x9f419782c314e5) (w 0x130c23a432f8bce 0x11ac2318300910f 0x141428183f30603 0x22762ad8b649113))) (q (q (w 0x25d245dc26f0419 0x804357493b858a 0xfcc18085048403 0x1be2180c14b0f66) (w 0x25160a889d912c6 0x25d6265845d1111 0x7524f0c0670209 0x17c48541d580be)) (q (w 0x27c651887fe9217 0x1402500c0cb0f59 0x1662512c50316a2 0x1ad22ccc61f047e) (w 0x9bc27b46498c92 0x1ffc00387f289ef 0x292e3208abe8d6b 0x254424f82e31759)))) (q (q (q (w 0x15fc2f78af30c6a 0x34c066865894e7 0x2a8e1658a1a9503 0x1e92197c639065d) (w 0x15343d046398da6 0x165c3104abf8f46 0xac0cf4aef863e 0x2b060a28ac08057)) (q (w 0x2c66220844b001d 0xe4e076839308e9 0x2682057c16b015d 0x9441df44758596) (w 0x2d46241847884a3 0x230c1064b8789be 0x17d42fb89070a86 0x16744a083650baa))) (q (q (w 0x1f1a5d3c3350c7a 0x1fec40dc81b0952 0x287a35ac6b5175b 0x1fcc31d8a9d0baa) (w 0x1ad25d8c7ff09be 0x1ffc5d887e1068e 0x154429b46b58faa 0x2ece241896c9763)) (q (w 0x1ffc3d283350b61 0x2eee2a58a728b63 0x189c2c683030c21 0xac4240833f068a) (w 0x14dc29c838f034e 0x17742d8814b1776 0x17b42b58bad0bde 0x2cdc41345b18ffe)))))) (q (q (q (q (q (w 0x15a43a9817f0ef6 0xa1440546118a9a 0x16c43f586110f22 0x2ecc3f085ed0ad6) (w 0x16c63ea87ff0d6a 0x2d740608b1d0da9 0xb3a1edc3db11b6 0x141426186d309fa)) (q (w 0x6b40e083db087a 0x1b24362868b0db6 0x14e402383950d86 0xf540fe83d90a6e) (w 0x1ad43ff8bad0ad6 0x1e921eac7490b62 0x1dec3f582c314e6 0xf542a585510a9a))) (q (q (w 0x16c435a87ff175a 0x13cc31c43d58e92 0x1d245d683d50296 0x1f821eac7d50ffe) (w 0xf543f0896d0906 0xb221eac7ff0faa 0xf6e3ff83d989e6 0x1f82242c48512d9)) (q (w 0xf6c3fd84851036 0xf563ea87ff07aa 0xf6e3c88a390f49 0x27c42f684c31115) (w 0x17b441744858c36 0x16c61d1848089fb 0x28c2308c14d1239 0x15ac19546278986)))) (q (q (q (w 0x18e62cf89868657 0x2bea35ac6451561 0x189c3ea86d38906 0x215c310462787aa) (w 0x1fca36ac5ed0ad6 0xcae0d3832b1346 0xc6c261877b0576 0x1b5431089f1057e)) (q (w 0x186c3ea85ed0ad6 0xcac15846d5850a 0x15ac310831b0bda 0xcae30d89f10986) (w 0xed41d780870179 0x11f437b826b041a 0x17b4146828b0902 0x6fc2ab86e2810f))) (q (q (w 0x26449e80870576 0xb3c0ae8143012e 0x1cb43f58bad0656 0xc6c3bd8b5d0f5a) (w 0x1f1c06b856b0c42 0x186c4f884c30bda 0x1202043c7490f22 0x6dc3f9853f071e)) (q (w 0x1184005426b834e 0xe414c801b0657 0x52c1d7c0f901fe 0x1f1c06b82c30f4a) (w 0x1b5404387490f22 0xf5424286270fc2 0x9ac158453f8faa 0xc6c2f680870a7e))))) (q (q (q (q (w 0x27c4261856b0c42 0xf54242861b0daa 0x21e3ea86270fc2 0xb82135c2790419) (w 0x174c4a742e18c8a 0x12cc28844858b9e 0x14fe25988008a23 0x3fa313c2c310f5)) (q (w 0xc3420446d58072 0x135c29f46db8b0e 0x1e223ffc6430e5b 0x202e3c3880188ba) (w 0x223c1b682230659 0x1dca111c30f058a 0x1d0417e80d70f5a 0x2164405845d0fa2))) (q (q (w 0xc3c30985dd0446 0x13140b685f10966 0x1dc2111c6430ffe 0x126c17e812b1402) (w 0x1774111853f0f86 0xc3c0b686131016 0x17c425988590ffe 0x15d426242238c86)) (q (w 0xdb63e2817f0ea6 0x126e17e82bd0555 0x1f0a29fc57f0989 0x1417e877106da) (w 0x190c29f849b0f0e 0x7e41b542fd82c2 0xc243218199065a 0x214c184c2bd14c2)))) (q (q (q (w 0x73a1b6c643057a 0x11e224dc17f0aa6 0x137459744798732 0x5b4098840d1616) (w 0x1eb4065830f098a 0x1dc43c384bd0f86 0x88c17e836d0f7e 0x263c186802a8a7f)) (q (w 0xe142c5840f0812 0x238a015c6430892 0xac585830d89ba 0x88c25e84830c86) (w 0x14fc17e836d0f7e 0x289c3c4402b956a 0xbf622e80cb01ae 0x244c1558ac10e49))) (q (q (w 0x1dcc32182bd0612 0x11743a082fd156a 0x2f1434f42ab8056 0x13142c6858b065a) (w 0x18439281710446 0x1dcc3a082fd01fe 0x5c6015845d156a 0x294c3a082fd0531)) (q (w 0xaac3c48ab502e2 0x1f420b8c02b08ba 0xc3c32842bd8f5a 0x1f442c6832d097a) (w 0x5143c487730f5a 0xbf415584c502e2 0xac55a845d0e82 0x120c23c402b8c86))))))) (q (q (q (q (q (q (w 0x120c4a1417189ba 0x3c2d989528557 0x190c0b688cd0556 0xac24185ed0446) (w 0xdd42d987588057 0x44009800f1322 0x5bc01542238906 0x1a7c22e8b0a8057)) (q (w 0xaae2e3881882df 0x2e1a17ec4d70a21 0xe8c21543098bca 0x2934348436d8b52) (w 0x9e405e442b951a 0x76415a444988b2 0x7662f68aaf1302 0x3e407f80391271))) (q (q (w 0x1f438e44799446 0x211c027889e898b 0x17a41cd8638809f 0x14fe16288c08a23) (w 0xf722d4c2f11715 0x7445146398946 0x3e407f84710072 0xec01e853a803b)) (q (w 0x1b5a321c17501fa 0x12a4382465184b2 0x206622e879c8fff 0xa4417188670549) (w 0x1c8412686ec9037 0x30a376c2030376 0x51c48e47218516 0x3fc06588b290a7)))) (q (q (q (w 0xb860b082e090af 0x1f0242cc2ed052d 0x15fc33b486788ba 0x1bae1fd86ea8cef) (w 0x254216fc2df09a5 0x2ae2447c5ef0c6a 0x10b424048cd8976 0x1aa471c1430bca)) (q (w 0x10b409e406b81a2 0xf9a068c47b0142 0x285c29b442d938e 0x12a42ff49138a72) (w 0x12be23184ae923b 0x102374c6e901ae 0x177c4f2493988ae 0x2240934943850a))) (q (q (w 0x37c073871492a3 0x1c4033871492a7 0x1936066864c92db 0x2d24c3c3c31415) (w 0x261c428498f80d2 0x1fd4145820c9347 0x2dc09a80bc8feb 0x87410a835a816f)) (q (w 0x140c20a843c826b 0x53c115443d8a0e 0x4a416b81308457 0x135e26b847c85af) (w 0x29aa3acc39d0eb1 0x130c1b949e58c76 0x251c28349f18296 0x16245aa4a018952))))) (q (q (q (q (w 0xe7400287889417 0x16cc1cc800e942f 0x109420089768b67 0x38c0834a27892a) (w 0x294e25b89769463 0x22c530c4531411 0x111422789769563 0x2ad61098356889f)) (q (w 0x187a289c9490a25 0x13cc29349498b26 0x2b06390836a9573 0xbec18585a111a9) (w 0x23560a4871c8617 0x1e5c55cc5e51571 0x299a58ec45d0f12 0x24f40fc4a678896))) (q (q (w 0x10e428041f984da 0x1bec380868f138e 0x16044904b2f8af6 0x1ce4243847a9243) (w 0x1c744fb8b378292 0x10dc21f84430f16 0x108e211880b144e 0x234221fc4bd0f15)) (q (w 0x108c5294443893e 0x54c09f44238802 0x110e221878a91a3 0x110c39c814915ed) (w 0x116406844438f16 0x1e240a78487106e 0x289c24f84370346 0x130422184990f16)))) (q (q (q (w 0x222a068c4230802 0x1e5c2218a270bca 0x3463c3880101a2 0x34606884b5089d) (w 0x11ea0d1c63d1539 0xdf43c344238986 0x25dc5a789008887 0xf1417e8ba90732)) (q (w 0x1154241863f0eb2 0x202a227c80b0a96 0x130c4754499915e 0x13ac59b44c18a0a) (w 0x190449e896e9003 0x17a40d983029117 0x2ea4405839d16de 0x17c440084c08367))) (q (q (w 0x34422c8b190e3a 0xf34434878b086e 0x152c24387bb0102 0x2ea4405839d16de) (w 0x25dc2f884c08f77 0x10dc068844b0882 0x185c2d786129003 0x52c26a880a8c27)) (q (w 0x1754309887689ab 0x127c3da85cb036e 0x17a45b7854b09aa 0x1eec39c81b3073a) (w 0xa226acba91016 0x1154241844f137a 0x6cc26a878b115a 0x202c5d4839d0a96)))))) (q (q (q (q (q (w 0x113e45789768367 0x19045b28a4b0b0a 0x2dbc0d9878304fa 0x13565d4880b0a96) (w 0x135422c88d51001 0x24943c587bb0e72 0x152c0d9878304fa 0x2ea4405839d16de)) (q (w 0x11043b389768367 0x152c53385c501a2 0x25da26ac1b30afe 0x112c22087678932) (w 0x1eee509880a8f6b 0x12642d98977085e 0x6cc2bf87b50b7e 0xaea217c54b1016))) (q (q (w 0x16b41248499849a 0x22c42e885d90a32 0x1ed42df842f07be 0x17742a584d50c6a) (w 0x25da217c1b30afe 0x1e3a26ac4eb09e2 0x1dac5bc85510a32 0x22b439647b58a96)) (q (w 0x762396c80b0f16 0x7661398a9f0516 0x17742bf842f0f6a 0x2d3a0d9c80b0366) (w 0x10be4058b41102a 0x2ca20ecc1d91015 0xc6c018871d098a 0x1e2c29d81a71302)))) (q (q (q (w 0x11fc217838f073e 0x1dac40584870366 0x7e632081f8885f 0x176428c842f0f1d) (w 0x7645bc85d10baa 0x1e0c2b0857f0bba 0x2b7429c442f83f2 0x140c18d87970c3a)) (q (w 0x1ed60a5865d14e6 0x1ed43c58171169d 0xb3c129880b093e 0x14643c785d90ba2) (w 0x15fc2b085dd16f2 0x1ce40d981f90f06 0xb8c4254171885e 0x5c45a086170f16))) (q (q (w 0x15fc2ee8b790baa 0x10bc39c82530ac2 0xa7a0b8c1f90f06 0x5c20fcc57f0bba) (w 0x148c364417183b2 0x14dc29c8913008e 0x141c28184150c3a 0x1e2c0d98473093e)) (q (w 0x1e3c0e081710efa 0x2c5a0ecc80b0ab2 0x17542f98b951676 0x15fc2ee81d90c2e) (w 0x14aa0ecc31b0ac2 0xa7e2ea8b95133e 0x73434a80191691 0x83c230847103a6))))) (q (q (q (q (w 0x14ac019837b02ee 0x1dac2ee87910a52 0xeb41674033893e 0x140c2618033174a) (w 0x1dac14f81f9093e 0xc6c169831f03b2 0x29cc1ac82e30f2e 0x15fc2ee880b06b6)) (q (w 0x1e2c0d9834b0ac2 0xce3c381710efa 0x6845c488af0b65 0x52c38e873908b2) (w 0x1e2c2b0880b029a 0x93a0ecc1710efa 0x130c2df8885029e 0x7e62838503086e))) (q (q (w 0x1e142258385123d 0x130c457822b0b66 0x202c1cf84870ac2 0x27f420984b0849f) (w 0x129c1278a6d0a0a 0xe743c781f9093e 0x1e5c4dd880b0f22 0x76401981b314e6)) (q (w 0x1e1c0b8877d0f16 0x13120fcc57f0ac2 0x10dc25883cd0872 0x29b41f9850513fa) (w 0x1e4424381f90846 0x1e5c4dd80331016 0x1e2c0ec856114e6 0x7e63c381710efa)))) (q (q (q (w 0x10e438e8b89089d 0x14144fe84b10822 0x202c3c88a6d07e6 0x29cc3cb89bb0066) (w 0x1df43c581d90ac2 0x284a019c78702e2 0x130c3dd424f8986 0x16fc2c98912853f)) (q (w 0x1b1445785b30896 0x11cc3c884a71392 0x285c3c784cd1016 0x29cc3cb8033053e) (w 0x1df43c581d90366 0x15fc2b0878702e2 0x2adc2df442383f2 0x1e3c2118507086e))) (q (q (w 0xcc14f838f142e 0x15fc0d981d903f2 0x5c43be878b0ac2 0x25dc0688bb68067) (w 0x222c53385c51726 0x5c401987830c82 0xce2ee857f0ac2 0x2202068c1530f05)) (q (w 0x22c47741718906 0x23c20741d980fe 0xb2c1ad41f9870e 0x128453686750962) (w 0x13cc28185050f2e 0x14ec11e80a10986 0x1e2c0a68537141e 0xe3c0d987910082))))))))) (q (q (q (q (q (q (q (q (w 0x1e341ce878f0732 0x1e1c1f7871d0066 0x1e1408880c70f06 0x112c2c284bf03f2) (w 0x202c1cf88af0b66 0x1a4c33a87068143 0x28d2211c5030942 0xdfc28f442f8bca)) (q (w 0x26ec4e48a150c9e 0x108c261842f0f2e 0x283c4c385931546 0x1e2c39c86430a6e) (w 0x2840a28155029e 0x1e0c0fc8785017e 0x161406384bf0f0e 0x22bc2d983ef0896))) (q (q (w 0xe7c1c781b30f22 0x17ec405839d0f1e 0x28638e80330f1a 0x11542418b4f0a19) (w 0x2fe405878b115a 0xa042e183b315f5 0x164c05084590c82 0x1e3c0d9838f0a6e)) (q (w 0x202a1bfc80b073a 0xa2c15d442395f6 0x9bc13c820d067a 0xecc21144c58bda) (w 0x116426285c30767 0x164c29d81a70142 0x1e3c0d9838f0a6e 0x1302286c80b073a)))) (q (q (q (w 0x1ce41be814b0dae 0x16cc243848d0f0e 0x181c30684230a3e 0x28c3c885750b0a) (w 0x1e0c28685950142 0x164c217879706fe 0x1e341cc80bf0a6e 0x1e3c0d9838f0066)) (q (w 0x16fa051c80b073a 0x116426280a30766 0x164c29d81a70142 0x1e3c0d9838f0a6e) (w 0x7a2051c80b073a 0x1fc13f8565126a 0xdfc0d3853a86ff 0x159403f83cf06f6))) (q (q (w 0xe3c019878d0366 0x28422c839d0f1e 0xdfe40580a308ee 0x9be13781bf0989) (w 0x284405839d073e 0x2adc2e143b386fe 0xe743c7838f0366 0xecc05084591016)) (q (w 0x110c246892a879f 0x1d4c28f85b302f6 0x164c2df85750b0a 0x1e0c3cb8bb114da) (w 0xecc1e786410c6a 0xe743c7838f0366 0x1164019878d1016 0x1dac05184c30142))))) (q (q (q (q (w 0x1354051437f86fe 0x22c05b43cf9016 0x28c0508459079e 0x2861d9837f076e) (w 0x1e2c1ef84e1017d 0x10fc18640a39016 0x22b439680a312ee 0x28e405878b0906)) (q (w 0x2e44204811916e5 0xc0c4378977096e 0x202c516842f049a 0x1e5c27987970c6a) (w 0xc7c23a40b79016 0x4b205fc031063a 0x22c0a8898f160a 0x1e4417180bf0e3a))) (q (q (w 0x1e141818b58817f 0x22c0a8898f1412 0x7e405f86110e3a 0x1614225878d097e) (w 0x17ec01981b30146 0xa7a05fc0b70ed6 0xb2c17b41198142 0xd6c12c84b0853f)) (q (w 0x1a3c36b86a1053e 0x76214fc50514da 0xa7c21c871d04fe 0x1ce40a589bb0a0a) (w 0x76622583ef0f22 0x4640ec848715a1 0x112c3c380bf0aca 0xcc3c681b31016)))) (q (q (q (w 0x2dc05180a10bf6 0x31c3c140338ece 0xce405844f0066 0x13c440580a11425) (w 0x10ba019c0331016 0x1442050c5a309de 0x166431140a38aaa 0x19e03380b4816f)) (q (w 0x187a05fc15112c1 0x180c16985ff1672 0x2b9208cc14b0c46 0x46c06441b38bda) (w 0x46e1e186208193 0x20a08cc1190a05 0x282413541d98112 0xd62135c085135e))) (q (q (w 0x25c05c42138426 0xdfe31e8a84853f 0x1e521d9c6671345 0x34c32643b78066) (w 0xb541108242879f 0x172c2e380f68443 0x90e226898e81ef 0x44c15d80930275)) (q (w 0xe840de442f8516 0x146453b43a18bd6 0x12640ff443f8bc2 0x4a0ffc5eb0376) (w 0x14bc29584071536 0xb6c32d896b053a 0x17ac2ed82dd0bf2 0xb762f082850a32)))))) (q (q (q (q (q (w 0x14ac11680e10551 0x14640dd820d0332 0x101e16e85e1050a 0xadc106829d1331) (w 0xb742f0828503fe 0x101e2f58519080e 0x664295822d0551 0x7fc10644438bc2)) (q (w 0x146416e84070886 0x14641d041ff850a 0x101e22e871485bb 0x7fc16e84438e0a) (w 0x1f6216ec51916d6 0x29da227c7cb08ba 0xe9c0de44758bc2 0x167c00741bd8bd6))) (q (q (w 0x17fa1d3c3750716 0x1c44111876f0ffe 0x15d41f083e50afe 0xe9c2978529033a) (w 0x6ec21f820d112e 0x17ac29a85470a86 0x6f40ff85e1050a 0xb741ce851905ba)) (q (w 0x7fe07480348377 0xaa20ddc5570375 0xb762f081990626 0xe9e39f845d0e81) (w 0x1dc421fc45d0ee5 0x89e113840e88ef 0xaec1588285059d 0x1074247889a8933)))) (q (q (q (w 0xd5431186210472 0x28e41fd85fb13de 0x214211cc2ed0c06 0xd5c302823707ea) (w 0x13065468a4d06b6 0x2262262c2d31305 0x180c3008b2d07f6 0x188c20e8603091e)) (q (w 0x15841f5450d8c42 0x5ac4d843eb8afe 0x188c11f861e8a23 0x156608981408a47) (w 0x3222ccc63d1089 0xcc431340c9851e 0x18160b188f68663 0x22c2303c489171d))) (q (q (w 0x57c5e2460d8bba 0x19360af89388c4f 0x1d6232dc56114cd 0x179c5d346678906) (w 0x1a8627a88e28d1f 0x1312364c33311a1 0x15ac24844c58ad2 0x1c1e06682988923)) (q (w 0x7f625881fd0ca1 0x190a215ca450855 0x291426044b18a9a 0x190e22a89e48983) (w 0x19463a680d70f29 0x89e2c082271699 0x24821edc56907b5 0x136c4f9472d870a))))) (q (q (q (q (w 0x122420d4759896a 0x18ec2fa883c8837 0x1e3605f871a8ecf 0x286a3dac2e31151) (w 0x9cc21047bb85de 0x286c3c647ff8b06 0x1512400c20f05de 0x178c2ea88c90482)) (q (w 0x10d62228434907b 0x1c3c1ee84cf016d 0x92c1c28222816f 0x88e29a86670146) (w 0x1f7a267c3771259 0x180a333c7dd12b2 0x11743e1448f891e 0x103a434c7d1108b))) (q (q (w 0x1e6a2c4c0910b12 0x22c12148819032 0xbec044812c8487 0x277219bc337065a) (w 0x11743e2488588b6 0x138444bc7d31117 0x225a44cc63f1696 0xff244cc8990906)) (q (w 0x105430f43fd8832 0x132c1b94419882e 0x22c627983ac915b 0x2346276814f1735) (w 0xa246ac0771461 0x2b9a014c3c5080a 0x23342d944298852 0x45425a849c919b)))) (q (q (q (w 0x238e0a48730893b 0x23ae279848713c5 0x1d52477c4871559 0x224224475580f2) (w 0x39c06f87108893 0x6560ca81ee91ef 0x7be2fa84ed0c59 0x29aa1d4c55b0751)) (q (w 0x13ac50949018c7a 0x24d60ab89e0923f 0x223249cc48715d1 0x24e43ec488d850a) (w 0x3c401087cb08ba 0x23dc01085309273 0x11743ec80f11272 0x147a010c14f0f96))) (q (q (w 0x75407f451f8a9a 0x96c4ef41d581f2 0x8bc20685908a63 0x15e41658600845f) (w 0x103626585228597 0xdfa47bc92b0235 0x52c4f649398676 0x22ee13c88ba927b)) (q (w 0xdca0ecc27903b1 0x1f459449618296 0x25be23d896b873e 0x1c0c1ee857b1645) (w 0x260e09a860092ef 0x187a487c089121d 0x12a408c424f849e 0x284c26181710f16))))))) (q (q (q (q (q (q (w 0x1e243c3839d0f22 0x26663cb8397076e 0x202c4cc88fd0e71 0x83446488b49333) (w 0x23f44f88738916b 0x137c347878b0f06 0x1e1c4cc83ed0ab6 0x18ca4ccc0330f2a)) (q (w 0x202a2a0c4810a82 0x121c4b746339332 0x202c243842292df 0x26664b5847e8847) (w 0x53428184a9076d 0x18cc13f826e9347 0x40c03d86a284df 0x9bc05c80bd0272))) (q (q (w 0x22c50480671332 0x53c4d1871d08a6 0x130c27084d50f16 0x18cc40585ed0846) (w 0x2a3433285fe80f7 0x12a44dd85b71402 0x1b043c541038296 0x11743c4810304df)) (q (w 0x153403d87390f22 0x18cc01987950f1e 0x139c3ff89c48847 0x117452744d58c76) (w 0xdcc49e8a01082a 0x1e5c26a878b0296 0xcc3b587950846 0x1e442a585511752)))) (q (q (q (w 0x1ec39c86330f1e 0x135620a8a4e8847 0x1a8e1b9893d1402 0x1ec39c87910296) (w 0xd1c516879508ba 0x1dae405879709e6 0x1e5c3b58bb30f15 0x9bc405476b9016)) (q (w 0x9942db83b284df 0x52c4dd81030eb6 0x1e4432e8103876e 0x18cc3c7826f0846) (w 0xece3b5807b0e72 0x18cc3c787910205 0x1ec39c826f0846 0x173430b41038ed6))) (q (q (w 0xdcc177842c8847 0x1e44081835b076e 0x1ce4137814b0ed6 0xeda081c3b300f6) (w 0x9bc0a581031402 0x1ee3c3807b0e72 0x40e25581c50a01 0x2cd2068c07b01a1)) (q (w 0x11644b141c58c82 0x179c29343b38502 0xede279807b0f06 0x17fc30185970989) (w 0xedc3cb861f0c46 0x1e1c25486330f1e 0x1e5403d83970f12 0x27643c243b78066))))) (q (q (q (q (w 0x4441408459012e 0x228a216c1490e3a 0x1b5c5978a230962 0x13342ff8603043a) (w 0x27b44a384a9098e 0xeb439c842d163a 0xedc261813f0286 0x1e441cb87890f0e)) (q (w 0x1e0c19986330f1e 0xcc3ca80d100f6 0x1ee03c81948067 0x16fa019c03304dd) (w 0x120c46640d18b02 0xdc439082b4832b 0x1c3e9426f858a 0x12cc25c869e872f))) (q (q (w 0xfde1fb88e0876f 0x2d42216c66b1451 0x19b2262c5e9073a 0x19b2319c4db09ca) (w 0x21a4335c4f109d6 0x11743e8471d8116 0xa3c092894e8e43 0x83437e85f9022e)) (q (w 0x26c04c80970cda 0x1c74042808b0112 0x2abc38e81510286 0x21243f741178112) (w 0x4b424e84b70fba 0x8343d082d505b6 0x26408b8151065a 0xccc3d0428f8272)))) (q (q (q (w 0x1fbc3ee82db9092 0x38401984b7168e 0x107433245f98f86 0x1fac51c86230c42) (w 0x1fbc3d088dd095a 0x23b444183370fe2 0x1234147820f0bf2 0xc6c08881510cda)) (q (w 0xcc3e181390136 0xef4207428f81c2 0xb5405e820d045a 0x1144096850f0442) (w 0xb6c01942d5968e 0x1fbc18189a485b7 0xa3c16a87dd05b6 0x45c0a880e10f86))) (q (q (w 0x4e404c809b0222 0x127c30187ee8273 0x49c09482e30606 0x45c0a880990272) (w 0x109433641398222 0x88424a80b90802 0x1c82093c1270252 0x1f0c0a8813d0cd6)) (q (w 0x1f7416d87ee851f 0x1f0c14784bb097e 0x1f742288632851f 0x2cc05c80531656) (w 0x4b419b82210f42 0x3740708745051e 0x4e409e81270196 0x2e6088811702a2)))))) (q (q (q (q (q (w 0x21243ee84e10e41 0xc0c01987ef0f86 0x4fc09d809905fe 0x49e05c811102a2) (w 0x1e8417d80990275 0x2e40888151024e 0x199420c8500824f 0x13cc3f8845f0bfe)) (q (w 0x1fac30182f10e42 0x1f7433683ef0986 0x1f0c5a384bf0fde 0x1254019809b0cda) (w 0x204409f813b093e 0x44405c8127025a 0x103a05cc11702a2 0xe5208bc4530b0a))) (q (q (w 0x224c23841278d8e 0x17342e48b668273 0x17141268426851f 0xc2a126c35d0b7a) (w 0xa4c0e542d586c6 0xc2e26d849c85b7 0x286219bc2e90c05 0x1d4283435d87f2)) (q (w 0x26e423c407581fe 0x103e0398842877b 0x10961ee84c91705 0x4ea213c4f11425) (w 0x5c2218c13f0862 0x2b0415a449d873a 0x171613b8a0a8993 0x1f14098855b05a9)))) (q (q (q (w 0x5fc3d687530196 0x1dca16ac7710f86 0x117415ec0d7057a 0xb560b6864505aa) (w 0x23c0fc82270aea 0xe1c22a82c30976 0x2304148802b1526 0x2b9c1d483c6811f)) (q (w 0xf7c006848900ee 0x1ee40194227870e 0x2a4c11383a7011e 0x14545238b74811f) (w 0xaf43df422782c2 0x11543228226857b 0x1f6c22e87cc844f 0x1d5403d8590870f))) (q (q (w 0xb0c13e85651456 0x22aa03dc6450056 0x11c428d845f07ee 0x139435a849f057a) (w 0x35c3ac800f0822 0x5c32280870f7e 0x30c29985588753 0xb8c21085bb11b2)) (q (w 0x127c2ff86030aea 0x1d6400784e50d6a 0x58400684550c8a 0xe042328648801b) (w 0x1f144ac831907ee 0x342b0855b0f86 0xcc1d4845d0ee2 0x1ec19981610eba))))) (q (q (q (q (w 0x113c1138489074e 0xac00b8a93011e 0x2cc2006c4550c8a 0xb8c1b7826d04ee) (w 0x139435a849f0c06 0x1d640b083331616 0xdec57040178c8a 0x1584047c57500f7)) (q (w 0xaf42ff84710532 0x1a7c27286b5093e 0xcc00b845d01ae 0x113c0b082e10eba) (w 0x115432287590056 0x5c29f83a6802f 0x89e3ae8032802f 0xf1215ec0490561))) (q (q (w 0x16cc008801306ea 0x17b4241881509ae 0x5e549801685c3 0x16b2182c3050065) (w 0xcc458485c5136e 0xb0c13e856510ea 0xb5218cc3df0c8a 0x16942e08575045e)) (q (w 0x12ec460836f05f6 0xcd448d803302da 0x191432d802b08aa 0x9dc5b881be82db) (w 0x2ba449d83710562 0xc643228489058a 0x170216ac1610666 0x144c2ba84c31292)))) (q (q (q (w 0xdbc1c382e30c02 0x113c22a864502da 0x1214217416d8056 0x9b414080c305f6) (w 0x58416a83a702da 0x2a4c1ef83190666 0x1992006c00d002e 0x5fc23883f708be)) (q (w 0x17fc3018299043a 0x58643f8032802f 0xccc5c0827706d1 0x86414d416d858a) (w 0x36a10cc2f10c02 0x28fa06dc0c3090a 0xccc18380db02a6 0x843a640db8066))) (q (q (w 0xb562d984808043 0x71218cc8670f9d 0xc3c19981531206 0x6162558184838b) (w 0x7ca198c2e50c29 0x2e6a0f9c9b513b6 0x11743e7437189da 0xf1617786968753)) (q (w 0x3a004c0090065 0x10a21e3c4bb096a 0x12fc58543df88aa 0xe8c43b4421896e) (w 0x212400443a38b3e 0x10be07489aa8853 0x502033c15700cd 0x25420a0c0990692)))))))) (q (q (q (q (q (q (q (w 0x4440a0828705fe 0x21243df414181c2 0x139627087d08693 0x1e02183c3070065) (w 0x234c2e0451389e6 0x14ce55c843e8a2b 0x2f0a219c4f50865 0x14cc3b8453f89ea)) (q (w 0x2a4c23b45338f02 0x1c6c18786e28ab3 0x1dd4500843b0efe 0x35c06d45918ab2) (w 0x1dec2838591003a 0x1dfa2c8c5590eea 0x171625485ad838a 0x1dc42a584110b22))) (q (q (w 0x17e62ac87750e6e 0x32648c80c90419 0x26c4a28b93121a 0x1dd40a4871b0502) (w 0x1cdc2fc84410ab2 0x3222fcc54b02a6 0x25f44a2890d0b4e 0x52438d82810136)) (q (w 0xe6422085590eea 0x1dfc25485910193 0x54c3b885f90c82 0x1dd439b854b0822) (w 0x204a220c4770ab2 0x13c42208477090e 0x121c4fc444188ee 0x1dc422e87730732)))) (q (q (q (w 0x156c2c887708733 0x131c42888f70ef2 0x324283850307ea 0x13c43bd82e902a6) (w 0x8742088bbd0ee6 0x14cc22086030bfe 0x15643ba83990e6e 0x1dc2064c5ad01b6)) (q (w 0x3242ac87750b8a 0xe662ad8ad28193 0x110606388af13a5 0x210410e845f10a1) (w 0x12a42ff8a790206 0x3243bd84410efe 0x165c2ca85590eea 0xba406d445f8a66))) (q (q (w 0x29e410e84c71256 0x164629984a90bfe 0xfbc4e981150d91 0x117c06484c30b22) (w 0x1dfa22fc5590eea 0x117e064845f0882 0x23cc2c8c51d08e1 0x36c47e873701ae)) (q (w 0x11043bf84a90bfe 0x1ddc2ac87750192 0x117c3bc8593015a 0x1a9c47982f288bf) (w 0xfdc33286cb0a3a 0x35c23842f3843a 0x297409f42f385e6 0x1cdc24388d5106e))))) (q (q (q (q (w 0xb4c18d80db05e6 0x188426184cd098e 0x12a42ff861f14f2 0x117c0a984410efe) (w 0x1dd4064834b0ef6 0x32621f85330ab2 0x260c1f342f38ee2 0x117e24784c08883)) (q (w 0x18aa260c55b0c85 0x262a2acc5a51592 0x39401945a789e6 0x274c2d989f881cb) (w 0x13c44e945ad95c6 0xa2614480328b8b 0x257a2fcc4a30a05 0xd1c0f746338b92))) (q (q (w 0x192632086da8c87 0xc0a09ac1351471 0x2c2c437808b1412 0x116c31f8b3f0eb2) (w 0x24320afc4bd02be 0xc44019466b812e 0x65e0cb80328623 0xca0c5c18b0065)) (q (w 0xa9c01946198c32 0x19b64028032854f 0xca353c8070065 0xaa401942a5854a) (w 0xa8615080328553 0xca35ac8110065 0x38401940e981d2 0x37e06f803281c3)))) (q (q (q (w 0xca073c0e70065 0x177c019429d853a 0x17862f080328bbf 0xca0c8c1910065) (w 0xb0401942bf857e 0xa1614280328583 0xca0c9c1930065 0x67401941998332)) (q (w 0xb3e14882ce833b 0x6920cfc291033d 0xc5401941a58522 0xc4e1898032862b) (w 0x23a2365c8e70065 0x22cc01946db8522 0x1c8645e80328e3b 0xca17fc2ff0065))) (q (q (w 0x25ec01947399236 0x1d7647880328eab 0xca3b5c8a70065 0x25a40194783927e) (w 0x1e1e4d980328f0b 0xca35cc6b90065 0x228401946738ce6 0x1e2e50680328f13)) (q (w 0xca3c7ca3d0065 0x2a0c0194791931a 0x1e5e56180328f2b 0xca3dcc9650065) (w 0x2bfc01947518ea2 0x20164a580328fff 0xca317c62f0065 0x2aac019480790c2)))))) (q (q (q (q (q (w 0x77e0ef80329017 0xca3fec7fd0065 0xec401947938f26 0x18de31b80328763) (w 0x279a408c9090065 0x2c0401948138522 0x21865868032906f 0xca143c2870065)) (q (w 0x20ec0194875954a 0x21de5a280329077 0xca017c02f0065 0x21e4019487f916e) (w 0x215e42b803290f3 0xca40dc81b0065 0xa44002472f8e5e 0x97612e8032800b))) (q (q (w 0xca16bc29105ad 0xa441ed48839286 0xa46148865087b7 0xca0ffc1ff0065) (w 0xb74019447588ea 0x6ee0dd803285bb 0xca328c88d0065 0x254c01940218042)) (q (w 0x10be2178032911b 0x23ca019c1410065 0x107416f41418036 0xa5a449c6210c46) (w 0xd8c57848a181b2 0x34c5ce436385f6 0x229e00687ce9147 0x22ae17f8927050d)))) (q (q (q (w 0x14421e2c2e70789 0x1a9a26cc4d9096a 0x55451d45118582 0x17d427486289167) (w 0x273c29346298bca 0xac3cd48b78f9a 0x23363e587c1117b 0x1ea446ec00d0fc9)) (q (w 0x17b40f0844e91c3 0x7860e2844f0fca 0x78444086c10f3d 0x6ec00441e1863e) (w 0x171c2e982a691cf 0x11fc2848480854f 0x20d60bc88348a13 0xee61c285810771))) (q (q (w 0x23a60368487020d 0x28e42bdc3fb0af5 0x2142476c2ed0c06 0x12a445348f188d6) (w 0x18f4136836a91ef 0x241411085bc9213 0x14b420282d6920b 0x2b642c0808b04f2)) (q (w 0x1c54036883e85af 0xa84152819d0512 0xa9617185e101ca 0x16060c980e50ffd) (w 0x2ec08280971119 0x1c940ab845900fa 0xa941ad825304c2 0x24d241fc5810ee6))))) (q (q (q (q (w 0x514590491981ca 0x246c48c888c9237 0x2094084488d907e 0x2234392861101ca) (w 0x1dcc152883f028a 0x2da438a41098b02 0xc1c144825d033a 0x1e742f080e50c32)) (q (w 0x4243ce81590212 0x76c0bf857a8213 0x9ba0fac1f5046a 0x18f40ac833b0bce) (w 0x9be16284c884bb 0xdba144c25d0f39 0x18f419d815305f6 0x2b3c276869e854b))) (q (q (w 0xbec4a7430788a6 0xa94061828b0bee 0xdcc3df42a5866a 0x13263a087250292) (w 0x5a417188a906c5 0xcd431e88d9060e 0x130c13687cf0992 0x18f400682a5152a)) (q (w 0x169442f87d9066a 0xa2431e82a50406 0xcfc31541698f3a 0xa26471874c84db) (w 0xa962c181990a59 0x281a183c5d10651 0xd7c12643298c7a 0x75407a8a80849b)))) (q (q (q (w 0xd8e048813286bf 0x2a82220c44106ad 0x1ac405b44c98c76 0xc440cb82a8816f) (w 0x160613288f08af7 0xd6c25584a3042a 0x180c51c814b1666 0x131c2fc421585da)) (q (w 0x171627585c48bef 0x1dca023c04714b5 0x13f63b8845d09fa 0x1dd453c84a90f31) (w 0x24aa27ec77109fa 0xd3c30f89bb07e6 0x105c0fe461985d6 0xfcc1ad861f0ef6))) (q (q (w 0x1dc453689bb0a0a 0x2fc55885c48d63 0x1dcc3bf83170606 0x16d22e2c77108ba) (w 0x4061df81bf0202 0x2640dc8a5d1071 0x18143f68b950202 0x53438d85c50c2e)) (q (w 0x17b43c986190d62 0x53c536877f0636 0x1dc429a845d0ee6 0x20ba080c7370c46) (w 0x4043ba863f0556 0x1dfc3b985dd0afe 0x1dc439b84fd08ba 0xaae2708a968203))))))) (q (q (q (q (q (q (w 0x25dc1f7880d0a11 0x1dfc3b8877b0d2e 0x1dfc27082ab1002 0x17b418e831f0636) (w 0x13f44b0877489fb 0x1dfc311861f0b2a 0x40423b851b0ee2 0x9042b085be89fb)) (q (w 0x164c495820f103e 0x26ec536857f0bba 0x52c282843707e6 0x17b418d87710932) (w 0x404078834b08ee 0x2ad432e40f189fa 0xfcc30f892b01e2 0x404536814b1376))) (q (q (w 0x18fc15540f18ee2 0x13f407887750203 0x3243b640f188ee 0x3c63b880f10193) (w 0x9060338a6f0179 0x214044809d0df1 0x8ac1a088bb0482 0x1cdc38d843f09e6)) (q (w 0x10dc0a2814b029a 0x1dfc25485010a06 0x14cc3b6878115e6 0xc5204ec77101e2) (w 0x2a5a115c2e30c2a 0x2d4c301424189be 0x1e0431d82408557 0x10fc04e877501e2)))) (q (q (q (w 0x17d4185409d8ee2 0x214074813081e3 0x9064b08770810b 0x28c2d78b7b13a5) (w 0x2b41248b430606 0x18342ee84770ec6 0x2743bc85190aae 0x121c39b82410efe)) (q (w 0x88c3ba876d105a 0x2743bc82f308ee 0x9061ce891e813b 0x146430680a313a5) (w 0x6ea120c2410aae 0x1dfc25482f30db6 0x1dc411187750482 0x83c12f878c8447))) (q (q (w 0x84e10983568483 0x12a43ba84c31551 0x12a43ba84830ee2 0x1c6a124c771013a) (w 0x53439b80cb11de 0x134c500893d08e2 0xf4c1fc83f50dea 0x1dec141868d07a2)) (q (w 0xbcc3b68a4d08e6 0xbcc3b68aef0ee2 0x92430185ff043a 0x88c3bc809d0a36) (w 0xee42d98a128447 0x15fc30b85d50be2 0x1dfc2ee809d0986 0xf4617182498446))))) (q (q (q (q (w 0x1e3a1e9c63f152d 0x121c39b84990c2a 0xc6c2df85ed08fa 0x13fc1ad835704a6) (w 0xbcc3b684c3086e 0x25bc38d44998ee2 0x13f60a5814d0e6e 0x90418f831d0d2d)) (q (w 0x141c1ad835712ae 0x1dd424c84cd09fa 0x15fc124876d07a6 0x1dec1e8856105e6) (w 0x1dfc3b8809d0986 0x130c40742238446 0x9261118781013a 0x24f41e8caf30efd))) (q (q (w 0x1dc43bd8a4e8933 0x251c1e844ff88e6 0x88c3b8878109fe 0x129c40e43d1813a) (w 0x1dec1e885070942 0x1dd40a58473013a 0x88c299876d0906 0x9243b884870e6e)) (q (w 0x1e0420a849887a3 0x88c299876d0ee2 0x121c24187750e6e 0x10fc1e8809d0492) (w 0x494154409d8ee2 0xa1437c819d006a 0x32c06b88730bc2 0x7201ac09d0ee2)))) (q (q (q (w 0xd200ec47107e2 0x11f41d5839f076a 0x133400e85ed1426 0x141c28187730986) (w 0x27424f877b0f66 0x1c7200ec7710296 0xbb42f080e50582 0x16b425f877f0c06)) (q (w 0x27424f84870bda 0x7439b8771087e 0x117a01ac513003b 0x274a092c41505da) (w 0x1dfc25b84bf0142 0x127c2838503024a 0x1e0401a84fd013a 0x23941544125803a))) (q (q (w 0xa940cc837b0447 0x1a5c11982ff050e 0x2a34526856112ee 0xa143a8877f1402) (w 0x141c20a81250bc2 0x1dec01a84fd0a06 0x1e0404e849f0a36 0x32423b8771003a)) (q (w 0x12ec170401d8ee2 0x158422a8815078e 0x1dcc00e8775013a 0x121c438401d977a) (w 0x29f443986f8806b 0x121c46a85ed006a 0x2762cd8912806b 0x1dfa01ac14f0069)))))) (q (q (q (q (w 0x33c32787890856 0x288c1de84b101ae 0xfb43bc8b9f130e 0x743bb877b09e6) (w 0x1dc4179876d0296 0xf9c0fe865c8193 0x2a3452689c7024b 0x13344dd85070eb6)) (q (w 0x1de2124c14b0a06 0x9c1e481750ab6 0x15437c846701fa 0x272436b864f006e) (w 0x26ec00e87770ef6 0x1dc4179876d0296 0x1492152c437099a 0x5dc152837d07ea))) (q (q (w 0xc542ef85b30f16 0x9243bf84b7097e 0x32c06b80cf0f0e 0x288c1de85030a0e) (w 0x1dec24f80c90f02 0x1db40a5801d0eee 0xd439b877105e6 0x1de40ba80fc873f)) (q (w 0xa94327839d00aa 0x54438d843b1392 0x1e1c3c586310262 0x35c06783150bbe) (w 0x140c283877f0196 0x1dec1248a23077a 0x1db40a5801d0eee 0xd439b839f05e6)))) (w 0xcf8ee2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1139537709519003701),(3,140204712976574),(4,8412152194057900466201),(5,387322213545590788),(6,1843393),(7,119860593524869),(8,119860593524871),(9,119860593524883),(10,657604719426961424),(11,309517049750148614813305348116),(12,468400752277233669),(14,15369306152),(15,3578961118363446878225),(16,138546787024920),(17,69826370871355),(20,8560316192426804510918),(21,16980385985),(22,17114833121),(23,9335097462319832473652),(24,436884902143926289),(25,9408839364679943987252),(26,118208775528488),(31,151043193563002863555249766407),(32,1013430876867526816),(35,32039153918680209994088487),(37,72241878047170970334658756),(39,140203236565127),(40,140204243083462),(49,144297005627654915935194551739055584886788),(51,936832844864520327),(53,1787975784867209222),(58,534849946030915779538251358228),(61,1062977070776754213),(65,932341890627543180),(66,8117414157132810461236),(67,876630),(71,1044961014946766885),(73,113260906021007),(78,906270640860244891070571855918),(79,1013423728363954336),(80,140204712845519),(81,127008962699471),(83,1148553160883183793),(84,127008023109777),(86,130857387729111),(87,1013431976714764433),(90,7674566190327542120583),(91,21103644621069591588241454013528621102),(92,125354191757412),(95,14899576977),(97,12953534641),(99,16980222145),(100,77076953857042374881247257),(103,7932856626258004115496),(104,8781695140107338227888),(109,1581108),(111,84122639949876),(112,10000425012),(114,10268876852),(115,84122639835188),(116,10000310324),(120,17114603739),(121,3468379737510098706453),(122,391835709717291015),(123,140204176105638),(128,139103322210519),(129,68725987065933),(132,8449572657244570042420),(135,972878685320454277),(139,9335043405928150999180),(140,314474552821496191459587948569),(141,572017632795746351),(146,4504923411159820272065034710632141325569720345),(147,1824005133320118278),(153,1004423675800354956),(154,562985691106353184),(155,67405289081771745413832844),(156,110016271425549869557055508),(160,382835107062423557),(175,139103321595988),(176,14429986868),(180,140202094542912),(182,1040437629412442265),(183,119861130412236),(184,15101255878),(185,60480052568102),(186,56631627014151),(193,454899300049461268),(194,314474553005990655443782287404),(195,10773348923201055662084),(196,10773348927599370608644),(197,95119098552372),(200,92919806599220),(201,125905424130100),(202,8302034752147771941024),(203,95118829854772),(204,125905692565556),(206,125905155432500),(207,774711505958502453),(208,8560257638483614703761),(209,1148555359436914881),(210,1026915284114505781),(212,262474420308376188456381071364),(214,1324083581899038726),(215,1324114368627269641),(217,118209849376915),(221,15504023604),(222,1044962122311327879),(225,4649056922773817245740),(226,2072769),(234,15089828488004130512916),(236,113811064619153),(237,68726724976693),(238,1153052362330136752),(239,135252682285108),(240,572025328839942191),(242,468412297619251205),(247,1153061708849963198),(249,122106193731489567057715232),(250,13429792686745225437225),(251,140200686092337),(252,1062970472298815621),(254,262470492148165809932731891761),(255,7231862344207974834228),(256,1436706559140151340),(259,8486502177488550289568),(260,563003284902903825),(261,1148544363917623464),(262,12483674284),(264,292763115857379348),(265,35738289020960),(266,38388006936217794862555161),(268,68723033874452),(272,12819341489),(273,604171565252566992884712636468),(275,140750441676852),(276,140754603188429),(277,139100905185305),(279,138554371768461),(282,68723436593188),(284,4686036000755103023157),(288,8191111009201855766568),(289,112710680453255),(290,1026917481862799460),(293,127008694296791),(294,76775497453693313842929849),(295,118210788581486),(296,1139537714082906257),(302,17114341529),(306,572025876515348512),(309,7674683292164526555269),(310,9445881521099734106284),(311,9445840957363247874201),(314,4612122903329531928601),(321,32947139744644019507281964),(322,1466420),(323,140199410892852),(324,9297843639466133823521),(327,9445836453763620503712),(328,9297843628468399939605),(334,101715899752500),(335,7674638256168252833927),(336,846777896022474804),(337,468429892288323589),(339,1112490274037334068),(340,9002857882567748780084),(341,309517049491862662688710967340),(344,12752191654),(348,382835107532316694),(350,104465953792135),(351,12416524340),(352,12416393268),(356,17114833118),(357,68726456885293),(359,864792844556238901),(362,1108007568755318988),(363,343043178113363146418225941908290763030581),(365,18438074320190232779202568),(366,9335083923479846879284),(367,32040076422541273759072332),(368,8560302678328850612356),(377,12953387048),(378,37480611406061045989883948),(380,32039855021076693526347794),(381,12953559214),(382,9445872500154771898583),(383,12685000756),(384,2576173060833618229673648045170713),(385,16980091054),(386,140202632290356),(387,1148548762098712766),(388,140202833797318),(389,16779059419),(390,9445746396616225120463),(392,12684992564),(393,139100905906228),(394,16980090932),(396,15034138720),(400,3910998008641085620268),(402,174830805057599),(403,88515048620080),(404,9408965512751597732015),(405,387356298741596164),(406,12953575596),(407,140204712665257),(408,382841706414252057),(411,68725651234869),(415,17114325164),(416,140202632241312),(420,7895769466833195245621),(430,490947339595644932),(431,15089828494601804316697),(432,139104597278913),(433,8228238761505041260692),(434,9445881521099197178046),(435,1148555359436857534),(438,9408884439714182652111),(440,140202430939296),(441,563003286044188704),(442,108311694327940),(443,109411205955716),(444,124804368744580),(447,1148544913472233662),(449,3689691127350883926025),(451,17047404670),(454,69826371133527),(457,463922444504342535),(459,9408979005958091751510),(460,130857387614374),(463,995413726423949352),(464,127558852821127),(465,1044962121573064870),(466,999917878962151559),(467,14362542104),(468,123159664394325),(470,14899929241),(471,3173222815785575194644),(472,139104999972916),(473,106113610686599),(475,9335065932723589333078),(476,134155788370125),(477,382835107062530056),(478,262473817284528615862038634516),(479,1139531663681945745),(481,57181517373487),(482,15089999660526313381934),(483,123709890871429),(487,1769943792292634630),(489,1139534415682830551),(490,8456593494),(491,15089914069593136472110),(492,17114833111),(493,105561505751093),(494,1837526928123871308),(495,77379812758015145183281288),(496,112709740839044),(497,3320801289016369528836),(498,113809252466820),(499,14905541226988472623148),(500,120406322233476),(501,139103590695076),(502,15503966423),(505,53332622811168),(507,8389238853),(510,8523472967),(511,8781713156154913759408),(513,1153052362061488304),(515,963850593599782997),(516,1153060608667254972),(518,69825498636335),(519,882795696851394693),(521,57181517520975),(524,8523489359),(525,1013431976714698905),(527,38387453479846891496267846),(528,139103053660244),(529,9335178530961013309619),(530,8276203598841108847657971733495825),(531,14430101702),(532,564538440425052069116923682841),(533,14610384306913283522592),(534,257516917532217056534332588038),(535,81922609545268),(536,113812205469850),(537,9408965512752537256096),(538,8781663611061588770958),(542,12396648917279309037584),(543,117659019157544),(544,122106193817080500771586080),(545,117657543164036),(548,95118494408840),(551,16913186940),(563,108312969494662),(564,17114652897),(565,69825498570784),(567,1044943978355630216),(570,1044961022799355956),(572,262473817100029646079260827668),(578,135802438254779),(583,68725852823612),(584,4095636594410358423596),(587,9076897086833824587954),(589,454892702174330888),(590,15503990999),(599,12839366271999205343308),(600,463926289104052231),(608,140203236532400),(610,127008694321367),(612,140202833731774),(615,972895726811005060),(618,38085074455493694733295692),(619,1108009218089877719),(620,140202833830033),(625,9445881507354093674656),(626,1026944425064693846),(635,628941247698933842577433174152),(646,38388006936220543641698364),(648,135252682154036),(650,9445804936811626078300),(655,59380540940356),(657,8523595823),(659,140204243140801),(662,1062977070777794724),(664,562985690569449504),(671,1148531717184946321),(672,631424986976108392361215115431),(676,1148545463832068262),(679,486445391383175204),(684,77380661420849021664755887),(687,16980123801),(691,17114833127),(694,3837377684226439749664),(695,8275485593014008022767903345057824),(696,68726255222829),(697,1013431426019229760),(701,9002812843821622140980),(702,1639378441399271468),(704,21104029996758604041533446101076901920),(708,990906280989720749),(712,4021845122214286106644),(716,17114456257),(723,1153061708849930412),(724,68723033874473),(725,1148545463832322223),(728,1108012516826079439),(729,119861197504711),(731,69825901371471),(732,3837215523848763613189),(751,16980549684),(752,16443547700),(763,572025878663094304),(764,563003286044237856),(771,140752589545625),(772,140204712845502),(773,32040371606475249795301392),(774,1139538264443338957),(776,436884902009708561),(777,9335178535360335151292),(778,46733271146521),(787,123708951216273),(788,1153061708313092311),(791,139103590686772),(792,125355601207437),(793,1130533264211607716),(795,864782396376481844),(796,123315045764145496264917068),(801,140754603131099),(804,139102986444973),(805,123314344747336648851308576),(806,123709823836305),(807,218254266122244),(808,118209849376820),(809,1751958533056086060),(810,222652312633348),(811,3318039),(812,224851335888900),(813,140752857964720),(814,436884902143983641),(815,140203236565207),(816,3252489),(817,3318025),(818,32947139744651717431099436),(819,69521647351997886754103337),(820,3350799),(821,7674638263316085088391),(822,101166680678452),(823,68725651152941),(824,141295700901952),(825,140204712501300),(826,2576128491365168170659189591752748),(827,139103724937380),(829,3219749),(830,3252517),(832,3350821),(834,3252519),(835,3285287),(837,3350823),(838,1769972931565568044),(839,140203303690433),(840,1783483730447679532),(841,1769972933713313868),(842,1819512527466643500),(843,1842030525603495980),(844,1148555359436914878),(846,1148557009576755388),(847,981902380337037398),(848,1148536116372553888),(849,2555893127110045093980352786202649),(851,135252682407988),(853,3350845),(857,10201260056),(858,846764700742025268),(859,3837377657284981891077),(860,140204712902708),(861,9334899274795613192337),(862,3318085),(863,571992890025566240),(864,1843415),(866,3252551),(867,3318087),(868,14899749018),(869,1098981675520786484),(870,1824016129241759820),(871,722988418703555085364703068164),(872,123709958054086),(873,15101313239),(874,144128933514870791),(875,3911115112128344326160),(876,14905446628855839596585),(878,1139515171947372722),(879,3318097),(880,127006345150599),(881,1139538262027108497),(882,9408668237784204836896),(883,3219821),(884,1002760449472315026431040233493),(885,32947139726638968994431054),(886,127558852477103),(887,3318111),(889,7121289990348714901657),(891,80273342496875),(892,756685010740740136),(894,1026900988382969956),(898,80273342496852),(899,29139474259987),(900,68726255263789),(901,864771401797632064),(904,1134987379439861884),(905,1143994578694602878),(906,963850593599782998),(908,9408708776786176376977),(910,1108019661100974132),(912,139100570034228),(918,134155922612429),(919,127006344945716),(922,125909182128261),(924,17114341428),(926,684627416702812184),(933,1044958823105216708),(936,140204712960052),(937,59380540940324),(938,17114013748),(939,1035908187637710950),(940,140752589643984),(941,68726255427661),(942,9002839868169843277876),(943,139103322210457),(944,140203236368577),(945,127008962699430),(946,16980385945),(947,140203236532443),(948,572008834085134369),(949,139100905914420),(951,1008886589873487968),(958,139103590686896),(961,140200081981492),(962,135252279681076),(963,1204276),(964,140204712845364),(965,1098981674178478132),(968,17114267700),(969,16979796020),(970,756686660007526440),(971,84672664199220),(979,5922721126019523290836145675747332),(982,55528894308372),(983,55529364168745),(984,140200685912217),(985,4685909894469454929945),(986,15906349181),(987,9445804950009323200717),(988,1031425481684066356),(989,562985690569318417),(990,257522056869069612493459275812),(996,32040297616812779986280454),(1003,140200686010521),(1009,1107986675349315678),(1012,126459138875433),(1014,138001058357342),(1018,1107991623554678956),(1022,1144053402029162520),(1023,1031425480744665140),(1026,140199611998260),(1027,140754468692020),(1028,779213455983067284),(1029,135251675521076),(1030,123708749963454),(1032,864760401983078424),(1033,8264825944947502260245),(1034,15101255887),(1035,130300450209876),(1036,117660629770304),(1037,73751264200036356721188916),(1039,9335151509363248971948),(1040,1153061707843354796),(1041,119307280056404),(1042,119307280056406),(1043,17114267814),(1044,17114267826),(1045,1139544861513105604),(1048,292763115857453076),(1049,9445881522748867313852),(1050,4021858611570007154696),(1051,684629065969598488),(1052,104463940657294),(1053,1112492474402766900),(1054,77078282337941882249027756),(1056,69825297096763),(1057,7231862348606625349765),(1058,15301640279),(1059,140203236565190),(1060,563003285440045109),(1061,436884902009765913),(1062,56631627399206),(1063,1153060608197492924),(1064,32039854985043497118449708),(1065,292766963879583761),(1066,118210855846020),(1067,74357940746098585391800328),(1068,68723839246356),(1069,14905446628855504027668),(1070,140200484733106),(1072,15503532084),(1073,141304223498304),(1074,855787843787800717),(1075,15033172055),(1076,15302574180),(1077,12819243173),(1078,1153060607593390268),(1079,140754468577468),(1081,1212563),(1082,125906699231284),(1083,828757999954894900),(1084,9334881247200346013720),(1085,104465954103465),(1086,9297843613625530097688),(1087,139100570148916),(1088,14362869824),(1089,140204712935476),(1090,8301823051074750234764),(1091,122601385541654),(1092,314474250590041287801958989856),(1093,15435874391),(1095,140204712960188),(1096,1153061709118496958),(1097,38387305914903150744666174),(1098,648564530192195625),(1099,15436791910),(1100,139103657795686),(1101,33551602663466231273193518),(1102,140752992198832),(1103,140203236565158),(1104,46733271146501),(1105,29139809804293),(1106,9445881522749001294014),(1107,117660696969302),(1109,77077138351539348116217908),(1110,4686035998007800537120),(1111,16980336855),(1112,17114521753),(1113,140752589668557),(1114,9408938482909710762156),(1115,1108003718786170964),(1116,3837377660034230853670),(1117,12483698833),(1118,139103321096256),(1119,1139538264174731440),(1120,15101075640),(1121,77380034150470326601253037),(1122,1153052362061512877),(1123,77380550686333686760734924),(1124,140204578291884),(1125,562985691106377760),(1126,68176164061248),(1127,140750441873584),(1128,140202430939289),(1129,15905824860),(1130,118757994471557),(1131,15503605935),(1133,436871705521209361),(1134,138551418126432),(1135,1071984268622536753),(1136,138546787385408),(1138,81919790981188),(1139,8522832658500157775897),(1140,968361891083747463),(1141,140203236450457),(1142,13429792690593918787628),(1145,46732801245209),(1146,8707709976289488437393),(1147,7896075727001489162325),(1148,12885614656),(1149,1008875592206417944),(1150,15503909017),(1151,122606351818844),(1152,9408884439712974512304),(1153,139100973138107),(1154,633902378470275651021328679101),(1155,127558852821167),(1156,9408708776786176442543),(1157,238713322386694149),(1158,7674638263316085088398),(1159,936843840987472014),(1160,1148553160883421371),(1162,104464343261326),(1163,118759605084308),(1166,68726725288021),(1168,1099005318041018564),(1169,936844940499099784),(1170,9335097460120071225520),(1171,8117414164280642797713),(1172,77077581330118790996132006),(1173,38387490413869084560539692),(1174,14497276102),(1175,4021858608821228085286),(1176,140754603163873),(1177,1153061707843215536),(1179,9076694401757962453124),(1180,140203236507841),(1184,140203236270257),(1190,936857587298934920),(1194,1148541614534877382),(1195,15053020599040051159118),(1196,463926291520200745),(1197,1107986675349397639),(1198,127005942497415),(1203,9445881521099733713007),(1205,972895730367930513),(1206,7895895594564756512854),(1208,12348547111),(1209,122058140147872),(1210,4686031499356646596640),(1211,1010196854899893411803036221484),(1212,8117414159882596286597),(1214,1071978770998018193),(1215,8523210791),(1216,118210252128422),(1218,9445881518900173586611),(1219,468430990457823264),(1220,12953518246),(1223,936836693155217543),(1224,1035947774888738918),(1225,532369834048249402894339637383),(1226,16040058942),(1227,1148544910921973926),(1229,55528894136325),(1230,752158315597078564),(1231,752191854459879465),(1232,37480611392548597437677612),(1235,792721505079361671),(1236,69825498669118),(1238,3837386660635610390535),(1242,571992889958408224),(1245,572010485097603104),(1247,633902378211985201893505482950),(1248,1153061709319692478),(1249,9445881522747390746814),(1250,140754602934444),(1251,14942434715138039472204),(1252,14610393321811267543116),(1253,1108013067185807526),(1254,140204712845505),(1255,122609975935060),(1256,1004420928095387712),(1257,981897982156013608),(1258,77380661434362020106969276),(1259,436895898266763281),(1260,936845490254913669),(1261,14905446628856040955950),(1266,9408884439714115485872),(1268,9335065933273747816608),(1269,10805051408),(1270,563003285440167968),(1274,57181517045767),(1277,8523227183),(1279,32038895664264827462058000),(1280,563003285440143392),(1281,9445795929612371353662),(1282,12818833502),(1284,936844940499099788),(1285,1153049061714428077),(1287,468430992605569056),(1288,10773348927599706152964),(1289,14899929286),(1293,292766964148019217),(1294,743151115872550920),(1295,140203236540631),(1296,20605184100368234123130370946324545540),(1298,101553347939368098071150657),(1300,3099287203109908037636),(1302,1148557008100319422),(1303,1071983716719779985),(1305,57181383303245),(1307,1319612968828518444),(1308,68726725025845),(1309,1153045214564819104),(1312,84023517487858735846146057),(1313,9408979019704269529184),(1316,57181517258799),(1318,68725651284027),(1320,1153060609606852828),(1322,382828510462550021),(1323,1004420927289540672),(1324,1071984268623061157),(1327,1837514832556367876),(1328,923334141616988300),(1329,144128933447737351),(1330,9445701345220748083264),(1332,1135029716073300092),(1334,69825297129531),(1336,140204712845487),(1338,7674638263316085088392),(1340,68725986992188),(1341,1008926177124515936),(1343,69825297260623),(1344,1842001386330562566),(1347,6789176495438848925732),(1348,1153060608801571021),(1349,1139532215585275928),(1351,1153045214564901024),(1352,140752589611168),(1353,15101255873),(1356,9445872504003733618864),(1357,135255434215631),(1363,140754602811582),(1367,1564844),(1369,1139538264443338916),(1372,17114521793),(1373,1153061707440644256),(1374,1153045214564941984),(1375,1035953271506542656),(1378,77380661308244735987212496),(1379,1153052362330136784),(1381,1648378493358686257),(1382,1013430876934627488),(1383,1153061706366836926),(1386,1013431976446263501),(1387,68723839246372),(1388,923334691372802184),(1389,604186074354943536038498705433),(1391,1026943871617933408),(1396,972878685320454279),(1397,1013428675763445908),(1398,17114218662),(1399,69825901109295),(1402,140204511707358),(1404,1153060608197533870),(1405,14899937495),(1406,9335178535360133562461),(1409,123707407409300),(1411,69825498636350),(1413,119860593524820),(1415,84122639843412),(1416,88255274419395444630257668),(1417,1040435979876712614),(1418,10847153946332009660422),(1421,981897982155882520),(1423,68725651185709),(1424,828750302635262097),(1426,972878685320454291),(1427,101165808427141),(1432,122057469034656),(1433,69823350931503),(1438,127558852378790),(1439,1139534415548506272),(1446,15369609380),(1449,309517049787042102961060036652),(1451,88255274473445787185610756),(1453,9445602263833815384224),(1454,436871705521192977),(1455,15503843494),(1456,1148557008771539137),(1457,140204713025767),(1460,828750302635262087),(1462,1026913084218613784),(1467,17114833085),(1469,1139544861982810300),(1470,122057334718606),(1471,932333093527847048),(1472,15503655084),(1473,436900846203306001),(1474,292756517445337105),(1476,139103590523025),(1478,127008492937414),(1483,9335151509363719110844),(1484,9335151509363718848605),(1488,1035951070872674400),(1489,17114833125),(1490,15235268792),(1493,9076599816266760175710),(1495,1035953268822188056),(1497,17114603735),(1498,122106193731489567527501856),(1500,122105418783588687511167017)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749052 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x212c07e803f05ed 0x255c0fe80550d56 0x54438d84391442 0x3543c586310262) (w 0x52c00e877b0196 0xc5425387370eda 0x1dc4254877f0bbe 0x92646b8778807f)) (q (w 0x83c142884d041a 0xbdc18f81ad072a 0x197434586ab0d86 0x2944ab86931096) (w 0x544089871b0872 0x1e2c3188131025e 0x26ec00e87770ef6 0x13ec53684a70296))) (q (q (w 0x177c18a876d0e6e 0x2963b884a90efe 0x87437087530ef1 0xbdc18d8285042e) (w 0x7f4355884b0cba 0x743bb877b12ae 0x29fc3b884a70952 0x3fc01c80a50f2a)) (q (w 0x52c4dd803f01f2 0x1dc439b84fb14da 0x1b34092403f8eda 0x19433183e6814b) (w 0x29420b84390c4a 0x3fc0c1899b0072 0x29b401f80d70572 0x743bb877b09f6)))) (q (q (q (w 0x1cdc3b6814b1376 0xf5a01fc771094e 0xe403283e7003e 0x3fc0c1899b052e) (w 0x7e0a580d70572 0x8c0d6884d1595 0x19741ab82f703f6 0x743bb877b07ce)) (q (w 0x1c3435486890296 0x212c10d80aa814b 0x25405f82410e36 0xe54052820f03e2) (w 0x130c07c80ff0072 0x198400f86690d8a 0x13344e389571392 0xe7c254803f0a0a))) (q (q (w 0x33c253814b08e6 0xd439b82f30eda 0x1dec3b8801d0eee 0x5d41428248812b) (w 0x1c6c106805501fa 0x4bc0cb81510226 0xdc31886f90262 0x32c06a8a210f16)) (q (w 0x7c3c385df012a 0x27244ab822b0cc2 0xfc28284cd138e 0x33c25484a70efe) (w 0x743bb877b1376 0xbcc3b6814b08e6 0xe7c01a87370ee2 0xc0c43789d2803b))))) (q (q (q (q (w 0x22bc53880a10c6a 0x1e0406484a90efe 0xd439b8771003a 0x7e25e8100803b) (w 0x10425a819508f5 0x120c270803582aa 0x74360877480ab 0x25606c899a803b)) (q (w 0x29631f83150811 0x10fa055c5fd08e1 0x21b200ec771003a 0xb3400e40c98972) (w 0x3560af8722819f 0x7ca080c65914bd 0x107a092c90b0caa 0x4be20c859509a2))) (q (q (w 0x57e0dc83431301 0x1d0c22e84c50e81 0x22ec47a41ad8986 0xc40e6871702ee) (w 0x745b689fb047a 0xb9c2ba88610922 0x17fc31082e305da 0x146c0d68a79099a)) (q (w 0xcf4311820f0a6a 0xccc39d831b155e 0xb9c249892a835b 0x17fc30185770af2) (w 0x6b43a386230c42 0x6b6199873b0636 0x12b4252845d1125 0xc6c3a481ad0952)))) (q (q (q (w 0x14d411c81ba835b 0x188c26186d28373 0x1e2a0f8c45d0e82 0xa0c0cc83f711ca) (w 0xbbc55785970bc2 0x188417182ed05ce 0x1d0c2548a790bfe 0x1d140dc874703e2)) (q (w 0x1cec18d8749035a 0x720d6c73f0666 0xd1c3a741b990ea 0x127c28a41ad835a) (w 0x156c22c8a5883e3 0x10c4049883883f7 0x11743924093829e 0x26b409241fd8e46))) (q (q (w 0x3bc00180648437 0x2cfc1dc869e80cb 0x12f452885d50be2 0x8ae0aa863f0bba) (w 0x1d7a084c2c10211 0x8f631f8607076e 0x11041e289fb0d7d 0x8242fb86cd07ba)) (q (w 0x64c00e4209829a 0x201453a82868327 0x7ac00e42419246 0xdb42ea81a283d7) (w 0x13cc49c41a389de 0x24045678a7a8493 0x18ac2fa89410806 0x18f42ce85e30676)))))) (q (q (q (q (q (w 0x16841cc42a58ab6 0xbce1608782859b 0xcf627884eb14f5 0x1f3a1b6c41d0921) (w 0x1a7a1cfc14b1262 0x1d1a1dbc4950816 0x25c0df43c98eaa 0x13cc05f81430406)) (q (w 0xaec1d383d1868e 0xafc1a385e7050a 0x5343aa87170f22 0x81c15d43f1828a) (w 0xa14273834703be 0xfc43a185e7028a 0xa1410542078eaa 0x82c15f88288417))) (q (q (w 0xf4418c420b850a 0x1c9c1a38aed03be 0x179c0a282850416 0x77e103814b028e) (w 0x17241b3420788d2 0x65c22e82a90e82 0x22435a873d0e7e 0x1d0c41b814d0e2e)) (q (w 0x82e17f8287028a 0x2140cb8405081d 0x29ec35a876f01d2 0x52c393853f0112) (w 0xa1c17f820b028e 0xd1c37088d706e2 0x77c0a28285040e 0x39458142078eaa)))) (q (q (q (w 0x171c3ae420b8582 0xaf40248aaf056e 0x202c43b4367850a 0x39c0828027054e) (w 0x1dba1e8c2c1028a 0x394082836710e6 0xf4410581450582 0xfc61608b208417)) (q (w 0xfc41b388730029 0x82c0a680e5020a 0x82e1e882c1028a 0x154431183510399) (w 0xac400e84c3034e 0x2abc0a2887b12e6 0xa9c3ae82ff02ee 0x225c2e382851076))) (q (q (w 0x17b410383870bd6 0xd9e203842e854f 0x4408e84510169 0xabc02486270276) (w 0xabe04b85cf0616 0x2abc0448457131d 0x51c0fe82af0562 0x3a40708367074e)) (q (w 0x82c0a285ed054e 0x1c144ad80b4854f 0x19b418880890d6a 0x2abc35342af850a) (w 0xf42157c2af07a3 0x12405a43d18cda 0x2abc04487870e2a 0x11741e886a7056e))))) (q (q (q (q (w 0x7f422b8285055e 0xe9c0a382a7028a 0x24dc36840498416 0x1e1c3538aaf0cda) (w 0xa14153804909c2 0x1c5c0a587268093 0x51c0a68742816b 0xabe13c8992854f)) (q (w 0x1dba1e8c2850e7a 0x2241e8814b055e 0x1e1c3538aaf0cda 0x2d40a282850bda) (w 0xabe1058049054e 0xabc1d3814b0631 0x147a024c0490416 0x284a157c57707ee))) (q (q (w 0x23409884bb101a 0x20dc39e82ff1662 0x13840a1804d048e 0xf4614289810f0e) (w 0x101411880b103fd 0x2c6c09881970816 0xc4404488370e7a 0x2fc026809b022a)) (q (w 0x26043c38143027e 0x1da453c40b1850a 0x2d405884c30e7e 0x6b41e882a70e86) (w 0x82c1d3874f028a 0x90c39e40b1840e 0x13c45458b1b010a 0x7fe45783150f0e)))) (q (q (q (w 0xa742c382790461 0x2241018315077e 0x2cc1e083a48487 0x65c10f873d121a) (w 0x26c09e811f0f16 0x2fc04482431516 0x51415380b503fe 0xc542ef83a70f0e)) (q (w 0x12410580b10042 0x12f42c380a48167 0x8405983d1155e 0x82c0a283a70162) (w 0x2ce044898e8163 0x4408fc37702e1 0x3c0b781978026 0x29459f85f10b0a))) (q (q (w 0x29625e81450762 0x4aa0ffc3771425 0x4ea121c11101c2 0x2140958367012e) (w 0x47414f43a58486 0x189c008411d86ce 0x4c40458443053f 0x45408988bb023a)) (q (w 0x90c042845b074a 0x4c408e812c86cf 0xd9c557808904f2 0x47622d80850486) (w 0x2abc04c88651109 0xdda1b3c31105fe 0x444089829f04d6 0x10d4487813d155e))))))) (q (q (q (q (q (q (w 0x164c261816f0136 0x180c1a786210c46 0x12d425d844f070e 0x116c1b3811d093e) (w 0x81c3608145014a 0x1b04058814703fa 0x1dbc45d89a6814b 0x22c30b80850be6)) (q (w 0xc542ef84bf0b0a 0x29ec0ec80be823b 0x1e1c457811d067a 0x116456387de823b) (w 0x180415585750b2a 0x188c2c9831f069e 0x191c3f287090c3e 0xd2c22e87cf023a))) (q (q (w 0x82c0a380b5028a 0x81c3f38a6d0fc2 0x1f04058814b014a 0x476058814b014a) (w 0x18040d3892f16a5 0xc6c1a789810c06 0x187c31185970b2a 0x25f453d413d94da)) (q (w 0x22bc5c485b3067a 0x187c22e87cf0b26 0x11743e7813d0fca 0x1f740dd87df0f82) (w 0xafc00e8285023a 0x1f841058147016a 0x12405282070fce 0x188a08ec0b10296)))) (q (q (q (w 0x81c3f3811d06a2 0x476058814b014a 0xa7453d84bf077d 0x22413c82310106) (w 0x22bc05f82030b0e 0x29ea09ec3150632 0xa744048453022a 0xd3c2ba82311406)) (q (w 0x20c18886030bfe 0x7660a282790112 0x25c0088453121d 0x214096876f022a) (w 0x9e404181d9093e 0x1e1c05f83110112 0x4f43f2834b0c8e 0x51c05a811d0986))) (q (q (w 0x81c3f381450416 0x2c40a58049014a 0x2b7c0dd8ba08107 0x2c40a580a50106) (w 0x134a024c049057e 0x22941db40838926 0x1a7431a86b91066 0x19cc2ef85e7067e)) (q (w 0x2c60d38980814b 0x4762f684dd0b61 0x2752064c63f0191 0x1774415412d8bde) (w 0x76631d8ac4827b 0x19d2101c48f0bf1 0x1d2103c46b0bee 0x1b8c00a40758296))))) (q (q (q (q (w 0xef400e81490aca 0x1bf437b88f302fe 0x35c1bc8375027a 0xc3c105c7110e0a) (w 0xddc1ba80750e16 0x1dbc388870501ae 0x1c4439e849f097a 0x82c0a5870a80eb)) (q (w 0x1bdc14b82e3077a 0xde41ba813d0dfa 0x1dbc388870501ae 0x1cf403a84830417) (w 0xf941f083e902de 0x121c2674075893e 0xf941f083e902de 0x10dc4a6803e8463))) (q (q (w 0xb5426185050f5a 0x52c07f83bd00a6 0xddc37b81c50e16 0xdd409e86fd08ba) (w 0x1cf438280d706f2 0x5bc11880750bda 0xf941f0871107d2 0x1d62b2801c807f)) (q (w 0x1dbc22a82e10f5a 0xdd409e86fd007e 0x1cf438280d706f2 0x9ae366885a807f) (w 0xfa40b78231007d 0xfe38883e507c2 0x1cf41bb83090415 0x5bc01f87130462)))) (q (q (q (w 0x82e1f283e107d2 0x52c507898704d5 0x1eb400e832f0e16 0x153410584a70942) (w 0x287c18487570ede 0x1cf406b803f0e26 0x1bdc09e86fd0462 0x5bc1bb837506f2)) (q (w 0xf941f0871107d2 0x1794028403f8e0a 0x82e22e87c680a3 0xcf2135c5e70c85) (w 0xa9c05a429f89c2 0xa9e2e98480816b 0x138a155c15d0765 0xce448442e18c76))) (q (q (w 0xc4619c83288613 0x5b2194c3170d75 0x17942d3415982b2 0xa0e2b4828282db) (w 0x206a05cc0b90489 0x15ac44d424585da 0xce62b48664865f 0x150219ec48712d5)) (q (w 0x54c147434f8bc6 0xd460a888aa851f 0x4ba1b3c6351209 0x9c400e412f8722) (w 0x9ce139801c84e3 0x720c6c18d0039 0x99c00e418b8316 0x9ee13d801c84cf)))))) (q (q (q (q (q (w 0x7213ec27d0039 0x157400e43918ac6 0xb0e161801c874b 0x7213fc27f0039) (w 0x1fc00e426984d2 0x206040801c80ff 0x72037c06f0039 0xb1c00e41918322)) (q (w 0xafe15f801c858f 0x720d8c1b10039 0x63c00e41b7836e 0x1e603c801c831f) (w 0x720ebc1d70039 0x6d400e41e383c6 0x79e0f3801c836b 0x720f6c1ed0039))) (q (q (w 0x7040df401d83d2 0x67e0e0819e837f 0x5ba0e0c1c1059d 0xf841f283e903fe) (w 0x2415f87ec83d3 0x11740f484c3053e 0x176c118873d0e0a 0xf941f4816f0bda)) (q (w 0x1c4c2ef828507c2 0x1c4401f83791106 0x1c441ba8379027a 0xbc441a8600807f) (w 0x93e2c9824e83d3 0x211c2f485430e26 0xb3e2b0837706f2 0x4644798293002d)))) (q (q (q (w 0x12a453c85b70e7a 0x11fc261829f090e 0xddc37b85ed1426 0x1d2a1d8c03f07c2) (w 0xec43ab43b38906 0x1c4a167c705059e 0x1461bb82cf00a2 0xb3e2f081930a5d)) (q (w 0xb8c39e80cf0de5 0x5dc0c7860311e6 0x14b2067c27d007e 0x212438580cf11a6) (w 0xde41ba82cf0952 0x33e2b08705007e 0x284a147c32d051d 0xddc02880cf053e))) (q (q (w 0x9f40f6405187c2 0xa7e0db8546819f 0xb3e24380810795 0x1c141b984c303fd) (w 0xfa41d98a7b007e 0xddc03a83e107ca 0x1fc237403f86ea 0x52401f41ff80ea)) (q (w 0xb3c39e81ff002a 0xdd403a83b314f6 0xf941f483e106ee 0xfe2cb811a802b) (w 0x9ba08dc17715ad 0x261415941ff866a 0x17ac14f426f8bce 0xb3e02886fc853f))))) (q (q (q (q (w 0x1cf41bac0d70f59 0x150a167c2cf0462 0x1c4c1bc859d06ee 0x1474055861486ef) (w 0x52055c0d711e6 0x6c417d42cf859e 0xb0c19982b106d2 0xdde1d2837686f3)) (q (w 0x2ed21d8c2cf0e09 0xc821d9c1470f76 0x3d409243b78432 0x1b640fa842a877b) (w 0xa5c06686550c9e 0xd7c07a890b0e06 0x12ac212435f85da 0x196434d842b04c6))) (q (q (w 0x34c06683cf0c9e 0x52c1768203052e 0xdda131c275046e 0xec420343778bc6) (w 0x14400443b18e0a 0x1dbc1d88473002a 0x56118873d023e 0xddc3894051880e)) (q (w 0xdde0288704823f 0x34c07d801b0531 0x6dc1d2801c8037 0xefe5578980803b) (w 0x9c0f181b30029 0x9e16180ce802b 0x33e163808103d5 0x7ac589818d0659)))) (q (q (q (w 0xec1dd418d8586 0x9ec1bc403b82ea 0x1724074857a82eb 0x118432a41e38bae) (w 0x12041d5847c84f7 0x256423682988757 0x9a410643bb82fe 0x1d41e643c184e6)) (q (w 0x18d411443cb8102 0xf3e27087be8453 0x225a1e8c6010fb1 0xac21f0c473000a) (w 0x4021f2c1b7140a 0x3ea080c5530d6e 0x1eba01ec03d008a 0xd140df404585da))) (q (q (w 0x23f414681b310ba 0x1dc040806d06ee 0x1640e8406d8216 0x175c4b3817280ef) (w 0x179c3d887d7034e 0xa2c0c640fb866a 0x9c413381a5041a 0xe940db81ed03d6)) (q (w 0x63642a892c8217 0x39e07381910541 0x83c0bc825b150d 0x6960c987fe8323) (w 0xa5a1a2c5531171 0x6ec3ef43e985d2 0xfc62a985510fba 0xe4a202c3fb0505)))))))) (q (q (q (q (q (q (q (w 0x9243ef44078996 0x4f2124c7e70f3e 0x15c4ff413d8a32 0xc2413b87f48817) (w 0x156213bc33506d6 0x4b4307876b0802 0x4b62ef85ef0b0a 0x13a43148a431385)) (q (w 0x8a453d43098632 0x1f9418c80a10612 0x9de16182768613 0x9ba1b5cab9089d) (w 0x65a137c5a50362 0x65e25c84b3001e 0x100642782e30c29 0x20f2207c5550f6d))) (q (q (w 0x16744f28417918a 0x1d3414880f88833 0xe2c319441d8f96 0xec20cdc58f0336) (w 0x17d400780130022 0x179426f84c90c5a 0x4400783768717 0xb0c460400f8026)) (q (w 0x16340c7852a8023 0x62c36540138bba 0xafc0da8650883f 0xafc189841e884b) (w 0xafc3c843138bbe 0x61c33e86fe883f 0x1a841b8800e8857 0x436163810c86e3)))) (q (q (q (w 0x23cc48e808f08e1 0xc22047c4a901ae 0x1fda184c7e50c6a 0x80419144359132) (w 0xc8e21588ec8403 0x13240f7c1ef001d 0x26c007442b8c76 0x10ee2d185148873)) (q (w 0x11142d181f105c1 0x55445980f1001e 0xbea078c4df0c76 0x6320f8c27704de) (w 0x1b4071c0dd01c6 0x432036c487058e 0x4362438081029e 0x27120c6c2731415))) (q (q (w 0x3c20484e90b0e 0x2ddc31a80a11516 0x9be424874d0452 0xeba13bc0390655) (w 0xcae0a582e181ae 0x2992137c47304de 0x1e821d7c61b0ce2 0x12a42ff808f0156)) (q (w 0x1d4137873b075e 0x204c42c8308811f 0x23e086808f0f3e 0x102055c0d710b1) (w 0x2840cb404188aa 0x23e5d9808e821b 0xf8a137c3e90385 0x70c11a83230962))))) (q (q (q (q (w 0x8dc13780cd01a6 0x9d446581350406 0x186c1ec87cb05da 0x1cfc3e3814b08e6) (w 0x8d2036c79b00da 0x216406981c30646 0x4d44258357046e 0x1f0211bc2ed0296)) (q (w 0x1b604787c500da 0xd5c18d84bb0715 0x4343e582ed0c76 0x18ec0ec8abb028a) (w 0x1e6c036848308aa 0x6d4028406d811e 0x4141588b2701ba 0x53c04082c7068e))) (q (q (w 0x1b1c387809c811f 0x261c50789db07ae 0x52c06b8297013b 0x1f4c3ea808f0e82) (w 0x23e30d845d0f9e 0x1f444248ba3089d 0x113c44787d0821b 0x76617182ed08ba)) (q (w 0x1d0a086c45d0219 0x1534086426f8156 0x1b40478319112e 0xb6016844e811f) (w 0x2041e5816707bd 0x43603a84550912 0x4343a080ab0059 0x1b4047845d0c76)))) (q (q (q (w 0x3a047c06d1102 0x4360ab88d10a7e 0x2c3a13ac3891085 0x53c08282b1036a) (w 0x23c04082c7068e 0x8a455381ee8647 0x7be2f383470c6a 0x4d411b84b104c5)) (q (w 0x7bc3e5814b1196 0x186c3e083230e7e 0x1e6c3df87c50f8e 0x2712036c06d011e) (w 0x1d431d842b031a 0x1b42f384e7068e 0x23e3ac800e80db 0x63625883951629))) (q (q (w 0x652036c06d083d 0x2bc0b583cd096a 0x2be241845700fe 0x14ac1bd85d90445) (w 0x3a0cac5e10a5a 0xe4429441ef89d2 0xcd416181f08447 0x1b6036863d0bce)) (q (w 0x24a20f8c4ed001d 0x33c0f6821f067e 0x6dc1d28081058e 0x120c1ce8954819f) (w 0x2d8c1b38832843f 0x8de2ce85e30c6a 0x1b42ce81b70731 0x6dc07b82368647)))))) (q (q (q (q (q (w 0x3de036844f074a 0xc8c07b88490631 0x9b207bc3231032 0x178c22a8419118a) (w 0xe9407b863b0b3a 0x68c00740f780da 0x68e2ce863d0c52 0x15d40d1891d089d)) (q (w 0xa942de840316c2 0x9f431e859d074a 0x3dc00680f700da 0x4b4314800e8347) (w 0x47a11bc0a10c6a 0x26fa037c06f00f2 0x6dc4cb40798bc6 0x107a08fc285057e))) (q (q (w 0x3b444341a38346 0x4d418d8263060e 0x1f2c46582ed06ae 0x1cfc002838f0296) (w 0x33c3cd85490a8a 0x1f1c2f1868f036e 0x1b41d2859d0f82 0x33e0d183230f7e)) (q (w 0x208403c83c11185 0x16742f184e71222 0x33c31d8767074a 0x1b6036811f00da) (w 0x1e61ac8bb906ad 0x1ee14c807b08e1 0x33e50983b515f5 0x209a08fc2e914f1)))) (q (q (q (w 0x68e41485d7069e 0x98e28c85570c19 0xa1416080490dc9 0x3a44bc82a884db) (w 0x6642c688f4854b 0x1cc13a4323862a 0x1241ac4275833a 0x5f406c8298869f)) (q (w 0xa661cb844e82fb 0x154c3f480070fdd 0x197c3fb400780da 0x1d321b3c2990ea2) (w 0x186c3048a69075a 0x10cc135800e871f 0x17bc31a8229029e 0xe3c22787410bce))) (q (q (w 0xae413b80fe871f 0x35c0a58a5504ef 0x117418d8309071e 0x11741c742b980da) (w 0x19f435282f6872f 0x69c0e682170312 0x2954169828515da 0x240a5884b0a36)) (q (w 0x1f9217bc06d08ba 0xd9a1d6c7cf0f12 0xeb400482f70aa2 0xc6c03682b9072e) (w 0xebc0b442b988ba 0xdac3d442f788ba 0x29944e6836a86cf 0x117415c81690ce2))))) (q (q (q (q (w 0x197c3ee42b98c36 0xe5e42482b886d7 0x16ac464819b059d 0x66e34c804f0aaa) (w 0xbb44588813052d 0xe5c1d483970572 0x15442888746859f 0x6ec4758744872f)) (q (w 0x1b42a985e5072e 0x8ec34087a6875b 0x280420a81c312ee 0x27b41b9851b05de) (w 0x10a4425814b14aa 0xebe2548a4d010e 0x141c50084d50a05 0x21c254861b0092))) (q (q (w 0xed615c82cf08e6 0x1d021e0c3b9001d 0x186c22e83af0eaa 0x1d543a243af80da) (w 0x1f4a1e4c3c90376 0xf2e036855108ba 0xf241e5845d11cd 0xed41d785510aa6)) (q (w 0xebe167806d0572 0x116445d81510cd5 0x1841f68727037e 0x8140d384f303a2) (w 0x70c5768233050e 0xfc422e87cf11f6 0x1241ad82ef05ce 0xb3c1d787e1050a)))) (q (q (q (w 0x81615c806d0c36 0x180c17883c30401 0x1d1a100c4a9023e 0x1e8212ec7a304ba) (w 0x89a143c68f0cbe 0x89e31e830511fe 0x154c06d82870f45 0x66a167c54b0aa2)) (q (w 0x53c1b8813f0222 0x186c39d87a114ae 0x66c279837e8337 0x74c11d81ae8337) (w 0x9720d7c17f1172 0xbc409c419b8336 0x66c53c891d01ae 0x12a418d8201035e))) (q (q (w 0x1ab43738473010e 0x81419286af0d0e 0x66e15c806d0c36 0x154c1438ab90f45) (w 0x66c0d7c54b0aa2 0x6220cdc20500da 0x744301821700be 0x18dc28d81a7039a)) (q (w 0x186c11388110012 0xb3c100c47300da 0xc94356867b0336 0x12a4102806d0c36) (w 0x11740b4419b8572 0x66e102819b050f 0x1e7c22e8ab90f9d 0x66e102819b0573))))))) (q (q (q (q (q (q (w 0x7ba102c6090fed 0x18d451680a1025a 0x4e448e412d8bca 0x6423841398952) (w 0x164448e41e583ca 0x12b414141ef8952 0x3a167c6030c02 0x137c31685f51166)) (q (w 0xc16264863b0bca 0x139c192c8b30855 0x179c0cd863b0636 0x13042ad84168337) (w 0x115431d859d1122 0x17542fa83c086ff 0x87c31687e90b92 0x18ec03685e509be))) (q (q (w 0xdfc44b421f8992 0x87e0368551043e 0xdfe184865d071d 0xdfc1d7c2ed0091) (w 0x66c1ac835506ff 0x27041b343b588ba 0x14ea1b3c61b0ce2 0xa4c23883f70706)) (q (w 0xd140e681d10c06 0x11840be811f0352 0x1dc13d417d8952 0x80431b867f034e) (w 0x186c0be81e51022 0x12a422e808700da 0x1dc1f687a280ef 0x2ae41da83670f3e)))) (q (q (q (w 0x1c456c407789e6 0x79655c879e82fb 0xbda03bc34700ed 0xebc1aa42018666) (w 0xd1c1bf42f786b2 0xdfe0b4835906aa 0x1de22e819b00ee 0x841bf863502d9)) (q (w 0xbbc17583090cba 0x83c22e819b06aa 0x8041b3416d80ee 0xd9e22e81690403) (w 0xdfe1b384a9163d 0x69c0e682170c05 0x1b430d82270c6e 0xae41b3837f0952))) (q (q (w 0x17fa03bc07702da 0x28ea0b6c603043a 0x137c31d838b064e 0xd3c03b819b068e) (w 0xe7c1ac421d8336 0x113c2f7823d0e82 0x18ec22e819b043a 0x8760cd82f700ee)) (q (w 0x87422e830502d1 0xe3a03bc34700ee 0x1f7c32e83971092 0x15442f284730336) (w 0x1a10ec06d00ee 0x239c1d640078cbe 0x874003836b1092 0x1b403b855308e6))))) (q (q (q (q (w 0x7641aa4007868e 0x1b403b85530336 0x1e0cd8007069e 0x66e14381af00d9) (w 0x87a003c077000e 0x1e0038077068e 0x186c0e18331071d 0x1de12d8255010e)) (q (w 0x6820d7c14b071d 0x290407f41a1867a 0x6843a68291083a 0x195c230856108b2) (w 0xf6439881af00f2 0x1174043830900ee 0x1de036800704c2 0x158422c81a104dd))) (q (q (w 0x1e613088490e4e 0x1c03c834700ed 0x25c028407780da 0x54405f890f13b2) (w 0x29a4028c4590f0e 0x94c30d812d0e62 0x1b403b800704c2 0x280421e4079868e)) (q (w 0x1a5436f8a7906a6 0x142096c4a9149a 0x1c9c129805189e6 0x95412d812d0343) (w 0x1e4003806d04c2 0x1de22e808700ee 0x9740d48057039d 0x35c06c829300d6)))) (q (q (q (w 0x27fc37d813914f2 0x19bc23086910ca6 0x12a40368337000e 0x1cac38c87a280d7) (w 0x95c53c82e31492 0x21c003825300d6 0x1ae1a3806d08ba 0x1c7c0ca80611439)) (q (w 0x1b42ff80510aea 0x144439d800704a6 0x158430182e30bca 0xa141138981034e) (w 0x804254851b00d6 0x1dc0f2834700ee 0x1de1ec87ee80a3 0x19541c789ad0409))) (q (q (w 0x276c0bf809508c2 0x1c03682550f5e 0x1dc1a3845d010e 0x243c4802080ef) (w 0x1174036830900ee 0x21c096407780a2 0x96c12a826108ba 0x4e602287dc80f3)) (q (w 0x1b40d0c2610341 0x1dc03c8139000e 0x1de028800700da 0x5fc47983bb04b9) (w 0x2042035c06d00d6 0x24254861b044e 0x1174036806b0273 0x14403b820103ca)))))) (q (q (q (q (q (w 0x1ebc1a9809c80a3 0x2ddc4478869014a 0x5a4003861b089e 0x96c096806d08ba) (w 0x1f4c3e7826104aa 0x1174043805102d2 0x2a62028c00700da 0x4b43fb406b8c6a)) (q (w 0x96c395845900d6 0x1f7c3f9826104aa 0x152c2a887e90336 0x1c129806d00a2) (w 0x8dc2d2876a80a3 0x4b2035c5e5111e 0x12a4337826104aa 0x18a4499800e80ef))) (q (q (w 0x1c12986350142 0x29a4183409d8b3a 0x2742ce861b143e 0xca204ec34700a2) (w 0x113c392833f03f6 0x1b4130809d0532 0x167429a800704a6 0x2761b3845d00a2)) (q (w 0x17242fa8921001d 0x3c21b80d08143 0x29626184e90a02 0x284007858307fd) (w 0x16ac34c85f51192 0x12a42aa80a3014a 0x1c12980510b3a 0x27403c8169068e)))) (q (q (q (w 0x28622e806d000e 0x1cea052cab90f41 0x18f40ee40d191d6 0x1484479857501a2) (w 0x167412980a502fe 0x27403c816900a2 0x28422e806d000e 0x1b403c80a10272)) (q (w 0x1e604e845d000e 0x249a050c51b06d5 0xbcc072816305fe 0x1140d040a59016) (w 0x27400380a10fba 0x14d430d824900da 0x117403c87cf00a2 0x14442481ba80f3))) (q (q (w 0x1fac03b40a1813a 0x1c03c85530142 0x1e40cd809d00da 0x1dc1b583a880ef) (w 0x1b402880790aa6 0xb403bcbb300a3 0x94c078402d80a2 0x10ec0074079800e)) (q (w 0x94c55e8a3b093e 0x5ac22d802d0c76 0x98403b81fd09b2 0x139c028800700da) (w 0x1e4016400780a2 0x144003845d02d2 0xa9c4ec8854800f 0x11644148151051a))))) (q (q (q (q (w 0x232c30882530e46 0x1f2c1a582ed0382 0x1cfc0a5806d0592 0x6ac005402d800e) (w 0x236c0e880190182 0x661308b8500c2 0x5441b881991699 0x1c00c8723017e)) (q (w 0xb403684730012 0x22c41a380070e7e 0x273c00387c50f82 0xec200cc0070c36) (w 0x25c08880bd00e2 0x4fc04884531176 0x4341a08143017e 0x9541af402d82a2))) (q (q (w 0x14639f814b1096 0xbb43088723005a 0xb243e587bf0f8e 0x1c03680190f82) (w 0x2764034837680e3 0x54422c80330482 0xd6c391803384a6 0xf0c0e182e70c22)) (q (w 0xc6c03881df0a62 0x1f2c3e287c70c36 0x1c03687c10592 0x1c61a3807080ef) (w 0x1c40ef803306b1 0x1f0403b80310e46 0x7c2019c00700da 0x18d42f388a50452)))) (q (q (q (w 0x1c61a380070f96 0xbb428282030c15 0xec445d817c80ef 0x6fc576828d0516) (w 0x1dc0a5873f00ce 0xfbc229808b1412 0x13d4391800f02a2 0x1f1c176861109da)) (q (w 0xcc03884c30f8a 0x19e003806d0f82 0x75432c85b90dad 0x104c1ee80f508ca) (w 0x1e63aa873e80ef 0x14141f984a300ee 0x1c403381df0a06 0x1f043e380330986))) (q (q (w 0x6400387bf0f8a 0xb40e0401980da 0xd2c1ab831b0346 0x1f2c17686110e46) (w 0x1b43e080190ace 0xd1c0164033800e 0xcc033c14b0e7e 0x1f2c17686110e46)) (q (w 0x1b43e080190ace 0x239c03c4033800e 0x1f0400c87bf0066 0x1cfa019c00700da) (w 0x9541af831b005a 0xcc3e388cb06ae 0x1f2c17686110e46 0x1b43e080190ace))))))))) (q (q (q (q (q (q (q (q (w 0x18443918067000e 0x642b387cb05da 0xb6003806d0f82 0x78c45a855b120d) (w 0x1724217887306ee 0xd1c57a86e1060e 0x642ce802d050a 0x4dc094402d800e)) (q (w 0x4341f4808b0196 0xd7c39f81630386 0x10dc18d825304aa 0x14141ab835b093e) (w 0x1f1c30d81350a06 0xbb430887230986 0x2d32019c00700da 0x1ebc3e1889f133e))) (q (q (w 0x94c03e8ad880cf 0x1cfc1a3810d00ce 0x1efc01981450296 0xbb4308872309e6) (w 0x1f0400c85670f96 0xce003802d00da 0x1cfc13680a51129 0x178c036800711ce)) (q (w 0x2e1435b8a2880cf 0x2014517407184c2 0x1194038872306a2 0x1b8439f842f01ea) (w 0x127c03383470e5e 0xa1402487c30a06 0xb426180330376 0x642ce87c100da)))) (q (q (q (w 0xd1c1924019800e 0x139c00c85e70c76 0x46c16b40198032 0x1f40b18347021a) (w 0xd2c027854b161e 0x1f2c17686110e46 0x154c3e181bb0ace 0x1b400c85510f8a)) (q (w 0x1f2c1768051000e 0x1efc3e381bb0ace 0x1f142a987c30cbe 0x1c03680190aa2) (w 0x1d9c207800e805b 0x1f02019c59d0c76 0x211c1cd8033005a 0x15442a987c50f86))) (q (q (w 0x66003806d0032 0x22da016c1f9033d 0x1c00c879b0c36 0x158429540338bce) (w 0xc441068177045a 0x175c2e6828b052a 0x3ec3eb8ba50f86 0x36c16283350c7a)) (q (w 0x179c00c879b05c6 0x1e6c31e81ff000e 0x1c2f387c50032 0x158402580a6809f) (w 0x112c31e865b070a 0x40417181f68097 0x12c3e189590f5e 0x149c26184650726))))) (q (q (q (q (w 0x1b400c879b0f8a 0x1ce41f780070f7e 0x122c2cc826b001e 0x179c019804f0e7e) (w 0x1c00c879b0c7a 0x16643b0800e8067 0x18f419d83650bea 0xcc2ce80190f36)) (q (w 0x343cd4033800e 0x1c00c80330097 0x2b6421c80ba800f 0x111c007401982a2) (w 0x9fc56c80190067 0x9c413387f4809f 0x19e420861480a3 0x3a036c1130125))) (q (q (w 0x4ec278812114c2 0xc5c1a18099017e 0x1c645781510606 0x26c48784f116f9) (w 0x3a03bc151088e 0x1ebc1414079897e 0xfa41db40918b52 0x13e0a8804e812f)) (q (w 0x183204dc5d70845 0x260204ec58b172e 0x2860db829f0bb2 0x2abc106828b0569) (w 0x29e275800e814b 0x2b6a016c5890059 0x2ee28c85550afe 0x15fc3968b7b001d)))) (q (q (q (w 0xe140168b4c8183 0x23a446a8376805b 0x4c0d880a481a3 0x1ea2009cba50562) (w 0x3c63cd879f0952 0xa2207dc87d0e7d 0xd82080c14502ea 0x436324830f051e)) (q (w 0x17b4028815306f1 0xbc434840518586 0x228c1ae411b85d2 0x48606b84710bfe) (w 0x120c40a84d7001d 0x22fc2d989248253 0x4b6241863f05fa 0x15540ac890705f5))) (q (q (w 0x9c45ad41358a32 0x4a09bc8cf02a6 0xfe44284013955e 0x188c29183208273) (w 0xb0c037810a8277 0x42e0a48a6280df 0x180204fc343013d 0x2cf20acc6030dd6)) (q (w 0x16c32a4169836e 0xd5c50d83e682eb 0x4dc13382fa82fb 0x1b40614137919e) (w 0xccc15883690502 0xb1c1f2406d82ca 0x66e1a184f68187 0xac204cc0991229)))))) (q (q (q (q (q (w 0x128c19b41a1836a 0xae015879c8347 0x14e20d5c8bd0f95 0x1f62023c537008e) (w 0xdb4310402b8056 0x1c020d7c3210c46 0x76c0fa83fb0dd2 0x70e00387f88363)) (q (w 0x540de85d912b9 0x9f4161802703ce 0x5a200ac1b7074a 0x1c1c0bb801d04e6) (w 0x177405d400b8016 0x9e0038802803b 0x15c205dc4350fbd 0xfa40d741bd85e2))) (q (q (w 0xe343f041d58432 0x83c59e41d98ad6 0x76e1f383a5036e 0x1f9a0eec0070f55) (w 0x128c17c41df800e 0x165404141e3866e 0x1a5431086230dde 0xc7c32e40838642)) (q (w 0xb9414b41e593f6 0x7d606a87ca83e3 0xd120fbcb3f001d 0x10120fcc9fb12fe) (w 0x1b5407c41fb863a 0xae01587ce83ff 0x192037c1b300dd 0x19607c80ff03fe)))) (q (q (q (w 0x1fc20d9c1f50f81 0x7143d141f5800e 0x7143ce42018fee 0x2274210810c8407) (w 0x8043cd827d0c82 0x1f6400a87a8821b 0x436100810d040b 0x87606b82f5052d)) (q (w 0x13ac027c07f009d 0x5240e2871f171a 0x814101839d05c2 0x1f7a03fc201021a) (w 0x1e7a086c7a31526 0x80400ac49d002a 0x2e0a03fc07f0056 0x8164ed8851138e))) (q (q (w 0x87e0a582e10f89 0x172c18b84210c25 0x5a41d183990baa 0xe741d281b7053e) (w 0x282c053422785c2 0x5a41d18b8d04e6 0xe741138647036e 0x2a053c3a509f2)) (q (w 0x3e40ff80530282 0x29c3df80d701fe 0xd2c0a5821f074a 0x130c5d5400b8c36) (w 0xe645c685d90b26 0x17a41d281b7053e 0x12dc03c40a7873a 0x168418140798c26))))) (q (q (q (q (w 0x5a631f80c91512 0x115431f89cb011e 0x1f643e781b70bd6 0x2c05d83a5014e) (w 0xc0c03c400b80fe 0xb341cc85d50b96 0xe740db829f0746 0x1f6a03cc1c3074a)) (q (w 0x9c03c807f800e 0x7143cd400b8016 0x20540b4800e80f3 0x13a047c7dd0496) (w 0x87e05a80a7915e 0x1ea2113c5670fb5 0xf842274229801a 0x1f12005c00b08e6))) (q (q (w 0x51c06a422d81ae 0x1f1401c827a846f 0x7cc48580f901fe 0x8b410080bb0296) (w 0x2ee23980870016 0xca100c04305b5 0x33c5bf4033889a 0x1e82116c00f13a2)) (q (w 0x22411682630f5a 0x1c7c45789eb1702 0x7043cd80d716ba 0x12743cf422d838a) (w 0x492116c22d038a 0x3e407f8039018a 0x28c06040c58296 0x126c3e140a38bba)))) (q (q (q (w 0xc5c07e80430146 0x3340928b8100b2 0x21c0a580c501ae 0x8b41a581c108e6) (w 0x23a021c0bb0016 0x6cc00e855b0f5a 0x804092401d970a 0x51c130885301fa)) (q (w 0x35c06681b300c2 0x2ec1168043003a 0x7623980870016 0x10e00381c50f55) (w 0xc0c05187ad03e9 0x1f3406b855b0dda 0xd2c0e080070386 0x76005801d0086))) (q (q (w 0x2d32021c1c50f41 0x1eb447987ef02ee 0x2a450984eb001e 0x1cc43e580d7073a) (w 0x23743e580d716ba 0x743d4800b0fee 0x3140b887e4811f 0xe743e580d7011e)) (q (w 0x743fd87f7004e 0x14101401d8016 0x1efa047c01d112e 0x2a63ea80c501ae) (w 0x2cfc0b484db001d 0x115c0b589e90ab6 0x1efc06b8b850e4a 0x23c05487cf097a))))))) (q (q (q (q (q (q (w 0x7444b80050016 0x2c00282268017 0xef2002c01d112e 0x113a005c14b08ca) (w 0x2bf2002c01d000a 0x35c14b807b05c6 0x762ee8adb0baa 0x632047c0430afe)) (q (w 0x255c349868b0d86 0x26ec5078479094e 0x22bc00c40a9810e 0x524053871e8177) (w 0x35c054808e814f 0x2b6c1718b988183 0x17742bf829700f6 0x71405380c1157e))) (q (q (w 0x14d403c807501ae 0x1440ee407b800a 0x1e203dc20300f6 0x10a03dc07b08ba) (w 0x35c3d6808f0ac2 0x21a021c07b00f2 0x283c0c640798416 0x1a14032805b16ae)) (q (w 0x198c32b86c70cfa 0x84407f86950d22 0x5f202dc14b03e2 0x27d4085406593b6) (w 0x7940a580650caa 0x334457804f0e46 0x79402d80d701a6 0x14021807908e6)))) (q (q (q (w 0x3c2d9842680b7 0x13c4007407b969a 0x176411183b90756 0x63c00981d7077e) (w 0x17742f688af00f6 0x153419587c3102e 0x10c239805b0a96 0xb843e6405b800a)) (q (w 0x52c239800700b6 0xcac3df405b8086 0x16c021814b12ea 0x82c3ea408f80f2) (w 0x3060038386814f 0x86a02dc05b011e 0x2e2047c5510e0e 0xa2c1f587291176))) (q (q (w 0xd6418d82b5174a 0x52c5c280ff038e 0x2e62f6817f02ee 0x35c3e188af00f5) (w 0x23c0bb817f0172 0x1e40a5834b0382 0x2e602d8043000a 0x15842bf801d0f7d)) (q (w 0x2c047817f10d2 0x1405c80790296 0x9da005c05b0086 0x11cc00387cd01ae) (w 0x2c060814b1216 0x23ca005c04300b6 0x1e7a00ec0d71622 0x10e0e288631522))))) (q (q (q (q (w 0x7402dc27b0cfd 0xf401d884c803b 0x514021403b81ae 0xf6466847305c2) (w 0xc64015845d0355 0x784310402b807a 0x16541ca403d8b2e 0x6a021c047162a)) (q (w 0x195c001800101de 0x2d5c04381f10d2a 0x7c404386530cf2 0x417582968003) (w 0x1a5436380428003 0x1f02001c68d0d06 0x10e005801b803e 0x401d81830005))) (q (q (w 0x10c06b80018662 0xac239808715de 0x5d2021c0050016 0x3e407f81ff01d6) (w 0x19540768a62811f 0x19404780d3019a 0xac3df80d5046e 0xac5778319014e)) (q (w 0x35c577800080cb 0x29c032845d0003 0x14005802b0086 0x1961348af88087) (w 0x1f0431f87c3025a 0x10c2a6854b0016 0xe400e408f800a 0x35c07c80ff0282)))) (q (q (q (w 0x20540cb8516803b 0x87c241863f08aa 0xac047801d028a 0x14021854d0016) (w 0x18fc032877c8073 0x153401c831910d2 0xe6002800b0086 0x45a021c077001d)) (q (w 0x2e24045866706f6 0x1c9c4578043097e 0xf4c20084e48087 0x11cc31f8815032e) (w 0x6c06b8b850086 0x1952021c5350056 0x5fc151803b0e0e 0x20c434a804300cb))) (q (q (w 0xf400d80d70662 0x6e015855100f2 0xd62021c0d50631 0x51c13081d112e2) (w 0x154400d804300c2 0x8ac43440438056 0x20c434a80650632 0x10c22e80d70662)) (q (w 0x70401e80790036 0xac1a580390aa2 0x1f3200dc0050016 0x5140204039800e) (w 0x9ec34a403d897a 0x153404a803b130e 0x1f9c01e801d0422 0x11741ea80f7070e)))))) (q (q (q (q (q (w 0xd2c01c80d703e2 0x1934399403b8056 0xe1c5c287e7097a 0xe406b803b000e) (w 0x14005802b0036 0x6e4ec83768017 0x2a2015c00b0f95 0x1ea4080801d0a9a)) (q (w 0xac002845d01ae 0xac22e832b0016 0x1b2408a80188077 0xa0422784c3019e) (w 0x165c30f401988b2 0x23cc0bc821c807b 0x1ea400c8067007a 0x35c5ae87310ff6))) (q (q (w 0x7cc0ff827a8033 0xec00c814b14aa 0x1fec002802b01ae 0x138405740198016) (w 0x153400e81470e62 0x1fec47080010a96 0x6227845d0fca 0x115c2708ad50251)) (q (w 0x17b41148b850e62 0x35c22784830002 0x1400c87e50056 0xaac00d40018016) (w 0x9a002c15d0502 0x1efa000c00b0002 0xd72005c79b00a2 0x23cc23881ef004a)))) (q (q (q (w 0x86400584a9123a 0x35c00540198002 0x3cc235400b8032 0x2da00cc4cb07fa) (w 0x25c00c832f0346 0x10341c686230206 0x13e400581d90996 0xf6c10a401b8002)) (q (w 0x400d80258696 0x6dc3b1806e8037 0x70c0ee807f0586 0x212401c402b8036) (w 0xae00d802b0002 0xac01dc45d0071 0x1164002401b8036 0xcdc25581e2800b))) (q (q (w 0x212401280388057 0x180a005c0010016 0x193c1ee811b0946 0x40c04b80d31502) (w 0x132c10a84650c46 0x101c2db81d9081a 0x12ac31c402589f2 0x117401280388083)) (q (w 0x2e000801b0016 0x1e7200dc10d0fa5 0x1963e78043801a 0x56005801b002a) (w 0x1e7a00dca930f35 0x6e00d806780a2 0x143c32288150ae5 0x19c22a8483151e))))) (q (q (q (q (w 0x130c0b9801d028a 0x165c310861f0476 0x8641f4801b0106 0x2a4c3f3401d80ca) (w 0x19400e800703ba 0x35c00d8064803b 0x2c0008015003a 0x6e0068880802b)) (q (w 0x12a008c0110f35 0x2c00a886708ba 0x1e9454987d4802b 0x2c00a87e10416) (w 0x8e437481da802b 0xfec1a583db0f8a 0x117417686030c02 0x1a5c37884ae803b))) (q (q (w 0x117400e81f10432 0xfec599834b07b6 0xec17686030c02 0x76000800b002a) (w 0x12341d9804f0e45 0xd2c1ed81590dd2 0x180c30083fb025e 0xec42c845d05da)) (q (w 0x400a800b003a 0x1efc1e786d2803b 0x1f0400e80d700cb 0x5442c800b01ae) (w 0x2ac032400b8002 0x543608042802b 0xe142c440158002 0x104408a800f0896)))) (q (q (q (w 0x130c16f86c91662 0xc84119823f0c3e 0x127c25284ad1126 0x86405580870242) (w 0xdd40a980d707d2 0x2ac3cf83750fba 0x26a409c401d8f82 0xc842db89590a9e)) (q (w 0x7e40de8235035e 0x864090404382fe 0x4ea033c0d70952 0x1408886c90986) (w 0x8641f48b5d0e46 0xaa002c2150f36 0x188430f8321099a 0xa4c4d6406f810e))) (q (q (w 0x1a540c286550c06 0xac2a880cd01a6 0x164c05687c50b6e 0x10c3e187bf00de) (w 0xae0668087042a 0x1be1ce824f0159 0x1bc3e28551007d 0x1f0c00285a90056)) (q (w 0x85402180670f7e 0x4005801d010e 0x6c40484005802a 0x28e459983fb10b2) (w 0x13e402582ed0c06 0x4005800508ba 0x103401281d4803b 0xae0ec885910ce)))))))) (q (q (q (q (q (q (w 0xcba01fc0d70f81 0x9400c810308c6 0xfc206838d0996 0x4002801d0056) (w 0x1f341ba8066800b 0x400a81df000e 0x1401d80050016 0x1d0c53c873e8003)) (q (w 0x1cea002c0010d82 0x1d0400282ed00a2 0x32400740058002 0xbf425e8303061a) (w 0x120c09682690c7e 0x2e000874d00ea 0x192a00ac39d0141 0x2ebc0238a0f0c3a))) (q (q (w 0x663a387490d2e 0x6428d81870529 0xc743298679002a 0x97c12c83570636) (w 0x1c5c05a88a106b6 0x1d24457873f009e 0x1d3403a80070e9e 0x1d04002800b0e86)) (q (w 0x161c12640158002 0x3c1b7889d065a 0xc3c4578153026e 0x1d43a08007018e) (w 0x5439d864104fa 0x5600080050e9a 0x17542e58a8b0c25 0x6dc14f8b5f0732)))) (q (q (q (w 0x214200cc075073a 0x261c50786970ade 0x1cfc3a48745175e 0x2a2a00ec0010e8e) (w 0x26c1dc82d509e2 0x4c0eb89810bb2 0x15fc03d818f155e 0x17b400c801d0bba)) (q (w 0x1d3c4dd88af00ea 0x2d4000873f000e 0x5417182eb05ca 0x1d0c3a688af009e) (w 0x43a080050016 0x2c0e2873a8017 0x1600080050e9a 0x1774545809d001d))) (q (q (w 0x1400086b28017 0x4e003874e800b 0xe9c00086c10e85 0x212402140158002) (w 0x1d3c00a87490e7e 0x140008745000e 0x1dc54582508033 0x184414d87170196)) (q (w 0x7600a80050002 0x3a012c7ad0009 0x109c2408a8b06c6 0x17b41ce8b81062e) (w 0xf4329402b915e 0x1bec38089c714da 0x25643a9837d0afa 0x94065802b0e8e))))) (q (q (q (q (w 0x71439d81c10322 0x1d3c2a9817f0e92 0x543a6873f000e 0x1d1400c8001000a) (w 0x102a00cc0010e82 0x6a40e681cf13f6 0x5c14980d900c6 0x21243a485510b6e)) (q (w 0x118458f8a79023e 0x1c3a780050952 0x5e000873f002a 0x6400b806f0e8d) (w 0x43a080070e9e 0x28c171801c802f 0x76457807b02ee 0x158403880770015))) (q (q (w 0x25c40e6400b915e 0x2c38b82610062 0x5dc00e87470aa2 0x1cec0e088af00f6) (w 0x1400a8019038a 0x400b874d0e82 0x1f62000c0010d66 0x7b2002c319047a)) (q (w 0x5615881eb10d6 0x430182e300d9 0x1d400a401791ee 0x41406e8231036a) (w 0xb1c0a78081164e 0x1f0200cc001002b 0xbac102401d8eca 0x23a443984ce804b)))) (q (q (q (w 0xae000814f11aa 0xae01580e30001 0xaa01dc31b0161 0x242015c001090e) (w 0x132c3008103063a 0xbb400c840d160e 0xac0028000807b 0x1c944b6819a807f)) (q (w 0x6417183030c22 0x40a7802b0632 0x12e01587be808f 0x26d417289d70049) (w 0x640a686111376 0x2dfa012c02b0632 0x2abc40f84310246 0xc0c5bd844902de))) (q (q (w 0xac5c4807d0336 0x53c2bf85dd000e 0x2abc04c404f8002 0x53c18b8303008e) (w 0x13c0fe40478002 0xac06087d5004a 0x834557890280a3 0xac03e819b0892)) (q (w 0x53c02380638002 0x157c440802503fa 0x400380c10faa 0x9601587d90096) (w 0x9601284f9007d 0x11e012802b0691 0x1e7416280170f7d 0xac18c8025008e)))))) (q (q (q (q (w 0x11400c40178002 0x14c4128106808f 0xb3c42c81e90196 0x224c18e804502ce) (w 0x180c25284ad1666 0x9400c87bf05da 0x13e4453879d0faa 0x1c00b83870002)) (q (w 0x53444440178056 0xc64265804f03fa 0xac3e380070f9a 0x9600b845d0f96) (w 0x1f2435e838112b1 0x7cc1f9805d00ae 0x5340e988b9136a 0xbac03181fd04c2))) (q (q (w 0x53c2658a6d05c6 0x1f1c00387cd0632 0xac00c817f0002 0x643d7801708ba) (w 0x11743e580250f86 0x740004025802e 0x1f2c00b845d09f2 0x76012801708ba)) (q (w 0x1f34015803d0631 0x7400b845d000e 0xb426d816e804b 0x208c22a8acd0836) (w 0x180c24f8a390aea 0x740ad84f905da 0x400b845d0032 0x72012c0250056)))) (q (q (w 0x943e1401d808e 0x7600b845d003a 0x1f2c000855f1101 0x5c22e801d0056) (w 0xda43da85be804b 0x2204162828108b2 0x94000802b003a 0x4445b48376805b)) (q (w 0x262404980cb164e 0x164c0b2802d012e 0x1034583838d0636 0x1f3400685610632) (w 0x220416287c7000e 0x94000802b003a 0x16c01708ba 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1245237),(1,21103644626026187743728264119004233734),(2,963854441219096662),(3,255),(4,8412152194057900466201),(5,9335083943819402682392),(6,1843393),(7,14631420108),(8,123700695793704),(9,10201579544),(10,1253416),(11,6980026421),(12,434216),(13,15101247552),(14,6979854389),(15,16980386007),(16,138546787024920),(17,69826370871355),(18,8322351157),(19,16912466044),(20,8560316192426804510918),(21,1761333),(22,15368781877),(23,9335097462319832473652),(24,436884902143926289),(25,14631444625),(26,1013431976446320848),(28,1032276),(29,118209445879847),(31,68176164077621),(32,15053106172381042024526),(33,314474552821514207505485832233),(36,4362502177),(40,76473007708264655510577205),(42,15101255888),(45,161084157771780),(50,15100198996),(53,1148557008570081332),(59,14430101649),(61,125908712874148),(63,14362329174),(66,8117414157132810461236),(67,876630),(72,309517955854104914440680226857),(79,123708951093408),(82,135252279673004),(89,936843840987472007),(93,9335020889577939411080),(95,14899576977),(97,1040415635085705256),(104,7969961801733610045586),(109,1581108),(111,84122639949876),(112,10000425012),(114,10268876852),(115,6936804518167793008680),(116,10000310324),(120,1135030264285339712),(122,391835709717291015),(125,1134990675491397656),(129,68725987065933),(132,1031441972680376372),(135,972878685320454277),(140,314474552821496191459587948569),(142,127008694264015),(147,1824005133320118278),(151,69825901289551),(153,1004423675800354956),(154,127008962519193),(158,139103724937412),(175,118209446797447),(176,14429986868),(182,8389361709),(183,119861130412236),(194,314474553005990655443782287404),(196,10773348927599370608644),(197,95118829191208),(201,125905154768936),(202,584377824689692690899568074804),(204,125905692565556),(206,125905155432500),(207,774709854475821097),(208,104465953775656),(210,1031425479670136872),(214,105013562023960),(218,11208286248),(219,15503515688),(220,125906698272808),(221,15504023604),(223,1035923583015108649),(225,15436071014),(226,2072769),(236,123153826013271),(239,15033417824),(243,8560118009300832780328),(245,8560118003803140194344),(251,9335065932174101938336),(253,314469716896838773715000213548),(254,14362476560),(259,21104029996758604189107398690753314848),(260,38388006936217795735068689),(262,12483674284),(265,35738289020960),(272,12819341489),(277,1139536614907363414),(279,138554371768461),(289,990895282853142580),(290,604170356326697856801511579709),(305,139103724937421),(306,572025876515348512),(314,1031405688260173876),(317,222656808927236),(322,1466420),(334,101715899752500),(336,846777896022474804),(338,73752592410659409078820916),(340,9002857882567748780084),(343,68726389776461),(344,12752191654),(350,104465953792135),(351,12415565864),(352,12416393268),(357,68726456885293),(366,9335083923479846879284),(383,12685000756),(384,2576173060833618229673648045170713),(385,16980091054),(389,16779059419),(393,139099831173160),(394,16980090932),(396,15034138720),(401,9335083922380335226932),(412,4021840617514677665836),(438,4095636603756207259692),(441,563003286044188704),(443,9798992004),(456,15638241320),(464,127558852821127),(476,134155788370125),(479,118209446772902),(482,15089999660526313381934),(483,123709890871429),(488,1135024761089998908),(494,1837526928123871308),(499,14905541226988472623148),(501,139103590695076),(504,1008864047334326313),(514,4021840619162602684460),(518,69825498636335),(530,118206560108584),(534,257516917532217056534332588038),(535,81922609545268),(551,16913186940),(563,108312969494662),(565,69825498570784),(570,1044961022799355956),(578,135802438254779),(587,9076897086833824587954),(600,463926289104052231),(626,1026944425064693846),(646,38388006936220543641698364),(648,135252682154036),(664,562985690569449504),(694,3837377684226439749664),(704,21104029996758604041533446101076901920),(731,69825901371471),(752,16443547700),(776,436884902009708561),(791,139103590686772),(807,218254266122244),(810,222652312633348),(814,436884902143983641),(822,101166680678452),(827,139103724937380),(830,3252517),(840,1783483730447679532),(842,1819512527466643500),(843,1842030525603495980),(849,2555893127110045093980352786202649),(857,10201260056),(859,3837377657284981891077),(864,1843415),(869,1098981675520786484),(871,722988418703555085364703068164),(875,3911115112128344326160),(876,14905446628855839596585),(878,1139515171947372722),(879,3318097),(880,127006345150599),(900,68726255263789),(910,1108019661100974132),(912,139100570034228),(922,125909182128261),(940,140752589643984),(941,68726255427661),(962,135252279681076),(963,1204276),(969,16979796020),(971,84672664199220),(985,4685909894469454929945),(988,1031425481684066356),(990,257522056869069612493459275812),(996,32040297616812779986280454),(1009,1107986675349315678),(1022,1144053402029162520),(1027,140754468692020),(1029,135251675521076),(1035,130300450209876),(1041,119307280056404),(1042,119307280056406),(1058,15301640279),(1060,563003285440045109),(1064,32039854985043497118449708),(1065,292766963879583761),(1066,118210855846020),(1067,74357940746098585391800328),(1075,15033172055),(1076,15302574180),(1079,140754468577468),(1081,1212563),(1083,828757999954894900),(1084,9334881247200346013720),(1087,139100570148916),(1088,14362869824),(1093,15435874391),(1099,15436791910),(1110,4686035998007800537120),(1111,16980336855),(1117,12483698833),(1123,77380550686333686760734924),(1135,1071984268622536753),(1148,12885614656),(1155,127558852821167),(1163,118759605084308),(1216,118210252128422),(1224,1035947774888738918),(1226,16040058942),(1230,752158315597078564),(1232,37480611392548597437677612),(1238,3837386660635610390535),(1242,571992889958408224),(1245,572010485097603104),(1251,14942434715138039472204),(1270,563003285440167968),(1280,563003285440143392),(1288,10773348927599706152964),(1289,14899929286),(1298,101553347939368098071150657),(1305,57181383303245),(1307,1319612968828518444),(1308,68726725025845),(1322,382828510462550021),(1334,69825297129531),(1357,135255434215631),(1367,1564844),(1369,1139538264443338916),(1374,1153045214564941984),(1396,972878685320454279),(1397,1013428675763445908),(1399,69825901109295),(1406,9335178535360133562461),(1413,119860593524820),(1424,828750302635262097),(1426,972878685320454291),(1454,436871705521192977),(1469,1139544861982810300),(1476,139103590523025)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749052 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0xb418c80430f85 0x1c3e68019001a 0x220400b845d0f8e 0x5e012802b003a) (w 0x71444080510f7d 0x185a00ec02b09f2 0x89414685f1092e 0xe240cf846702de)) (q (w 0x205c09e86771536 0x98c2ee855308ba 0x14641d085eb089e 0x642a8802b112e) (w 0xfa012c0170a96 0xac2278025003a 0x212409a879c803b 0x154400087d30f7e))) (q (q (w 0xac00c801d002e 0x28e45368090804b 0x40c09a879b05da 0x1f343e284cb081a) (w 0x7400b85510002 0x117401280070032 0x374439401d804a 0x14641d0873506ee)) (q (w 0x400e8319112e 0x5c2a580190aa2 0x5c2a988690056 0xce2000c0190056) (w 0x4216401787ea 0x762cf800e8033 0x9600081090e81 0x79c0f582210579)))) (q (q (q (w 0xae00081b5057e 0xb630184050c01 0x42f08afd0329 0x2acc2ea8315007b) (w 0x34201fc0010afe 0x121c072814f0f0e 0x39448b40438002 0x5a022c001090e)) (q (w 0x11ac2818507098e 0x11e02f80fe802f 0xdda025c00104e9 0x19b2027c06900e6) (w 0x415440518002 0x15e00082a080a7 0xa7202ec00101bd 0x42f040638002))) (q (q (w 0x1a6000828480cf 0x662036c0010311 0x40ce406f8002 0x1ce000831480e3) (w 0x1c7203ac0010d95 0x439040798002 0x20600082fe80fb 0x1e1a041c0010f09)) (q (w 0x44d0408b8002 0x260008008811f 0x1ee2048c0010f2d 0x431740938002) (w 0x25e0008806812b 0x202a04cc0011421 0x43fe409b8002 0x2860008792813b))))) (q (q (q (q (w 0x21da051c0010d9d 0x401740a78002 0x2a6000887e805f 0x215a055c00110f1) (w 0x423a40ad8002 0x2c60008118815f 0x6ea05ac00105b9 0x401040b78002)) (q (w 0x2e600080da8043 0x382060c001085d 0x40b040c58002 0x32600082c0818f) (w 0x3a2066c00101c9 0x404240cf8002 0x3460008192810b 0x122069c0010485))) (q (q (w 0x415f40498002 0x35e000818a81ab 0x69206cc0010371 0x407340db8002) (w 0x37e000831281bb 0x1aa070c0010849 0x41f8406b8002 0x396000832281c7)) (q (w 0x1442073c0010549 0x2c941bb40018002 0xdb2074cae9021e 0x188c31082e705de) (w 0x33c1bb40eb8a1a 0x3be10b808e81db 0x226044804f0179 0x1a404980c506ed)))) (q (q (q (w 0xe4401580d501b6 0x292015c0d101b2 0x26c181807500de 0x17b403380758192) (w 0x19c5bd807a8127 0x16dc09386d880f7 0x16fc2c980230a7a 0x98439184590ac2)) (q (w 0xefc0d381cd04a6 0x1a40bb806f135a 0xac2a88473010e 0x1ea05ec0b70f8a) (w 0x24c39f80bd00e6 0x25403587cd0f82 0x1ae3e5851b102e 0x10400bc0170bfd))) (q (q (w 0x1f042db85310d2e 0x1f1413289b50a36 0x1060158049016e 0xe4239808700ca) (w 0x2c38b406580d6 0x1ae01580310017 0x2e01582610015 0xd6c03dc0ef0399)) (q (w 0xc744c081a70016 0x24c3a1806b0636 0x26d4239808700d2 0xac2a880210092) (w 0x2c03a87468017 0x2dc2f680670042 0x11644ca85c28017 0x197401882530e62)))))) (q (q (q (q (q (w 0x9ea035c5610056 0x1a4433e80a300b2 0xac28d825b0db2 0x1d60328473010e) (w 0x73410b8a3700d9 0x26040d3807506b6 0x146c035831b063a 0x26d4239808700d2)) (q (w 0x1544024806514aa 0xd2c3f286470056 0xdda035c00b0c36 0xb44106815f10e6) (w 0x18e031808f00d2 0x1bc0388aaf056a 0x1a41ab8213007e 0x26d423980870bda))) (q (q (w 0x1584015804900ca 0x85c13d83e68127 0xd6c0e881cd00b2 0xc744c081a700ea) (w 0x21c03480a38636 0x19452a89b508e6 0x24c01585510092 0x1d2035c06b0016)) (q (w 0x16fc0d385930046 0x1cac0378459077e 0x1974018803f04a6 0x19452a89b500d2) (w 0x15fc05b80490056 0x21c03480a30ac2 0x19452a89b508e6 0x2b203ac0490056)))) (q (q (q (w 0x724037807100c6 0x19741ab803f04b6 0x11cc04385ed00ce 0xac0248065136a) (w 0x22c1bb403f8ac2 0x9ec06580370096 0x72436c872b01fe 0x2954239808704c2)) (q (w 0x2dc02480650056 0x11cc043808e806f 0x2e244c8404b863a 0x22bc030872b00ee) (w 0xd6c02582170396 0xc744c081a7006e 0x1a403a803f0636 0x1f7c0158049136a))) (q (q (w 0x2c03580b70fee 0x57c36e820c8017 0xde034808b06ee 0x2ea01fc0070139) (w 0x12e22c808b009e 0x1c12982610e66 0x16c036404f8056 0x7440e68059042e)) (q (w 0xd6c18d8981034e 0x1a428d804f0cba 0x2dc52a81c30aa2 0xfc024802b00ca) (w 0x1b0400581df004e 0x5e25480168017 0x9e06480cd00f1 0x19c28d80170e86))))) (q (q (q (q (w 0x12403285310bda 0x26b413d40178056 0x2dc3ef80e3007f 0x271c1b9404f8056) (w 0x2954036804f1402 0x1a4434a867d002e 0x146c2988265136a 0x19423980870092)) (q (w 0x9a00bc6c10056 0x13e2f6802780ce 0x5c23980870d45 0x77a02dc04900ca) (w 0x13c009805b0d82 0x14a005c00b002e 0x102009c071019e 0x2644d640178f8e))) (q (q (w 0x1a4434a867d04f6 0x11642df85930046 0x94c12d82610e4a 0x29544da85510a36) (w 0x2dc3e980870ac2 0x1efc03f802b004a 0x1c92011c00b0092 0x140c03084c3017e)) (q (w 0xbc0bb849f03a6 0x173c2e8803d0c2e 0xd6c171856100ce 0x15443df857f0046) (w 0xac01280b70fa6 0x1ea017c00b0092 0x26d403482bb034e 0xd6c169807f010e)))) (q (q (q (w 0xc6c05b87d30aa2 0x113c2bf802306b2 0xbc005802b0092 0x2c227822b0632) (w 0x19f4036803e8047 0x14c413286910d2a 0x15444da8a550046 0x1efc024851b00fe)) (q (w 0x9405b87d3010e 0x7ea011c02b0016 0xd5c301825504b6 0x113c122835b0c02) (w 0x1cfc01c80c90142 0xac03480670a36 0x8c22e800b0092 0x74c03081fc805f))) (q (q (w 0x16fc0bb82531176 0x17542f9859307d6 0xac03386170c3e 0x127c21b80730ac2) (w 0x12426587b30a0a 0x2dc3e285510016 0x2543e0403d8056 0x146c2278817007a)) (q (w 0xbc011800b0072 0x2c2c04f820c8017 0x121418583b9015e 0x19c2e785d1055a) (w 0x2fa01ec1550ac2 0x130c2c985bf0b06 0xd3439186230c42 0x1584015825304c2))))))) (q (q (q (q (q (q (w 0x17c036403f88aa 0xac28d81d1039a 0x13e03482ba8083 0x69c027803d0561) (w 0xfc1ac831b0082 0xb434882e30cfa 0x2c00b82650a62 0x1f1401c8551136a)) (q (w 0x2dc024851b0f8e 0x8c22e802b005e 0x1a403380128017 0x11cc05c88808027) (w 0x9c39d40178016 0x5c01285ed018e 0x2abc01b40178016 0x9e4072402380e6))) (q (q (w 0x2d40658b5d0e3e 0x1a403980130046 0x9600b800b0056 0x130c00988551425) (w 0x3c430180b105c6 0x21c04580250f52 0x2c3cf879d002e 0x2e4005879d0d82)) (q (w 0x1eac06387da8027 0x4e00580070026 0x4c239800b1101 0x3741bb400b8172) (w 0x32406b80a68027 0x3a200bc5ed0136 0xc43918157090e 0x418d8aaf002e)))) (q (q (q (w 0x15a00bc5ed0192 0xd5c06b82e30182 0x20c15a80a50636 0x1cfc00480d501c2) (w 0x17b40248069002e 0x1e6c3e087bf0016 0x96253856c802f 0x2ac01081ad0569)) (q (w 0x38406a85ed00d2 0x21cc0408012804f 0x17b4013809b019a 0x1f8a009c0e101aa) (w 0x832013c5ed00d2 0x24402b82d901ae 0xae06e837700ba 0x23c4c0817b1339))) (q (q (w 0x98401886110636 0x2cc1bb402d80d2 0x5440428023005f 0x154c045802d0e2e) (w 0x3ec21b874500e6 0x1414064849f0952 0x26d40138a6d0a06 0xb2011c00b0092)) (q (w 0x1244da8031063a 0x2fc019802e804f 0x9c38b8151010a 0x1d142a9808b115e) (w 0x12a401080a100e6 0x1d12016c00b093e 0x180a017c00b0086 0x9c36b4031878a))))) (q (q (q (q (w 0x154c51983dd0062 0x13340168507005e 0x26ec4da80230986 0x2aba009c0130092) (w 0x22c15a837700a2 0x38406a85ed00d2 0x4c013c0090047 0x4e0058017010e)) (q (w 0x32407080810055 0x17b43a1809b0002 0x3340b18b208057 0xd6413087270192) (w 0x1d0c000831b0056 0xdda000c0490bda 0xefa015c0a900fa 0x83c12d817b133a))) (q (q (w 0x94c025402d80d2 0x23c429835b0e4e 0x193a017c0490fca 0xc60e8805908c2) (w 0x18042ba84590b81 0x94c130834d0e4e 0x164c4c081a70062 0x188c30f86470636)) (q (w 0xb4348802f0bf6 0x38c3ee806914da 0x402489b514aa 0x1c9a019c00b0c36) (w 0xd6412982610096 0x26d43f2802f063a 0x22405f402f8092 0x984393845902a2)))) (q (q (q (w 0xc201bc08b04a6 0x1a4401b83590076 0x130c016802f04ca 0x1f7404380690066) (w 0x8c4da8a5501c6 0x5c00980010092 0x11439d40018016 0x1e7c013873b0192)) (q (w 0x1d02000c00b0002 0x5b42c04013802a 0x8200ac9bb0952 0x26d401280150142) (w 0x1f443a080130aa6 0x2c3e780490faa 0xac55781a08027 0x9606a801581be))) (q (q (w 0x27b423582090dad 0x24012844f0eb6 0x1f3c02489bb0026 0x43ce87d10faa) (w 0x605c800b002e 0x1aca009c0c501d9 0x5e00080210142 0xf9c0c286df1449)) (q (w 0x15ac2ca82cb0206 0x1534311861f063a 0x22b43e140258996 0x9600580250092) (w 0x9e26580c31115 0x1a406a81ad0565 0x9c3a381b70bd6 0x400b88f9004a)))))) (q (q (q (q (q (w 0x11cc00a844e802f 0x1b5a00ac00101aa 0x1ecc28282090946 0x52c08181d908d6) (w 0x11cc44080010996 0x5600a8001002e 0x423980a1089d 0x5c180873e802f)) (q (w 0x132c22e879b0f8e 0x14c410340178002 0x1242658103081a 0x5c440800103b2) (w 0x2e400a800108e6 0x1adc23187bc802b 0x4bc23286550302 0x6600c8046802f))) (q (q (w 0x960db85eb056d 0x219c000402781aa 0x139401a4001802a 0x1f44000848308aa) (w 0x5600588450016 0x2002c0050e81 0x13e40028021003e 0x209407440058002)) (q (w 0x32400084f902b6 0x7c0118740803f 0x4c408e83c68043 0x6fc0098377011a) (w 0x91c026820d0102 0x4fc4c081430226 0x6b427081550116 0x7c3a0802100d2)))) (q (q (q (w 0x2baa002c001000a 0x154000401f819a 0x9ea010c00108aa 0x5540fb402b8962) (w 0x12f404b81f6805b 0x21bc016402f8c7e 0x18fc25e8073012e 0xb601087d90002)) (q (w 0x99457784b10005 0x943e940038e12 0x12403487d50006 0xb8c099400381aa) (w 0x16ec2ba822f07a2 0x2af4261861f0b26 0x2c00081550bf6 0x12ec00e88c6804b))) (q (q (w 0x17ec0008759004a 0x172c483401d8016 0x44c073808d041a 0x34c095813106ee) (w 0x237a012c01300d2 0x204300835b0b42 0xe6c007403185c6 0x142c25a84bb0052)) (q (w 0x4c00e8031004a 0x3ac2ad831b0dc2 0x1efc52a802b0fa6 0x422a806902aa) (w 0x1400189b50d2a 0x5413287d50e12 0x2c0108049005a 0x9a001c0210f3a))))) (q (q (q (w 0x154c3e9800580d2 0x8400a80030a9a 0xba001c001001a 0x113c31f807310de) (w 0xc000847302aa 0x4bc2318850801b 0x99444b82af15de 0x1c243e38049000a)) (q (w 0xc22e8473001a 0x422e8011002a 0x208c00f40058006 0xc000845d09f2) (w 0xc22e873f0192 0x542a98016801f 0x193a008c6950006 0x1a443e484650032))) (q (q (w 0x26d4132801101ea 0x3c3e3804901ea 0x154c22e800d0e12 0x6c0018015000a) (w 0x600184730002 0x1c22e80230fb5 0xe2001c0010072 0x240ef40058002)) (q (w 0xe00080030016 0xc00080430e9d 0x4002845d00fe 0x1422e807f0d82) (w 0x70002 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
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
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h28 h41 h44 h58 h59 h60 h64 h75 h78 h79 h81 h91 h100 h106 h120 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u105 := (R u41 Z2064 41)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u41 Z2924 41) 57)
  have u49 := (R u57 (R u41 Z2926 41) 57)
  have u25 := (R u57 (R u41 Z2928 41) 57)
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
  have u33 := (R u41 (R u37 (R u1 Z1677 1) 37) 41)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have good : Claims4 f s2749052 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4161,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1933 101),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u100 Z187 100),(R u120 Z1228 120),(R (R Z2222 u75 75) u105 105),Z3496⟩,⟨Z607,Z1533,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3816⟩,⟨Z899,(R (R Z1734 u33 33) u36 36),(R u120 Z2791 120),Z4033⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1104 85),(R Z1983 u167 167),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R Z349 u69 69),Z1335,Z2330,Z3598⟩,⟨(R u78 Z705 78),(R (R Z1574 u15 15) u27 27),(R (R (R Z2563 u49 49) u58 58) u178 178),Z3905⟩,⟨(R Z931 u81 81),(R u100 Z1801 100),(R u120 Z2839 120),Z4071⟩⟩,⟨⟨(R u1 Z100 1),(R u85 Z1156 85),(R u120 (R u100 Z2043 100) 120),(R u120 Z3305 120)⟩,⟨(R u1 Z408 1),(R u91 Z1423 91),(R Z2376 u106 106),Z3642⟩,⟨(R u79 Z774 79),(R u79 Z1595 79),Z2639,Z3930⟩,⟨Z989,(R u100 Z1862 100),(R u120 Z2909 120),(R Z4115 u106 106)⟩⟩,⟨⟨Z158,Z1199,(R u57 (R u41 Z2074 41) 57),Z3353⟩,⟨(R u78 Z491 78),Z1496,(R u79 Z2415 79),Z3696⟩,⟨(R u79 Z813 79),Z1640,(R u120 (R u100 Z2685 100) 120),Z4003⟩,⟨Z1027,(R u101 Z1890 101),(R u121 Z2981 121),Z4135⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R u85 Z1068 85),(R u101 Z1938 101),Z3188⟩,⟨(R u78 Z287 78),(R u121 Z1271 121),(R u100 Z2267 100),Z3505⟩,⟨(R Z614 u75 75),Z1539,Z2467,Z3821⟩,⟨Z908,(R u100 Z1754 100),(R u120 Z2795 120),Z4040⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1109 85),(R u101 Z1995 101),Z3258⟩,⟨(R Z375 u136 136),Z1339,Z2341,Z3603⟩,⟨(R u78 Z719 78),(R (R Z1579 u15 15) u27 27),Z2588,Z3910⟩,⟨Z943,Z1817,Z2849,Z4077⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1168 85),(R u100 Z2048 100),Z3317⟩,⟨(R (R Z455 u75 75) u105 105),Z1432,Z2387,Z3651⟩,⟨Z795,(R u79 Z1599 79),Z2645,Z3934⟩,⟨Z1008,(R u100 Z1867 100),(R u121 Z2931 121),(R Z4119 u106 106)⟩⟩,⟨⟨(R u100 Z174 100),(R u120 Z1215 120),(R u41 Z2122 41),Z3390⟩,⟨(R u78 Z502 78),Z1507,Z2420,Z3706⟩,⟨(R u78 Z817 78),Z1653,(R u37 (R u21 Z2710 21) 37),Z4015⟩,⟨Z1038,(R u101 Z1898 101),(R u121 Z3039 121),Z4141⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1077 21),Z1958,Z3206⟩,⟨(R u78 Z293 78),Z1288,(R u41 (R u37 Z2281 37) 41),Z3521⟩,⟨(R u79 (R u78 Z645 78) 79),(R u78 Z1543 78),Z2484,Z3854⟩,⟨Z923,Z1782,Z2804,Z4044⟩⟩,⟨⟨(R u65 Z70 65),Z1128,(R u101 Z1999 101),Z3262⟩,⟨Z385,(R u91 (R Z1388 u75 75) 91),(R Z2354 u14 14),Z3612⟩,⟨(R u78 Z723 78),(R u91 Z1584 91),Z2592,Z3916⟩,⟨(R u91 Z967 91),(R u100 Z1850 100),(R u120 Z2889 120),Z4086⟩⟩,⟨⟨(R Z139 u75 75),Z1180,Z2052,Z3322⟩,⟨Z469,Z1447,Z2399,Z3666⟩,⟨(R u79 (R u78 Z805 78) 79),Z1614,(R u60 Z2656 60),Z3981⟩,⟨(R (R Z1014 u28 28) u148 148),(R u37 Z1873 37),(R u121 Z2936 121),Z4125⟩⟩,⟨⟨Z178,Z1219,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3422⟩,⟨Z565,Z1518,(R u79 Z2426 79),Z3749⟩,⟨Z823,Z1657,(R u101 (R u85 Z2745 85) 101),(R Z4023 u106 106)⟩,⟨(R u21 Z1044 21),(R u37 Z1906 37),(R u121 Z3137 121),Z4147⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1083 21),(R u37 Z1969 37),Z3210⟩,⟨(R u79 Z334 79),(R (R (R (R Z1312 u25 25) u28 28) u58 58) u154 154),(R u101 Z2311 101),Z3545⟩,⟨(R u78 Z654 78),Z1548,(R u121 Z2516 121),Z3898⟩,⟨Z927,(R u100 Z1796 100),(R Z2829 u56 56),Z4066⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1133 21),Z2020,Z3294⟩,⟨Z403,(R u91 (R Z1392 u75 75) 91),Z2369,Z3635⟩,⟨(R u79 Z770 79),Z1588,(R (R (R Z2616 u49 49) u59 59) u179 179),Z3923⟩,⟨(R u91 Z979 91),(R u100 Z1855 100),(R u120 Z2905 120),Z4094⟩⟩,⟨⟨Z149,Z1190,(R u120 (R u100 Z2056 100) 120),Z3327⟩,⟨Z479,(R u85 Z1487 85),Z2411,Z3690⟩,⟨(R u79 Z809 79),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2677,(R Z3995 u106 106)⟩,⟨Z1020,(R u37 Z1880 37),(R u121 Z2943 121),Z4131⟩⟩,⟨⟨(R u100 Z183 100),(R u120 Z1224 120),(R Z2217 u105 105),Z3488⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1527,Z2435,Z3756⟩,⟨Z894,(R u101 (R u65 Z1704 65) 101),Z2771,Z4027⟩,⟨(R u21 Z1049 21),(R u37 Z1911 37),(R u121 Z3150 121),Z4153⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4167,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1060 85),(R u101 Z1934 101),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R (R Z272 u5 5) u14 14),Z1229,(R u100 Z2254 100),Z3500⟩,⟨Z611,(R u78 Z1536 78),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3817⟩,⟨Z901,(R (R Z1735 u33 33) u36 36),(R u120 Z2792 120),Z4035⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1106 85),(R u101 Z1985 101),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z353,Z1336,Z2332,Z3599⟩,⟨(R u78 Z706 78),(R Z1575 u27 27),(R (R (R Z2565 u49 49) u58 58) u178 178),(R Z3907 u106 106)⟩,⟨(R Z932 u81 81),Z1808,(R u120 Z2840 120),Z4072⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1157 85),(R u100 Z2044 100),Z3306⟩,⟨(R u41 (R u1 Z415 1) 41),(R u91 Z1425 91),Z2382,Z3644⟩,⟨(R u79 (R Z775 u75 75) 79),(R u91 (R u79 Z1596 79) 91),Z2641,Z3931⟩,⟨Z990,(R u100 Z1864 100),(R u120 Z2910 120),(R Z4116 u106 106)⟩⟩,⟨⟨(R Z163 u36 36),(R Z1205 u56 56),(R u57 (R u41 Z2076 41) 57),Z3357⟩,⟨(R u78 Z496 78),Z1500,Z2416,Z3697⟩,⟨(R u78 Z814 78),Z1643,(R u120 Z2686 120),Z4005⟩,⟨Z1029,(R u101 Z1892 101),(R u121 Z3036 121),Z4136⟩⟩⟩,⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R u85 Z1073 85),(R u101 Z1939 101),Z3196⟩,⟨(R u78 Z288 78),(R u121 (R u91 Z1274 91) 121),(R (R Z2272 u106 106) u124 124),Z3506⟩,⟨(R Z615 u75 75),(R u78 Z1540 78),Z2473,Z3823⟩,⟨Z920,Z1757,Z2796,Z4041⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1110 85),(R u101 Z1996 101),Z3259⟩,⟨(R Z377 u136 136),Z1340,Z2343,Z3604⟩,⟨(R u78 Z720 78),(R u91 Z1580 91),Z2589,Z3911⟩,⟨Z946,(R u100 Z1846 100),Z2850,Z4078⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1169 85),(R u120 (R u100 Z2049 100) 120),Z3318⟩,⟨Z459,Z1434,Z2388,Z3661⟩,⟨Z796,Z1606,Z2647,Z3935⟩,⟨(R (R Z1010 u28 28) u148 148),(R u100 Z1868 100),(R u121 Z2932 121),(R Z4122 u106 106)⟩⟩,⟨⟨Z175,Z1216,(R u41 Z2124 41),Z3412⟩,⟨Z516,Z1511,(R u79 Z2421 79),Z3742⟩,⟨(R u78 Z818 78),Z1654,(R u37 (R u21 Z2716 21) 37),Z4017⟩,⟨Z1039,(R u101 Z1901 101),(R u121 (R u91 Z3040 91) 121),Z4142⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1078 21),(R u37 Z1959 37),Z3207⟩,⟨(R Z296 u69 69),Z1305,(R u41 (R u37 Z2287 37) 41),Z3522⟩,⟨(R u79 (R u78 Z647 78) 79),Z1544,Z2485,Z3866⟩,⟨Z924,Z1785,Z2806,Z4045⟩⟩,⟨⟨(R u65 Z71 65),Z1129,(R u101 Z2000 101),Z3263⟩,⟨Z400,(R u91 Z1389 91),Z2358,Z3613⟩,⟨(R u79 Z754 79),(R u91 (R u79 Z1585 79) 91),Z2593,Z3917⟩,⟨Z969,(R u100 Z1852 100),(R u120 Z2894 120),Z4088⟩⟩,⟨⟨Z141,Z1182,(R u120 Z2053 120),Z3323⟩,⟨Z473,(R u21 Z1449 21),(R Z2404 u15 15),Z3668⟩,⟨(R u79 (R u78 Z806 78) 79),Z1620,(R u60 Z2662 60),Z3983⟩,⟨(R (R Z1015 u28 28) u148 148),(R u37 Z1875 37),(R u121 Z2938 121),Z4126⟩⟩,⟨⟨(R u100 Z180 100),(R u120 Z1221 120),Z2170,Z3425⟩,⟨Z566,(R Z1521 u14 14),(R u79 Z2427 79),Z3750⟩,⟨(R u21 (R u1 Z836 1) 21),Z1658,(R u101 (R u85 Z2746 85) 101),Z4024⟩,⟨(R u21 Z1045 21),(R u37 Z1907 37),(R u121 Z3138 121),Z4148⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u21 Z1084 21),(R u37 Z1970 37),Z3211⟩,⟨(R u79 Z335 79),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u101 Z2317 101),Z3546⟩,⟨(R u79 Z656 79),Z1553,Z2541,Z3900⟩,⟨Z928,(R u100 Z1797 100),(R Z2830 u56 56),(R Z4068 u106 106)⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1140 21),Z2026,(R u120 Z3298 120)⟩,⟨Z404,(R u91 (R Z1393 u75 75) 91),(R u78 Z2370 78),Z3637⟩,⟨(R u79 (R Z771 u75 75) 79),(R u79 Z1589 79),(R (R (R Z2618 u49 49) u59 59) u179 179),Z3925⟩,⟨(R u91 Z980 91),(R u100 Z1857 100),(R u120 Z2906 120),Z4100⟩⟩,⟨⟨Z152,Z1193,(R u120 Z2057 120),Z3328⟩,⟨(R Z484 u14 14),(R u85 Z1488 85),(R u79 Z2412 79),Z3691⟩,⟨(R u79 Z810 79),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u120 (R u100 Z2679 100) 120),Z3997⟩,⟨Z1021,(R u37 Z1885 37),(R u121 (R Z2945 u105 105) 121),Z4132⟩⟩,⟨⟨Z184,Z1225,(R (R Z2218 u75 75) u105 105),Z3489⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u78 Z1529 78),Z2437,Z3810⟩,⟨Z896,Z1712,(R Z2776 u56 56),Z4028⟩,⟨(R u21 Z1050 21),(R u37 Z1913 37),Z3158,Z4158⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u85 Z1062 85),(R u101 Z1936 101),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z284 78),(R u121 (R u91 Z1265 91) 121),Z2256,Z3501⟩,⟨(R Z612 u75 75),Z1537,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3818⟩,⟨Z903,(R u100 Z1750 100),(R u120 Z2793 120),Z4037⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1107 85),(R u101 Z1986 101),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z372,Z1337,Z2335,Z3601⟩,⟨(R u78 Z717 78),(R (R Z1576 u15 15) u27 27),(R (R (R Z2566 u49 49) u58 58) u178 178),Z3908⟩,⟨(R Z934 u81 81),Z1809,(R u120 Z2841 120),Z4073⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1166 85),(R u120 Z2045 120),(R u120 Z3310 120)⟩,⟨(R u41 (R u1 Z421 1) 41),(R u91 Z1426 91),Z2383,Z3645⟩,⟨Z777,(R u91 Z1597 91),Z2642,Z3932⟩,⟨Z995,(R u100 Z1865 100),(R u120 Z2911 120),(R Z4117 u106 106)⟩⟩,⟨⟨(R Z164 u36 36),(R Z1206 u56 56),(R u57 (R u41 Z2080 41) 57),Z3372⟩,⟨(R u78 Z497 78),Z1501,(R u79 Z2417 79),Z3699⟩,⟨(R u78 Z815 78),Z1647,(R u120 (R u100 Z2692 100) 120),Z4006⟩,⟨Z1033,(R u101 Z1894 101),(R u121 Z3037 121),Z4139⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1941 101),Z3198⟩,⟨(R u78 Z290 78),(R u121 (R u91 Z1277 91) 121),Z2276,Z3517⟩,⟨(R Z616 u75 75),Z1541,Z2482,Z3824⟩,⟨Z921,(R Z1763 u106 106),Z2797,Z4042⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1111 85),(R u101 Z1997 101),Z3260⟩,⟨(R Z378 u136 136),(R u91 Z1374 91),Z2346,Z3608⟩,⟨(R u78 Z721 78),(R u79 Z1582 79),Z2590,Z3912⟩,⟨(R Z957 u27 27),(R u100 Z1847 100),Z2858,(R Z4082 u106 106)⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1170 85),(R u100 Z2050 100),Z3319⟩,⟨Z462,Z1437,Z2390,Z3663⟩,⟨Z797,Z1608,(R u60 Z2649 60),Z3938⟩,⟨(R (R Z1011 u28 28) u148 148),(R u100 Z1869 100),(R u121 Z2934 121),(R Z4123 u106 106)⟩⟩,⟨⟨(R u100 Z176 100),(R u120 Z1217 120),(R u41 Z2126 41),Z3413⟩,⟨Z521,Z1513,(R u79 Z2424 79),Z3746⟩,⟨(R u78 Z819 78),Z1655,(R u101 (R u85 Z2736 85) 101),Z4019⟩,⟨Z1040,(R u101 (R Z1904 u69 69) 101),(R u121 (R u91 Z3041 91) 121),Z4143⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u21 Z1080 21),(R u37 Z1960 37),Z3208⟩,⟨(R (R Z326 u5 5) u15 15),(R (R (R (R Z1310 u25 25) u28 28) u58 58) u154 154),(R u101 Z2304 101),Z3524⟩,⟨(R u79 (R u78 Z648 78) 79),(R u78 Z1545 78),Z2486,Z3868⟩,⟨Z925,(R (R Z1787 u33 33) u36 36),Z2823,Z4048⟩⟩,⟨⟨Z87,(R u21 Z1130 21),Z2009,(R u120 Z3292 120)⟩,⟨Z401,(R u91 (R Z1390 u75 75) 91),(R u78 Z2359 78),Z3632⟩,⟨(R u79 Z759 79),(R u91 Z1586 91),Z2594,Z3920⟩,⟨(R u91 Z970 91),(R u100 Z1853 100),(R u120 Z2903 120),Z4090⟩⟩,⟨⟨Z146,Z1187,(R u120 (R u100 Z2054 100) 120),Z3325⟩,⟨Z474,(R u85 Z1475 85),(R Z2408 u15 15),Z3670⟩,⟨(R u79 (R u78 Z807 78) 79),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u120 Z2674 120),Z3987⟩,⟨Z1016,(R u37 Z1876 37),(R u121 Z2939 121),Z4127⟩⟩,⟨⟨Z181,Z1222,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3427⟩,⟨Z567,(R Z1524 u14 14),(R u79 Z2428 79),Z3752⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1692 65) 101),Z2753,Z4025⟩,⟨(R u21 Z1046 21),(R u37 Z1908 37),(R u121 Z3143 121),Z4149⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1085 21),(R u37 Z1972 37),Z3231⟩,⟨(R u79 Z343 79),Z1328,(R Z2325 u105 105),Z3548⟩,⟨(R u78 Z702 78),Z1557,Z2560,Z3901⟩,⟨Z929,(R u100 Z1799 100),(R u120 Z2837 120),Z4069⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1142 21),(R (R Z2034 u36 36) u56 56),(R u120 Z3299 120)⟩,⟨Z405,(R u91 Z1421 91),(R u78 Z2371 78),Z3639⟩,⟨(R u79 (R Z772 u75 75) 79),(R u91 (R u79 Z1591 79) 91),(R (R Z2619 u59 59) u179 179),Z3927⟩,⟨(R u91 Z982 91),(R u100 Z1859 100),(R u120 Z2907 120),Z4102⟩⟩,⟨⟨Z153,Z1194,(R u57 (R u41 Z2067 41) 57),Z3351⟩,⟨(R u78 Z486 78),(R u85 Z1490 85),Z2413,Z3692⟩,⟨(R u79 Z811 79),Z1637,(R u120 Z2680 120),Z3999⟩,⟨Z1022,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u121 Z2977 121),Z4133⟩⟩,⟨⟨(R u100 Z185 100),(R u120 Z1226 120),(R (R Z2219 u75 75) u105 105),Z3491⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1530,Z2439,Z3811⟩,⟨Z897,Z1729,(R Z2777 u56 56),Z4029⟩,⟨(R u21 Z1052 21),(R u37 Z1914 37),Z3178,Z4159⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u85 Z1064 85),(R u101 Z1937 101),Z3186⟩,⟨Z285,(R u121 Z1268 121),(R u100 Z2258 100),Z3503⟩,⟨(R Z613 u75 75),(R u78 Z1538 78),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3820⟩,⟨Z906,(R u100 Z1751 100),(R u120 Z2794 120),(R Z4039 u106 106)⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1108 85),(R u101 Z1987 101),Z3247⟩,⟨(R Z374 u136 136),Z1338,Z2340,Z3602⟩,⟨(R u78 Z718 78),(R (R Z1578 u15 15) u27 27),(R (R Z2567 u58 58) u178 178),Z3909⟩,⟨Z936,Z1811,(R u120 Z2842 120),Z4074⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1167 85),(R u120 Z2047 120),(R Z3313 u124 124)⟩,⟨(R u65 Z437 65),(R u91 Z1428 91),Z2385,Z3649⟩,⟨Z794,(R u91 (R u79 Z1598 79) 91),Z2644,Z3933⟩,⟨Z1001,(R u100 Z1866 100),(R u121 Z2930 121),(R Z4118 u106 106)⟩⟩,⟨⟨Z172,Z1213,(R u41 (R Z2086 u33 33) 41),Z3376⟩,⟨Z499,Z1504,(R u79 Z2418 79),Z3703⟩,⟨(R u78 Z816 78),Z1650,Z2700,Z4013⟩,⟨Z1037,(R u101 Z1896 101),(R u121 (R u91 Z3038 91) 121),Z4140⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1076,Z1957,Z3205⟩,⟨(R u78 Z291 78),(R u121 Z1280 121),(R u37 Z2278 37),Z3519⟩,⟨Z617,(R u78 Z1542 78),Z2483,Z3825⟩,⟨Z922,Z1765,Z2798,Z4043⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1112 85),(R u101 Z1998 101),Z3261⟩,⟨(R Z379 u136 136),(R u91 Z1385 91),(R Z2351 u14 14),Z3610⟩,⟨(R u78 Z722 78),Z1583,Z2591,Z3913⟩,⟨(R Z962 u27 27),(R u100 Z1849 100),(R u120 Z2887 120),Z4084⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1171 85),(R u120 Z2051 120),Z3321⟩,⟨Z463,(R Z1446 u124 124),Z2394,Z3665⟩,⟨(R u79 (R u78 Z804 78) 79),Z1609,Z2651,Z3939⟩,⟨(R (R Z1013 u28 28) u148 148),(R u100 Z1870 100),(R u121 Z2935 121),Z4124⟩⟩,⟨⟨(R u100 Z177 100),(R u120 Z1218 120),Z2135,Z3417⟩,⟨(R (R Z538 u15 15) u27 27),Z1515,Z2425,Z3747⟩,⟨Z822,Z1656,(R u101 (R u85 Z2742 85) 101),Z4021⟩,⟨Z1041,Z1905,(R u121 Z3132 121),Z4146⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1081 21),(R u37 Z1961 37),Z3209⟩,⟨(R u79 Z331 79),(R (R (R (R Z1311 u25 25) u28 28) u58 58) u154 154),(R u101 Z2310 101),Z3525⟩,⟨(R u78 Z651 78),(R u78 Z1546 78),Z2487,Z3895⟩,⟨Z926,(R (R Z1788 u33 33) u36 36),Z2824,Z4049⟩⟩,⟨⟨Z88,(R u21 Z1131 21),Z2011,Z3293⟩,⟨Z402,(R u91 (R Z1391 u75 75) 91),(R u78 Z2365 78),Z3633⟩,⟨(R u79 Z765 79),(R u79 Z1587 79),(R (R (R Z2615 u49 49) u59 59) u179 179),Z3922⟩,⟨(R u91 Z971 91),(R u100 Z1854 100),(R u120 Z2904 120),Z4093⟩⟩,⟨⟨Z147,Z1188,(R u100 Z2055 100),Z3326⟩,⟨Z475,(R u85 Z1481 85),Z2409,Z3689⟩,⟨(R u79 Z808 79),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u100 Z2676 100),Z3990⟩,⟨Z1017,(R u37 Z1879 37),(R u121 Z2941 121),Z4128⟩⟩,⟨⟨(R u100 Z182 100),(R u120 Z1223 120),Z2201,Z3428⟩,⟨Z576,(R Z1525 u14 14),Z2429,Z3755⟩,⟨Z883,(R u101 (R u65 Z1698 65) 101),Z2770,Z4026⟩,⟨(R u21 Z1048 21),(R u37 Z1910 37),(R u121 Z3144 121),Z4152⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u85 Z1103 85),(R u37 Z1974 37),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u79 Z346 79),Z1331,Z2329,Z3551⟩,⟨(R u78 Z704 78),Z1562,(R (R (R Z2562 u49 49) u58 58) u178 178),Z3903⟩,⟨(R Z930 u81 81),(R u100 Z1800 100),(R u120 Z2838 120),Z4070⟩⟩,⟨⟨(R u1 Z99 1),(R u21 Z1144 21),(R u100 Z2042 100),(R u120 Z3304 120)⟩,⟨Z406,(R u91 Z1422 91),(R u78 Z2375 78),Z3641⟩,⟨(R u79 (R Z773 u75 75) 79),(R u91 Z1592 91),(R (R (R Z2620 u49 49) u59 59) u179 179),(R Z3929 u106 106)⟩,⟨(R Z985 u81 81),(R u100 Z1861 100),(R u120 Z2908 120),(R Z4114 u106 106)⟩⟩,⟨⟨Z155,Z1196,(R u57 (R u41 Z2070 41) 57),Z3352⟩,⟨Z488,(R u85 Z1493 85),Z2414,Z3694⟩,⟨(R u79 Z812 79),Z1639,(R u100 Z2683 100),Z4001⟩,⟨Z1026,(R u101 Z1889 101),(R u121 Z2979 121),Z4134⟩⟩,⟨⟨(R u100 Z186 100),(R u120 Z1227 120),(R (R Z2220 u75 75) u105 105),Z3495⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u78 Z1532 78),Z2444,Z3813⟩,⟨Z898,Z1732,(R u120 Z2790 120),Z4032⟩,⟨(R u21 Z1057 21),(R u101 Z1932 101),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),Z4160⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
