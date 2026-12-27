import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 548899) (lf 57349) (lf 57349)) (lf 11879686309) (lf 62128917192783) (lf 110016824868412175078228012)) (node (node (lf 113809185431687) (lf 117661971955796) (lf 113809185431687) (lf 113809185431687)) (lf 12550824083) (lf 122060287959238) (lf 974931)) (node (lf 14698111123) (lf 138551150198956) (lf 12913288357382577635406) (lf 1153060609606910140)) (node (lf 1368103) (lf 4765294601) (lf 4353927054535982596166) (lf 3326251))) (node (node (node (lf 873787397950718084) (lf 16107462768) (lf 873787397950718084) (lf 873787397950718084)) (lf 7449600047) (lf 132506252353681) (lf 62129856897071)) (node (node (lf 7674638247921714299016) (lf 139652339056726) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 828761849185206420) (lf 16846135515) (lf 1024117)) (node (lf 14966546575) (lf 34088887386144) (lf 17114587343) (lf 140204578824383)) (node (lf 1384489) (lf 1695939) (lf 7047274597) (lf 3244363))) (node (node (node (lf 11074183301) (lf 12080144436) (lf 11074183301) (lf 11074183301)) (lf 7583703087) (lf 8043744303020015894674) (lf 140203773452463)) (node (node (lf 5704425491) (lf 131956831289446) (lf 5704425491) (lf 5704425491)) (lf 4228358203) (lf 6510321749) (lf 2056315)) (node (lf 303139) (lf 5704884293) (lf 123709890961617) (lf 3227907)) (node (lf 128105521225897) (lf 15906513101) (lf 7584161833) (lf 3244397))) (node (node (node (lf 891803995215036551) (lf 15033172035) (lf 891803995215036551) (lf 891803995215036551)) (lf 132503030833297) (lf 972894631594852500) (lf 141303419363565)) (node (lf 14563942549) (lf 4094124085) (lf 9298167940976811344076) (lf 68727732019261)) (node (lf 55528894275589) (lf 6912860231) (lf 59930162520101) (lf 3326235)) (node (lf 1433763) (lf 7449862223) (lf 1941739) (lf 98965710602256)))) (node (node (node (node (lf 548871) (lf 14227767331) (lf 548871) (lf 548871)) (lf 12684992677) (lf 62128917192781) (lf 139104396091597)) (node (node (lf 13892706439) (lf 14227955796) (lf 13892706439) (lf 13892706439)) (lf 270245118056103956) (lf 15101272279) (lf 1007667)) (node (lf 4093911067) (lf 1432213954964701230) (lf 123710025162959) (lf 2089087)) (node (lf 10847144907794593103878) (lf 57179302821896) (lf 4353927053985891008550) (lf 3277119))) (node (node (node (lf 4630585349) (lf 11274838056) (lf 4630585349) (lf 4630585349)) (lf 16040468655) (lf 1080987069898653840) (lf 69826438291503)) (node (node (lf 1204243) (lf 15772418144) (lf 1204243) (lf 1204243)) (lf 12416606375) (lf 14698569883) (lf 8389566565)) (node (lf 122058542678158) (lf 4161142816) (lf 53332689952801) (lf 1153061709118423230)) (node (lf 26940786647049) (lf 1925339) (lf 7584161895) (lf 3178833))) (node (node (node (lf 1543577607) (lf 123157382692916) (lf 1543577607) (lf 1543577607)) (lf 7583703085) (lf 522468140014780436) (lf 9372022478413690945710)) (node (node (lf 5704687637) (lf 16108052592) (lf 5704687637) (lf 5704687637)) (lf 4501284810151336230938) (lf 68725718556749) (lf 8523833435)) (node (lf 1351843) (lf 6778560517) (lf 9445746397716005191888) (lf 3318163)) (node (lf 8560081976655523119240) (lf 13758931085) (lf 128108608659625) (lf 3244399))) (node (node (node (lf 2751602697) (lf 15435874371) (lf 2751602697) (lf 2751602697)) (lf 1080961229026328720) (lf 52232641470535) (lf 141303419314353)) (node (lf 14563942537) (lf 499765) (lf 1135030266232471756) (lf 563017031416119356)) (node (lf 99517413531813) (lf 6912794631) (lf 4280113054993776934948) (lf 3309861)) (node (lf 1925307) (lf 14966989007) (lf 1941613) (lf 117657408552976)))) (node (node (node (node (lf 1204357) (lf 15033720928) (lf 1204357) (lf 1204357)) (lf 15906349229) (lf 62128917192721) (lf 139104127590573)) (node (node (lf 1187857) (lf 139652204838996) (lf 1187857) (lf 1187857)) (lf 522450545680875540) (lf 6376104027) (lf 4501537042519412064306)) (node (lf 6241624085) (lf 1564847) (lf 15101321423) (lf 572024230805094494)) (node (lf 11342766215) (lf 745549) (lf 131407143297191) (lf 3178821))) (node (node (node (lf 4630814725) (lf 123156577386536) (lf 4630814725) (lf 4630814725)) (lf 12819226767) (lf 5704933395) (lf 110621361574202983892762670)) (node (node (lf 1812127763) (lf 126459138850916) (lf 1812127763) (lf 1812127763)) (lf 12349489318) (lf 53332555817045) (lf 7852564533)) (node (lf 6509830161) (lf 581699) (lf 53332622835744) (lf 141304359002337)) (node (lf 468400752277372936) (lf 6241787981) (lf 7047274537) (lf 3211615))) (node (node (node (lf 4764917767) (lf 15772057652) (lf 4764917767) (lf 4764917767)) (lf 62125695639569) (lf 121510330785989) (lf 62129856716849)) (node (node (lf 117110136283283) (lf 17047576702) (lf 117110136283283) (lf 117110136283283)) (lf 16845889723) (lf 105181121531399715726983244) (lf 16980599003)) (node (lf 1351717) (lf 125908377247941) (lf 9445746397715736690848) (lf 3293449)) (node (lf 385069) (lf 8707854109071898083468) (lf 128108541542568) (lf 3342703))) (node (node (node (lf 9731907717) (lf 1597547) (lf 9731907717) (lf 9731907717)) (lf 3959857203) (lf 531476438915366934) (lf 9445818464107209818288)) (node (lf 118757994430600) (lf 1024061) (lf 53332690001999) (lf 563013732344234044)) (node (lf 125906229469349) (lf 127008023109831) (lf 130307497435301) (lf 3260711)) (node (lf 4094042157) (lf 16040714439) (lf 68727060930637) (lf 15771762704)))) (node (node (node (node (lf 1335431) (lf 1925155) (lf 1335431) (lf 1335431)) (lf 4228259887) (lf 132505178595473) (lf 9298240007368015970476)) (node (node (lf 114908697059465) (lf 14362173526) (lf 114908697059465) (lf 114908697059465)) (lf 101716973625493) (lf 8255168603) (lf 1859795)) (node (lf 414364153214615564) (lf 4228358193) (lf 17114587355) (lf 572022031244836926)) (node (lf 15503581351) (lf 1695949) (lf 1071984270166769830) (lf 3211591))) (node (node (node (lf 13221568645) (lf 15771959336) (lf 13221568645) (lf 13221568645)) (lf 1450033) (lf 14698586323) (lf 140203907735759)) (node (node (lf 14161240211) (lf 138553766936676) (lf 14161240211) (lf 14161240211)) (lf 1515701) (lf 6241869909) (lf 974935)) (node (lf 1843361) (lf 1630403) (lf 123710025179345) (lf 141304291885280)) (node (lf 101716705222823) (lf 7315628109) (lf 860261) (lf 3228003))) (node (node (node (lf 13355786375) (lf 14227767363) (lf 13355786375) (lf 13355786375)) (lf 132503030849705) (lf 119311307415701) (lf 508967238281003056)) (node (lf 117110136283269) (lf 1548349) (lf 123709890928845) (lf 16846119099)) (node (lf 55528894308389) (lf 1026932878448541828) (lf 106993846205060452603936802) (lf 3277079)) (node (lf 1433773) (lf 7449747535) (lf 893035) (lf 3309947))) (node (node (node (lf 9887797121270329483268) (lf 16912449603) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12550840499) (lf 122609976631495) (lf 958547)) (node (lf 972878685320413320) (lf 8389107757) (lf 69825364418639) (lf 141304224653501)) (node (lf 125906229436549) (lf 1035945575865442498) (lf 1062975421309026468) (lf 3195179)) (node (lf 3020201997) (lf 1712209) (lf 68726792429613) (lf 11274616867))))) (node (node (node (node (node (lf 155653) (lf 1597475) (lf 155653) (lf 155653)) (lf 12685025453) (lf 6510223437) (lf 139104396091621)) (node (node (lf 11745239183) (lf 123159530176596) (lf 11745239183) (lf 11745239183)) (lf 1482805) (lf 122060220809414) (lf 974899)) (node (lf 14698373275) (lf 1564735) (lf 123710025195735) (lf 1153060609606779068)) (node (lf 56628003282983) (lf 5436399625) (lf 4353927054535982596134) (lf 3309873))) (node (node (node (lf 1089541) (lf 16912769148) (lf 1089541) (lf 1089541)) (lf 11879702695) (lf 1080987069898670284) (lf 69826572574799)) (node (node (lf 7674638256168252850316) (lf 125359358771296) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 846776247694688404) (lf 14832853147) (lf 958565)) (node (lf 104464343318670) (lf 4161241136) (lf 9371954918371161194702) (lf 140203773386943)) (node (lf 26940786663461) (lf 1794255) (lf 7047274597) (lf 3260747))) (node (node (node (lf 13221666949) (lf 13087703092) (lf 13221666949) (lf 13221666949)) (lf 62125695688721) (lf 1744981) (lf 131407143362735)) (node (node (lf 46732801122323) (lf 138553901154406) (lf 46732801122323) (lf 46732801122323)) (lf 4094124083) (lf 68725987057741) (lf 8523849851)) (node (lf 319523) (lf 6778626117) (lf 141302345474265) (lf 3252619)) (node (lf 128104984289417) (lf 14027432077) (lf 7584161833) (lf 3309933))) (node (node (node (lf 1122313) (lf 15033983072) (lf 1122313) (lf 1122313)) (lf 132503030800529) (lf 990909030104334484) (lf 141303419363561)) (node (lf 12416360585) (lf 68723570860085) (lf 1008927827197329612) (lf 68727731888189)) (node (lf 88253503491431971867082756) (lf 5302181895) (lf 59930162274341) (lf 3178789)) (node (lf 1532079) (lf 7449731087) (lf 1958123) (lf 9664225296)))) (node (node (node (node (lf 548883) (lf 14228414548) (lf 548883) (lf 548883)) (lf 11611185293) (lf 7584096337) (lf 139104396091565)) (node (node (lf 113811198697607) (lf 15772319828) (lf 113811198697607) (lf 113811198697607)) (lf 522450545680990244) (lf 15101272277) (lf 811091)) (node (lf 4093911061) (lf 1564859) (lf 140202833862871) (lf 69827243663455)) (node (lf 11745435815) (lf 57179973926920) (lf 131407277777095) (lf 3309887))) (node (node (node (lf 2483134469) (lf 13087604776) (lf 2483134469) (lf 2483134469)) (lf 12819226791) (lf 1728595) (lf 110621361578709332567834702)) (node (node (lf 1543675923) (lf 131956428636256) (lf 1543675923) (lf 1543675923)) (lf 12819308711) (lf 16846119067) (lf 8389566549)) (node (lf 122058542629006) (lf 4026925088) (lf 53332555735073) (lf 1153061708313116862)) (node (lf 57727649128485) (lf 1053962173398220994) (lf 62129454243881) (lf 3211601))) (node (node (node (lf 2617319431) (lf 125356405981236) (lf 2617319431) (lf 2617319431)) (lf 62125695672337) (lf 522464291522641940) (lf 1974385)) (node (node (lf 46732801122309) (lf 16912449643) (lf 46732801122309) (lf 46732801122309)) (lf 12819341499) (lf 6241820749) (lf 8523833403)) (node (lf 1368227) (lf 55531042086981) (lf 8302034753247350751392) (lf 3326211)) (node (lf 8560118005452542083208) (lf 15906611405) (lf 132506789404841) (lf 3260783))) (node (node (node (lf 9740061023700435124228) (lf 15436636262) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1080961229026295952) (lf 52232641372183) (lf 9445818464107210014928)) (node (lf 14564139169) (lf 8389107765) (lf 1826911) (lf 563017031415988284)) (node (lf 95119098552453) (lf 56630687948871) (lf 4280131071041755185188) (lf 3326245)) (node (lf 1053944579064430754) (lf 16040730831) (lf 68727060930661) (lf 123154966773776)))) (node (node (node (node (lf 1335429) (lf 15302156388) (lf 1335429) (lf 1335429)) (lf 15906218125) (lf 101553901350691461298487312) (lf 130307497500845)) (node (node (lf 26940249612297) (lf 123159664394326) (lf 26940249612297) (lf 26940249612297)) (lf 103915996995749) (lf 6241869907) (lf 2056419)) (node (lf 6241624077) (lf 17114325167) (lf 17114603743) (lf 572024230805094462)) (node (lf 15503532199) (lf 647235) (lf 1071984270166999238) (lf 3227973))) (node (node (node (lf 9463472261) (lf 125355600674856) (lf 9463472261) (lf 9463472261)) (lf 16040583343) (lf 6107619411) (lf 140203907735783)) (node (node (lf 3422740499) (lf 15301697636) (lf 3422740499) (lf 3422740499)) (lf 12752191654) (lf 68725987057755) (lf 7852433461)) (node (lf 794657) (lf 680003) (lf 53332488618016) (lf 141304358904033)) (node (lf 468400752277356552) (lf 7315529805) (lf 7584161893) (lf 3244383))) (node (node (node (lf 4765048839) (lf 131953475846196) (lf 4765048839) (lf 4765048839)) (lf 7583703057) (lf 121510330785941) (lf 62129722695729)) (node (node (lf 12147925125) (lf 138554572243056) (lf 12147925125) (lf 12147925125)) (lf 12550824091) (lf 123709890978005) (lf 16980598971)) (node (lf 29140078370853) (lf 125907840311429) (lf 9445746396616225063072) (lf 3326221)) (node (lf 483373) (lf 1695823) (lf 131957033582760) (lf 3252619))) (node (node (node (lf 11342520453) (lf 1925315) (lf 11342520453) (lf 11342520453)) (lf 3557187603) (lf 531472590289027094) (lf 9445818464106941382832)) (node (lf 118759605141652) (lf 4094074925) (lf 69825498701911) (lf 139105067180221)) (node (lf 125905424130181) (lf 118211393151111) (lf 1062977070778040516) (lf 3309863)) (node (lf 3288702989) (lf 13893165199) (lf 68727060930605) (lf 131951059927056)))) (node (node (node (node (lf 1597575) (lf 1335403) (lf 1597575) (lf 1597575)) (lf 7449485359) (lf 132506252353741) (lf 1957999)) (node (node (lf 114910844559503) (lf 15772336214) (lf 114910844559503) (lf 114910844559503)) (lf 103915996881045) (lf 4501428942933745877018) (lf 1859763)) (node (lf 414364152811913228) (lf 4228358177) (lf 140202699579599) (lf 141304358887647)) (node (lf 127005338427527) (lf 1679555) (lf 1071983720075411622) (lf 3342663))) (node (node (node (lf 10000375941) (lf 131952670539816) (lf 10000375941) (lf 10000375941)) (lf 3288719401) (lf 14295916691) (lf 140203907735727)) (node (node (lf 945853788618653843) (lf 139653278580836) (lf 945853788618653843) (lf 945853788618653843)) (lf 1515689) (lf 8389369947) (lf 8523800679)) (node (lf 15100813457) (lf 1728707) (lf 141302345490649) (lf 141304291786976)) (node (lf 97318121824393) (lf 7315496973) (lf 7047258153) (lf 3309923))) (node (node (node (lf 11208351879) (lf 14228676692) (lf 11208351879) (lf 11208351879)) (lf 132503030849681) (lf 121510330671253) (lf 508967238012370992)) (node (lf 954862087049461892) (lf 4094124085) (lf 139103322218709) (lf 9372081034554964132026)) (node (lf 55528088969221) (lf 1026937276495052932) (lf 15504023779) (lf 3293463)) (node (lf 1417379) (lf 6375989319) (lf 909419) (lf 9663963152))) (node (node (node (lf 112711552868493) (lf 16913031292) (lf 112711552868493) (lf 112711552868493)) (lf 12148170899) (lf 999917878962176198) (lf 958515)) (node (lf 1269787) (lf 139100906021045) (lf 105785658228184424664186958) (lf 141304224522429)) (node (lf 6641602578041397330052) (lf 963883583311200390) (lf 1062977070777794724) (lf 3244331)) (node (lf 7315234853) (lf 6510223439) (lf 110016824881924623630630988) (lf 11275624488))))) (node (node (node (node (node (lf 548869) (lf 1335363) (lf 548869) (lf 548869)) (lf 11879686285) (lf 7583965261) (lf 132507057823949)) (node (node (lf 13892722831) (lf 125358553464916) (lf 13892722831) (lf 13892722831)) (lf 33538661834773) (lf 123709622509781) (lf 1007715)) (node (lf 119859250946194) (lf 8523341883) (lf 140202833862875) (lf 1139548160517701820)) (node (lf 56627600613383) (lf 5436383241) (lf 4353900032388126785574) (lf 3326257))) (node (node (node (lf 1409359877) (lf 17046986878) (lf 1409359877) (lf 1409359877)) (lf 12819243183) (lf 1008921229322190992) (lf 69826572574767)) (node (node (lf 7674638256168252850312) (lf 126458870415456) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 846777897163456660) (lf 16846151899) (lf 958549)) (node (lf 122056529363086) (lf 4161241120) (lf 1843297) (lf 1153061709118554334)) (node (lf 22542605918217) (lf 1925327) (lf 57731273498665) (lf 3293515))) (node (node (node (lf 13221798021) (lf 116560312827956) (lf 13221798021) (lf 13221798021)) (lf 3288703017) (lf 51132995510293) (lf 8855513644349823500462)) (node (node (lf 3556941829) (lf 139653412798566) (lf 3556941829) (lf 3556941829)) (lf 8254890043) (lf 6510321741) (lf 8389615707)) (node (lf 417827) (lf 6778691653) (lf 141302345474257) (lf 3260675)) (node (lf 6789194545579406164104) (lf 14832738501) (lf 860201) (lf 3342701))) (node (node (node (lf 2751537159) (lf 15301640259) (lf 2751537159) (lf 2751537159)) (lf 797232803100295312) (lf 990910679573102740) (lf 141303419347177)) (node (lf 14563844233) (lf 8389107771) (lf 1135030266232520916) (lf 68726792364093)) (node (lf 88255274378863047984037892) (lf 6912925767) (lf 4280131071041755430980) (lf 3195173)) (node (lf 1925295) (lf 4058707078566841466894) (lf 1925347) (lf 13087408144)))) (node (node (node (node (lf 9518817198302440767492) (lf 14362632278) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15906218149) (lf 6510223377) (lf 132507057627309)) (node (node (lf 13892968591) (lf 131955623329876) (lf 13892968591) (lf 13892968591)) (lf 522450545680990228) (lf 123159866687700) (lf 811059)) (node (lf 6241394709) (lf 17114325179) (lf 15101321431) (lf 69827243663423)) (node (lf 96218610196615) (lf 57179973910536) (lf 131407277777063) (lf 3326271))) (node (node (node (lf 2483200005) (lf 116559507521576) (lf 2483200005) (lf 2483200005)) (lf 11745419407) (lf 5839167571) (lf 110620845065368920025317422)) (node (node (lf 1812111379) (lf 138553498501216) (lf 1812111379) (lf 1812111379)) (lf 104465954128038) (lf 9224371956933029675162) (lf 8389566517)) (node (lf 1318945) (lf 1597507) (lf 53332622934096) (lf 1148555359906676926)) (node (lf 468400752277372964) (lf 1679437) (lf 860263) (lf 3293521))) (node (node (node (lf 4764803079) (lf 126455917625396) (lf 4764803079) (lf 4764803079)) (lf 3288670225) (lf 522468140014665748) (lf 62129856946257)) (node (node (lf 12147925139) (lf 16913358972) (lf 12147925139) (lf 12147925139)) (lf 12685107355) (lf 8389369941) (lf 114248139091603012690067514)) (node (lf 1466531) (lf 55531042021381) (lf 9445746397716005191840) (lf 3350935)) (node (lf 8560118009301034123400) (lf 14832738445) (lf 132506789388457) (lf 3285391))) (node (node (node (lf 9731907719) (lf 876611) (lf 9731907719) (lf 9731907719)) (lf 1080961228892078224) (lf 531476438915366982) (lf 9445818464107210014896)) (node (lf 14564139145) (lf 499757) (lf 53332690034775) (lf 563017030879117372)) (node (lf 125905692598437) (lf 56630687883271) (lf 130307766132933) (lf 3211559)) (node (lf 1417261) (lf 14027448463) (lf 62129722662989) (lf 125353990062096)))) (node (node (node (node (lf 1597573) (lf 15435874339) (lf 1597573) (lf 1597573)) (lf 1433647) (lf 132506252353743) (lf 139104127393965)) (node (node (lf 44533509398537) (lf 125358687682646) (lf 44533509398537) (lf 44533509398537)) (lf 99517816152213) (lf 8255152219) (lf 2056403)) (node (lf 270233571573268492) (lf 2089151) (lf 140202699612375) (lf 572024230804963390)) (node (lf 127004935774343) (lf 745539) (lf 1071984270166999206) (lf 3293509))) (node (node (node (lf 10000343173) (lf 126455112319016) (lf 10000343173) (lf 10000343173)) (lf 16040452239) (lf 5839151123) (lf 132507192058063)) (node (node (lf 12013707411) (lf 15772450916) (lf 12013707411) (lf 12013707411)) (lf 12752142502) (lf 6510321755) (lf 1040503)) (node (lf 6509830161) (lf 811075) (lf 141302345490653) (lf 141304224686305)) (node (lf 97318121824421) (lf 6241755205) (lf 7584161893) (lf 3318163))) (node (node (node (lf 9597689991) (lf 138550545711156) (lf 9597689991) (lf 9597689991)) (lf 91882494582086001678942224) (lf 117112149942421) (lf 62129722499121)) (node (node (lf 14295408773) (lf 139654083887216) (lf 14295408773) (lf 14295408773)) (lf 16845856923) (lf 139103322218715) (lf 17114816731)) (node (lf 55528357437477) (lf 125908377182341) (lf 1859683) (lf 3211543)) (node (lf 876603) (lf 5436465223) (lf 131957033566376) (lf 3187075))) (node (node (node (lf 11342585993) (lf 16107044931) (lf 11342585993) (lf 11342585993)) (lf 11289668610479358230546) (lf 531476438915268630) (lf 9445818463007429755056)) (node (lf 118759605043336) (lf 68723570810925) (lf 69825498701903) (lf 139105067049149)) (node (lf 125906229502117) (lf 127007486173319) (lf 1062977070778040484) (lf 3326247)) (node (lf 7315267629) (lf 16040845519) (lf 62129722466349) (lf 138548129792016)))) (node (node (node (node (lf 1335443) (lf 1925283) (lf 1335443) (lf 1335443)) (lf 4228243495) (lf 123709085556881) (lf 69826572574823)) (node (node (lf 6493974569610265067656) (lf 131955757547606) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 846777897163571364) (lf 14967087323) (lf 1728691)) (node (lf 414364153214566412) (lf 4228259873) (lf 14967038159) (lf 141304358887615)) (node (lf 15503515783) (lf 1794253) (lf 1908841) (lf 3162443))) (node (node (node (lf 11074117765) (lf 138549740404776) (lf 11074117765) (lf 11074117765)) (lf 62125695688745) (lf 14698602707) (lf 132507191861423)) (node (node (lf 1220629) (lf 15435915366) (lf 1220629) (lf 1220629)) (lf 12416622761) (lf 53332555767885) (lf 8523800663)) (node (lf 15100813457) (lf 1859779) (lf 141302345490641) (lf 141304157569248)) (node (lf 128104984289447) (lf 14027432133) (lf 7047258153) (lf 3342691))) (node (node (node (lf 13355835527) (lf 14362001475) (lf 13355835527) (lf 13355835527)) (lf 97318390276241) (lf 990910679573217476) (lf 508966138500743216)) (node (lf 152833659912198) (lf 499771) (lf 139103322218701) (lf 2072701)) (node (lf 29140078338053) (lf 1630279) (lf 8634112179769926238370) (lf 3326231)) (node (lf 1532077) (lf 7449731143) (lf 876643) (lf 10939924496))) (node (node (node (lf 112161729912964) (lf 17046683715) (lf 112161729912964) (lf 112161729912964)) (lf 1532083) (lf 122060287959250) (lf 1007735)) (node (lf 1270064576834265106) (lf 139100905971885) (lf 12913153249393756520526) (lf 139104127525053)) (node (lf 8412490009117514285188) (lf 1035941177349128326) (lf 1892455) (lf 3260715)) (node (lf 7315365933) (lf 7583965263) (lf 110016382146554406048989228) (lf 12080021539))))) (node (node (node (node (node (lf 155655) (lf 1597603) (lf 155655) (lf 155655)) (lf 15906250925) (lf 5436448785) (lf 132507057823917)) (node (node (lf 11745222791) (lf 126458065109076) (lf 11745222791) (lf 11745222791)) (lf 29140480991253) (lf 14564384981) (lf 1007699)) (node (lf 2214813717) (lf 8523341871) (lf 15101321435) (lf 1153060608667254972)) (node (lf 10846892702916925472774) (lf 57179973926980) (lf 4353927054535982366758) (lf 3309875))) (node (node (node (lf 2483101701) (lf 98967321215016) (lf 2483101701) (lf 2483101701)) (lf 11879702671) (lf 1080987069898670224) (lf 69826438291535)) (node (node (lf 7674638256168252833928) (lf 15033262176) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819308723) (lf 14967070875) (lf 958517)) (node (lf 122058542678170) (lf 34088887386144) (lf 53332690051153) (lf 1153061709118554302)) (node (lf 26940786663433) (lf 1794243) (lf 7584161895) (lf 3342667))) (node (node (node (lf 1105927) (lf 117659824472116) (lf 1105927) (lf 1105927)) (lf 3288702993) (lf 522468140014780484) (lf 9372026984762365821102)) (node (node (lf 5704425477) (lf 16107044971) (lf 5704425477) (lf 5704425477)) (lf 8254906427) (lf 8389402717) (lf 8389615675)) (node (lf 811043) (lf 5704818693) (lf 123709890896033) (lf 3293443)) (node (lf 8560118009301034123428) (lf 15906480325) (lf 132506789404901) (lf 3211631))) (node (node (node (lf 2751537157) (lf 15302418532) (lf 2751537157) (lf 2751537157)) (lf 1080961229026328744) (lf 1761367) (lf 141303419314385)) (node (lf 14564139157) (lf 4094074925) (lf 1135030266232520908) (lf 563017031416119388)) (node (lf 88255274414894044026257412) (lf 5839052807) (lf 4280131071041755430948) (lf 3227941)) (node (lf 1532067) (lf 14027448519) (lf 2056427) (lf 116557896908816)))) (node (node (node (node (lf 1106053) (lf 15033172003) (lf 1106053) (lf 1106053)) (lf 12684992653) (lf 7583965201) (lf 139104127590605)) (node (node (lf 927837190414786694) (lf 138552693194836) (lf 927837190414786694) (lf 927837190414786694)) (lf 522446697188851732) (lf 1794139) (lf 679987)) (node (lf 6241624097) (lf 17114325179) (lf 140202833862863) (lf 69826438225983)) (node (lf 127005338443943) (lf 647245) (lf 128108608413863) (lf 3350935))) (node (node (node (lf 4630683653) (lf 117659019165736) (lf 4630683653) (lf 4630683653)) (lf 16040452263) (lf 6107603027) (lf 110621361578709332567638062)) (node (node (lf 3422724115) (lf 139653010145376) (lf 3422724115) (lf 3422724115)) (lf 12752191666) (lf 1810525) (lf 7852564565)) (node (lf 270353) (lf 565315) (lf 53332622934048) (lf 141304359002353)) (node (lf 468396903785332744) (lf 5436448837) (lf 7047274537) (lf 3277149))) (node (node (node (lf 2617434119) (lf 12080472116) (lf 2617434119) (lf 2617434119)) (lf 7583703081) (lf 121510599237843) (lf 62129856946225)) (node (node (lf 14295408787) (lf 17046683755) (lf 14295408787) (lf 14295408787)) (lf 12819325083) (lf 8389369933) (lf 17114833147)) (node (lf 1859747) (lf 97926681115943859833552900) (lf 9445746397716005126304) (lf 3211529)) (node (lf 8560118009301034107016) (lf 15906480269) (lf 131957033582820) (lf 3309935))) (node (node (node (lf 11342520455) (lf 1925187) (lf 11342520455) (lf 11342520455)) (lf 1466419) (lf 423386199232135190) (lf 8892402629997261095088)) (node (lf 101165808386184) (lf 8389107757) (lf 69825498701915) (lf 4612235521360850026556)) (node (lf 99517145063557) (lf 98531217821735768159698950) (lf 128108474179749) (lf 3227943)) (node (lf 3288703013) (lf 14966972615) (lf 62129722662957) (lf 126453501706256)))) (node (node (node (node (lf 1204359) (lf 15436374118) (lf 1204359) (lf 1204359)) (lf 3288719399) (lf 123709085573265) (lf 8855504637150434525356)) (node (node (lf 2951695242168969035784) (lf 126458199326806) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 103916265447589) (lf 6376087635) (lf 2056371)) (node (lf 414364153214615572) (lf 17114325167) (lf 14967070935) (lf 572024230268092478)) (node (lf 11745419399) (lf 12175328519692063703106) (lf 1044962122311188646) (lf 3342661))) (node (node (node (lf 11074084997) (lf 11275165736) (lf 11074084997) (lf 11074084997)) (lf 8781505959783715618958) (lf 14430150867) (lf 132507192058031)) (node (node (lf 14161191059) (lf 131956697071716) (lf 14161191059) (lf 14161191059)) (lf 12416622761) (lf 68725718605909) (lf 974951)) (node (lf 1319057) (lf 1614019) (lf 123710025212065) (lf 141304291885296)) (node (lf 128104447402149) (lf 7315497029) (lf 62129454227497) (lf 3342687))) (node (node (node (lf 11208302727) (lf 139650057355316) (lf 11208302727) (lf 11208302727)) (lf 97318524493969) (lf 121510599237829) (lf 508967238281003088)) (node (node (lf 14295670933) (lf 139654889193596) (lf 14295670933) (lf 14295670933)) (lf 9224227824150620029082) (lf 139103053766869) (lf 17114816699)) (node (lf 29139809902597) (lf 954875284410613892) (lf 6913040483) (lf 3227927)) (node (lf 10994736881380318609442) (lf 6376005711) (lf 1925227) (lf 3219847))) (node (node (node (lf 1155085) (lf 16107724912) (lf 1155085) (lf 1155085)) (lf 1482931) (lf 122610110881991) (lf 1007733)) (node (lf 118759605141640) (lf 8389107765) (lf 69825364451415) (lf 141304224653533)) (node (lf 125905692565637) (lf 127008023044231) (lf 1044961022799544484) (lf 3162411)) (node (lf 4094009381) (lf 16040714383) (lf 68726792429645) (lf 139647641436176)))) (node (node (node (node (lf 1597587) (lf 16107044899) (lf 1597587) (lf 1597587)) (lf 7449468967) (lf 132505178579089) (lf 62129856897103)) (node (node (lf 7674566190327676371080) (lf 138552827412566) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 846777897163571348) (lf 14832853203) (lf 137454121795762)) (node (lf 14966841505) (lf 4094042145) (lf 17114587351) (lf 141304358756543)) (node (lf 8486285992611741450374) (lf 1925325) (lf 62129454243941) (lf 3195211))) (node (node (node (lf 13221601413) (lf 139649252048936) (lf 13221601413) (lf 13221601413)) (lf 3288719377) (lf 14430134419) (lf 140203773452495)) (node (node (lf 3556941843) (lf 15772467302) (lf 3556941843) (lf 3556941843)) (lf 1531963) (lf 68725987057749) (lf 7986798679)) (node (lf 1335331) (lf 1613893) (lf 141302345490593) (lf 3195139)) (node (lf 128104984289445) (lf 14832771277) (lf 925801) (lf 3178861))) (node (node (node (lf 13356032135) (lf 14362894422) (lf 13356032135) (lf 13356032135)) (lf 132503030833321) (lf 990910679573217428) (lf 132507192107241)) (node (lf 12416458901) (lf 8389107771) (lf 139103053717709) (lf 68727732019293)) (node (lf 55528894341157) (lf 5839118407) (lf 1876069) (lf 3277083)) (node (lf 1925293) (lf 5302181903) (lf 1007723) (lf 92368640737296))) (node (node (node (lf 9731956871) (lf 17047249022) (lf 9731956871) (lf 9731956871)) (lf 1466515) (lf 118761685926086) (lf 974947)) (node (lf 12550627475) (lf 103916332548268) (lf 12913288357932669026382) (lf 1153060609606910172)) (node (lf 8412526040113556504708) (lf 5436399685) (lf 61029808136231) (lf 3309867)) (node (lf 7315234829) (lf 5436465169) (lf 110016824881924623630434348) (lf 12080930868))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11b2366c5df0d99 0x9dc15748d986ca 0x2376361871491b7 0x111a46fc42d08e1) (w 0x1c52470c6e70d0e 0x4a2471c6810d0e 0x11ba472c2250a22 0x11ea237c4750d02)) (q (w 0xd9423744758a36 0x239e11a808e8d03 0x1c4a474c69b0b29 0x1a5439248eb8c3a) (w 0x180c021835891db 0x1b4437f845d08be 0x141c1d548ef8872 0x1a3c23848f18a22))) (q (q (w 0x1a5422f48f38d06 0x1b3c37f48f58dfe 0x23e6216844891ef 0x41247dc6c30dd5) (w 0x1dc247ec27f04fa 0x180c42547718f9a 0x221247fc85310aa 0x2406446888f0c06)) (q (w 0x1602481c13901ed 0x35c22f49058aae 0x242630188f6920f 0x20ec41f883d1066) (w 0x24363eb879e9217 0x243e416848b1061 0x3c2488c6cf0e05 0xbf438149138272)))) (q (q (q (w 0x196a48ac7310d9e 0xc5415949178b4e 0x246e18a81229233 0xaba48ec68b0ad1) (w 0x1b0c388491f862a 0x248e286847c9243 0x11b4492c6870e21 0x1136352844c924f)) (q (w 0x2442494c6cf0e01 0x1684451492b8e62 0x24be35a8712925b 0xca2498c75501b9) (w 0x17a438249338606 0x1c441844935895e 0xa2249bc68904e2 0x1c1a144c2910cf6))) (q (q (w 0x1d243ad42918c06 0x215c06b88908cf7 0x1d6e35a87148e93 0x24e642980d71119) (w 0xe5c3bf87b50f49 0x644158493b83ae 0x34413d829e927b 0xf7c1f18926927f)) (q (w 0x75c3a6878087bf 0x1e0621b845e87c7 0x112a4a0c1910565 0x6440304943885a) (w 0x251e3468568928b 0x1d5a4a4c51f08f9 0xaec413494b8fa6 0x1f4c3d9494d8572))))) (q (q (q (q (w 0x1d343ae47578eae 0x1ece10081ea8ebb 0xaca4a7c2bb106d 0xc340f549518316) (w 0x254e2ab8568861b 0x72a4aac53f0e05 0x1c1a4abc1490296 0x1a944a149598bd2)) (q (w 0x256e28684809287 0x19aa4aec6c90e29 0x1a74158495f8c06 0x258e15d890292c3) (w 0x75a4b2c68f0895 0x136c495477f8efe 0x4e4289855092cf 0x25ae30e871892d3))) (q (q (w 0xeaa4b6c3f10c91 0x154c1f7849d078a 0x18742c0496f8aa2 0xac24b9c55712e3) (w 0x1baa4bac14b029a 0x25e6263897785ee 0x1bc24bdc1590511 0x4b4195497d8bd6)) (q (w 0x260612687e692ff 0x48c1f784a70a45 0x1b6434f45238252 0x261617b828a9307) (w 0x1f1a4c3c68f0519 0x18b44c4c397121a 0x26360a881ac9317 0x1c924c7c33f070d)))) (q (q (q (w 0x1f4c3a049918d9e 0x2656006877b1327 0x15cc2bb820d0c31 0x266617e81ea932f) (w 0x26624cdc4af08c5 0x264c3d0499985f6 0x1cb24c9c397001a 0xbc4375499d8d2e)) (q (w 0x26861aa8996933f 0x11b24d1c6850acd 0xc9a4d2c6bd09e6 0x15d24d3c70505b2) (w 0x1d343a549a98c1e 0x1d3613d80ba8e97 0x111c4d5c68b0ac9 0x26be10481ea935b))) (q (q (w 0x236c150829f0616 0x9f434f49b184ee 0x1b6621e86d91367 0x26d6223833f0ae5) (w 0x16dc4dbc1590359 0x26ee13e81ea9373 0x11224dec6c30dcd 0x1acc26089bf8192)) (q (w 0x270e0a8828e9383 0x27160ac85bd0ad1 0xeaa4e3c40b0a65 0x19cc33683e70c1a) (w 0x81c335460d8672 0x1b5c0f549c98ce6 0x2736175832a9397 0x111a4e7c5f30dd1)))))) (q (q (q (q (q (w 0xfe429949d1868a 0x1d0c3a0800c93a7 0x1d0e35586ea8e83 0x2756147868f0891) (w 0x212a4c1c43d1305 0xbac3a149d7868a 0x276e1f187d093b3 0xca24eec3b70dcd)) (q (w 0x26ec15749df8472 0xd6a4f0c14b0332 0x9dc14e49e3808a 0x9f4168869e93cb) (w 0x6640a581eb13c2 0x27a613b885093cf 0x1c4a0c7c18f03d5 0x170c1c549eb8606))) (q (q (w 0x26540eb49ed8816 0x27be2068532932b 0x276417586890519 0xa0434f49d98d56) (w 0x102c1c342818dae 0x1dee3bd81d693e3 0xe5a4f9c6850ac9 0x1a1c37547a18f42)) (q (w 0x1cb24fbc44713eb 0x16d41c349f989d6 0x93c4dc49fb868a 0x27fe104829e93fb) (w 0x112a500c6110ae9 0x1a2438a4a03867e 0x281e25e8446940b 0x14ba504c4c10891)))) (q (q (q (w 0x179c4e54a0b8982 0x283628c872c9397 0xcfc2234a0f8daa 0x284e36787269423) (w 0x276a50ac21105fd 0x1c54110862d060a 0xd542bb49db8e22 0x1aa42f586e6942f)) (q (w 0x286e18a872c9433 0x28760ac85bd035d 0xa3450fc6890dd5 0x288e13782ae9443) (w 0x289641784f3107d 0x289e21d827f0d3d 0x14c2514c30f0e59 0x130447c4a2b825a))) (q (q (w 0x28be03a80a4945b 0x1a7a518c43708f9 0x1ba2169c2d505a6 0x3ba16ac5f305ea) (w 0x24343d84a3380c6 0x1406280890d872e 0x23a514c6d71451 0x8140f54a35845a)) (q (w 0x28e6126832a946f 0x28ee18a899d123d 0x25f251ec1370149 0x98c517497d8d52) (w 0x28fe3128710945f 0x2906257812d0a9d 0x290e2bb83c70ae9 0x152a522c33f08c9))))) (q (q (q (q (w 0x17a432c4a4787ce 0xbdc26687429493 0x293634685669497 0x133447c4a4f851e) (w 0x1602528c6ad0192 0x292529c4730d16 0x18743884a558106 0x2966266844894af)) (q (w 0x196a52dc50908f5 0x10fc23f4a5d8c3a 0x29861a8845c94bf 0x15e2531c5130e51) (w 0x103c3f04a65867e 0x29a62ab858294cf 0x29ae36184cd0dd5 0x5f414e4a6d8d56))) (q (q (w 0xac2537c1dd04f2 0xfc43234a7180be 0x189c314893a94e7 0x29de345858494eb) (w 0x67a53cc55b0b29 0x1a744b082af0456 0x29f602b80f694f7 0x34c07c80370541)) (q (w 0x2a0630d858694ff 0x23c2541c6850b01 0x1542478c84310a2 0x14242a84a85882a) (w 0xbdc5354a87882a 0x2a262f586e894d7 0x2a2e23f858f0561 0x2a3607b803501e5)))) (q (q (q (w 0xe32547c4af08c9 0x2a4e0348a91881e 0xa7a54ac083046d 0x12bc05e87030d2e) (w 0xab254bc4470896 0xd942c24a998332 0x186c2c04a9b8aae 0x2a7e35088fa953b)) (q (w 0x2a861b28a7708e5 0x2372551c35d0b09 0x12145184aa58d6a 0x2aa653b846c954f) (w 0x1a842244aab86ca 0x223a556c4cd085a 0x1c02557c6a10d4a 0x18744434ab18c06))) (q (q (w 0x1ad44b54ab3911a 0x2ad61b2847292d7 0x165a3d9c2250f65 0x1a9452c4ab780b2) (w 0x237e35c88de9573 0x248255dc0d708c1 0x1a6c14e4abd8c3a 0x2b0634d82a0957f)) (q (w 0x1f2561c4371575 0x1d2c0064ac5879e 0x2b1e28584808e97 0x2b262ad85c70b2d) (w 0xe32565c2070af1 0x16ec45b4acd80d2 0x6741584acf8b82 0x2b4e1b2858695a3))))))) (q (q (q (q (q (q (w 0xa82186c3130619 0x8bc1564ad582f2 0x1b3c189872715af 0x236c11582b095b3) (w 0x1b4c0f58adb84ee 0x29762078a5c95bb 0x11f24ffc9ff0541 0xc0c1594adf8a16)) (q (w 0x1962571c18115c3 0x9343f94ae58c3a 0xbc45364ae7849e 0x2bae17888fa95d3) (w 0xc44159822d0251 0x2bbe18688da95db 0x26c2578c5570b09 0x1afc54d49b195b6))) (q (q (w 0x9dc56c89989537 0x15c02d809c95e7 0x2bde05b869e95eb 0x2be61b2861d0b0d) (w 0x153257dc4db08bd 0x32452c4afd89d6 0x156c2c94a598d66 0x29ae3568a6a95ff)) (q (w 0x1cac394863b1395 0x2c0e13b891e9603 0x2c1637f86930af1 0x272c0f5830f0e51) (w 0x2c261a288b8960f 0x2c2e01e820b02f9 0x28d2473c3f711cd 0x5245854a3580b6)))) (q (q (q (w 0x1b6e2f386da9617 0x1912324c5e30c91 0xce41bc46458bc6 0xdf619c837c86f3) (w 0xdea2aec33d0ab9 0xcec220437b8672 0xd5e19b83568883 0xd6a1acc33706b1)) (q (w 0x52c0cf435b866e 0x191e2f18646833f 0x186230bc5e10c2d 0x5240be46198bc2) (w 0x5ee0a4817a82fb 0x25b20bfc14902fd 0xcdc4f1496d8bc6 0x2c3615c8b0293c7))) (q (q (w 0x1eca561c4871585 0x178c53947b38292 0x17ee2ec85fa94e7 0x17fa300c5d90c01) (w 0x17642fe45ff8bb2 0x61e0a181868bfb 0x9d20c4c1430311 0xcbc1a74275828a)) (q (w 0xdbe198836e869f 0x18ba0b1c14102c5 0x176c318462f8bb6 0x18ae2ed862a8c63) (w 0x1562316c5db0c59 0x5040b245598bba 0x59e0a0816682cb 0x236254dc5a31535))))) (q (q (q (q (w 0x1aec4754b0f8d7e 0x25be19b896e91d7 0x29ba306c1df0c19 0xe9c4774a6f83ce) (w 0xf7e27c83de91df 0x29d2588c6bf0b0d 0x89c4724a758bb6 0x23962d48a5c844f)) (q (w 0x3252ec6bf1569 0x1cfc00647478e8e 0x363a2800c8e7f 0x75a3a2c77703ad) (w 0x1df40eb47778ef2 0x9d63c3827483af 0xe5a3bcc79d072d 0x1e8c1cb477d8f3e))) (q (q (w 0x1e763d283968f0f 0x15621cbc7a7072d 0x1ef42ac479f8f72 0x15663dd85588f47) (w 0x1d12366c7d90d99 0x1f543bc47458faa 0x1d963eb87648ef3 0x1dda39fc7d70e7d)) (q (w 0x1f5c3be47778fae 0x1d9e3e987668efb 0x1e4a3b7c7d30edd 0x1f4c3cf47938fa6) (w 0x1e963e687ca8f3f 0x75a006c7cd0019 0x1f343c341d78f9a 0x1d463da87508f0f)))) (q (q (q (w 0x1eb23cac7b50f29 0x1ed43a347a78f6a 0x1e763da879c8e8f 0x1daa3c6c78f0f19) (w 0x1e3c3b0476b8f1e 0x1dd63c787748ec3 0x1e123a9c78f0ea5 0x21cc01047858f1e)) (q (w 0xe861d080208f1f 0x8219dc33b0041 0x200c0104337866e 0x1ed643880208f5b) (w 0x82196c32d0041 0xcf401043398672 0xe6e1cd8020867b 0x821d3c3a70041))) (q (q (w 0x219c01047b99056 0x1ef642d80208f77 0x823e5c87b0041 0x21dc01047cd90fe) (w 0x1f5642f80208fa7 0x823ebc86b0041 0x210c01047d990c6 0x863f280209007)) (q (w 0xeaa00fc01f0755 0x541d547e5900e 0x6e00d83aa802b 0x1e3a1d5c81d0fc9) (w 0x53c2ae478f903a 0x1eb609f87ac8abb 0xcb23dac81b0f69 0x53c19e432d900a)))))) (q (q (q (q (q (w 0x1e8e0a387a2867b 0x1e7a2acc1470ab1 0x1fec3dc479f828e 0x1eee40987ba8f73) (w 0x1f2a3dec80b0f79 0x20943e647cb9046 0x1f4e41087d28f9b 0x1f5a3eac80d0fa9)) (q (w 0x20443ec47d7902e 0x1f963ff88028fb3 0xaca010c7dd0041 0xe7447747dd93c2) (w 0xf7e35e83de9007 0x24da403c5c31525 0x564527482b8d06 0x216e2f485789087))) (q (q (w 0x217e0ac89470515 0x218e13982711329 0x219e144828d02ae 0xa844ff803702f9) (w 0x217e358885e90d7 0x2a22438c2e90655 0x1aa454448738d5a 0x21ee0c9859690ef)) (q (w 0x21fe302841b0cd5 0x23be282850f0035 0x185c49bc2110e05 0x5c413d82a093c3) (w 0x2a2618682ae949f 0x1ee2549c0c90895 0x221255ac0cf01aa 0x2132589c6a50d46)))) (q (q (q (w 0xd9c3a04b1586ca 0x2c5e238846f086a 0x2c66429861d1099 0xa8258dc3451175) (w 0x16e445d4b1d82de 0x2c862dc8884963f 0x2c8e4b081910675 0x22e24f0c9e10dfd)) (q (w 0x1522592c6a10d46 0xcda593c50f082a 0x2ca623289070876 0x2cae35186a71095) (w 0x22e2596c5b91095 0x64c2ca4b2f8b72 0x156c599c6331663 0x1ac41454b358b9a))) (q (q (w 0x21cc3448b3782b2 0x2bd657a82b090e7 0x1b042cd861b0e25 0x10414e4b398d26) (w 0x29be53782791677 0x264e218842f1325 0x15a259ec40b0719 0x2f434582a502a2)) (q (w 0x2cfe357844d088e 0x26525a0c9650519 0x1ca24cac183030a 0x8340be4b438d9e) (w 0x1a5c14e829f0082 0xa7a5a2c7070e06 0x29a537c27914de 0x13bc4ae4b4780c6))))) (q (q (q (q (w 0x2d2634a847e92bb 0x102c29989350cb9 0x2d2e127832a926b 0x2d362ec85db0cb1) (w 0x2d3e0a181410359 0x14ca5a8c4b1072d 0x1f0c3004b538982 0x2f42254b558f3a)) (q (w 0x2d66258844696af 0x12c45adc4ef0a5d 0x15942f4892896bb 0xcbc19a886510fa) (w 0x2d8628f872c96bf 0x28a5b1c6d30e05 0x12d45ad4b65810a 0x2d9e1e4807c96b7))) (q (q (w 0x1c0a5b4c2ed0655 0x6c3e64b6b8796 0x195a5b6c8d1002a 0x266a5b7c5d90bb6) (w 0x17ac2b24b71817a 0xcbc19a886510f2 0x177c37488ca96e7 0x1b0c43b4b758bb2)) (q (w 0x2de605e845e96ef 0x1baa5bdc5df0dcd 0xb961728b7d8d8e 0x2dfe10c821b0e25) (w 0x2e06199832f088d 0x2e0e10c821b0e31 0x2e16389861b0ce1 0x2e1e3bc87bf0bfd)))) (q (q (q (w 0x2e262ec81f50766 0x7d45c3c5d9170d 0x2e363bc87a89717 0x2a525c7c1f50bfd) (w 0x2a5631b81990622 0x2d0a5c8c72f1321 0x17742b34b93862a 0x2e5e3978b42972b)) (q (w 0x52c2f1822f1331 0x2dee2ec8b7a9733 0x26b25cdc1f10de1 0x1b9a5cec5f70696) (w 0x2e7e2fb83af13e6 0x29a25d0c0510b09 0x159a5d1c21b042e 0x2e9e3518ba58aae))) (q (q (w 0x2ea61ed83e10b01 0x19ca5d0c04f1741 0x155c2b24bab8c66 0x2ebe1fd87a0975b) (w 0x2ec61da83b90ad5 0x2ece15186970e05 0x17645c783e30f89 0x177c2ed8710971f)) (q (w 0xc14365875a976b 0x2ee61dc8564976f 0x1adc5ddc5571741 0x2bc635b8af0977b) (w 0x1bfa5dfc2dd0649 0xf643884bc18bd2 0x2e525e1c4f50a62 0x7c43744b958bb2)))))))) (q (q (q (q (q (q (q (w 0xc141924bc58bf2 0x27ce4f986e8978f 0xe325e4c045066d 0x268c5e24bcb881a) (w 0xb40d74bc58bf2 0x7c00d87ba979b 0x7d45cd4bcf802a 0x1cb4319873c9737)) (q (w 0x1adc5344bd18e52 0xad40c081b097a7 0x2f5e0ce82b497ab 0x2f225ecc3030e29) (w 0xbc41954bc98292 0xebc1d989ac97b7 0x1f263e4862c97bb 0x2f7e2ec85dd0ac9))) (q (q (w 0x4625f0c6cb0e25 0x18e44c84be381fa 0xbf4305892897cb 0x2fa630d89ea97cf) (w 0xad2488c72f1221 0x1f0c2fe4beb8302 0x17a433a4bed8f3a 0x2fc636286ea97df)) (q (w 0x2f1a5f9c6330b29 0x9143bf4bc785be 0xc1c1944bf58476 0x18dc0cc859497ef) (w 0x2fee3978be697f3 0x7c00a801b0fa9 0x1aec3164bfd9136 0xc225ffc7150e2e)))) (q (q (q (w 0xc3439443098f12 0x2f9e367872f17ce 0x1f1c18286cb17fd 0x111a5ffc77d1276) (w 0x19f438b4c01885e 0xf141ac47178e32 0x139a38cc45f08c2 0x1b4c3804c038746)) (q (w 0x26441198b06980b 0x182c3804c079686 0x2f22604c1eb1332 0x131c2974c0b8036) (w 0x2c0618b8b00981b 0x120a607c4c7133d 0x13bc3ce4aa39546 0x13bc3d04c1189ea))) (q (q (w 0x10bc5ac4c1389ea 0x234400f8b6c96b3 0x305628f889096db 0x14ba60bc51f10f9) (w 0xfc43964c19895e 0x5340a4829c9837 0x2cfc16c89f6983b 0x12fc2f589ac983f)) (q (w 0x6c3e94c218d5e 0x1572611c8c9003e 0x25d453d455d8bca 0x2cee59d829e94f7) (w 0x1b6a612c2330c89 0x10fc19d4c278942 0x30ae100809c9853 0x30b630484df11ed))))) (q (q (q (q (w 0x30be12d80830145 0x30c631d83170e4d 0x27254cc3111531 0x116c1514c3380fe) (w 0x2e8e5d18328986b 0x1aa41a185f70ac9 0x30e65c08858986f 0x72261dc3c706b1)) (q (w 0xf542c04c3d80c6 0x1f1c3174c3f87b2 0x310e1b481869883 0x3116198832f070d) (w 0x11ea60fc6a9183d 0x7ec0b14c478a2a 0x2cce2e58b3282c7 0x1a14396861b0b05))) (q (q (w 0x312635b86eb0d82 0xdf2625c2eb0dd1 0x1392626c58b07e2 0x3721cec4e9073a) (w 0x1f2272c00d0eb2 0xce05180a50066 0xaca274c1331415 0x1f40534c4f8302)) (q (w 0x494118808e98a3 0x1aec55e4231824e 0x314e3228726957b 0x81401d83cd00f9) (w 0x1d6a1e6c09f014a 0x14dc4aa4c5589d6 0x255639a866a8a6f 0x119262bc7350dfd)))) (q (q (q (w 0x180c37f4c5989b6 0x307e1a28c1e98b7 0xe224f9c5eb13e5 0x1641be4c5d868a) (w 0x11f423f850918bf 0x248e244892298c3 0x2ada631c5e90af5 0x15c07a4ab780ae)) (q (w 0xbac4f94c658562 0x16cc41d49f38d62 0x102c2984c679066 0x3e603880f898d3) (w 0x11fa635c12d1415 0x10442994c6d92c2 0x11f41f7837c98df 0x4dc07b4c7188fe))) (q (q (w 0xd842c04c7380da 0x16b441a4c758c3e 0x31e6560857698ef 0x5f2473c8e70e59) (w 0x4b42974c7b93fe 0x31fe308870498fb 0x4a2640c5a715c9 0x1a5c4734c83811e)) (q (w 0xacc0c08aa891cf 0x16b435c8aa50606 0x5d42ba4aa986ca 0xd1459f4c858c0e) (w 0x32262df883a990f 0x15d24e8c6af13a1 0x16e460f4c8b8ab6 0x323635e88dc983f)))))) (q (q (q (q (q (w 0x11fa56bc23315ad 0xfe43384c8f886e 0x2e1a649c5e91923 0xf7c1f24c9583f6) (w 0xf96311835f07bf 0x1e8252bc6bb14ad 0xcfc22e4c978ece 0x1ca456b89ca9933)) (q (w 0x15a256bc30d0e56 0x4140954c9b868a 0x327626d87068257 0x11324d5c9ab0895) (w 0x167c2b34c9f868a 0x13b42974ca18aae 0xbbc5cd832a9947 0x24be361892e9737))) (q (q (w 0x329624884970891 0x2dce43285b316e5 0x1a94653c4cd088d 0x32ae2ad869e9953) (w 0x117a439c2eb10e5 0x2e02656c45d0086 0x1532657c4bf0d56 0x4cc2974cb18272)) (q (w 0x32d627984e89967 0x4a265bc63b0e55 0x217265cc72b046a 0xccc2254cbb934a) (w 0x250a65ec0c9065e 0x122c4834cbf8192 0xcc42df89f09983 0x130461c4cc3865e)))) (q (q (q (w 0x331e174828c998b 0x16fc6224cc98d4e 0x4ec2a54ccb87f2 0x10842a74ccd8912) (w 0x21d2668c735199f 0x33563978cd39986 0x335e15e81710549 0x269266cc6330e49)) (q (w 0xc9266dc3330662 0xbc41924cdd8266 0x10dc243894899bf 0x291e2848a4699c3) (w 0x338e199833108e5 0x1194672c03901e1 0x33a62e2882899cf 0x1caa675ca931081))) (q (q (w 0xcb2676c6390a1e 0x25a2677c01f002a 0x1a845754cf18e66 0x33d60648cc699e7) (w 0x4a267bc0630711 0x33ee2a88cf987da 0xcbc19885c50711 0xcd419789c499fb)) (q (w 0x8340bd49c58d4e 0x34062c0886899ff 0x166a681c4c110c1 0x15c42314d058c7e) (w 0x342657888689a0f 0x2162685c5130e55 0x14843954d0d8896 0x330c4304d0f8c72))))) (q (q (q (q (w 0x344e3678c309a23 0x11fa68ac4170aa1 0x3ba68bc47d07de 0x118268cc13700ea) (w 0xca268dc45f078a 0x13642324d1d849a 0xcbc19889f09a3f 0x3486301857493e3)) (q (w 0x1ca2691c3570aed 0x28f2612c725184a 0x1f8c43a826300fe 0x1bc1fc840d0816) (w 0x349605e828c947b 0x349e36984ab0209 0xcbc1998b5701e1 0x32bc43c4d298d4a))) (q (q (w 0x12a4251845e9a57 0x31f62578c7c9a5b 0x94c697c12f0651 0x34ce34a87029a63) (w 0xc9269ac69508f9 0x94c5ed4d37825e 0x20a269cc12f17b7 0x18744974d3b99fa)) (q (w 0x34fe289854e9a7b 0x2ea6a0c3f91889 0x350e066827b087e 0x33ba6a2c50b0a91) (w 0x4bc1954cef8036 0x30163018c049a8f 0x19c2677c86f19dd 0x156c2bb4d49844a)))) (q (q (q (w 0x35362878cee9a97 0x353e19783310711 0x1a9c65e4d5180c6 0x33ba6aac8411aa7) (w 0x21726abc5030a12 0x3566275846d0a1a 0x356e28286d50959 0x35761f483eb0e55)) (q (w 0x356619983311ab1 0x1541f680990461 0x1bfa02ac12501e2 0xef41e0845d0d2a) (w 0x273e17789ce8133 0x357e129840f0cb5 0xcb26b0c43d08f9 0x93c32d4d63819e))) (q (q (w 0x358e06a8d629acb 0x15ea689c72f1a25 0x18f43364d6782a2 0x35ae09988709ad3) (w 0x33726b6c1a10ba1 0x1cc1964d6f8606 0x35743384d7180de 0x35c24387809ae7)) (q (w 0x35d618182b48f03 0x35de21e851708f9 0x33aa686c0d71a19 0x216419686a502f2) (w 0x10dc21f83730aee 0xccc23e84810d32 0x180c6954373865e 0x34ae42c8cc310ea))))))) (q (q (q (q (q (q (w 0x1a6421b8d798ae6 0x355c1f7886108fe 0x9f43d9437386e6 0x72c0e682b10566) (w 0x21a441481930576 0x35ee43785ad0b8a 0x21626becc6b1a51 0x12744308d7d08ba)) (q (w 0x10f423e84eb1aae 0x305a1b9c37319de 0x137c43c82f7153e 0x11f4420845d095e) (w 0x15ca60bc4371586 0x11f43028d7f8d32 0x35f466184eb10ea 0x35f61b98c1710b2))) (q (q (w 0x2a4c05e894d01e9 0x4f43f1844b00d2 0x35f44308d4f1a52 0x2164352832f0666) (w 0xdce6bd8373182e 0xcb25abcb5701e9 0x9fc02b8577006e 0x34a615782b30d36)) (q (w 0xac269dc2bb1a75 0x64c6b88d7d84fe 0x16b42e288691052 0xdcc0318d4f1b03) (w 0xdce1b980631a76 0x1a642bb8cff0ae5 0x68c6b5886099ff 0x21e42d7858509b6)))) (q (q (q (w 0x17a42ad86ef10d2 0x1a240a8857b0aee 0xcd4198828d0512 0x1bbe17484af0d4e) (w 0x1ae4230845d017a 0xaec4148d5310b2 0xdcc42e82b91082 0x361617486f09b07)) (q (w 0x12bc35384db10f2 0x1ca437b84e69b0f 0x21844d2887d061a 0xf2c23684eb1b0e) (w 0x3540bb85e908ca 0x10e467f85770ae6 0x21646c186950d32 0xaec42086b91aa6))) (q (q (w 0x21bc40283310572 0x1bde1b9885d0666 0x3d42bb80bd1385 0x247c694826f0d36) (w 0xcc44d2887d062a 0xdcc42e86f70666 0x13cc586887c9387 0x270c420846d1a53)) (q (w 0x217435c83330662 0xc924e1c86106e6 0x1bdc4814d8385d2 0x1bbc22e4d879386) (w 0x33c6b8882919fe 0x2a3405e844b10b2 0xcbc141813901e6 0xdcc42e86b91386))))) (q (q (q (q (w 0xdce6c386f70666 0xcbc19980bd1a19 0x20a412687e28ddf 0x5c4096813d0656) (w 0xa7c15080f305b2 0xdcc42082770dde 0x35fa1b9c9c30dee 0xa7c55d84650dfa)) (q (w 0x2164420827701ae 0x1a8435286a710f2 0x2d5a1b9c6f706e6 0xcbc1998d4f00c6) (w 0xfbc67746f78d4a 0x117423f847d093a 0x1f8a4e1c437182e 0xc8a5abc0f7027a))) (q (q (w 0x34361278c1785d2 0x3d421d80731645 0x1f8a6bfc80508c2 0x218409e8c45081e) (w 0x33c6b880f71986 0x1bde37b88591afe 0x18c0348b5710c1 0x1bdc4148d4f1986)) (q (w 0x4dc3f146f78b3a 0x353c031806901ee 0x1bdc43a85cd1052 0x355237bc3730b3a) (w 0x17a432e4b578572 0x270c42c4d558e0a 0x1cb24e1c6f716ae 0xc5415a4d7f9266)))) (q (q (q (w 0x362618183229b0f 0x21a40ce8d8b856a 0x6940d48d8d8b0a 0xba4146828904de) (w 0x2f406780d5065a 0x1a43f1813701e2 0xcd41988cfd00c6 0xaec41483730b3a)) (q (w 0x1ae415c88410d4e 0xdce37b89c310ba 0x21624e1c1350655 0xccc1b98cfd9526) (w 0xae442086a7065e 0x1ae467143738dee 0x201418687dc8def 0x8342b94ce390de))) (q (q (w 0x15ec3038cd29b1f 0x338e2ad8ce31b1e 0xaac23b8b9710f1 0x18cc2ca8593195e) (w 0x21f46718cc310ea 0x1adc434855b0d6a 0x1224430848710b2 0x338e1b986b910ba)) (q (w 0x218467185c719a5 0x1adc42e88690912 0x372669c3730d72 0x11b43abc4ff0eae) (w 0x2184244885d0dee 0xcc42e388751986 0x2c00483330726 0x1d5a671c709072a)))))) (q (q (q (q (q (w 0xe5400580090726 0xcc41cac47308da 0x217466987090666 0x1d5e1b988610912) (w 0x28a4303819903d5 0x21d431985730b2a 0x156c43788051986 0x1d5c1b98cd319c6)) (q (w 0x121c6bc4d8f89d6 0x363c2364d7986e6 0xccc1988d7910ba 0xdcc6698ce30ab6) (w 0x121c69547578eae 0x21f41b98cdb10ba 0x2f40774ce38eae 0x18c22581391af3))) (q (q (w 0x1a9419783331a9e 0x35ee6c08d7a9b1f 0x218424588591b1e 0x156c2b9837319c6) (w 0x122c65f885899c7 0xccc19889a510c2 0x21826c0c841065e 0x217424484871a56)) (q (w 0x15cc67182b91b02 0x1d5c43e855b06e6 0x1a9c2458cfc99c7 0xae4661884110c2) (w 0x33f643a832f0666 0x1f8c225813d1af1 0x353c4308d2b80d2 0xcbc19986a51986)))) (q (q (q (w 0x121c65d88609af3 0x32ee19983310916 0x32ec42c8d511af1 0x172443a882919fa) (w 0x21f4671859d0b8e 0x25c23abc3730eae 0x25c62d683350662 0x3bc159812d1265)) (q (w 0x33f639a829099c7 0xbac295887910c2 0x12bc191832905b2 0x1a4413782b49af3) (w 0xcd419983030e1a 0x35e415c88409b03 0x1d443b94ce399c6 0x2540c3875180d6))) (q (q (w 0x35e60048005034e 0x60410f8d8119c6 0x16142c08c45017a 0x353c0318c390896) (w 0xcd419783330662 0x21d435284430b5a 0xe5442e497192e2 0xccc19885250912)) (q (w 0x180c39786fe872b 0x21e443a8ce38d9e 0x21824f8ccaf13e2 0x30e425789f1072a) (w 0x110c352897110fa 0x87c31743958b5a 0x1e942c2858113e3 0x11cc06e87591986))))) (q (q (q (q (w 0x2419983930662 0x26942d683350016 0x122c243886110ba 0xccc198839510b2) (w 0x21a466983730727 0x6042c243738eae 0x6040c98d08872b 0x271448c88290eaf)) (q (w 0x11b443e8d291082 0xcc435c85b3134a 0x1e961b988650666 0x13cc43e86331475) (w 0x28ee434846d09d6 0x1ae443a83330662 0x32be0c089189873 0xcc44d28af110fa))) (q (q (w 0x30e661c85a10666 0x30e2669c2870d21 0x1e961b988650f4a 0xaec42089c51051) (w 0x21943d28c398572 0x10dc23047a586e6 0x34263d2885d090e 0x16407b8c7d08b9)) (q (w 0x11fc2758d091ac6 0x30e4243843708fa 0xdcc43287a510ba 0x21643518cc48f4b) (w 0x1e961b988650f4a 0x30e61b985b910c9 0x354263ec6a31979 0x136c22e4cbd9872)))) (q (q (q (w 0x136c39888f6998b 0x27144b188289a13 0x21943d28861197a 0x31f442c496386e6) (w 0x1e9443089630916 0xac23d2c37310ca 0x35c15049638326 0x15a40a882a098fb)) (q (w 0x1a8c19a832f0dde 0xae413b837310ca 0xdce61c87a51082 0x1bbe02b805918d9) (w 0x21c23d2c26f0519 0x33dc07a4c39849a 0xcbc1988d6318db 0xcbc1988c6c997b))) (q (q (w 0x269409c886098db 0x354407b83330662 0x21840968c0c9a53 0x1bbc2758d5701ee) (w 0x1154694885d08fa 0xdcc1a88cbd18da 0x4b4665855298db 0x93c43084af0656)) (q (w 0x20a41758cc3153e 0xae415d88410e6e 0x1c2432586dd18da 0x2f6c3f14c6d9976) (w 0x18c07b812d027a 0x16fc6618d4f10c2 0x2f6c2458d1097b7 0x116c477854a97b7))))))))) (q (q (q (q (q (q (q (q (w 0x4f466580f11ac6 0x1a443087e30916 0x20a469d8cc300c6 0x31b443e8bdb0576) (w 0xdcc2df835110de 0x2f6e6a880f688b7 0x219435486dd16e5 0x16ec42f445b88b6)) (q (w 0xaec420882905d6 0xaca5b9c32f0572 0x60410f8d791b12 0x1adc2c08585188a) (w 0x16742e588691a9e 0x1d5a636c3350662 0x8e419147578662 0x1d5c15981c70606))) (q (q (w 0xcd4197856902a2 0x27144148c6d0b72 0x2dcc354845b10ea 0x32ee06b89b098db) (w 0x21bc4028c6d1082 0x35e25b9c2f116e6 0x16142c08c450436 0x353c5ed812d0656)) (q (w 0x171c43486b70726 0xbc419a83310b3a 0x116c43a8b7310ca 0x32f63d282ae98db) (w 0x2f406b83031082 0x353c03180f5064a 0x1ae41c98a3a9997 0x122c243886110ba)))) (q (q (q (w 0x2dcc43283330662 0x332a22dc45b10ea 0x35ec22d8bdb025a 0x116e63682f10d42) (w 0x152a51dc59d1af5 0x1a0c6c64b7389d6 0xa340d281a904de 0xcc405e8d630512)) (q (w 0x210417586ad066a 0x20a42e28d3b0572 0x18c078845b0576 0x34ec03487e3026e) (w 0x2f6e22d82bb1052 0x19ec1728bf50655 0x11b406e85270a52 0x218442e86b90dee))) (q (q (w 0x31145ed848b090e 0x20a435682eb0b8a 0x116c15c82bb1082 0x21b440083330662) (w 0x2d0a005c00b0012 0x13ac43e831519aa 0xccc198846d134a 0x121c430885d0d72)) (q (w 0x14146a6445b8916 0x1cc447b8729078e 0x356237bc4db0d9e 0x35042a548018d6a) (w 0x200426d845b0272 0x1bda400c00b10f2 0x24ac47b8211061a 0x136c400887d0e62))))) (q (q (q (q (w 0x21e41b9886f100a 0x1ae423646f78016 0x33bc28a885d1003 0x1bfc27583f5078e) (w 0xccc1988b430e4e 0x21e466a86cf06e6 0x1bdc43083150016 0x18fc35c8d0090db)) (q (w 0x11f4396885d0c36 0x14bc19284eb0606 0x1144677813305d2 0x21b425784df09ae) (w 0xdcc19a83310d9e 0x21e422d86f710c2 0x28f4414486d8016 0x14c44328d63138a))) (q (q (w 0x33bc09983511a36 0x11f428b84eb0a3a 0x21f44d2885d086e 0xdcc199833110da) (w 0x21e422d86f710c2 0xae465d400b8016 0x21bc402800b1082 0x33a222dca3b0017)) (q (w 0x2e005845b0576 0xacc13e823303d5 0x20140c9816d0562 0x31ac077445b90de) (w 0x111c62280bd0a4e 0xccc6a780630896 0x2c42c86a5065e 0x12bc38246f79476)))) (q (q (q (w 0x353c0318d2a90db 0x1a9419783331476 0x218451dc00b10b2 0x72a37bc6f7147b) (w 0xac422d827f1ae2 0x1bdc41481930b2a 0x330c51e445b8ab6 0x28ee51d88288def)) (q (w 0x3ca51ec2770541 0xc821c9c6b70726 0x4f43f18111049a 0xacc1818d03025a) (w 0x161405e81810726 0xcc42d7844b088e 0x1a9419a832f0666 0xc8635b800b10b2))) (q (q (w 0xe4e0b880cd0541 0xccc196827f19d6 0x2c42c86a5065e 0x116c43483211052) (w 0x72c2d6839497b7 0xcd41988039008a 0xc8441486b706e6 0x21f21cac45b10d2)) (q (w 0x72c0b6830d12e2 0x2f6c0c8806f0566 0x1adc1908829072a 0x21bc402845b10d2) (w 0x1d421cac00b10b2 0x31143108187081e 0x1adc6a785810b0a 0x17342e4887510d2)))))) (q (q (q (q (q (w 0x2400283310342 0x161ca859d066a 0x21a42e386f710e9 0xe5400288290642) (w 0x16e43ab82b0800b 0x28ec002827710ca 0x1a94197833319d6 0x1f8a004c00b10b2)) (q (w 0x714206887504c6 0x16e43ab8c451986 0xe5630d8a128643 0x278c4e283211051) (w 0x141ad803910ca 0x2443083730016 0x2451e88408013 0x141ad89e30086))) (q (q (w 0x2f92002c00b06e6 0x2d5c00240098a1e 0x5ea002c00b10b2 0x6042c4400b8416) (w 0xd6e15b829e8643 0xdce15b81711479 0x60430d899d1b0d 0x1ef222dc5850b02)) (q (w 0x222c00d8015003e 0x33406987bc8def 0x11f41bb8c288ea3 0x9e414e47578902) (w 0x12441cb47e382e2 0x1140bd49718772 0x161410f8186933b 0x156c43d49c58b02)))) (q (q (q (w 0x28ee2d48c7493c7 0x2d5e06180cb0e95 0x1d325edc4bf13ed 0x7aa5f2c43b01a2) (w 0xc44185899918fe 0x311616781049853 0x31ae2d685bf1181 0x7aa636c30d1425)) (q (w 0x1c0c37f82110596 0x232400a8c2298eb 0x218e431828c9847 0x492623c43d188d) (w 0x1b0c4bc4c7f988a 0x32ee24680f292f3 0xa24139803109c9 0x1202272c445051a))) (q (q (w 0x184c2bc4cc38912 0x278e2e489e29997 0x191266ac1fb0de1 0xa2a674c23507ee) (w 0x3ba66ac2f519aa 0x131c6794ceb826e 0x2aa62798aa899df 0x303258ec0d91639)) (q (w 0x142c6614c0d8266 0x24ce49982ae9a03 0xadc40c813f1361 0x33406987ac827f) (w 0xac40c8813f0f5b 0xaca09fc2b704ee 0x340e0c588198622 0x1ae439684eb08e1))))) (q (q (q (q (w 0x29e60cc8a789a23 0x34a609f85c50ff1 0x29247cc6a511f1 0x1132695c421027a) (w 0x34ac40784c10702 0x93c126881f0fb6 0x202440a86b70b0a 0x1eb406b819d00b6)) (q (w 0x2d3c11c8147017a 0x5040a181af00c6 0xac409f87f91a52 0xa7a0a3c2b904ee) (w 0x3bc096832505b2 0x9dc46d8303028e 0x5040a181af00c6 0xae409f87f91a52))) (q (q (w 0x50e4928470827f 0x28020a3c69d0541 0x18cc50947ad82ea 0x17a416c87048fb7) (w 0x14cc32e832b095e 0x94c20881350ff3 0x203e1db83869013 0x186c40ac4eb0e55)) (q (w 0x24961e38356903f 0x2d3e39686950905 0x34a636184f30e21 0x346269dc4c70a65) (w 0xdfc2964d41857a 0x353e1f8837a9a9b 0x1bc0774d518b2a 0x35666a8887a9aaf)))) (q (q (q (w 0x29126b1c2e90515 0xba43fe4a45817a 0x1a9c0a0828b027e 0x4fe0a2813f0ffa) (w 0x50621d80ff0175 0x2bea0a2c25714a9 0x95e24584db1a66 0x26923fec3e90aa5)) (q (w 0x34ce5e183d50d0e 0x992578c5a115e1 0x1141ab4d718406 0x182420d86749af3) (w 0x4f421085509af7 0x186c2f4866a9b03 0x156619a85589b1b 0x1e8a3cfc3350f3d))) (q (q (w 0x1cbc3ed47a3866a 0x1d4606b87508fb7 0x2f4a593c733164d 0x16845de4bd38b42) (w 0x2661df8098977b 0xe4a4b8c5d912e1 0xaec6ab4393857a 0x200e26b88029b1f)) (q (w 0x2e9a4b9c59f12e5 0x19545c44ba78b42 0x25e635689789713 0x2ca25a0c6b31681) (w 0x1aac4fb4b2981ae 0x2d562ec8b5493ef 0x2e724d6c6af1359 0x1abc5ee4b9d8d56))))))) (q (q (q (q (q (q (w 0x27d633c89f497bb 0x210a529c6bf14a5 0x1aa45cf48438d62 0x2f160f78bc4973f) (w 0xf92601c3991805 0x1af40a143e589f2 0x2a4e3528a928287 0x9b2624c6a11891)) (q (w 0x109a135c26b03b2 0xe4a136c4290732 0x1aec4b9439384f6 0x10a635e8d28884f) (w 0x2f724b9c4c91739 0xec45cf4b9d8762 0x2f163548bc4973f 0x1fba1f2c3fd07c9))) (q (q (w 0x111a5eec7ed0b42 0x1944c98b5716a2 0xe1c1c4840307f6 0xe5a5a8c13f0196) (w 0x264a694c4b1097a 0x34a4223852d0806 0xda42418b5709d6 0x32c5a8835d06c2)) (q (w 0x1ac42b44b51827e 0x341a6c8c55702b2 0x1c0c3838bb30d2a 0x302e00f8c0a9767) (w 0x364263bc5c518ed 0x334c2254d078b42 0x12c5c389930d92 0xe241d981fb004e)))) (q (q (q (w 0x15a42138af1070e 0x1adc2d085570aca 0x1a9c1464cd3827e 0x36560b0828e9b27) (w 0x333a6cbc7311321 0x98433a4ccf8e66 0x157434f4d998c16 0x36761fc838a9b37)) (q (w 0x346c022856f06b1 0x367e1b285808adf 0x22d45e74da18aae 0x368e367869e979f) (w 0x369630582fd0e0d 0x1874239804f0b0d 0x1e743a5855906ce 0x1a2c33f83e5072e))) (q (q (w 0x12c0c3467f827e 0x215458688d69b4f 0xaec4ba8a889b53 0x1bc0c881ca9b57) (w 0x5c00780da9b5b 0x1df43d884fe9b5f 0x36ce25785329b63 0x277626489dd088d)) (q (w 0x3e26dac1ef02cd 0x33407940f981a6 0x35c63d8c7c9b6f 0x36e6098853298f7) (w 0x36f62638dbb881a 0x36fe2df85b9116d 0x3706205840d0fe5 0x15a42b281fb0bfd))))) (q (q (q (q (w 0x15322ffc68b0cf2 0x125c29646798ffa 0x87c32d44978926 0x121466247fd842e) (w 0x196c0fa8b549b87 0x9dc1ad4dc58cae 0x371e17786ea86b7 0x12026e4c05f0901)) (q (w 0x13dc3884dcb80b2 0x4ec0924dcd8d92 0x13dc27c893a9b9f 0x16e41c34dd1827e) (w 0x107420b80149ba7 0x375e3988b929bab 0x14ba6ecc69908c5 0x276a6edc5310762))) (q (q (w 0x4fc53a49db827e 0x219e09f886694eb 0x324cac13f1329 0x4fc39f400d827e) (w 0x264e09f89928e7f 0x1d023a5c13f0e95 0x4fc3a34741827e 0x1dfe09f877e8e8f)) (q (w 0x1dea1f1c13f07c5 0x4fc3a2477b827e 0x1dde09f87768e8b 0x2c5a0ebc13f03ad) (w 0x4fc5ff4b17827e 0x24ee09f893a97ff 0x2e3a5fac13f17e9 0x4fc2724b8f827e)))) (q (q (q (w 0x218e09f886289cb 0x281209fc13f16ad 0x189c46046838d06 0x1d1c3bf4a058c46) (w 0x1d1c3b9818696af 0x16126eec0ab1742 0x23a41584ddf86d2 0x64c2e485949bc3)) (q (w 0x10343fa4de38ab6 0x379e324866e9bcb 0x37a610682010cdd 0x5946f5c7470ed1) (w 0x1dec3b781869bdb 0x37c6205865a9bdf 0x7c00a801b0fb1 0x1d2c1cb4df39152))) (q (q (w 0xfec1af83869beb 0x37e621f847c9bef 0x1bfa6fdc159051d 0x1adc4624dfd8d2e) (w 0x52c0c74dff8d6a 0x380615c8ada831f 0x380e05c84a90209 0x1202702cdcb01e1)) (q (w 0x37b2703c75706fa 0x37b6145828d005a 0x195a704c1770af5 0x382e311871107ae) (w 0x13e4706c35f08d9 0x1cfc4984e0f8d6a 0x7640f182fe9263 0x75e0eb830883c7)))))) (q (q (q (q (q (w 0xc26353815f0515 0x165a708c2b713c9 0x264a709c19506ee 0xd1c299844907f6) (w 0x13b43d04e158682 0x86c3164e1789e2 0x2a240c589ba9c33 0x32451049bb8566)) (q (w 0xae456a4a21899a 0x184c7044ad581a6 0xd4c1588a890b1e 0xf2c1e0854a9c13) (w 0x33d63598cf49c37 0x2c7270ec3411be9 0x3642314b1d856e 0x387e0c9859a81b3))) (q (q (w 0x38862f085e70e01 0xe7c2b98d790ae9 0x2332711c5e50bc2 0x178425784bf0e0e) (w 0x389e02c837a9c4b 0x1652714c57b1169 0x5640d94e2b8b8e 0x165402f85929c5b)) (q (w 0x38c62f285e31c5f 0x178c0ce8a710b35 0x2dc3c74e338bca 0x2cec14f869f1c6b) (w 0x166a71bc5e50bce 0x38844664e3986f6 0x1a9c21689be9c77 0xe340a88a649c7b)))) (q (q (q (w 0x38fe2f285e10366 0x1a7a720c5f31275 0x390e2f285e7086e 0x1f404f4e4584ee) (w 0x39260ac88509c8f 0x171c5e780691c59 0xea41d2839f0b3a 0x15d44ce85729c97)) (q (w 0x17942f081df1c9b 0x3946061888a9c9f 0x1e3a729c4350d21 0x4aa72ac0cd01a6) (w 0x1a7a72bc01700ba 0x226c2368e598856 0x12bc2a584eb0a1a 0x179c19586eb025a))) (q (q (w 0x1a8436182390bca 0x179c72c4e5b8d6a 0xbc472d4e598bca 0x233439988d106ba) (w 0x1784210866b0e6a 0x77c13282670bc6 0x17942ca82a903ca 0x4f407b4e5b8bc6)) (q (w 0x17140d880631cbb 0x17942ca81811cb6 0x9942f188390472 0xc8a72dc1e503be) (w 0x17942c94e5f85e2 0x119c1bd4e618bc6 0x122444d4e63874a 0x398472d8e311cc6))))) (q (q (q (q (w 0xcfc1a28e289cb7 0xae41504e298bc2 0x30c05e885104ee 0xe5c4c9874b0896) (w 0xe1c2018b5907f6 0x121c44586a51c52 0x6b4032806702a2 0x21bc2eb85c50362)) (q (w 0xe941bd4e6386ba 0x22a441c82391cc6 0x165471881811cb6 0x286a72dc5e30bca) (w 0x398e2f185e709d6 0x21440ac8e4f1169 0x18c09b80f70572 0x8e42e281b1035a))) (q (q (w 0x7940ef82651072 0x16540c08e611cb6 0x38ea72dc5e30bca 0xcac730c2d905e2) (w 0x14346c04e658472 0x99473281331152 0x77c1338e5b0cd2 0x3042254e6583ca)) (q (w 0xfec1cb89930e96 0x2d6403280670806 0x222c1a28389070e 0x399424488a9090e) (w 0x20e443785d706ba 0x171c45a86a30b3a 0x7940ef82671cb6 0xb647128b3e9ccb)))) (q (q (q (w 0xc0c4458323068a 0x9dc15c82af18fa 0x6b40a8815910a2 0x330a712c8b50472) (w 0x38944548e678a1a 0x178c732859b0302 0x99c33485c70bca 0x396c2ce81e503be)) (q (w 0xae463d4e259072 0x21444458c7b84ee 0x6cc1c48159068a 0x38ea732c8b51072) (w 0x11ca71dc2d905d6 0x1a3c1398e699262 0x31ec4288e3b0516 0xf5c6fa4e6b90de))) (q (q (w 0xe1c05583b10922 0x112c223846d08e6 0x21bc2eb842d068a 0x31ec7248e6a9cdb) (w 0x39940338e6d1116 0xd741bd800f008e 0x22d441c8239074a 0x2f41504e659136)) (q (w 0x31f444583450896 0x214413b8e590572 0x6040d6815102b2 0x226c35c8e650b36) (w 0x8e42f285e31c4a 0x1a8c334859d1072 0x99c72d85c7116a 0x1e82712c1e503be)))))))) (q (q (q (q (q (q (q (w 0x396e3a084b90996 0x8e42f185e71afd 0x38826bfc8a90266 0xc9c4668e6585b2) (w 0x196c32e870f0bd6 0x22d4464873b0816 0x8e42ce85c90b96 0x22a446881331c4a)) (q (w 0x17942f18d7f1662 0x4cc63443279c4a 0x172c46483271aff 0x1bfa193c8a91c4a) (w 0x2cc2735c5e10bce 0xc9c598c5e50bc6 0xba442843279c4a 0x370e21b8dc29cdb))) (q (q (w 0x39be26d84371959 0x2d02738c96108f9 0x39d61a28e7385d2 0x64c19384891ce1) (w 0xc9e7128b310382 0x9dc1818c1710a1 0xdec7198e778566 0x2cc42cd81c1064e)) (q (w 0x17941d285e30326 0x38ea193ce250472 0x1d6c46883230e3e 0xacc13b830310a2) (w 0x13ac712823912c6 0x1ae42368687064e 0xd742758e250382 0xddc44d805f064e)))) (q (q (q (w 0x2a2a73cce251662 0x64c59881c11cee 0x39e41bd847708f2 0xc9c7128239074a) (w 0x17942f18e1e864f 0xc9e1938e2508ef 0x37bc184c2e70611 0x23ac3428d9e88f3)) (q (w 0x23242d3861d1517 0x22fc35b87f104c6 0xaec1594e1f864e 0x234273bc3031c4b) (w 0x39dc1914e7996c2 0x39ee11c82e91cef 0xcaa73ec5130e59 0x9dc1584e7f8266))) (q (q (w 0x39ec42882b71d03 0x7dc0fe85669cf7 0x1bc6db878e9d07 0x39de11c8e769d0b) (w 0x2652743c3151c49 0x3922744c27104e6 0x15ec44588b51586 0xe240a8833f1c52)) (q (w 0xa22714c5e10366 0x392615c885105d6 0x69457885751169 0x3c405e8e4902a2) (w 0x1784714806301ee 0x22fc2d782390bca 0xd744ad4e29864e 0xa2a4adc13d1c52))))) (q (q (q (q (w 0x12bc6794e2982ae 0x3a2e21b89229c93 0xad2746c50d1bf1 0xca4181887113d2) (w 0x3a4611c812d1d1f 0x39b26c8c3451b21 0x8e47474e9384ee 0x3a560ac88b49d1f)) (q (w 0x214472786a70516 0xc6c15a826f04ee 0x39b274bc8390606 0xc8c74982b10572) (w 0x39ec11c8e8f1d2e 0x39ee0ab81b29cdb 0xc542f185e70e4d 0x3a5e16c8e7e9d1f))) (q (q (w 0x1c1425789f90a5d 0xc0c39e832b05b2 0x3a3c334813313be 0x17842f185e70a4a) (w 0x1b9a4efce6d0472 0x3ca4fcc6c5096e 0xe7c1ab80d70916 0x3a6402180ee9d33)) (q (w 0x17942f08579027a 0xa3413782ac9d33 0x4b418180ef017a 0x2144175832b0646) (w 0x70435085cf1d32 0x99c46681c3037e 0x77c334873104d2 0x39b4193823903ca)))) (q (q (q (w 0x298a0dfc9df1152 0x398419141c3862a 0xc0c6854a638472 0x1a3c2364d0b8bc6) (w 0x342c11c8e5e9cc3 0x3a664ef88a9037e 0x342c11c8e650645 0x23344ef88a9037e)) (q (w 0xae415841bf9d32 0xbac428827713bf 0x179c2e88ab1119a 0x77c1338669064e) (w 0xc8c16c8e6d03ca 0x317c0784e658472 0x2d444454c5f88fe 0x15e462f833f090e))) (q (q (w 0x5440ac80bd116a 0x22a471d828b051a 0x9dc42886a71246 0x3a4415a826f0d3a) (w 0x99c3348e650606 0xe940f281df1072 0x21bc2f285e10bae 0xc9c45f8e6d0b3a)) (q (w 0xc8c74982b096a3 0x8e45a881c115c2 0x39144454b519cda 0x399635386a510a2) (w 0x214411c8303182d 0x24c2748c2b513be 0x387c44d4e938186 0x9a4048826716a2)))))) (q (q (q (q (q (w 0x6fc46881df03ca 0x136c17f87048123 0x1c3c055868084d3 0x69403285870e82) (w 0x15e419f83650712 0xc1418388b50ef6 0x5440ab815902a6 0x38ec145828d0646)) (q (w 0x19a413b88510d4e 0x7940ef883904ce 0x21bc2f285e10bae 0x1aec736859d0472) (w 0x6fc4688327117e 0x3a441378b511136 0x27a25a8ce77037f 0x3a443348b511c76))) (q (q (w 0x2b8404849e99cda 0x39b40df81c113d2 0x15c0dd819e8123 0x67c02f8c8e8377) (w 0x70602f847e837f 0xdf44f4c51f0905 0xc9c04883a50382 0x15d20e0c487086e)) (q (w 0x2aaa5a8c1bd036a 0x1adc04881811cc6 0x387e19388bf0b5a 0x2442f285e116a1) (w 0x70470f889a96a3 0xaac4f288508383 0x4a416c82e902a2 0x4ec19181ad00b6)))) (q (q (q (w 0x22a441c8265033e 0x26945a884eb0e1e 0x161c45a868b08da 0x77c1b28a9b0b0a) (w 0x2440c0823903ca 0x16b40e088d10d6e 0x11ea70fc327117e 0xe940c8837d0a1a)) (q (w 0x24424281bf086e 0x387c44d81e5064e 0x12bc38789a69c77 0x19ac29985310e72) (w 0x1fc4212840d026a 0x29a430e88c904c6 0x179c0de8b51116a 0x17841d2839f0bc6))) (q (q (w 0x1adc04881810472 0x22fc2d68e3b1152 0x7060e088d1064e 0x226c0e08487037d) (w 0x24419381e51c3e 0x70609d8e46837f 0x1a424d3c3e30fa1 0x17c1be4e1f88d2)) (q (w 0x6f40da857a9c77 0x15ec33485529c8f 0x54409e80f1079a 0x20e413281ad0842) (w 0x3c02d83571c8e 0x8e42f0839f03be 0xc9c04881bb0302 0x67a736c1bf03ca))))) (q (q (q (q (w 0x79445a8e6d16a2 0x240a736c3270122 0xc9c04881bb0372 0x25544664e7783ca) (w 0x9942e8895b0842 0x2a6c44d8e771072 0x178c0ef8e6d0abe 0xc9c45f85e103ca)) (q (w 0x22d24aac0910302 0x1874534895b96a2 0x77c4aa88c904ce 0x1adc048818103ca) (w 0x22fc2d68327117e 0xd9444d4955864e 0x25545788e6d8912 0x22fc048818112b6))) (q (q (w 0x10840e04955864e 0x16c13281bb04ce 0x67c00781df073e 0xc9c04881e512aa) (w 0x1ccc6858a628377 0x7940ef81a104ce 0x20e20e0c1bb11a2 0x70645a81c116a2)) (q (w 0xd741b28d011135 0x2440c081c115e2 0x6ec4688327117e 0xd5c2bc41bb9152) (w 0x67c0d6800f02a2 0xe7c0f281bd1072 0x60411c85e50bc2 0xc9c45f85ad0122)))) (q (q (q (w 0x54414541bd837e 0x6fc0de8e228383 0x996310893a837b 0x25560dd82391ad5) (w 0x12bc25f87051199 0x179c15280bd193e 0x22d40df888b0bc2 0x255442881bb037a)) (q (w 0x3a5c04881b50372 0x14ba0dac1bb0472 0x1f44694862f0e1e 0xca411082c107c6) (w 0x192c0aa81330656 0x6d441c8267035a 0x21bc2eb81e503be 0xf740df888b0472))) (q (q (w 0x168457886b714d2 0x22fc0de88b50376 0x2460488181064e 0x31a20dac6c30dd1) (w 0x54414441b989e6 0x6f6279852c8377 0x6fe2f785ed1275 0xc9e09c8a8d0ead)) (q (w 0xdf24aac2d90645 0x5442bc495b80ba 0x2d46020817a94c7 0x1592685c4bf183d) (w 0xa2a0b1c56902c6 0x189c3884d2984e2 0x12dc6004e2389ea 0x1d143df4e77868a))))))) (q (q (q (q (q (q (w 0x7d42fe8b7f1d23 0x2a7c374832b0772 0x1ad45e386c30bae 0x26542c24e978d42) (w 0x3a6e3a38bf49d33 0x3a760aa82450365 0x1c425c6cb8d0825 0x2bc274fc3d907ae)) (q (w 0x2efa750c18506da 0x2ee42994bbf860a 0x226a751c4030686 0x222c587826f1c86) (w 0x12545ae84930d22 0x2f82249c52f0d6a 0x102c5a94e43860a 0x3a9e12783229d4b))) (q (q (w 0x1b9a73ec3151cf9 0x1ba2754c6c50922 0x24ea755c6c705c6 0xd7423b4ead8986) (w 0x136c7354eaf917e 0x3ac64aa87049cd7 0x3ace25782d90e0d 0x39f275ac1f11275)) (q (w 0xaca73ec5e30bce 0x9241914eb78326 0x196c0fa86569d73 0x3a3e74788d09d77) (w 0x234275ec3af1275 0x14ca731c4f31cc6 0x90449d4ebf897a 0x17942f085789d83)))) (q (q (q (w 0x3b1626285329d87 0x195a763c3030649 0x3b262f886e70762 0x3b2e1eb83db070d) (w 0xc143bf4ecd867e 0xc0c46d4ecf860e 0x93c4aa4ed18572 0x64c71988391c6e)) (q (w 0x22fa71bc2770572 0xac40c08e3715f2 0x2be613b82b90d6a 0x38de30e8a8311d5) (w 0x1fc257cced115f1 0x388421082d91a6e 0x2be446487350ce2 0x3b4404885e10bc6))) (q (q (w 0x29fc53e878e9c43 0x1a7c158843f0272 0x179c710889b0912 0x233413b82b90bca) (w 0x388615c88da94ff 0x6c44ee89891c31 0x3bc24580631116 0xac472a818101e6)) (q (w 0x175c2be8e331cb2 0x9dc15c86a110de 0x3b4e08281249cb3 0x7940cf801700b6) (w 0xac40f2c3a903d2 0x9dc15c88391cb2 0xdcc45a4e598272 0x6040c88af11caa))))) (q (q (q (q (w 0x258c45f83650562 0x2be413b82b91cb2 0x13e427586c30e26 0x1ad47688aa509ee) (w 0x3a140f24a7f94fe 0x14341938903151a 0x226c24482b10272 0x207415c827714fe)) (q (w 0x207621689dc83cb 0x165445f4a7f8d42 0x17544dc8d910302 0x17942f18af9916a) (w 0xd5a72cc64b1072 0x5442208ec30022 0x60415481ad0d3e 0x396472785d30b36))) (q (q (w 0x179c245837b1116 0xea41d2839f0bc6 0xaec41c88510bca 0x2bdc07842a98c96) (w 0xad40c081b100c6 0x9fc12785e50bce 0x23e417f886c95ef 0x7a42f381df017a)) (q (w 0x25ec45a486d8bc2 0x1040218ec305d2 0x3b0c74a4e85817a 0x18c01b80390366) (w 0x2bdc3c78e8501e2 0x119c428824f0552 0x22fa154c2bb1072 0x1a4725838b06ca)))) (q (q (q (w 0xfe421087f1049a 0x178c39a866d0ce2 0x2be257bc0910bc2 0x122c1ab888b1d86) (w 0x20e42f2839f0bc6 0x4140914af99192 0x178c0ce859b00ba 0x5c2f283a903d2)) (q (w 0x22a40f280da9d2b 0x7a42f381df04d2 0x233445481e50bc2 0x1b420787f084d3) (w 0x187432d826901e2 0x5ec57c8e95117e 0xc0c1548017001e 0x2bdc464824f03be))) (q (q (w 0x22a40f28851119a 0x93c60b82bb1072 0xaec41c8af71192 0x233445481e510a2) (w 0x93c0bd8af884d3 0x192c42881df0342 0x60457088ea8553 0x39b46cf85870d0a)) (q (w 0x28ca57cc6b50c3a 0x93c15481b11d0a 0x166c23b81811072 0x178c1bd8af9117e) (w 0x79442885e5074a 0x21b4445447788ce 0x2a34079878f019e 0x334a23bc1e508ee)))))) (q (q (q (q (q (w 0xd146cf8a9b0afe 0x10b445f85571c1e 0x173444585cb116a 0x2bdc3368e6b1072) (w 0x17842eb85e30e6a 0x2144353809110de 0x21b646686b503ca 0x1724037817f0389)) (q (w 0x22fc41c819d1c62 0x2440ef8af90552 0x22fa154c00f03ca 0x20e412688e50b36) (w 0x164036806f0fe2 0x11dc15480f714fa 0x233413485e50bc6 0x4e4454886d1192))) (q (q (w 0x122474642699152 0xe47618e588553 0x3a1444580f1006e 0x93c244878f1cde) (w 0x395c66144779072 0xea40f483030a1a 0x93c1548477182e 0x79442882bb1072)) (q (w 0x2dc49142a98272 0x2a3407986ef0f1e 0x122409c82a901ee 0x1a471f85d08553) (w 0xea641c824d1c96 0x3cc3778e3518c1 0x11de24480f7151a 0x11dc2a382ff0e0d)))) (q (q (q (w 0x1fc41d482bb0b96 0x19b433883f90842 0x77c15488c90e6a 0x2442f081e90bc6) (w 0x9a444d81e510a2 0xe5a0f4c8a9119a 0xf8c38886230976 0xc8c18383051ba2)) (q (w 0x1b0c35a886f0bae 0x1c4c1828dd084d3 0x9a4120864f0e22 0x1ad443785d7139e) (w 0x1b0c37488fb0772 0x122c528888a84d3 0xea60f288510553 0x33c23bca211115))) (q (q (w 0xc0c5ea486d8d4e 0x6042cd48e58646 0x3a5c2af8a1d0ba2 0x152c2758aa5063a) (w 0x1fc4210837b0cde 0x3c403188e5049a 0x178c3c7827f10da 0x2442f285e1074a)) (q (w 0x119c17588fb095e 0x79442886a70272 0x219a519c8391192 0x175c57bc28902a6) (w 0x43457cc6a710de 0x11c1958323060e 0x2f403680f097ab 0x2dfc12688670fe2))))) (q (q (q (q (w 0x28cc0238bd5048a 0x23ec361886f0bae 0x2144353813905d6 0x20e41d486b503ca) (w 0x3546734c618576 0xea46308a211116 0x4e417588fb095e 0xea60f288510d4e)) (q (w 0x79442882a903d1 0x2dfc57c42a99152 0x28cc05e804717aa 0x20e41548a8d01e6) (w 0xea409c88fb0d86 0x1a9c35a82eb04d2 0x22a40f481e510a2 0x1bc436878e9467))) (q (q (w 0xaa407b8a8d01e6 0x4e413483a91466 0x7a442882eb0d4e 0x11da134c8a903ca) (w 0xbac134889b1d16 0x22a40f288510d4e 0x43419241e583d2 0x9a61ee839683d3)) (q (w 0xacc154c1810b0d 0x11de3538a208753 0x39f4454486d85d6 0x17140f2c1e511a2) (w 0x28862d681e49153 0x22fa519c1ef0515 0x22a441c8a211662 0x20e20f2c1e50b3a)))) (q (q (q (w 0x3b4419448a99662 0x28860f2824f0266 0x3954435c86b01dd 0x22fc2c98e330b8e) (w 0x238c4d28b0f06ba 0x17942f18e210606 0xae40f288d109e6 0x10343f84af984ee)) (q (w 0x2be409681370a62 0x23240f288d109e6 0x376a510c8391442 0x238c5874af98266) (w 0x22fc71083031663 0x288415e827712c6 0x28860f288d109e6 0x17842978eb30655))) (q (q (w 0x17860f2813303ca 0x12cc16a86231d59 0x1b0c175842911f6 0x305c18385e1119a) (w 0x175c325824f0e76 0x2144353852510de 0x23442798bb71442 0x792214c83903ca)) (q (w 0x2c3c4ed45e18266 0x91449d86c90866 0x376c1fd82e90656 0x175c18385e10a62) (w 0x13cc5db86b910de 0x214441c842903ca 0x15a25eac8d11442 0x22d450e81590702)))))))))) (q (q (q (q (w 0x164c2cd85c70302 0x2c3c342835d117e 0x178c471875b134a 0x1a9c0f284f30bca) (w 0x288442888d117aa 0x10a621488c91072 0x4b409b8c390fe1 0x2f5634285829443)) (q (w 0x22fa60bc61d14ae 0x389475b81811556 0x3aba630c2bb0d72 0xc0c47189a5161e) (w 0x10a40f284f318c2 0x1a41c5442991a2 0x93c6b581e498c3 0x10a458688511072))) (q (q (w 0x23cc1b3893099a7 0xa2c1a482731cc2 0x1ae4437815910be 0x339e35381e51cc6) (w 0x1a3c21a8e291261 0x2c3c3408aab030a 0x79473186b910de 0x38c41bd4e298d4e)) (q (w 0x38a445f85c70b26 0x23341758ce7116a 0x20e466988c90e5e 0x21443848e8f0bca) (w 0x119c1d285e3161a 0x2f466348cd8852 0x20243f88d1919a7 0x38a6586842899cf)))) (w 0x179c48f826f19cd 0x214435388cd0576 0x3a3c39788c91c52 0x339e21481e50e12)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,67),(4,9445881522748665897167),(5,810740302977540228),(6,1805979735667294212),(10,1053962173398220933),(13,1053962173398220935),(15,1053962173398220947),(16,657604719426961424),(25,62871669684270893737582734),(42,8191327261156256727188),(72,1925297),(76,9445872495206566863053),(108,8117526774614708363397),(124,7969822201690503389317),(149,8191336257911895769230),(159,15089819494550180372486),(160,959369536913703059),(161,572017632124526614),(162,7674633757517434462344),(163,950360688592978068),(177,5922750837791199965689772211765252),(178,10773348923201055662084),(179,10773348927599370608644),(189,810742502202318980),(190,1026915284316102788),(191,1026919682631049348),(195,1324083581899038726),(196,1324114368627269638),(199,8634116660276118233255),(207,1035923583082487942),(218,572025879938302012),(220,572019281593294880),(221,90713736257556),(222,572010485164728400),(223,2292182188181463838263381710028846),(224,743157714217508914),(225,140754603163873),(235,4649056922773817245740),(241,12685050031),(242,1925216),(244,51131451932693),(275,1013423727491539104),(280,8191282198221545406598),(299,9445872500154369015956),(306,18777597050402363529304283675741339692),(308,123314529255307582965866562),(309,131953274978448),(310,131956429430928),(314,1819486138784964626),(320,1148542163887808659),(324,32988905898004),(328,9445872508951536042172),(340,6161744005855139651654),(361,124258908332187),(362,4612235521361185251373),(370,68727262117947),(388,55528894382125),(390,1148546560659128482),(400,6161744005855072501830),(403,69823768117495883099472034),(406,80273342496835),(411,887298196832829572),(412,896305396087570564),(413,950348591616016516),(414,124804368744580),(423,11953940565911115702276),(427,116561924366468),(428,125358017388676),(429,103366241099924),(439,12027736550504854511622),(441,125906229469332),(444,126458200178887),(445,117661570228358),(446,126457663250566),(457,125906229469331),(458,1153061709319487599),(459,15053020595190753755202),(461,923326993851793540),(462,138553499295956),(464,932334193106534532),(467,986377388634980484),(468,57430765364999247062949958),(469,119860593524899),(486,66800826099900788803485832),(495,38387453479846891496267846),(497,1842030525603495980),(498,69826572378191),(531,572019281996062790),(532,139653748162647),(544,981902380739747986),(550,50583239688212),(557,631416522428826782064926539846),(567,51682885550102),(570,9408812373322977894598),(571,68725181481013),(572,2150185499406392676243147325759494),(585,4766680728690770275726954769113120),(587,53332421533776),(626,2352989796563120464672618579156998),(628,6510329941),(640,311992929939422362203222278210),(657,76775054650753708889211022),(667,9335178524913900683425),(684,222108194734179),(686,15436906723),(695,70427898945374174525563028),(752,1925153),(765,13429788193594314358860),(766,13429734148748914294828),(767,901257829432703996034072281156),(768,13429788191944442740780),(774,633898146676441616215547707565),(779,1080994217999302828),(780,1135039063399170220),(789,13503584177088541540430),(790,13503521126143398363182),(791,13503584177088541343790),(792,13503584176538181550126),(802,1080995317645164718),(803,1144046262788145326),(804,1144045712428351662),(828,9445746396616225054880),(829,3318039),(831,1416251145350923396039850737252569450780180484),(832,56631157776406),(833,69825297104947),(870,14905536733288342437946),(876,124259512541371),(877,1144052860663316666),(887,972895729361166471),(891,981901280825409620),(907,69826371108926),(908,8412688192243149996164),(927,1769950938648330244),(928,1787965337157812228),(929,563017029805318204),(930,1751958533056086060),(931,1823994134176776196),(932,1143996227424780340),(933,1842008532686258180),(934,945855437886095507),(936,99515802632276),(937,3350797),(939,8523395679932774629508),(941,69827176415294),(942,3350807),(944,3350811),(946,3219749),(947,3252517),(949,3350821),(951,3252519),(952,3285287),(954,3350823),(955,1769972931565568044),(956,14352044320389790793794),(957,1783483730447679532),(958,14499618272979467206722),(959,1819512527466643500),(960,120960709206197),(962,3350833),(963,14794766178158820032578),(966,3350847),(967,129202415255684),(969,3252549),(970,3318085),(974,14942340130748496445506),(975,218259904036963),(976,14610298737421724516418),(977,224307217989731),(978,806208109000695828),(979,3318097),(982,9335097462319832539309),(985,1053947328648847525),(986,80273342496875),(988,756685010740740136),(989,1026900988382969956),(990,954843394345042004),(996,14610325770565971460142),(997,1134987379439861884),(998,1143994578694602878),(1001,1080944183911415920),(1002,963850593599782998),(1003,1035908187637710950),(1004,1008886589873487968),(1005,1148557009375518910),(1006,1053969319149895852),(1009,8449455565305607004329),(1010,810728206269186100),(1020,626473221911560921773664239648),(1022,508963937866604583),(1024,51682885648454),(1025,9445872508950864920789),(1027,62126970707985),(1028,9335178463333262827537),(1031,490949539357368390),(1034,1153061708312854623),(1036,12349464742),(1038,4612235521359440683085),(1039,1153061705090981983),(1045,96113661366432238636785710),(1057,3984965149811403989012),(1069,1031448572636463213),(1071,3837377668281373466665),(1073,19275956037725488262696618093675855876),(1075,19275956037725488262696618095085256710),(1077,68915560935102388437778580),(1078,8389304373),(1080,3557163040),(1081,563012082606710825),(1083,563017031214735420),(1085,1044962122311188649),(1087,77380144857964065217847501),(1108,129208187412520),(1126,129203891404887),(1132,531481387187494994),(1133,12752191669),(1134,572025880072405054),(1135,51682885672982),(1136,4612208495363965493316),(1137,69825297276990),(1138,6567509297590417301512),(1139,77077212210583682084364422),(1140,1071984270166614182),(1141,572024230469492798),(1142,1153061708313116883),(1143,9408893443614701092999),(1144,1013432525396541492),(1145,51682885394454),(1146,77380587570808037050065044),(1147,1153061709319864540),(1148,50583374045204),(1149,572025879938170940),(1150,14631198875),(1151,8744567407048492089396),(1152,8744711522236567945300),(1153,123709555146888),(1154,4353927054535982620742),(1155,990910679573217461),(1156,9445881522748665929948),(1157,633891797232867035849656401960),(1158,12950091770787864870978),(1159,977373484559269928),(1160,1148557009375428796),(1161,123709554851976),(1162,9408979012007419617453),(1163,508967237945262128),(1164,17114267814),(1165,140198471221390),(1166,4280113054992770301988),(1167,17114267826),(1168,572025880072536158),(1169,15101255890),(1170,130306356584580),(1171,4686004479957704302662),(1172,1153061709319864508),(1173,1148557008301686972),(1174,1026943867390058592),(1175,69827377872958),(1176,297250220998180868),(1177,101167015526432),(1178,626473224678613069076174864416),(1179,9445872513899875238061),(1180,1080945831702069300),(1181,262470492037476332793191841836),(1182,101167016517767),(1183,959370087072440467),(1184,104465954054279),(1185,47834460618772),(1186,891805644482478215),(1187,4280113054991763529764),(1188,140202229817554),(1189,3252503),(1190,12415565864),(1191,12416016424),(1192,104465954103465),(1193,4280113056093489889316),(1194,12684083248),(1195,1044936279962443912),(1196,1153060607593250925),(1197,126457663250575),(1198,572022030372397118),(1199,77380587593335931865440464),(1200,14161477798),(1201,127005942497449),(1202,522464290582978580),(1203,1148557008301629628),(1204,1153061707440652496),(1205,572019281996005438),(1206,1144045712428294318),(1207,633896030576569881606447734944),(1208,15053034108739421585474),(1209,563007134804648013),(1210,1507491),(1211,563017031415988277),(1212,69827377766453),(1213,454896551270359060),(1214,563012082607030332),(1215,10805018672),(1216,954842291477291049),(1217,1017933926738911410),(1218,563013728652902436),(1219,522463190534496276),(1220,13540387581146570522690),(1221,2271904730338006202848682145497134),(1222,743151116342337574),(1223,108308875313222),(1224,1153061709319880926),(1225,262468981064678267941168398340),(1226,2150190453584585897409895756611588),(1227,623994323983129723818510745796),(1228,9335106447525834768546),(1229,959382182505381981),(1230,887308094182588581),(1231,68727664967772),(1232,5111761502069798697521240633606277),(1233,4538421519069932724260),(1234,572010484829143110),(1235,1652879341253935148),(1236,9335097462319832735908),(1237,35062833733974059618172948),(1238,3984965149814021595204),(1239,8633927509091902857378),(1240,1053943480022483092),(1241,137454121795771),(1242,584377824689863801297129087058),(1243,3837377660034230853670),(1244,4169419053361002782758),(1245,77077654932444201771933858),(1246,572025879938302044),(1247,522468140014780469),(1248,53332018872373),(1249,53330340872209),(1250,727944410248868925175312482310),(1251,62128917282848),(1252,9445818464106941382829),(1253,1148555905367113890),(1254,68723033899040),(1255,563017031416160301),(1256,55531511914578),(1257,114905475416096),(1258,4280059002999135305748),(1259,1026919676791791668),(1260,563000536660877332),(1261,2576168112700792003370089796190252),(1262,4612235521359306440781),(1263,12148162726),(1264,77380587633869427754893516),(1265,127008962560169),(1266,103366442524836),(1267,70730683861146837389246631),(1268,140202162667718),(1269,860257356004376686),(1270,508960088904769544),(1271,53332488224785),(1272,13503584177088541343783),(1273,4612194982366663966773),(1274,68725651431484),(1275,563000536661000252),(1276,563013732344225877),(1277,508962288934977606),(1278,508962286787174438),(1279,828761849185280148),(1280,9335097462319832473764),(1281,887272903971323924),(1282,1080990362929848399),(1283,4280081520999218651204),(1284,522470888793849876),(1285,53332622876704),(1286,1148555359906652350),(1287,140203706245310),(1288,887272904441110610),(1289,1153061709319880894),(1290,130304812990644),(1291,8560320698775009263749),(1292,563017031214735452),(1293,140204511707358),(1294,454892702174330888),(1295,563013731270230067),(1296,129203421225001),(1297,12752191539),(1298,9371909852130196578344),(1299,137454121820307),(1300,140203706269883),(1301,88517196365904),(1302,522470888928092180),(1303,8892267485169968095374),(1304,122060287959253),(1305,4279914870218672185389),(1306,113260906021007),(1307,8633913993345218396301),(1308,32988100558865),(1309,531486885349703759),(1310,101167217803412),(1311,4686022498755535421487),(1312,9445746397715198877729),(1313,1044961022799618212),(1314,990910679572062229),(1315,68010194893611054185111712),(1316,1067415241476603952),(1317,68727664713781),(1318,4280131071041755045924),(1319,8449437547607555735699),(1320,68725315903541),(1321,4058752127208035762198),(1322,7674638264415596716168),(1323,572024230469492830),(1324,68725181661237),(1325,8302007728900404797638),(1326,56630687973398),(1327,118761685827731),(1328,8449599696438547857613),(1329,1062975421309026341),(1330,1062975421308764229),(1331,810727105347854388),(1332,4353927054535982620710),(1333,69827377668149),(1334,69827377668156),(1335,8412562077158187901096),(1336,109413756452999),(1337,1144046262788087982),(1338,314470321470415540720478142508),(1339,4353900032387120152614),(1340,1071984270167023791),(1341,1035943925121351814),(1342,972878685790273671),(1343,563017029469773901),(1344,8818075149170712821798),(1345,4538430527368699109446),(1346,77380144799411771631329440),(1347,77380144799408473029337248),(1348,9408893421071692562594),(1349,314472437459624835183918374974),(1350,118759605141637),(1351,972894630654935133),(1352,508963937061052424),(1353,46734747664437),(1354,1085494515601891473),(1355,5192923313021008769871601545658436),(1356,127005942497455),(1357,56631627538470),(1358,8818075149170713051206),(1359,69827377725500),(1360,4353900032387388325910),(1361,549710364953677121268910669862),(1362,69827377741886),(1363,123709958054101),(1364,6788973845004180791383),(1365,4353900032387858489382),(1366,68725315903508),(1367,16913170549),(1368,9445872513900143747260),(1369,8855473099851636269140),(1370,959359089606967336),(1371,1044962122310688903),(1372,68725181661204),(1373,972894631594852533),(1374,572025879736934494),(1375,1022420481855627428),(1376,1022418282630906004),(1377,118211795779765),(1378,130303671771268),(1379,1148541614534877382),(1380,1085494519158849702),(1381,8449626707038779580580),(1382,468418346275381265),(1383,131956697014313),(1384,127005942497415),(1385,4353927054535982506022),(1386,125906229543045),(1387,633902377769191260138602070178),(1388,9445881522744840306863),(1389,12349513903),(1390,76473819410093777517641890),(1391,1148541614534877394),(1392,12349390911),(1393,12348547111),(1394,4685981960860727042096),(1395,131951059410985),(1396,8523849813),(1397,69827377922140),(1398,122058140147872),(1399,9408893421071893889186),(1400,56631627399206),(1401,633902378470221580884275273890),(1402,55617155535884687716221063),(1403,2353021977261412141442458062061574),(1404,6510329933),(1405,9335065929974743187604),(1406,9445746396616224669791),(1407,1071984270167023814),(1408,77380661380303426784952482),(1409,17114267829),(1410,77380587570812985120686244),(1411,77380661348778229326250146),(1412,1135032458745126981),(1413,125355601207437),(1414,2089141),(1415,56631157776466),(1416,4058752127208035762214),(1417,15302557813),(1418,1035926876180766772),(1419,119990241451739539201769476),(1420,8855473082259450224692),(1421,1144039658134085701),(1422,959366238378991749),(1423,139653278580841),(1424,125358553505876),(1425,7785354754356472332420),(1426,16913301621),(1427,9408924968811891458255),(1428,66498890031610684440100996),(1429,15302295669),(1430,125356406022196),(1431,138553766936681),(1432,572013783833829438),(1433,1148550411634622633),(1434,1148550411634647209),(1435,454896551270432809),(1436,75868618468384028733915198),(1437,846777897163571333),(1438,508963939007627272),(1439,465521072037195040879723323460),(1440,382843355748802580),(1441,1153061709319749822),(1442,633901773084911518939671339176),(1443,7674638256168252833801),(1444,138003206561990),(1445,62126433837088),(1446,62129588469808),(1447,9408911456363406213310),(1448,810742502202318997),(1449,53332018855968),(1450,307042076661112988414421516332),(1451,262463237744553761983627837444),(1452,522470889196527684),(1453,69825498669088),(1454,572010485097603104),(1455,633901773084767369662170988611),(1456,1148555359906619582),(1457,1153060607593251003),(1458,7674777876553801015436),(1459,108313439215748),(1460,3221594144),(1461,9445872513899875115196),(1462,1144034165945630846),(1463,62129588469840),(1464,959382182504931349),(1465,8302025743848535490655),(1466,138546250604604),(1467,572025879736918076),(1468,990910679573217301),(1469,68727262240860),(1470,563013731270230075),(1471,572024230804594735),(1472,63777849122883),(1473,572022030170726447),(1474,5192893616968061177324143782051902),(1475,307042983687519092713074475052),(1476,37480722203630075017445425),(1477,307042983687519092713074475057),(1478,2271892347914856037619194541916176),(1479,307042983687456031321362907180),(1480,1148557009375576286),(1481,140754603188446),(1482,522476387627212836),(1483,1148557009375445182),(1484,1139542110049312935),(1485,563013731270107168),(1486,468429892288651341),(1487,563007134804615245),(1488,4353900032388126400519),(1489,35667149065325183358066720),(1490,4280131071041889673252),(1491,59380540940324),(1492,4353900032388126990415),(1493,77380661380308928101482672),(1494,4280131071041889673284),(1495,119687567288490562035482690),(1496,4280113054993441464356),(1497,633901773121805020831254225044),(1498,69826908086366),(1499,8523595835),(1500,35062686146509022329151556),(1501,4353900032388327727111),(1502,56631627014151),(1503,8523309088),(1504,1153060609606778989),(1505,4686022498754461556768),(1506,563007134804353069),(1507,69827377455136),(1508,108312969494662),(1509,468427692124020744),(1510,3837107435808439205893),(1511,1026940575633997924),(1512,77078319285472674971369662),(1513,60480052568102),(1514,4538430527368699109414),(1515,127006345150599),(1516,860257356004376670),(1517,4612208489316181639228),(1518,1035953268285317136),(1519,522476387627212868),(1520,572022031244574779),(1521,698225990771489792647470661644),(1522,117110136324243),(1523,77078356138430074877026466),(1524,1076465322825826422),(1525,12752142375),(1526,2271899778577775274351287710793772),(1527,9445818460806795624557),(1528,563013731270484028),(1529,9408924972660920434854),(1530,1819512527466668073),(1531,69822209974304),(1532,1085495069049110703),(1533,1148557009375109293),(1534,981902380337037398),(1535,21103766325432849875462237062840041516),(1536,522468140417458244),(1537,138553499295951),(1538,9445872508951535780027),(1539,77380661434353222537281698),(1540,5192923331761462141452026243301538),(1541,8634058124478226407589),(1542,8389402718),(1543,68727664967777),(1544,122408425186410819356295234),(1545,119688342092277903713206338),(1546,1004420928631717972),(1547,38387748713329811161595942),(1548,121502545199136),(1549,9408965499558397796542),(1550,103366442524835),(1551,6789217039383924539477),(1552,37783101295547713162223684),(1553,1080983771162443888),(1554,77380661420845722727334094),(1555,1144052860663341242),(1556,626473226376236005192212324514),(1557,52292129844532700460974216),(1558,9445881522748665798861),(1559,8892267488468502978700),(1560,1153061709118578863),(1561,6493974569610130817159),(1562,66801010733996155004666020),(1563,563007134804754509),(1564,29139809861649),(1565,130307430326404),(1566,8560081976655523119113),(1567,4353900032388126875727),(1568,14462814868921438027822),(1569,10847149425138585632807),(1570,119859586490514),(1571,1148538315999994054),(1572,5172564151737207253092909745405990),(1573,563017031416119349),(1574,131407277514886),(1575,12752191527),(1576,515044718053547161498277707908),(1577,633902378359568160581247025326),(1578,122604070322238),(1579,9335178533710866424028),(1580,9335065929974743072916),(1581,9445872513900143747292),(1582,468429892288561160),(1583,69521204589670402503213204),(1584,468418346409598993),(1585,1044961020786016365),(1586,972878686528372871),(1587,1080989266169634856),(1588,62128917299232),(1589,16108011625),(1590,77380661434355422365843618),(1591,508960090381090833),(1592,1035946675981140102),(1593,118759605018759),(1594,633901773896631326170330546338),(1595,15436415081),(1596,70126147029240945290018964),(1597,1026937825176912004),(1598,959367887847833764),(1599,8191336258459906752654),(1600,572019282331623472),(1601,67102983902949884982067334),(1602,8892375604550803300525),(1603,56826302738915410263638101),(1604,131952670482472),(1605,1062977070912282788),(1606,572025878461734974),(1607,118761685950662),(1608,9445818464107209556049),(1609,9445818464103182475345),(1610,307042983687519092713074475045),(1611,10810269458237556883522),(1612,990910679573217349),(1613,4280113054993777074212),(1614,9445872506202488479932),(1615,55531511914516),(1616,4280153591239049781284),(1617,436899747497435168),(1618,522469789684899860),(1619,563013730800648260),(1620,68725181661252),(1621,1126026915805282482),(1622,990910679573217413),(1623,17114267687),(1624,1153045214564942040),(1625,6510329948),(1626,69825498636373),(1627,9445881516150320775343),(1628,9445881505702812704928),(1629,8265105231902718296212),(1630,7010591474116767162388),(1631,47834460618805),(1632,1013430876733325493),(1633,123709958054086),(1634,9335065929974743187652),(1635,63775231590420),(1636,3557179412),(1637,8449626711987856973988),(1638,8302034753247283642513),(1639,77077913344508114605703313),(1640,76473450434700800018350225),(1641,81921401331762),(1642,4612208486565254938669),(1643,1031427680908943508),(1644,9445881521099398504670),(1645,69825498636355),(1646,6510067772),(1647,8389115936),(1648,17114521813),(1649,1148557009375502556),(1650,972885832145993861),(1651,139103992348759),(1652,131957436235919),(1653,101165003055240),(1654,9445881516150522241214),(1655,8523849825),(1656,1148550411231887568),(1657,8523849820),(1658,5704687666),(1659,75323526398020),(1660,999914030134444192),(1661,77379554490087314904563872),(1662,9335137994716412084412),(1663,70126147096801536703266948),(1664,140202833797318),(1665,12349464745),(1666,9408879933364501004454),(1667,463926291520200745),(1668,1148557009039925461),(1669,6789217039383924580437),(1670,62126568153129),(1671,1153061708514320574),(1672,77078245444430635421286422),(1673,140204713058479),(1674,77379554490087314904318097),(1675,118761685926095),(1676,101166412365969),(1677,972894631594926228),(1678,34087612186641),(1679,8302007727800557535380),(1680,9335137996365948010660),(1681,70126147164364328817426564),(1682,671100120179580978),(1683,139105066508434),(1684,522450546083668004),(1685,8892344050210917433480),(1686,986407079945396372),(1687,4161142801),(1688,7583809553),(1689,38387748641262869798314016),(1690,138003609223383),(1691,4161241105),(1692,8389533713),(1693,68725986951200),(1694,572025879736934462),(1695,9445881507354093682848),(1696,99517144924305),(1697,118209647952019),(1698,77380661308244735987212496),(1699,4026925073),(1700,77380144857966262831538351),(1701,1044962122512498852),(1702,436900847076040773),(1703,131406002446470),(1704,70126220951341722831732870),(1705,5704802357),(1706,626473225859542464713911304240),(1707,828755250907349127),(1708,70126220951341720818466950),(1709,9408852908469007302810),(1710,1153061706366836926),(1711,62129789796369),(1712,122060489294039),(1713,63775231590436),(1714,508967238012370985),(1715,1062977070777794597),(1716,77380144848956864486310063),(1717,6509994032),(1718,128108541542441),(1719,12818587708),(1720,851277648030400656),(1721,633902378027517763353822347440),(1722,11946737727),(1723,14698610903),(1724,116561924366501),(1725,77380587593332632860598448),(1726,12349390995),(1727,7584096350),(1728,9445818456959444779153),(1729,4161183776),(1730,563013732344234037),(1731,17114218662),(1732,12818284592),(1733,97867675435056),(1734,9445818460806795092077),(1735,92919471177863),(1736,3837386693624247787561),(1737,32988906012692),(1738,4280099517803394138117),(1739,1148557009174143198),(1740,77380587593332631719485585),(1741,1126026365982359730),(1742,114905944997896),(1743,4353927054535982596183),(1744,4353927054535982620759),(1745,1148557008368713906),(1746,9445872508950931742893),(1747,1324083581899038729),(1748,138546921832500),(1749,1148546559786713257),(1750,1044936279962452103),(1751,116560313360519),(1752,311992929976338370547801489474),(1753,121502545084448),(1754,10773348927599706152964),(1755,972878686729797779),(1756,53332488618001),(1757,6510313489),(1758,8389402641),(1759,16107995241),(1760,131951059804241),(1761,1139534415213011140),(1762,20605326119329653072614739004164243522),(1763,563017031415988269),(1764,999917878961823879),(1765,999917878961578119),(1766,572022031244812375),(1767,1013431972284997774),(1768,2576128491667288936085707345477676),(1769,55530706485316),(1770,8634089656273022886021),(1771,140204712927454),(1772,1022438075987951764),(1773,53332622811168),(1774,160630559239959004033855856661615127732228),(1775,4353900032388126523399),(1776,1071984270166655142),(1777,130857387729065),(1778,1134986279256858705),(1779,5152328797761643523430703074508974),(1780,8892402627796626940069),(1781,1319590975911280644),(1782,19275834343267866352692088810019897350),(1783,32038674249289998237229062),(1784,508967238012510256),(1785,1008926177124515936),(1786,262470492037476332790507159556),(1787,468427693399597124),(1788,122060287959187),(1789,4280099517803394310164),(1790,1153060608667254963),(1791,17047535735),(1792,1482927),(1793,14161494171),(1794,8191327264454791561351),(1795,67103352950438942177542276),(1796,42373889021488964656768065940663582853),(1797,38387896309805347112812623),(1798,531476438915366991),(1799,69824827506767),(1800,103366241099940),(1801,8560329705974398263431),(1802,19275956114487443285642327775093358598),(1803,119687567288493311217205314),(1804,13503521126143398363185),(1805,8744770122914773704864),(1806,2150158272886700103058918511525892),(1807,302093037177397448732779798578),(1808,1556661),(1809,4686022498754864357455),(1810,12752068774),(1811,117661570228361),(1813,8892402627248280846502),(1814,3837377660034230853640),(1815,1071984270166999175),(1819,38387748713329811161399358),(1820,71939609680763667063554182),(1821,126457663250599),(1822,50583374045237),(1824,20771479616327491572077834781940203566),(1825,69826908110907),(1826,129207046414517),(1827,8707894634869595381927),(1828,14832099453),(1830,71335183677961894102401192),(1831,1058473471150293160),(1832,1058462464221552659),(1833,36876591452319023966339091),(1834,129204764188806),(1837,262471398990104467993576652804),(1838,1013428675763380360),(1839,8389115952),(1841,129199126601815),(1842,15772344437),(1843,15101255878),(1844,292180146433507679408117301252),(1848,999917878961963174),(1849,46733808017428),(1850,55531041890324),(1851,563013731874463829),(1852,9224444022773136212094),(1853,3837161484502867968005),(1855,6510051376),(1856,12349513894),(1857,4280113054993776877613),(1859,17114144934),(1860,2150190453584401461496005454520324),(1861,15101255893),(1863,17181794430),(1864,1643872141999194156),(1865,25692108875732025667010564),(1868,1315888263718934519309604655732203339942871044),(1869,262463237744567271133242507268),(1870,468429889603969032),(1871,572024230804856911),(1872,463926292795170823),(1873,35062686146509022597586976),(1874,62128917225504),(1875,62126568210473),(1876,563013732344258651),(1877,563013732343963701),(1880,9335178530961012277296),(1882,2150158270771006118243477641109550),(1884,62126568210477),(1885,508967238012370989),(1886,2150158271677774283444292021501996),(1887,436895898468458528),(1888,2292174755704676234238832587186220),(1890,53331683287072),(1891,12818284576),(1892,37783433390990833404936269),(1893,57180980633668),(1894,108308875436111),(1895,1819524075560099884),(1897,8191336255711127683214)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22fc55581811d0d 0x2334673873d1666 0x3a3c73186b90bca 0x79429284290e12) (w 0x179609985328853 0x792466c3f9095e 0xc0c40a4ce799ba 0x8741108582902b)) (q (w 0x236c1818ce69c53 0x125c1cb4e318572 0x1c341dc87a30d22 0x14b432e861d0c46) (w 0xa2c0ac840b1be2 0x1ad40f2886f0bae 0x55c0328740892f 0xad44728181035a))) (q (q (w 0x1dec24b826f04e6 0x399443785d707c6 0x93c18184291136 0xc1c7188851176e) (w 0x1c361378bea892f 0x39e2472c28b035a 0x93c4728153092e 0x226c73285e30bce)) (q (w 0x38c442883030852 0x3bc0968c68892f 0xa343c780bd00e6 0xacc137827f0322) (w 0x125c41c82bb055e 0x10a444d8e6503ca 0x23241818e3110a2 0x222c2438c5e892f)))) (q (q (q (w 0x265415a80c30d3a 0x21bc2eb83a50302 0x39421d2c0bd117e 0x1940788741090e) (w 0x232605e886f00c6 0x376c1fd84b5072d 0x6c418e852f0a62 0x226c43783a51192)) (q (w 0xf8c51083030852 0x21440f28bb70ef6 0xe962eb83071c62 0x1a34464c1851bbd) (w 0x22fc1d2828d10ce 0x54c45a8e4f0b8e 0x21bc2eb815702b2 0x125c214889b1cca))) (q (q (w 0x1ad441c8e3110a2 0xe5a1d2c8d1060e 0x376c1f189db0926 0x1a3418e82451786) (w 0xe9414588e50d12 0x234435a8bb7060e 0x226c732886f0bae 0x125c32583030852)) (q (w 0x20e4718885103ca 0x226c2f185e716c2 0x15921d2c3030852 0x12fc25885571712) (w 0x222c45a83fb068a 0x1734195852f0a62 0x3d40e7812d090e 0x2f40a8807301de))))) (q (q (q (q (w 0xa34145878f117e 0x9bc13f81910326 0xe9415d82af0566 0x39940f2809110de) (w 0x38c442884291136 0xe9667384970606 0x282a249c1a30515 0x794722888b0bc2)) (q (w 0x125e214889b10a2 0xe9624b82e90749 0x2bd224bc4c10a59 0x395403e8dc901c2) (w 0x2441cf81df01a6 0xe9427584291136 0x1fc414f82b904ee 0xc9419482d9049a))) (q (q (w 0x236c15883030bc2 0x24641c82770572 0x33720efc3451239 0x244428439f85b2) (w 0x178609a8d1c8123 0x178e67a868f1381 0x28c2048c1e50122 0x10a444d848709d6)) (q (w 0x246048888b074a 0x395422680471c29 0x1a9443785d7017a 0x35043f845d783ca) (w 0x24429985d7081a 0x2460f284c10266 0x79404885e310a1 0x7962438a308123)))) (q (q (q (w 0x10a444d80911116 0x1d02048c3a509d6 0x171404843a58196 0x16742d688bf1152) (w 0x5543bf40918122 0x43c19141558f3a 0xf5c32d44298652 0xbb476745d787c2)) (q (w 0x17bc6e845e78656 0x1c3c32d8659173a 0x1e3e5a68305060e 0xc8a3f8c5131bad) (w 0x2d0a41cc3290216 0x2ee422348518e62 0xf74490486f8696 0x112a445c4f908da))) (q (q (w 0x1a94216889b868a 0x22d63528a2c9153 0x1f6a45fc513199d 0x12dc5f848d1862a) (w 0x2e7429948e58d4a 0x28862fc86e8923b 0x226a516c34b088d 0x85c0c44a318d4a)) (q (w 0x232a5b0c1af0366 0x14c0d74b89955a 0x2fae35c8dcc9773 0x317e0b381d304e9) (w 0x339e38286c10e21 0x235c6e4c2771b0d 0x375e36386e89b9b 0x59c0d881d10311)))))) (q (q (q (q (q (w 0x231a6efcb611b6a 0xebc2994e158cae 0x1b3636686909c63 0x1d1c3b687691bbd) (w 0xd041cb4e338e7e 0x6bc6da81b09c6b 0x179e2f383289b6b 0x1fc442b4e3f97ea)) (q (w 0x392e42a8e459092 0x564727c2e90511 0x9d63a382749ca3 0xa22504c6a51411) (w 0x9a272ac2e702be 0x3b3c3ad8717092a 0xbbc51042698e8e 0x190418b8a12892b))) (q (q (w 0x395e39a88d49443 0xe5c3b587751bbd 0xd7c1c083650972 0x237c0028051076a) (w 0xd1c21686b908da 0x214c39889089cb3 0x398642a88571096 0x398e3d0894b01b9)) (q (w 0x372730ce611091 0xb7c6eb467b8cf6 0xd1c1af8df49ccb 0x112472c844a9cd7) (w 0x3966454842d0d4a 0x2e22736c24f1699 0x39b446387331212 0x11242578bb5119e)))) (q (q (q (w 0x22cc21686b90d4a 0x22a64548e59114e 0x1a42134c74b04d1 0x130445442c5858a) (w 0x22a621686a50892 0x165a56ec09115b9 0x2f641574b89833a 0x31c72d4bd98d82)) (q (w 0x2f360128bcc9cb3 0x2ac00280c71261 0x10b435c846d00a2 0xb40d94e5b91be) (w 0x19ec5fa4e6f804a 0x24c402880ab1cde 0x1fc03680608cf7 0x22fe09c88be9cf3))) (q (q (w 0x39f62ef85dd0d21 0x2d82742ce5b1151 0xa0c7424e878eda 0x54c17382889d0b) (w 0x6cc18c86829d1b 0xa4018828f0512 0x9a41398cf49d1f 0x112c1da8e8d1d1e)) (q (w 0x32c74942698d4a 0x1433d4e8f800a 0x213c5db80ab00a2 0x1ae42368e851152) (w 0x6ca33dc8df085a 0x144984e8583ea 0x9a274ac0511d27 0x237c2368051000a))))) (q (q (q (q (w 0x1a9422486b9176a 0x32433d4269885a 0x38ca134c67b04d2 0x1c5a33dc02f068a) (w 0x1fc0304e338c4a 0x1b2c16087149d2f 0x171c3198afe8d97 0x228c3f888ba9d5b)) (q (w 0x140ab89309d5f 0x1425c8e6a9d67 0x1a94224844b076a 0x10b435c846d00a2) (w 0x1e742ac4eb791be 0x3b461af83651d87 0xd7c768879d0d99 0x3b562ac86908d9b))) (q (q (w 0x296425c82e10d99 0x9cc147828d02b2 0x112c1da80051d6e 0x1ae423686a50892) (w 0xbac46542e1885a 0x231c399890916ea 0x233c42188b31cda 0x12bc17085d9114e)) (q (w 0x10b435288a90892 0xee4300426984d2 0x22a61718d2885c3 0x19ee1b283810cf5) (w 0x3a4a484c24516d1 0x11b40288b698156 0x9a672d82689a53 0xd941cb87750311)))) (q (q (q (w 0x1bf42bc4eb786be 0x38d671a84469daf 0x9cc36682c50519 0xb162168ed11cd6) (w 0x212c42a8ce310a5 0x130413446cd90ae 0x111c6a6846c9db3 0x9a421686b90d4a)) (q (w 0x184460342699db2 0x1b3c62d86ff1042 0x1cbc4554c078122 0x3abc6038d4d8e62) (w 0x3b6e25784eb1db3 0x153c3fa83f918c1 0x234c09c8733199e 0x13ac2358edb115a))) (q (q (w 0x9c45fa4c61895e 0x3b662578ed8999f 0x232c162c3670589 0x1ae463084731db2) (w 0xed465284eb000a 0x1a94216844b0892 0x3b663978b9298c3 0x318621689c118c1)) (q (w 0x6ee16c81bb1609 0x3b6e3018cfd0e6a 0x6ee30181bb0521 0x1c14147869314c5) (w 0x139406e82d904e6 0x298e19f84af000a 0x298c76ec0490715 0xb14239446b88d6))))))) (q (q (q (q (q (q (w 0x149c70b894b08d6 0x23543018edb115e 0x318446788d71176 0x329425783b5067e) (w 0x1ae435284490896 0x39aa162c005085a 0x2db2235c34106ce 0x324162494b8da2)) (q (w 0x1345dc42c584d2 0x13c02481ae94c7 0x3942531ca6308e6 0xc8a162c2c50192) (w 0x3b3c1748cf5199e 0x3b6c4654bb98f3a 0x2ee445388b3118e 0x3a34257833f076a))) (q (q (w 0x1a9406484490896 0x13dc2798005085a 0x3186162826909f2 0x1d2c1cb8bb11459) (w 0x2e5453180cb0186 0x13e463081591ca2 0x1ae435282c509ee 0xb161348005085a)) (q (w 0x234c45b8c0711a9 0x149c5dc84fe945b 0x2d543be865d0f62 0x112c6528e8d076a) (w 0x175c73686a50892 0xb646c44bb1849e 0x31865c988ae9773 0xc8a005c03d0015)))) (q (q (q (w 0x3245d84edb85ce 0xb141348005085a 0x2ec6032838a858b 0x25c476fc2730e95) (w 0x112c421828f069a 0x39a2421c1590892 0x210c1a6827307b6 0x14216844b051e)) (q (w 0x56453180c902b2 0x10b435c86a5058a 0x18cc71542c584d2 0x374239434d8ab6) (w 0x341cb875907b6 0x32c002842d027e 0x1941c4400d8186 0x1e7c3e0484386ce))) (q (q (w 0xb123cfc6910bfa 0x377a162c42d14b2 0xe062398a5d0702 0x1dcc1a3874b0166) (w 0x1ae43ce83970ed2 0x112c1da8ca5000a 0x1f0621686a50892 0xc4014877116c1)) (q (w 0x2cc06e89310eb2 0xf6c1f084730b02 0x1a3400286b90f82 0x1d66352842d0896) (w 0x2ec23b8c76918bd 0x1dc43ce83db07ae 0x1d64003800114c6 0x11242258ca5076a))))) (q (q (q (q (w 0x1421686b90d4a 0x1bfa3acc2c504d2 0x180c39a82fd15ba 0x1dc615c881b19fa) (w 0x229c3b88e6d118d 0x1a9422484af0982 0x213c45988cb085a 0x36c23acc759058a)) (q (w 0xae456e47c1876a 0x28b46d28c5b104a 0x395c4574a2d980e 0x3594516ca2d1a9a) (w 0xf847258da91d5e 0x13ac00287c107ae 0x5244d747c1895e 0x1bfc58281e30da6))) (q (q (w 0x24442588ff0e0e 0x29661268d46935f 0x2d1466882d90fda 0x22dc45182b90272) (w 0x2c140a48adc968b 0xcfc3018da518b6 0x4a43688c289763 0x107403f84171846)) (q (w 0xcaa603c0911042 0x4bc03480970226 0xfe46038ae70fe6 0x2b5409c87d30a9e) (w 0x12bc13b82b91762 0x22ac15c8bb0812f 0x12bc4d78b45012e 0x1cd44294097867e)))) (q (q (q (w 0x349c61441139092 0x24403f81291b9e 0x179e09785e6935f 0x1f4c4d78ae70fe6) (w 0x22dc13b813915aa 0x179a4d7c7351042 0x2a404b45e7849a 0x141da83970e96)) (q (w 0x15fc7678be0812f 0x6bc239824517ea 0xa406e8b610366 0x15fe3b980030062) (w 0x4dc07c8c730fb1 0x26bc24687eb0572 0x119c22180970226 0x179c25782c509d6))) (q (q (w 0x1d542bf874b0152 0x1ae4216879d0efa 0x1413484f9072e 0x187476a4097876a) (w 0x7ec0d949af8e16 0x359432c838516aa 0x39f43ce824f135e 0xc2c1888a36870b)) (q (w 0x1fc04f8129014a 0x2b543e5801900da 0x234c09c82770842 0x215445c88ad0fea) (w 0x1d2c0548385012e 0xe5c3aa85e70afe 0x1f0427c879d0efa 0x39f416284eb000a)))))) (q (q (q (q (q (w 0x9a465286b90eb2 0x1a94224844b076a 0x11ca04bc091085a 0xe161ed83d71dba) (w 0x1946da804f08e5 0xe143ce876906ce 0xed404b857f8002 0x39f4224844b194a)) (q (w 0x1421686b90d4a 0x25e3ac82c504d2 0x25a3acc24f0ff1 0xc0c41c4097916a) (w 0x3984398824f1686 0x12bc27588571092 0x229c3b888c68f83 0x1fe65168eae8ee3))) (q (q (w 0x22d6088810d0655 0x13ac3e087f9049e 0x52457747c1895e 0xae413b8a3d13fe) (w 0x1fe6048885511ae 0x2ac3b487730701 0x24c433d84728703 0x19ee0178005085a)) (q (w 0xae451e815114c6 0x392c06080bd085a 0x1ae435287c1088e 0x1f0605e87f9085a) (w 0x15fc3ce83810cf5 0x14216802f0682 0xfe456687e08703 0x111c257854f19a2)))) (q (q (q (w 0x10b442981130702 0x212409c884f09d6 0xe0445a8446945b 0x213c51688b5849e) (w 0x13dc21686b90d4a 0x298a516c7c109f2 0x2bc13a8a3d02a2 0x140ea8e7d0572)) (q (w 0x1a4c2b940af817a 0x9d6057838083ab 0x13e4352842d005e 0x396251bc6b909ee) (w 0x5445318b458182 0x210c5a24b618542 0x1dc44594bb1800a 0x28dc22384af1762))) (q (q (w 0x1f0427c842d0d4a 0x39b445a4771945a 0x10b435c86a50ee2 0x1dc63e084f909ee) (w 0xae451e81491361 0x24405e877110aa 0x1dc604b82c504d2 0x35942938381088d)) (q (w 0x1cb4397861b10a6 0x213c36783151726 0x13c4275842d10ae 0x9d21c0c4ed09e6) (w 0xbc27684f1085a 0x1f06260844684eb 0x1ae41c0842d04ea 0x1dc42798da90d4a))))) (q (q (q (q (w 0x25e1628269012e 0x15ca13ac34d118d 0x156c30183818b8e 0x233c13a88bc8ee3) (w 0x18440bd42759166 0x28b6127865c916b 0xe020f4c11103d1 0x23fc42983818ab6)) (q (w 0x7aa51bc84b109a 0x2444b741eb8122 0x268604889a092df 0x279a3eec0910fb9) (w 0x2444d849e78122 0x265e04889969363 0xc323d9c0910f65 0x2444cc430d8122))) (q (q (w 0x2c1e0488b069333 0x2bba579c09115e5 0x2445444aef8122 0x5604880149513) (w 0x7a00dc0910035 0x244477401f8122 0x2ec60488be691df 0x2b5a5f0c0911811)) (q (w 0x2446144ad78122 0x301e0488c7497cf 0x3752604c09118d9 0x2446d54c298122) (w 0x302e0488c0a98bf 0x26ea0c7c091031d 0x24470449bb8122 0x4cc71883968123)))) (q (q (q (w 0x31b601780050e96 0x213a63acb7b1195 0xd3440b40af815e 0x52c40988251042) (w 0x18c411e865c9a4f 0x1d2c71a4dab8cae 0x313c0d74db59cb2 0x212458688ae9bab)) (q (w 0x382600a87e49bbf 0xb946e3881d1275 0x15fc33d4e2b8d4a 0x111c47286f1076e) (w 0x31c26682f1015e 0x1ae4352842d0182 0x2be00282c504d2 0x15fe13b82b9053d))) (q (q (w 0x19ee23983db1b61 0x68404b80af1559 0x2be3198592812f 0x38c621689d1012d) (w 0x13343784e35899a 0x10b44e84e578d4a 0x39862608e309cb3 0xe1a734cb450895)) (q (w 0x36c41ed83d7068a 0x3abe24884cb000a 0x245456b814b13bd 0x245615c82770e62) (w 0x1ae421680bd16c1 0x3abc04b4ad7800a 0x2d861348e611c62 0x10b458488431cd1)))))))) (q (q (q (q (q (q (q (w 0x25c2af80050d4a 0x9a427c8e311c6a 0x1e3c2144e3596c2 0x25c0028269049e) (w 0xae413b886a8853 0xae456b889a8f1f 0x25c352842d04ee 0x2d8413484f91c62)) (q (w 0x179c66887e090d7 0x132c214879d10a6 0x38d443588490272 0x12bc2488b6109f2) (w 0x13ac00282c51c62 0x1f2a134ce6104d2 0x6c3eb42c5803e 0x2f7a214c015003e))) (q (q (w 0x1a9404b8269068a 0x3041b68740812f 0x11243d08473018e 0x1ae4352842d12e6) (w 0x5c42e68c7884d3 0x7c00d8e0886db 0x5b430385748bcf 0xa8244dc5cd10d7)) (q (w 0x15ea56bc14d0292 0x2d862e6816d0c0e 0x26ea63cc0c910ad 0x1a5c39449bb862a) (w 0x73a718c315123e 0x4a271ac35700e6 0xc5448f8d1911ce 0xe4427f48e79b1e)))) (q (q (q (w 0x7c3dc4e61871e 0xc5c65b4eaf802a 0xd6a76ac999196f 0x344c5834ee195e6) (w 0x1c0c0b483cb0c2e 0x1b3c66b82a51252 0x22463f81289a27 0xb945cd877e8113)) (q (w 0x3b965d089c49dc7 0x33543b3856302c9 0xedc3448e170516 0x209c17586f10dd6) (w 0x8641924767907a 0x3b8e1758ee30656 0x6040c98c491099 0x215418a891905e2))) (q (q (w 0x1d9c27585e31893 0x111c5c088f9005e 0x3b9e3528097085a 0xa2a774c04d08e5) (w 0x2c347734eeb8d12 0x9a45de8c6c9dcf 0x22ec4b188c50182 0x36a4773883f06e6)) (q (w 0x25c14182770572 0x10b422388f9017a 0x13c427686a51702 0x346409a87f684d3) (w 0x3b9c46b88571dc6 0xbc1348767017a 0x10b42238b8111f2 0x36125dec6a5012e))))) (q (q (q (q (w 0x235c42b879d076e 0x1d9c15d8ee7177a 0x111c5c0802f04d2 0x10b427884ed11f2) (w 0x352a134c0970d4a 0x6c16247678b92 0xb9c3bf42c5802a 0x2c3441f4bbd85b6)) (q (w 0x22ea6a5c09718db 0x352c1b98e59161a 0x39826a5c8f9017a 0x3bac3754da98f6e) (w 0x341c28db09cb3 0x361417583b711ca 0x352c5c08827001b 0x1ae4352842d088e))) (q (q (w 0xe1604b826911f2 0x352c2758c4910ad 0x2e0400683850576 0x1a9421688f9088e) (w 0x2152006c2690d72 0x10b40068d4b137e 0x4cc4e3400d8d4a 0x1734301857a84d3)) (q (w 0x2e0618b8cb8870b 0x266458386110e01 0x1cc436781391702 0x62c1888e249893) (w 0xa7c56b899918da 0x9dc04b88f9017a 0x212265cc00d0572 0x17342b94d4b8272)))) (q (q (q (w 0x3b9e5c08b069dc7 0x2534429872f1c61 0x3bb627580971c7a 0x4dc0968c6f0fc1) (w 0x324413894d11ce 0x25c47c80bd1dda 0x275c2234c6f89d6 0x32e46378e449ddb)) (q (w 0x3647c80c9001a 0x32e400689bf10ad 0x2442006c6a5085a 0x324dfc72f1daa) (w 0xb7c1924c6f8982 0x1d9e0b887669973 0x6040c98b111149 0xc541ed83e1055a))) (q (q (w 0x124426588611b62 0x20c415c8277001a 0x2bba588cc6f012e 0x32722c81102d2) (w 0x6444ef4ed5899a 0x25c48a883c93bf 0x34c4ef87ca9ddf 0x3bbc13b87f9019a)) (q (w 0x12bc5888ed5122a 0x36c248ac4eb001a 0x299c1c649df8922 0xd744f18b1494cf) (w 0x31bc76a8e4a9623 0x97c0f54915922a 0xe8c0954eef84b2 0x9fc778cce90c8a)))))) (q (q (q (q (q (w 0x1cb40ec81dd0326 0x26ec3978919123e 0x1b3c4088c61062a 0x25c41884eb0576) (w 0x318676a8c6f115a 0x239c48f80bd0f49 0x239e09c8c608f4b 0x3bce04b87f11079)) (q (w 0xba477982bb0f49 0x13ac35284cd11ce 0x1e966308915001a 0x7aa473c1711c21) (w 0x271248ac3110616 0x278c46249c58aae 0x31bc43e89de98c3 0x132e3d2800d0996))) (q (q (w 0x239c71283111331 0x24142c388bb0302 0x1ae41ed83e1104a 0x9dc15d8963118a) (w 0x235c2658097107e 0x23124efc7a51daa 0x9bc3468ba112c6 0xba45498cf509ca)) (q (w 0x215c26583db08e6 0x1a9421682bb13be 0x25c41f800d0d72 0x32ea006c7a510fa) (w 0x148462944cb825a 0x38c434b81930f4b 0x277e18a891f1232 0x2a4e23680511d1d)))) (q (q (q (w 0x228a629c00d09d1 0x39aa637c84906e6 0x1bc437583b70d8a 0x112422380ab05e2) (w 0x1a942368051000a 0x133446f842d0d72 0x391417e829c9977 0xaf4408827715de)) (q (w 0x39162908df295df 0x2bbc4564e6b8a32 0x15da577c0971062 0x31244194e8f8b92) (w 0x1fec41e851313a2 0x2b0474788c29893 0xcfc584817106ca 0x344c17e8ee69d1f))) (q (q (w 0x2b5c39885130272 0x312415e8e8f057a 0x1124223846d017a 0x1ae4352842d15de) (w 0x346298cbb012e 0x156c58a846c9893 0x275c0b686110af2 0x1a942168447067e)) (q (w 0x215404b88270d72 0x144c09c8b81160e 0x1ffc42488550e62 0x346298cbb1892) (w 0x2b6c60388da9703 0x20f4624c6cf0e62 0x1f2a747c0970ff6 0x3b847474ed58322))))) (q (q (q (q (w 0x25d425787f90e62 0x314c65d8b8115de 0x1fe604b894d001a 0x34c6248ed51b99) (w 0x3a3c4ba87f9019a 0x2bbc2578097129a 0x346298cbb1702 0xd7c2358e688ff3)) (q (w 0x2bbe25c86a5085a 0x314c65d87f91c95 0x353462d47f9801a 0x258a5c0c6cf1156) (w 0x3243fc4c4984fe 0x18cc12f866c98a7 0x10741624cbb8b96 0xba42724dcd882e))) (q (q (w 0x1124028800509cb 0x392e352842d0896 0x11b2734c01b1d5d 0x3446f86b91c96) (w 0x1fe63fc842d18a6 0xd741b28c611635 0x392e13b896298a7 0x111c19f87671635)) (q (w 0x20fc1b288c50d4a 0x10b435c846d012e 0x15a2747c7f9001a 0x23142ab8e8f088a) (w 0xa8445d81511c96 0x1a9405e827706e6 0x25c3fc883f057a 0x2c6c3b388c49d1f)))) (q (q (q (w 0x112c236833f06ca 0x3435c86a5085a 0x3a3c04b87f9107e 0x21ea63cc7f918f2) (w 0x112a747c9630d36 0x20fc2368c7918a6 0x1a94216800d0ff2 0x4a2006c0970d72)) (q (w 0x3046da47f98606 0x1bc0e240c1818e 0x1fec4d840c7831a 0x245446d418d812e) (w 0x1fec1a2883302ea 0x314c4cc89e498a7 0x4e427587fb15da 0x133441e84f31062))) (q (q (w 0x63405e88f90896 0x25c00686a5085a 0x314e1a38e1c831b 0x63604b894d0319) (w 0x31e63fd894d1361 0xd144198be711b5 0x12bc266883d0ff6 0x2f45ec88f90896)) (q (w 0x6344a68c7904ee 0x1a940068097085a 0x7bc195418d8d72 0x2f9e1978c5297b3) (w 0x17f463cc6250e25 0x38ac4de83451d9e 0x1f0c35c84451b8e 0x1b0c352881d0f3a))))))) (q (q (q (q (q (q (w 0x13dc2168ca7103b 0x1a94006800509f2 0x1241c44ca7955a 0x2d146dac36708e6) (w 0x13e435c842d088a 0xd6a5a2c005001a 0x2c2409c8aed1332 0xaf456b837318de)) (q (w 0x13cc2758b09868a 0x2d142238ca7031a 0x2d16352842d001a 0x112a70ec9151c49) (w 0x10b46538b451612 0x3427984eb0d4a 0x26644734b09831a 0x2d1645888171186))) (q (q (w 0x714653c2031229 0x239c03789410322 0x208c45c87cb02e2 0x5a448a4e2b857a) (w 0x26644a08e119c22 0x33415e88130f76 0x1a144754eaf81a6 0x18741818a8a9dab)) (q (w 0x26640a588211c4a 0x3abc0b888e7070a 0x38ac15e8e4b168a 0xaf468180cd01a6) (w 0x2f4225833f068a 0x2a2e35286b9085a 0x2a2a5a2c9991c21 0x2c24545c0bd155a)))) (q (q (q (w 0x396c584c18d001a 0x1cc1b987ba9c23 0x4e415e80ef1aae 0xcc463789310152) (w 0x132c298493180a2 0xd141bf89310a4a 0x110c708844b068e 0x1a94216846d08ce)) (q (w 0xaf458488df0d72 0x2a2c00644cb831a 0x3020c6c18d0996 0x13e427b88411b6a) (w 0x1ae4006844b031a 0x3b8a060c6a5085a 0x2e8442988ff0aaa 0x11cc1c5884d081e))) (q (q (w 0x9fc629846b12c6 0x18c03987e50152 0x34640778d8f0fc2 0x1ae421680bd103a) (w 0xcfc27c84f71082 0x212409c834513ae 0x209c006894d09e6 0x132e060818d012e)) (q (w 0xfe420781130a9d 0x1f94054846b0716 0x363c3f0806300e6 0x4e44208d1901de) (w 0x29cc6f1481d9092 0x2e8442688ff93c6 0x153c08987350cfe 0x314c024838b07f2))))) (q (q (q (q (w 0x25c41388410e12 0xd041a3818d1092 0x1ae40068473068a 0x17a4723467f885a) (w 0x8e412e86591c3a 0x357c1fc87e1014e 0xe1442989af1b8a 0x1f94039803b0082)) (q (w 0x11cc33f80a90166 0x215440e8daf1622 0x132c47c84af099a 0x275c1a083450f3a) (w 0x110c4a6813915da 0x210435c86a5085a 0x13ac3ff8097104e 0x13cc42484f909ee))) (q (q (w 0x30419f818d001a 0x6344208aee8077 0x2ac223846d00a2 0x1a9435c842d0896) (w 0x275a060c03b11be 0x1ae4216846d1622 0x3040c68097104e 0x30665f803b8076)) (q (w 0xc8a0c6c1fb0515 0x153a265c7131c32 0x104a33fc735082a 0x4bc387838b0cb2) (w 0x11cc08a83230092 0x3f40fd81ef03f2 0x9c40b28c5308d6 0xba467a828904e6)))) (q (q (q (w 0xec04b86b9085a 0x1df43d5844509e6 0xe5c3b587870ebe 0x3427c84f7076a) (w 0x3041a28347065e 0x45618183a8801b 0xea0fccb7f0645 0x1962006c00d1c7a)) (q (w 0x258c40b43478c4a 0x172c747446b829a 0xcbc35284e4903b 0x173430181d489cb) (w 0x14427248f998b6 0x237c21686b908da 0x146060803b001a 0x237a060c20d03d5))) (q (q (w 0x112435c800d1526 0xec028842d0d4a 0xee1d88386801b 0x6040c985831179) (w 0x22ca028c5dd0bb6 0xec60a88171172a 0x1a44028826f0561 0x1a942ee842d0bbe)) (q (w 0x1ae40068097106e 0x360068097129e 0x165a028c13901e5 0x29cc2ca40979aa2) (w 0x237e71381cc89cb 0x1652498c16d1401 0x144433f49af8c6e 0x96431e86708cff)))))) (q (q (q (q (q (w 0x316a545c9990dfa 0x18745414a938e6a 0x180c2e685749507 0x2bbe30881ea95db) (w 0x284a500ca0103d5 0x2afc5004b098e62 0x73c11189990fc6 0x1bc3e647e38396)) (q (w 0x15dc49285749403 0x2c4626089d0957f 0x1652629c12f0fd5 0x1f8a65fc7130c36) (w 0xd5a3f1c17112ae 0x10c49249579352 0x7aa492c5770aea 0xa7c152827902d2))) (q (q (w 0x35462f88e409353 0x2a2a580cb01160d 0x1bc19e4a8b882a 0x17343f18aed00e6) (w 0x1caa583c1710726 0x3bbc31d81cd0456 0xaf468982fb1332 0xf2c24e84e28457)) (q (w 0x135426e85e69a27 0xfc477788de9aaf 0x258c40e827d11d2 0xc1c0fc481d8326) (w 0x237e30d859883f3 0x1eea6dac365084d 0xcfc6314e1180de 0x389e31f837a98c7)))) (q (q (q (w 0x38ae0948ce90e59 0xce271ec0311681 0x12dc49d4e4194e2 0x3a442fe4e478992) (w 0x3a3e2898e309cb7 0xaec4dd81d913bd 0x3a4618882b493bf 0x385a757c41b0aa5)) (q (w 0xd7446f4ee18ede 0x5b412e81c491bf 0x2bb2771c0751c3a 0xad2773ca930d26) (w 0x26bc0f54ef3946a 0x245415a869b04fa 0x236635e88d89deb 0x3bde0a48aed1041))) (q (q (w 0x2b3277cc4bd0891 0xfd45a14efb881a 0xa2277ec6cf0e4e 0x1afc6cf4eff85b2) (w 0x3c0610580a29b3f 0x15da781c20902f5 0x228a45ac573116a 0x204a782c8310b76)) (q (w 0x53c3fd85bb1a42 0x319a690c59d0292 0x19042ca4acf959e 0x212c2dd882698cf) (w 0x214c2e088269e0f 0x344e68989289e13 0x26d2501c0bd1405 0xa4455884af0d26))))) (q (q (q (q (w 0x13942cb49b58c06 0x48c28388fc89cb 0x34844104f0b8252 0x6ea690c5c10342) (w 0x144467d4f0d895e 0x32ee3058cba99f7 0x63e0f5818f18cd 0x32633c5b90019)) (q (w 0x18d45b64f0f8b8a 0xc3c0f54f118c66 0x295612d8a549e27 0x2e9278ac2230cd9) (w 0x8bc78a45a58b4a 0x313e48a8c4e974b 0x3c5672682090ae9 0x3c5e72682010ae9))) (q (q (w 0x1a3413982711d31 0x322e2e38c8a9d33 0x1f7278cc6451425 0x1d1c5de4f1b922a) (w 0x3c7e2758b929e3b 0x2e4c28c85211845 0x3c8e3ce8ece9e43 0x3c9637f86931c99)) (q (w 0xa2a793c30710cd 0x1a245e14f299056 0x3cae1d98b549787 0x24ea796c5190851) (w 0xf044f04f2f84e2 0x3c6677e8f189e63 0x1bfa799c2cb05fd 0x17a45164f319e62)))) (q (q (q (w 0x3cde7958d649e6b 0x22d279cc1991d21 0x255e009814912ae 0x2ef279dc70f0cb5) (w 0x190453c4f3d8482 0x99630f82649e7f 0xa2a7a0c3151c55 0xc6c2974f4382a6)) (q (w 0x2e425484409e8b 0x2e613e89b305ae 0x38e2254c0650361 0x21e0468087046a) (w 0x2c7211ac03f16cd 0x9dc56a4b1d84ee 0x2d9e15d894095ab 0x36b2725c2b71c95))) (q (q (w 0x1cc40044dad8576 0x35ee39a8d7a8013 0x26f27a3c6b51241 0x170473649bd8d42) (w 0x3bde0a78ef69cdb 0x2ec24c9c3331325 0x7d45c74f498a3e 0x36563588d94971f)) (q (w 0x36426d0c6bf1b41 0x1b7451b4d918b7a 0xb5635682d4946f 0x39da711c6bb1c45) (w 0xaec4dd4e778d5e 0x312e3568c4a9e97 0x2c1a6c2c6ad1b09 0x30744d44b07857a))))))))) (q (q (q (q (q (q (q (q (w 0x3d3656b89b09353 0x33525edc6ab17b5 0x1aac4ee4cd58d5a 0x275635989d493bb) (w 0xc9a555c6bf1555 0xcd476843278a1a 0x22600b8088866b 0x3542768c2bb1dc5)) (q (w 0x17640df4d518bb2 0x305e35d8c16837f 0x21a132c5db04c9 0x1a843754087845a) (w 0x3d3e35785689dc7 0x2072437c6af10dd 0x1cd4545481d8b96 0x3ade1b38eb69517))) (q (q (w 0x2424edcbb513b5 0x168c6d040918026 0xc9e24483269b43 0x22219ac5dd0669) (w 0xcc475b40898746 0x3d461878be09d6f 0x164a57ec12d15f9 0x19c6fa4f5387ce)) (q (w 0x23027abc4051eab 0xad27acc5c30b62 0x7543824f5b8d2e 0x19620eac4af067e) (w 0x3d5c1c44f5d83fa 0x1f6a7abc5c3070e 0x1cbc3678a211ea2 0x2dae5b589289443)))) (q (q (q (w 0xa744948a6f0181 0x9dc15c8ad915e6 0x29be03880f08183 0x294c2c3804f1d25) (w 0x23bc00f8e0895b3 0x26a2477c50f0a0a 0x75422449a99332 0x342ce842d1286)) (q (w 0x16bc45241d58d4a 0x17044554e099062 0x16e44194f519062 0x3d860068f5f8b8a) (w 0x1fea7b1c5c51911 0xef41ab4d219a42 0x1354283854c9ecb 0x26645d289ae9ecf))) (q (q (w 0x2e96301855b136a 0x1f047b4c5c51061 0x10b42ad8573067e 0x180c006859d0d4a) (w 0x1f060068c771ec2 0x39327b5c69b055d 0x3db62ad8c8b0412 0x3dbe301859d18ee)) (q (w 0x26d47b78ba518ed 0x10b47b087c10e6a 0x34690859d0d4a 0x29e411987dc8f83) (w 0x3d8a4dac00d0b3a 0xc323e0c00d0f82 0x2e9639787db1976 0x1836777860d031d))))) (q (q (q (q (w 0x342ce81931de9 0x3d8658f800c9977 0x2cca081c1030959 0x2312599cba5029e) (w 0x21325d2c8bb0b42 0x22927b7c84b0b42 0x16b4458492d925a 0xad418187169ee3)) (q (w 0x165c2cc869b0c36 0x166627989a506ba 0x119c7b9c2bb1039 0x319c40987c11eeb) (w 0x3ddc6338f709eef 0x3bdc65d4f77801a 0x1f042ad89310c96 0x32ee006859d1eee))) (q (q (w 0x19d27bcc2bb1ed5 0x3dee195823913a6 0xcfc14481510709 0x10b40ea844b05b2) (w 0x32430187c10d4a 0x16b442641d59eee 0x3465d81d5070b 0x52c0a7859483ab)) (q (w 0x32ec51081d49977 0x342ce8f610c66 0x2f7403a822a9977 0x14cc296813509d6) (w 0x96431d867307f2 0x2f415e8ad71352 0x1cbc49684c10892 0x1a942168cbb174a)))) (q (q (q (w 0x7543e0800d0b3a 0x32d42dc88a28457 0x1f04583822b001a 0x2d8c0f5422b83aa) (w 0x16e47b846739332 0x53c5f9882496c7 0x16e44094bdd8296 0x7c00a833c9977)) (q (w 0x1a4c5588a8b0036 0x3b9c57684d509ba 0x1cd47bb81711dee 0x1f0432581d50456) (w 0x1a6c13e818e83ab 0x8ae0c9830d055a 0xab60ea8dbf0019 0x2132545c23311fd))) (q (q (w 0x8aa773c8530b4e 0x16744da88ff08d6 0x156c498857d001a 0xab40ea800d0b3a) (w 0x214a156c7c10576 0xab4635446b8b7e 0x218a0eac00d03aa 0x1ac472a828902c2)) (q (w 0x19e404c8c22855b 0x6223e0cf670aa6 0x8743bb876d0096 0x25ec19482db05ce) (w 0x3db467e4189849e 0x152a47fc5c70c06 0x137c734497b882e 0x10423249b589ae)))))) (q (q (q (q (q (w 0x39561aa8a170083 0x23da78fcf1f11a9 0x215a49bc6cf126e 0x3d8618183151b06) (w 0xc9414683031445 0x3d9e634883a9447 0xc342758c19126d 0x3dc636787db19b2)) (q (w 0x22ba5fbc23b17ed 0xca27bbc7350e5e 0x3cf676783251e7a 0x4a27bec30718f1) (w 0x3e062888f7f810a 0x3e0e26a84dd0ded 0x3e1630783510af1 0x179a6acc1931ab1))) (q (q (w 0x9247674f878a32 0x3e2e5c785669f13 0x1b047ad8be90b29 0x3bd430587050d26) (w 0x156c0b98a1697d3 0x186c47482b482e7 0x1a1c47187110606 0x21ea2ccc4f30b32)) (q (w 0x378a43dc33d0672 0x191c71c48e99516 0xb74176877e9517 0xc947c4832a9deb) (w 0x36541a489469f13 0x31e478e416182c2 0xa3c18d868904e6 0x7445de431b8512)))) (q (q (q (w 0xad24a3cf3d1f12 0x355263cc30d04fa 0xa3218fc2d9063e 0x172c4294d5584e2) (w 0xb9c5ec82889b2b 0x37ee3588dfa97b3 0x32fe34986c1197d 0x249a78ec5bf0cad)) (q (w 0x278c6f1835d0c36 0x4ec66849278d7a 0x3cf612681b299a3 0xeac00d801f066d) (w 0x16627c6c35506a2 0x172c2ccc6bd0326 0x2c5c1ee87c89f1f 0x1f2635e846f0286))) (q (q (w 0x3a1a7c8c355066d 0xebc1c44e878e7e 0x11c411088e29f27 0x50e35e87c90286) (w 0x29223e4c4391f19 0x137c2f34a498442 0x301c28c85211f2b 0x1cbc3ed8cd91862)) (q (w 0x3e52618c6cf0ffe 0xb3417f4f9589ae 0x10cc69481429f2f 0x50e35e800509ee) (w 0x376c2988b5b175d 0x34a6347828a975f 0x24ea6b5c24f1ad5 0xba46b74f99898a))))) (q (q (q (q (w 0x17a41fc8a2c9adf 0xc8a7cdc6ff0aa6 0x3c2a793ce8d1e4e 0x9bc4b14f9d80fe) (w 0x3e7e15d86a7051a 0x10e41c3833f1989 0x674030801b06ba 0x1b403f841d082e)) (q (w 0x35406787df0f72 0x1f327d0c3f90916 0x8843878af7008e 0x39b41278d650646) (w 0x13ac2a583f91f42 0x35406780bd000a 0x1a9c174848b09b6 0x3e86097812d0b7e))) (q (q (w 0x20dc41f8a3f0eed 0x3740ab815d0eaa 0x23cc23683671d26 0x1a3c34482891f42) (w 0x1a9c146827304e2 0x1ee23aac2e9017a 0xc94127830317ae 0xa34137875510e2)) (q (w 0x35406780bd0d4e 0xba47cf86b905d2 0x1a240fc4755817a 0x1a9c023828d15ee) (w 0x231c46a883b0fa6 0x141748f9f0eaa 0x35406780bd0d72 0x2bdc3448f7c8eab)))) (q (q (q (w 0x3e7c4188a3f851a 0x1f6435382e9008e 0x1445388af1156 0x33c06a87550d72) (w 0xaec0284755817a 0x3e341fa854a9f3f 0xe342ea859b07f2 0x3c40318ab700b2)) (q (w 0x122c232833f033a 0x93c0a58d8a9f43 0x1a743e987b90676 0x94c3ef4d8b85d2) (w 0x2b9c41d4fa3849e 0x4b409e88711f46 0x3e846728d8a9f4b 0x10e42328f631f4a))) (q (q (w 0x122c34c843b1f3e 0x339626d848b08be 0x34c2624c2bb1891 0x346471287eb0606) (w 0x1d1a698c1930576 0x6c4767815700ca 0x7ac0c081ed035a 0x2ec79c82b501fe)) (q (w 0xc0c054843b04fe 0x1fc2918e969b17 0x2852291c19d00da 0xad438186ff04fa) (w 0x2fc3a34a159eb6 0x1947678af71f3f 0xba40d681b102a6 0x2140914fa7860e))))))) (q (q (q (q (q (q (w 0x135c26f88fd1be6 0x3e9c0c082b5142a 0x362c29187d90046 0x4b409783030fd6) (w 0x20c412788710646 0x1a9c2df82e91a62 0x204445788ab0e76 0x142338ce5114e)) (q (w 0xfdc03040238eaa 0x17541ba8f8c8a47 0x1d563688cbf1672 0x1a7c382855b1875) (w 0x67415a83030eaa 0xdd4291859a8eab 0x33c06a87d88a47 0x1d545dc82b4942b))) (q (q (w 0x3e743f04755833a 0xcfc3aa8807054e 0x214c12784db198a 0x245430a8eb0854f) (w 0xad429185e70606 0x1a5434e86990872 0x38c06f824f054e 0x136c3ff894d0576)) (q (w 0x3543f2819d0916 0x299a06fc853019e 0xcfc481806300da 0x16fc06f8961198a) (w 0x1f940ce848b10a6 0x215c35c80cf01aa 0x1f9401c891281bf 0x122c62c8afb0876)))) (q (q (q (w 0xca40968fa081c7 0xaec18185c1049e 0x67463282b5129a 0x1a7434c843901c6) (w 0x136c42980df15f6 0x37e01188490916 0x152a071c07f013d 0xcdc66242a78272)) (q (w 0x5400f83ab0676 0x19e4401841b0036 0x1cd424584db0aa6 0x37c30ac1390a47) (w 0x200e5268b368eab 0x298c6fa491382b2 0xbc1a181431c1e 0x217c144868f04e6))) (q (q (w 0x17140028159166e 0x2f347cf8bf48287 0x229c5f48181035a 0x210c1388f6d1022) (w 0x54419f82890516 0x180c64585c70ae6 0xba40a188a30ab6 0x229c32580050afa)) (q (w 0x3dcc41885c50d4e 0x228a533c4671022 0x115c17481430ee2 0x229c325857d14ce) (w 0x119c4088f731062 0x217c52282888ee3 0x228c7828a4582b2 0x1a545bc4a679062))))) (q (q (q (q (w 0x3db40a887050512 0x299c30185c71916 0x50c4514a6785d2 0x19ba5dcc831114e) (w 0x180c2e38f171ea6 0xba431a8bb90ab6 0x299c26b84df1be6 0x15f42338f730ee2)) (q (w 0x38923b8c8110c96 0x1dc44574a678326 0x1dc606f86b90eaa 0x37c3b886151091) (w 0x1dc61ac8cc481bf 0x363c07780730f79 0x258c137828d017a 0x26e25dcc2bb1892))) (q (q (w 0x2bba386cb370e1a 0x9f47858705010e 0x21e2ad82b51eb6 0x2bbe0d681571f4d) (w 0x21c7ce81e31515 0x3e045778181056a 0x14233812f0fce 0x2114353880b1112)) (q (w 0x22342e08303049e 0x37c441855b1122 0x4bc3f3408783aa 0x3ba2545cf831f02) (w 0xad40c081b10092 0xa3457b826f0d1e 0x2214545808695df 0xc8c181870d0656)))) (q (q (q (w 0xba45dc882d049e 0x21143538883111a 0x50a043c1d501be 0x13746bc41438d7a) (w 0x171c47f8c8b0ae6 0x50c48088850ab6 0x192c7b9882d05d2 0x15f436e8467010e)) (q (w 0x2114441880b1112 0x21e0ea80df1122 0x21a0a1c5e914c9 0x75406f88830272) (w 0x24061748b36810f 0xdea532c0cf0fa5 0x52c0a7859b07de 0x171c7b64a8b8032))) (q (q (w 0x10ac5bc4bb98c06 0x2de64798471051a 0x2f363fb84190ce1 0x343a5f4cc350af1) (w 0x10e434f430f861e 0x30d60a6814f0756 0x19c261dc27d1b45 0xfa4624c60b0406)) (q (w 0x1b3c18b8c0698cb 0x23e43688f8c862f 0xf1c23248f998b6 0x278636788f713c2) (w 0x6ee23180bd0375 0x2d462bc8b5108c5 0x18e46048c651321 0x32fe2828cd898cb)))))) (q (q (q (q (q (w 0x1faa672c521196d 0x9343388d318832 0x11463e4d798472 0x9dc15c8c7b18b2) (w 0x15a263dc0d70916 0x16f40adc15b0692 0x135c26f8df29b17 0x3bbc6b481ea9b1f)) (q (w 0x180c34986d31262 0x32b43b84d698b9a 0x35a447c477189b6 0x2c3c3458d9e91f3) (w 0x35c4f04d698c36 0x33124f0c4db0916 0x33047cb4eb18676 0x136c49584391ab6))) (q (q (w 0x23b46608f329ab7 0x122c2a483eb1aba 0xdd42cd4d5d8a1e 0x25a20cdc6430336) (w 0x190e3678f310916 0x17240c7496989b6 0x26434a87709dd3 0xcea3b8c4db1e62)) (q (w 0x16a441a4f0b8756 0x3c62798cf591076 0x24ac49b8f3303c6 0x3a0c5c34f5389b6) (w 0x341c59b8ba70686 0x3a0e2ab85b902b2 0x284a7accda50ce5 0x3c4a18bc6fd062e)))) (q (q (q (w 0x3682672cd0f19ca 0x2f3a789c315072a 0x3c4c5c985210a32 0x240441a4f97985a) (w 0x10a463289289203 0x368c2b384390bd2 0x24040ac826f0d1a 0x157463b8835102e)) (q (w 0x1d1a480c6a7185a 0xbc5fa8f9f94c6 0xa24347827104e6 0x5645ca8b3710be) (w 0x2e5635386b90b76 0x24067cb88d11201 0x204c45881331ee1 0x24067cb89011146))) (q (q (w 0x10a2796c5211e59 0x32dc26b8be1061e 0x205c4268f2d137e 0x30c2187cc2d0d9e) (w 0x33643198a8b1442 0x1b3c2338f13061e 0x304425430f9202 0xc3e480830f1026)) (q (w 0x1a3c21986271d05 0x24063538b0f1b42 0x13dc1cb8edf1d05 0x48c25381289443) (w 0x26c20f8b6d122a 0x1fdc09b841904c2 0x19ac11c81b300d2 0x2e9c30d85e90cda))))) (q (q (q (q (w 0x20fc41281591b42 0x1a3c23c409b8b42 0x1a0458786291776 0x2ed42d08a9b1b42) (w 0x21c223cc6b9176e 0x129e09982e9172a 0x26c2798cdb08f2 0x129a04dc57d0ba2)) (q (w 0x20aa23cc83f10fa 0x1e243e383090c5a 0xfec3c3877d1276 0x376c5ad83251706) (w 0x4cc17488710a62 0x13cc3258bb7176a 0x2fd2335c6b919b6 0x11e2336c3fb0f3a))) (q (q (w 0x26e187809b0cd6 0xba43878b950645 0x21c45289011b42 0x26c4308831115e) (w 0xa0c187864b0dba 0x376c5ad866c8137 0x2edc09988710a62 0x219441988bb09e6)) (q (w 0xc3c04d88a31166 0x11e612d80328137 0x100c762466b83b2 0x2d6c3ce8e3e8cdb) (w 0x1b2458789da8f13 0xfec3c44a8b8866 0x213c5ddc5311bb6 0x4cc42084f3176e)))) (q (q (q (w 0x26925f0c82710ae 0x15ac2b3837f0d16 0x3bd41958b8f03de 0x369433982151276) (w 0x14bc1fd84af0f3a 0x4cc5ad866d0a62 0x20dc41f8a25176e 0x119c36e88290ff6)) (q (w 0xdfe2dc86a30c96 0x18bc6d08a951189 0x1f1c339821504b6 0x12d43be87f71b4a) (w 0x14bc1fd840d095e 0x233c002864b0a62 0x15ae099866d104a 0x9344628a950fed))) (q (q (w 0x18bc1958da10472 0x233c32582151dea 0x35c09b878e8ce7 0x103454ac7f70f1f) (w 0x19cc7ac84af0a66 0x13b43be879d0f8e 0x4cc336856b09e2 0xdfc00288cf104a)) (q (w 0x13cc0028bba8ad7 0x13cc5da8bb70266 0x1ae45f0837f0ad6 0x3cf21bfc30f0136) (w 0x1fac0a8856b80d2 0x20c415c878f18fa 0xdfc4248f0504ee 0x3bd4195437f8136)))))))) (q (q (q (q (q (q (q (w 0x3d645fa82150ce7 0x2d6c1fd84af0f3a 0x2edc6ed85310a5e 0x212c45d84f30266) (w 0x22cc40988651066 0xc3c04d837f1146 0xb642f488028137 0x1b3c0ac870311ee)) (q (w 0x23dc31d8316861f 0x2e4a18bc9111eb2 0xdfe3ff8c651f0e 0x1a8c2d281a317a5) (w 0x200e35c8d328347 0x2eee2988ddb0f12 0xca339cbf50ce5 0x48a051c0a3041e))) (q (q (w 0x48e17f8f33059a 0x2aac18181811eb5 0x242c51288350eb6 0x2f8663b86c108ce) (w 0x2aac58781a51a51 0x21411c80a4834b 0x694294832b026e 0xe243fb83f900c6)) (q (w 0x23141b28efb070e 0x8e433841a58d4e 0x30c6298832b07f2 0xfb61f683e90251) (w 0x4b41f68c4905fd 0x1c44181861b1862 0x2f840d284f30eb6 0x6ec19f8f8d18ee)))) (q (q (q (w 0x1ae436e82831772 0x180c671855f0c96 0x1b4436986c10d2a 0x2f8614882d918b6) (w 0xa6e582829b08c5 0xcac11c824d1799 0x4cc14d8f8d0c7a 0x242c42b88251eb2)) (q (w 0x180c2af864b0dba 0x316c368869519c6 0x30c2485c29105b2 0x1ae4388861b0266) (w 0xb6462d86c10c06 0x2f8448584f30522 0x4cc7638d0e9217 0x2db2582c83f136a))) (q (q (w 0x4dc0514bcd8e52 0x18e41fb87f717c3 0x13ac1fc8671179a 0x14cc11c824d0606) (w 0xb6419583250a5e 0xb6437a8b050266 0x12bc26f84d70c06 0x3c042bc46f59216)) (q (w 0x7ac0d2833f026e 0x21431a863d0b3a 0xfe43fb86710cea 0xcac2998239049a) (w 0x20945b6813305d2 0x30144948693107e 0x135c30186f51562 0x69648584af09be))))) (q (q (q (q (w 0x69437ac4f31965 0x35ca0d2c90b095e 0xcac19282390606 0x180c42b85e70c72) (w 0x20546184b0585b2 0xeac4cc863b064a 0x205616c860316da 0x18f431c88251331)) (q (w 0x8e44e98670979b 0x20545e689d38656 0x135c2578603160a 0x242c0d282d909be) (w 0x13b4201893a902b 0xbb416e852f0a66 0x18f443e88cf13a6 0xf4c0ba81eb042a))) (q (q (w 0x20945b6885717d2 0x301449486930d2e 0x180c09988151562 0x242c26f84d7095e) (w 0x242c25786f5034a 0x31946c741a58136 0x180c3258b811252 0x8560d288110136)) (q (w 0x80c12dc25b03d5 0x1fac0428137014a 0xe241fc806300d2 0xcfc7c68365070e) (w 0x2ee44528e090376 0x69441888110506 0x316c36886d30d2a 0x30bc3f541bb8136)))) (q (q (q (w 0x4b4097830307da 0x18f46bc832b0646 0x266414d82351f1a 0x1b440dd88491b4a) (w 0x26c3018c5b0d2a 0xb640d288311022 0xfac1fb8be08377 0x8e41268d790fd6)) (q (w 0x80c091429b90e2 0x1fac20c80850146 0x212414d812d025e 0x19aa091c8310c06) (w 0x4b409787eb0832 0x18f46bc808d0656 0x137c6c781231332 0x26c30182d90376))) (q (q (w 0x48e0d288311022 0x367c2c3868d0925 0x186c31a88a506ca 0x1a9c35c832b1af2) (w 0xc141838ebc8377 0x1c4c5f5838b0712 0x229430d806306ca 0x9842e38671014a)) (q (w 0x19ac0f581ed1b32 0x4bc3f58419010a 0x1ae417481bb025a 0x204445388610c06) (w 0x106423c41bb87a6 0xca4096812f0fd6 0x6b40c0808d1aea 0x5d40f5863d1af2)))))) (q (q (q (q (q (w 0x6ec4248be902a2 0x1b0426f8d8f1ed2 0x301414886930d2e 0x85445781231562) (w 0x180c0d288111062 0x102c32b408d8136 0x320430e81a28137 0x68e20588d48247)) (q (w 0x21d445b8b9510a5 0x13ac39441a5849e 0x69441f8f670d9e 0x69619283030656) (w 0x9dc6048b991b0d 0x6ee17e87fb107e 0xcac12788210181 0xcac0dd824f11aa))) (q (q (w 0x30604682d9034a 0x3020d2cb93107d 0x2fac3ce40c18266 0x6ee1958f890ca2) (w 0x200c0dd87891075 0x2ed466d85311bb6 0x4cc2798bb70d72 0x30604682d90182)) (q (w 0x1c0c4da85211725 0x28946bf41bb8d9e 0x6ee233883b0376 0x8562578f1f0a5d) (w 0xa6e46a86cf0e06 0x88425a879d1de9 0x17a4367865910fa 0x12bc20087070e06)))) (q (q (q (w 0x39b429785311bb6 0xfb612783290656 0x1024110879d0ce5 0x1b3c516865910fa) (w 0x39b438387030bd2 0x2e4c42b4479849e 0x17a44948a948ca3 0x2d7c49d82210cb2)) (q (w 0x1944208824f0d46 0x13c427684091ad6 0x1962208ce6d09d6 0x19465aa893b0442) (w 0x1b74176841110ca 0x13c4160824f1cda 0x12bc299840909da 0xfb427884ed08f2))) (q (q (w 0x93c19583290582 0x4cc0dd8acf0536 0x336c5dd81ba8537 0x13cc5db86b9176a) (w 0x23406081330536 0xcc4199846c8183 0xa6e10182668377 0x2362198c6c11781)) (q (w 0x1ffa199ca570d0e 0x183c79043ed983a 0x2c34429441191ee 0x23420880c088f3) (w 0x23446a8f1f1832 0x2a2c3ce44118266 0x14c46ed8ecf1006 0x1ae41958245064a))))) (q (q (q (q (w 0x200c3ce46f589e6 0x3b3c2988ddb16b6 0x13cc1958325048a 0x21d416c86f4902b) (w 0x1044099883b118e 0x13ac0d24411811a 0x2d2c0dc841118d2 0x696099841105b2)) (q (w 0x1b3c38181330429 0x21d43c4421591aa 0x200c6ed8bb7118e 0x85441d84f30a62) (w 0x856099808d034a 0x1b3c38184af04d1 0x207c2974411907e 0x1c0c2f484af0cb2))) (q (q (w 0x194237ac6cf1252 0x14cc27884ed0812 0x1d245d984af0a5e 0x1b746b582ed10ae) (w 0xb04736855f03aa 0x1412783030dea 0x194611081d68813 0x93c19484091695)) (q (w 0x69406084110266 0x3060468f63042a 0x3040d2c1330371 0x35c23140c1842a) (w 0x17a41ca86588373 0x856455824f11ee 0xc0c10a8efd1b1d 0x3d44418824f0646)))) (q (q (q (w 0xb6404680c11156 0x320210ac0c1115e 0x3c92198ca570662 0x15f464085e90ba6) (w 0x3140c2874a872b 0x54c74681ad017e 0x196c1d9839716aa 0x102630e8c8117d6)) (q (w 0xc0c3c7870d1091 0xcac09787eb0646 0x1046418824f1146 0x1b7419884f90811) (w 0xcc401188a48663 0x1c2445388611092 0x10442af8831049e 0x3d4445582d9042a))) (q (q (w 0x2662011c0c1011a 0x204401183319c02 0xa6c05140238182 0x1e3c09481e307d2) (w 0x1fac04283230606 0xb64195812d025e 0x28e41888ab049e 0x1024208c0df1149)) (q (w 0x229c43086dd1092 0x22ac12787091ea2 0x28c2af83d31062 0x85401184df1b1e) (w 0x2044198808d0182 0x2d943f540238182 0x3bf2051c12d025e 0xfe405183290606))))))) (q (w 0x81c109824f145a 0x22ac7a888310c2e 0x24a41e585e9011a 0x8c36787031b1e) (w 0xa38182 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,67),(4,1148557009375469775),(5,98967322140813),(6,6980034645),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,657604719426961424),(17,77380587516760991418613847),(25,62871669684270893737582734),(29,468425493705179204),(32,8117540287062857785477),(40,123709555146900),(42,8191327261156256727188),(67,9372085527155850346583),(68,122059683528839),(70,77380587593328234008477783),(72,631419243951158818129734680709),(75,8560329705974331129990),(76,9445872495206566863053),(77,508967238281003105),(81,633902378470194578529910587479),(87,9408924972660920434886),(92,75566202618122521378521275),(96,77380587516760990008746071),(99,6789194548878142374023),(108,8117526774614708363397),(111,76776124638478873618284631),(113,7674566190327542120583),(124,7969822201690503389317),(129,9224371956933029675195),(137,9482765963555997745204),(138,55614941629327478018850879),(145,4685981960860659916841),(149,8191336257911895769230),(159,15089819494550180372486),(160,959369536913703059),(161,1031448570488528965),(162,7674633757517434462344),(163,950360688592978068),(170,17614319690372888063741565640026431525),(173,4280113054993776713733),(176,4280113054990756642821),(177,5922750837791199965689772211765252),(178,10773348923201055662084),(179,10773348927599370608644),(185,8560329707623531487365),(189,810742502202318980),(190,1026915284316102788),(191,1026919682631049348),(195,1324083581899038726),(196,18777495628450219128533599441737908233),(198,4280135550448905371693),(199,631419546256495266526410383522),(205,1040455772629491847),(207,1035923583082487942),(209,1144046255203950673),(210,69826572460119),(218,572025879938302012),(220,990909030104334517),(221,64877494984771),(222,572010485164728400),(223,279807395833728110513388732462),(224,743157714217508914),(225,140754603163873),(234,16979255381),(235,4649056922773817245740),(239,4280113054992904642596),(241,12685050031),(242,14899929301),(244,6241632277),(245,102266259734690),(252,572024230804684847),(275,1013423727491539104),(277,77077581330115491655917730),(280,8191282198221545406598),(282,13221855373),(299,9445872500154369015956),(301,8892168410377017901201),(306,279808000370424893023302664236),(308,7584096348),(309,131953274978448),(310,131956429430928),(314,6124886547604452458596),(320,1148542163887808659),(324,32988905898004),(328,9445872508951536042172),(333,1080967826297438376),(339,1013431976714764496),(340,6161744005855139651654),(342,262473816140686350512724017158),(354,1135026966690889852),(361,124258908332187),(362,563017031214342189),(368,13429788191944442880044),(370,68727262117947),(388,55528894382125),(390,140200551743650),(391,5192928284427538352963160543502377),(395,77380661434357070693834914),(397,1416257952659979366072003179032266366764761092),(399,626473225859204689792445423649),(400,6161744005855072501830),(403,1040455223410622626),(406,80273342496835),(408,139100905971874),(409,572019281996005463),(410,3689794720588882346055),(411,887298196832829572),(412,896305396087570564),(413,950348591616016516),(414,124804368744580),(419,4685981960860726591535),(422,1148550411634647206),(423,11953940565911115702276),(427,116561924366468),(428,125358017388676),(429,103366241099924),(438,72846230123373860933148820),(439,12027736550504854511622),(441,125906229469332),(444,126458200178887),(445,117661570228358),(446,126457663250566),(447,633902378470253114328339611700),(448,1085497268072390852),(450,126455917649972),(457,125906229469331),(458,2854839791048728841936334587529622139683266608),(459,15053020595190753755202),(461,923326993851793540),(462,138553499295956),(463,12684369982),(464,932334193106534532),(466,119989023840511190087385094),(467,986377388634980484),(468,57430765364999247062949958),(469,119860593524899),(472,6678482553737378095208),(486,66800826099900788803485832),(495,38387453479846891496267846),(497,1842030525603495980),(498,69826572378191),(502,103366442377268),(516,11602052046341595040710503849201786248396840239145),(520,628950012780164515649456701527),(531,572019281996062790),(532,1035947774888738918),(544,981902380739747986),(550,50583239688212),(557,631416522428826782064926539846),(565,131953475788852),(567,51682885550102),(570,9408812373322977894598),(571,68725181481013),(572,140203839586356),(585,35061062616831362542673959),(586,563017031416061997),(587,53332622876752),(595,3726679199886369792041),(596,468400752277372935),(613,7423676388583081296061342224465980),(626,76775645027646455489609894),(628,6510329941),(640,311992929939422362203222278210),(657,1139543211977121952),(667,9335178524913900683425),(684,222108194734179),(686,15436906723),(693,57177356402705),(695,70427898945374174525563028),(703,12617949332),(716,8560329674632410701911),(722,4280131070491999150116),(747,508963938873499696),(752,53330475032593),(753,6510256181),(754,6510313552),(755,981897982156111924),(765,13429788193594314358860),(766,13429734148748914294828),(767,901257829432703996034072281156),(768,13429788191944442740780),(774,2854842513474000280329566383196065650500247714),(778,139104395993301),(780,1135039063399170220),(789,13503584177088541540430),(790,13503521126143398363182),(791,13503584177088541343790),(792,13503584176538181550126),(801,633902378470248623925268021461),(802,1080995317645164718),(803,1144046262788145326),(804,1144045712428351662),(808,4649079464411789738028),(821,72845455396146612939137166),(822,6510190624),(825,14905446625006743527456),(828,9445746396616225054880),(829,171521921191263944284595012889902859173910),(831,9335137992517053178016),(832,56631157776406),(833,69825297104947),(869,572022030170824763),(870,66497561474192870334038068),(876,124259512541371),(877,1144052860663316666),(887,972895729361166471),(891,981901280825409620),(902,57428145850752095427625001),(907,69826371108926),(908,8412688192243149996164),(927,1769950938648330244),(928,1787965337157812228),(929,563017029805318204),(930,1751958533056086060),(931,1823994134176776196),(932,1143996227424780340),(933,1842008532686258180),(934,945855437886095507),(936,99515802632276),(937,3350797),(938,628950013038472994024095219799),(939,8523395679932774629508),(940,626473221911560921773664182304),(941,69827176415294),(942,3350807),(944,3350811),(946,3219749),(947,1040457421158785193),(949,3350821),(951,3252519),(952,633901773527669425848832401617),(954,3350823),(955,1769972931565568044),(956,14352044320389790793794),(957,1783483730447679532),(958,14499618272979467206722),(959,1819512527466643500),(960,120960709206197),(962,3350833),(963,14794766178158820032578),(964,2576128492271419804499695160860704),(966,3350847),(969,3252549),(970,3318085),(974,14942340130748496445506),(975,166077403523392643218638004635030149021740),(976,14610298737421724516418),(977,224307217989731),(978,633902378359568160582387876014),(979,3318097),(982,9335097462319832539309),(985,105015844151461),(986,80273342496875),(988,756685010740740136),(989,1026900988382969956),(990,954843394345042004),(992,5192923328738557233571194639482992),(996,1031441426817859781),(997,1134987379439861884),(998,1143994578694602878),(1001,1080944183911415920),(1002,963850593599782998),(1003,1035908187637710950),(1004,1008886589873487968),(1005,1148557009375518910),(1006,127006345199788),(1009,76473118411300978417803400),(1010,810728206269186100),(1016,17114833121),(1020,122056529264703),(1022,508963937866604583),(1024,51682885648454),(1025,4685909891720273322016),(1027,62126970707985),(1028,9335178463333262827537),(1031,490949539357368390),(1034,314468810091766577252652097568),(1036,12349464742),(1038,8892371092702020051106),(1045,96113661366432238636785710),(1052,4161142805),(1057,468422194566078471),(1064,1148557008301703358),(1069,1031448572636463213),(1071,3837377668281373466665),(1073,19275956037725488262696618093675855876),(1075,19275956037725488262696618095085256710),(1077,8892375604550803234985),(1078,8389304373),(1079,3837377684775725842509),(1080,3557163040),(1081,563012082606710825),(1083,563017031214735420),(1085,70126220694607953212260484),(1087,77380144857964065217847501),(1093,4686036009552672604239),(1101,1085493419445690537),(1108,563013729055580196),(1114,626467786025566774630070681732),(1119,1148550411231920273),(1124,4353900032388126547975),(1126,14832771169),(1128,140204713058535),(1133,12752191669),(1134,572025880072405054),(1135,1044962118283944007),(1136,4612208495363965493316),(1137,69825297276990),(1138,68725584339004),(1139,125906699329705),(1140,9372026980363983642793),(1141,572024230469492798),(1142,1153061708313116883),(1143,9408852910117267865652),(1144,1013432525396541492),(1145,51682885394454),(1146,77380587570808037050065044),(1148,5192923332063693573856379245240482),(1149,572025879938170940),(1150,14631198875),(1151,626470506182461410585037144232),(1152,21104009729206094655926453907250126889),(1153,123709555146888),(1154,4353927054535982620742),(1155,990910679573217461),(1156,3020234784),(1158,12950091770787864870978),(1159,977373484559269928),(1160,1148557009375428796),(1161,35062833733974057940328489),(1162,12819202210),(1163,508967237945262128),(1164,17114267814),(1165,140198471221390),(1166,31435797989182994966487072),(1167,17114267826),(1168,572025880072536158),(1169,15101255890),(1170,8560320698774942154901),(1171,8523427179285736833111),(1172,1153061709319864508),(1173,1148557008301686972),(1174,1035953273654026336),(1175,69827377872958),(1176,9335097462319832473769),(1177,101167015526432),(1178,626473224678613069076174864416),(1179,1153061709319733421),(1180,1080945831702069300),(1181,262470492037476332793191841836),(1182,101167016517767),(1183,959370087072440467),(1184,104465954054279),(1185,47834460618772),(1186,891805644482478215),(1187,14905541230839514701856),(1188,140202229817554),(1189,9372085538152712339582),(1190,12415565864),(1191,12416016424),(1192,104465954103465),(1193,4280113056093489889316),(1194,12684083248),(1195,626467786025566783426163703971),(1196,1153060607593250925),(1197,126457663250575),(1198,572022030372397118),(1199,77380587593335931865440464),(1200,14161477798),(1201,127005942497449),(1202,522464290582978580),(1203,1148557008301629628),(1204,77380661434356521475252437),(1205,572019281996005438),(1206,1144045712428294318),(1207,77379554463061318557016224),(1208,15053034108739421585474),(1209,563007134804648013),(1210,1507491),(1211,563017031415988277),(1212,69827377766453),(1213,68010268698602297288294545),(1214,563012082607030332),(1215,10805018672),(1216,954842291477291049),(1217,1017933926738911410),(1218,563013728652902436),(1219,522463190534496276),(1220,13540387581146570522690),(1221,2271904730338006202848682145497134),(1222,743151116342337574),(1223,108308875313222),(1224,1153061709319880926),(1225,32039670540121858879045636),(1226,2150190453584585897409895756611588),(1227,76171182117838041390874820),(1228,1139514621721690274),(1229,959382182505381981),(1230,887308094182588581),(1231,68727664967772),(1232,623994323909329235074650570885),(1233,4538421519069932724260),(1234,572010484829143110),(1235,1652879341253935148),(1236,76471347307691621823561876),(1237,35062833733974059618172948),(1238,3984965149814021595204),(1239,8892375605650314879142),(1240,101167217787028),(1241,137454121795771),(1243,3837377660034230853670),(1244,4169419053361002782758),(1245,1148519071593341090),(1246,69827377856604),(1247,77078356138423477673042082),(1248,53332018872373),(1249,53330340872209),(1250,727944410248868926824579923974),(1251,62128917282848),(1252,9445818464106941382829),(1253,1148555905367113890),(1254,68723033899040),(1255,563017031416160301),(1256,55531511914578),(1258,414377898519330836),(1259,1026919676791791668),(1260,563000536660877332),(1261,314473646569920896649327657004),(1262,563017029335531597),(1263,1153061708446900386),(1264,633902378470248623925267964085),(1265,127008962560169),(1266,103366442524836),(1267,8523413691030668935335),(1268,140202162667718),(1269,860257356004376686),(1270,508960088904769544),(1271,53332488224785),(1272,13503584177088541343783),(1273,4612194982366663966773),(1274,68725651431484),(1275,563000536661000252),(1276,563013732344225877),(1277,508962288934977606),(1278,508962286787174438),(1279,828761849185280148),(1280,9371707178055021658238),(1281,887291047993581650),(1282,1080990362929848399),(1283,4280081520999218651204),(1284,53332018872340),(1285,53332622876704),(1286,1148555359906652350),(1287,140203706245310),(1288,887272904441110610),(1289,1153061709319880894),(1290,1008923424519667808),(1291,8560320698775009263749),(1292,563017031214735452),(1293,140204511707358),(1294,454892702174330888),(1295,563013731270230067),(1296,6378295567752874074828918873210075281023039341205992905949188),(1297,6788924269670795837460),(1298,9371909852130196578344),(1299,137454121820307),(1300,140203706269883),(1301,88517196365904),(1302,508966138500743209),(1303,8892267485169968095374),(1304,55531042127892),(1305,4279914870218672185389),(1306,113260906021007),(1307,76471790025011701868167220),(1308,32988100558865),(1309,531486885349703759),(1310,101167217803412),(1311,172883050861813887459961357100005980274694),(1312,9445746397715198877729),(1313,1044961022799618212),(1314,544758907138607916221928480809),(1315,68010194893611054185111712),(1316,8744265654875053228079),(1317,68727664713781),(1318,4280131071041755045924),(1319,8449437547607555735699),(1320,68725315903541),(1321,4058752127208035762198),(1322,8892267488468502978696),(1323,572024230469492830),(1324,4026867729),(1325,8302007728900404797638),(1326,56630687973398),(1327,118761685827731),(1328,8449599696438547857613),(1329,35667148993257142550298631),(1330,8855396504023824629872),(1331,15503704233),(1332,4353927054535982620710),(1333,69827377668149),(1334,69827377668156),(1335,972865490375549061),(1336,109413756452999),(1337,1144046262788087982),(1338,314470321470415540720478142508),(1339,4353900032387120152614),(1340,1071984270167023791),(1341,1035943925121351814),(1342,972878685790273671),(1343,563017029469773901),(1344,8818075149170712821798),(1345,38387933203293494263472198),(1346,77380144799411771631329440),(1347,77380144799408473029337248),(1348,1148519071996018850),(1350,118759605141637),(1351,972894630654935133),(1352,508963937061052424),(1353,9335178533710396661980),(1355,5192923313021008769871601545658436),(1356,127005942497455),(1357,56631627538470),(1358,8818075149170713051206),(1359,69827377725500),(1360,4353900032387388325910),(1361,549710364953677121268910669862),(1362,69827377741886),(1363,123709958054101),(1364,6788973845004180791383),(1365,468430992404308006),(1366,68725315903508),(1367,16913170549),(1368,9445872513900143747260),(1369,8855473099851636269140),(1370,959359089606967336),(1371,1044962122310688903),(1372,68725181661204),(1373,972894631594852533),(1374,572025879736934494),(1375,8560320698774942154884),(1376,1022418282630906004),(1377,118211795779765),(1378,130303671771268),(1379,1148541614534877382),(1380,1085494519158849702),(1381,8449626707038779580580),(1382,468418346275381265),(1383,131956697530473),(1384,127005942497415),(1385,4353927054535982506022),(1386,15369412741),(1387,101167217795220),(1388,292187098568775833105157210116),(1389,12349513903),(1390,9335183005970720981154),(1391,1148541614534877394),(1392,12349390911),(1393,12348547111),(1394,4685981960860727042096),(1395,131951059410985),(1396,8523849813),(1397,69827377922140),(1398,9335137994716478775460),(1399,17356647845179818092279725474304992309376943726612),(1400,56631627399206),(1401,77380661434328480975593634),(1402,55617155535884687716221063),(1403,2353021977261412141442458062061574),(1404,6510329933),(1405,9335065929974743187604),(1406,9445746396616224137249),(1407,1071984270167023814),(1408,9445881516150320627874),(1409,17114267829),(1411,1139543212245295273),(1412,1148557009174143166),(1413,125355601207437),(1414,2089141),(1415,56631157776466),(1416,55531847458898),(1417,15302557813),(1418,1035926876180766772),(1419,119990241451739539201769476),(1420,8855473082259450224692),(1421,1144039658134085701),(1422,117110136447109),(1423,139653278580841),(1424,125358553505876),(1425,7785354754356472332420),(1426,16913301621),(1427,9408924968811891458255),(1428,66498890031610684440100996),(1429,15302295669),(1430,125356406022196),(1431,138553766936681),(1432,572013783833829438),(1433,1148557009375518889),(1434,1148550411634647209),(1435,454896551270432809),(1436,75868618468384028733915198),(1437,846777897163571333),(1438,508963939007627272),(1439,465521072037195040879723323460),(1440,382843355748802580),(1441,1153061709319749822),(1442,9334912788343341523106),(1443,7674638256168252833801),(1444,138003206561990),(1445,62126433837088),(1446,62129588469808),(1447,9408911456363406213310),(1448,39216871107069651019518920144064970920),(1449,53332018855968),(1450,307042076661112988414421516332),(1451,262463237744553761983627837444),(1452,522470889196527684),(1453,69825498669088),(1454,572010485097603104),(1456,1085493417432424617),(1457,15436906601),(1459,12752068743),(1460,12645793054724),(1461,9445881522749269713084),(1462,1144034165945630846),(1463,62129588469840),(1464,959382182504931349),(1465,8302025743848535490655),(1466,138546250604604),(1467,572025879736918076),(1468,36558151411957699592984906730039582742),(1469,68727262240860),(1470,563013731270230075),(1471,572024230804594735),(1473,572022030170726447),(1474,5192893616968061177324143782051902),(1475,307042983687519092713074475052),(1476,1044962122311188615),(1477,307042983687519092713074475057),(1478,2271892347914856037619194541916176),(1479,37480832969660160073408558),(1480,1148557009375576286),(1481,140754603188446),(1483,1148557009375445182),(1485,563013731270107168),(1486,468429892288651341),(1487,563007134804615245),(1488,4353900032388126400519),(1489,35667149065325183358066720),(1490,1144040764491153513),(1491,59380540940324),(1492,4353900032388126990415),(1493,77380661380308928101482672),(1494,4280131071041889673284),(1495,119688342092277903646015520),(1496,9408979020803646857378),(1498,69826908086366),(1499,8523595835),(1500,76473450461726243993059496),(1502,1819512527668027438),(1503,8523309088),(1505,4686004472809871794208),(1506,563007134804353069),(1507,69827377455136),(1508,108312969494662),(1509,468427692124020744),(1511,1026940575633997924),(1512,77078319285472674971369662),(1513,60480052568102),(1514,4538430527368699109414),(1515,127006345150599),(1516,29140078297108),(1517,563003285440069692),(1518,1085495069048594558),(1519,522476387627212868),(1521,698225990771489792647470661644),(1522,117110136324243),(1523,32039855016569794759639046),(1525,69826371084375),(1526,2271899778577775274351287710793772),(1527,9445818460806795624557),(1528,563013731270484028),(1529,9408924972660920434854),(1530,1819512527466668073),(1531,69822142816288),(1532,1085495069049110703),(1533,1148557009375109293),(1534,981902380337037398),(1535,21103766325432849875462237062840041516),(1536,522468140417458244),(1537,138553499295951),(1539,77380587633858430155210914),(1540,9445881522748464136354),(1541,981897982156251301),(1542,8389402718),(1543,68727664967777),(1544,122408425186410819356295234),(1545,119688342092277903713206338),(1546,1004420928631717972),(1547,4685981958661636603942),(1548,121502545199136),(1549,9408965499558397796542),(1551,6789217039383924539477),(1552,37783101295547713162223684),(1553,1080983771162443888),(1554,77380661420845722727334094),(1555,1144052860663341242),(1556,1013429776952729733),(1557,52292129844532700460974216),(1558,9445881522748665798861),(1561,6493974569610130817159),(1562,1126017018657079459),(1563,563007134804754509),(1564,29139809861649),(1565,1148557008368713915),(1566,8560081976655523119113),(1567,4353900032388126875727),(1568,14462814868921438027822),(1569,10847149425138585632807),(1570,119859586490514),(1571,1148538315999994054),(1573,68727664902197),(1574,131407277514886),(1575,101166613807143),(1576,515044718053547161498277707908),(1577,123154966773793),(1578,122604070322238),(1579,9335178533710866424028),(1580,9335065929974743072916),(1581,9445872513900143747292),(1582,468429892288561160),(1583,140199679328425),(1584,9371977422622113644646),(1585,1044961018638082117),(1587,6778708053),(1588,62128917299232),(1589,16108011625),(1590,99517077635112),(1591,8264902534729476866100),(1592,1035946675981140102),(1593,118759605018759),(1594,138546250604636),(1595,15436415081),(1596,1148520720860758178),(1597,9335079445721427386536),(1598,959367887847833764),(1599,8191336258459906752654),(1600,572019282331623472),(1601,67102983902949884982067334),(1602,8892375604550803300525),(1603,56826302738915410263638101),(1604,131952670482472),(1605,1085497268072390820),(1606,572025878461734974),(1607,118761685950662),(1608,9445818464107209556049),(1609,9445818464103182475345),(1610,307042983687519092713074475045),(1611,10810269458237556883522),(1612,990910679573217349),(1613,4280113054993777074212),(1614,9445872506202488479932),(1615,55531511914516),(1616,4280153591239049781284),(1617,436899747497435168),(1618,522469789684899860),(1619,105016045478050),(1620,68725181661252),(1621,1126026915805282482),(1622,990910679573217413),(1623,17114267687),(1624,1153045214564942040),(1625,6510329948),(1626,69825498636373),(1628,68723637968928),(1629,15302156393),(1630,7010591474116767162388),(1631,77380661420846272550281435),(1632,1013430876733325493),(1633,123709958054086),(1634,9335065929974743187652),(1635,63775231590420),(1636,3557179412),(1637,8449626711987856973988),(1638,8302034753247283642513),(1639,14905446622258300067881),(1640,9335137992517187502225),(1641,81921401331762),(1642,563000534513369133),(1643,1031427680908943508),(1644,9445881521099398504670),(1645,69825498636355),(1646,6510067772),(1647,8389115936),(1648,17114521813),(1649,1148557009375502556),(1650,9445881516149313994914),(1651,626468994619173821209320996958),(1652,131957436235919),(1653,101165003055240),(1654,9445881516150522241214),(1655,8523849825),(1656,1148550411231887568),(1657,8523849820),(1658,5704687666),(1659,75323526398020),(1660,999914030134444192),(1661,9445746394416597680288),(1662,9335137994716412084412),(1663,70126147096801536703266948),(1664,140202833797318),(1665,12349464745),(1666,9408879933364501004454),(1667,463926291520200745),(1668,1148557009039925461),(1669,6789217039383924580437),(1670,62126568153129),(1672,77078245444430635421286422),(1673,633902378470176563582182523068),(1674,77379554490087314904318097),(1675,118761685926095),(1676,101166412365969),(1677,972894631594926228),(1678,34087612186641),(1679,8302007727800557535380),(1680,139099496538217),(1681,70126147164364328817426564),(1682,671100120179580978),(1683,734156016010969188),(1685,8892344050210917433480),(1686,986407079945396372),(1687,4161142801),(1688,8892339564757392293904),(1690,138003609223383),(1691,4161241105),(1692,8389533713),(1693,68725986951200),(1694,572025879736934462),(1695,9445881507354093682848),(1696,99517144924305),(1697,118209647952019),(1698,77380661308244735987212496),(1699,4026925073),(1700,77380144857966262831538351),(1701,98966851813428),(1702,1157565308946219104),(1703,131406002446470),(1704,309519165997544756919495245870),(1705,5704802357),(1706,522450546083667988),(1707,9335065932723052249140),(1708,8560329705974331154566),(1709,9408979012007352770732),(1710,633902377437140875557440299180),(1711,62129789796369),(1712,122060489294039),(1713,63775231590436),(1714,508967238012370985),(1715,1062977070777794597),(1716,1076417492459176023),(1717,62128916963369),(1718,128108541542441),(1719,12818587701),(1720,851277648030400656),(1722,11946737727),(1723,14698610903),(1725,9335137996365679403184),(1726,12349390995),(1727,7584096350),(1728,9445818456959444779153),(1729,4161183776),(1730,68726725247029),(1731,17114218662),(1732,12818284592),(1733,522473088689184773),(1734,9445818460806795092077),(1735,9335061429123894853728),(1736,463926292661051433),(1737,32988906012692),(1738,8597223168829962453044),(1739,1148557009174143198),(1741,1126026365982359730),(1742,114905944997896),(1743,495453140528414807),(1744,60480052568151),(1745,1148557008368713906),(1747,1324083581899038729),(1748,1837537923642941517),(1749,7423673909982550660257605707481129),(1750,127554691563655),(1751,116560313360519),(1752,311992929976338370547801489474),(1753,121502545084448),(1754,572019281996062807),(1755,972878686729797779),(1756,53332488618001),(1757,6510313489),(1758,8389402641),(1759,16107995241),(1760,131951059804241),(1761,1139534415213011140),(1762,20605326119329653072614739004164243522),(1763,563017031415988269),(1764,17114243238),(1765,999917878961578119),(1766,9298172442926566744188),(1767,1013431972284997774),(1768,2576128491667288936085707345477676),(1769,55530706485316),(1770,7010591467518422188040),(1771,563013732343971899),(1772,1022438075987951764),(1773,53332622811168),(1774,160630559239959004033855856661615127732228),(1775,123153758814260),(1776,1071984270166655142),(1777,130857387729065),(1778,1134986279256858705),(1779,5152328797761643523430703074508974),(1780,8892402627796626940069),(1781,1319590975911280644),(1782,19275834343267866352692088810019897350),(1783,32038674249289998237229062),(1784,508967238012510256),(1785,1008926177124515936),(1786,262470492037476332790507159556),(1787,468427693399597124),(1788,122060287959187),(1789,454892702778335252),(1790,1153060608667254963),(1791,17047535735),(1792,1482927),(1793,14161494171),(1794,8191327264454791561351),(1795,67103352950438942177542276),(1796,1035951070872674400),(1797,38387896309805347112812623),(1798,531476438915366991),(1799,69824827506767),(1800,8412476486222124974180),(1801,8560329705974398263431),(1802,8854932610720404930640),(1803,119687567288493311217205314),(1804,13503521126143398363185),(1805,8744770122914773704864),(1806,94569342746786),(1807,302093037177397448732779798578),(1808,1556661),(1809,572024229798355023),(1810,12752068774),(1811,9408915964910768808070),(1812,4353900032388126728239),(1813,77078245453459833969164448),(1814,3837377660034230853640),(1815,1071984270166999175),(1816,140754602934456),(1817,572019281391763503),(1818,574468258824014915266424414372),(1819,38387748713329811161399358),(1820,71939609680763667063554182),(1821,126457663250599),(1822,3136216737647807332357),(1824,7342632901535245418628),(1825,69826908110907),(1826,9408848406518580215904),(1827,2535563671855448907461402672087084),(1828,14832099453),(1829,15503630505),(1830,71335183677961894102401192),(1831,3557064724),(1832,55528894308372),(1833,36876591452319023966339091),(1834,70126147164368727669645445),(1835,68726725189692),(1836,4612208486565724725284),(1837,277331515939669825596911108140),(1838,1013428675763380360),(1839,8389115952),(1840,1576329145255452749),(1841,262470492037476332790842802182),(1842,68727262249019),(1843,15101255878),(1844,981897982156013608),(1845,1148541065248735328),(1846,7584178217),(1847,468400752277233669),(1848,999917878961963174),(1849,46733808017428),(1850,55531041890324),(1851,68726255476821),(1852,108862792409223),(1853,3837161484502867968005),(1854,531488534885449778),(1855,6510051376),(1856,12349513894),(1858,4021858607171692167176),(1859,2109623158496576760461501847879684),(1860,2150190453584401461496005454520324),(1861,15101255893),(1862,29140078370836),(1863,140754602959032),(1864,11946811558),(1865,12645591728132),(1866,39034206437380),(1867,891803995416363143),(1868,160630891567252740476532354771047632150532),(1869,262463237744567271133242507268),(1870,468429889603969032),(1871,572024230804856911),(1872,463926292795170823),(1873,35062686146509022597586976),(1874,62128917225504),(1875,62126568210473),(1876,563013732344258651),(1877,563013732343963701),(1878,1148550411634647238),(1879,77380144799410672119685280),(1880,5132006768031404493342332089843844),(1881,1955539539740443426822),(1882,2150158270771006118243477641109550),(1883,32039855025575894637199399),(1884,62126568210477),(1885,508967238012370989),(1887,436895898468458528),(1888,2292174755704676234238832587186220),(1889,262474119626695511910847709250),(1892,37783433390990833404936269),(1893,57180980633668),(1894,108308875436111),(1895,1819524075560099884),(1896,1031417234541789329),(1897,8191336255711127683214),(1898,572019281996046398),(1899,76473007717346079250292900),(1900,140204713058526),(1901,34088417624109),(1902,468418346409451527),(1904,89162190343223924555874370),(1905,68727664771132),(1906,727944410248868925175312482327),(1907,1080990366486569012),(1908,631419243951253386574278500514),(1909,554006529867948068),(1910,68915413068368538411614260),(1911,1085469776657326242),(1912,594283460661206683534526627986),(1913,927845988789518479),(1914,222108462850094),(1915,1139536611148849264),(1916,4280081520999218651156),(1918,1153061709319626942),(1919,103907405889556),(1921,851279296895164548),(1923,1026919682362122292),(1924,1080962877890568244),(1925,65894242622850078675615876),(1926,633901773564567401644704571412),(1927,5839167529),(1928,8892407130847169839230),(1930,71335183677961894706446504),(1931,71335183677961894102442152),(1932,77380661434356521609183406),(1933,127005942448290),(1934,62129789829200),(1937,314468809833471633322033012780),(1939,21103847455062800894489380639524159494),(1940,6450093489299273714086927636217892),(1941,307042076661112990063823175724),(1943,2150158270771006118239079124811820),(1944,131956831748201),(1945,105016045502636),(1946,1067415241073754153),(1947,168798831569560898580547595256961442349097),(1948,15503605935),(1949,38387564205351728073662512),(1951,1148545463832322223),(1952,9408965509455546138784),(1953,4279914870218672152617),(1954,436900847075975229),(1955,69827377872990),(1956,9408979020803177095330),(1957,140199276650658),(1958,12349513876),(1959,3837377684775725727780),(1960,1080987067146379360),(1961,633902378470248625024779591860),(1962,2150158270771006118232479840149510),(1963,18777495598732707489532599266479063046),(1964,77380587593326032837787810),(1965,16845881510),(1966,4169459613796068098093),(1967,15302197353),(1968,105015441080352),(1969,16107503721),(1970,116562259910788),(1973,15235268792),(1974,596758434119240263244606505128),(1975,1035953270701236276),(1977,1085494518151979170),(1978,1085494515132022871),(1979,1157564208629399648),(1980,15235268777),(1981,633898146602654573393074421792),(1982,572024230805119023),(1983,999912929481719953),(1984,1013423728363831441),(1985,9335065932723455115348),(1986,9335083949870810767524),(1989,168799330070611756824142206481096799272996),(1990,1031444175731146949),(1991,8892371067959182630999),(1992,8449568160792372723846),(1993,468418896635412488),(1994,9335047913926496256052),(1996,2150175606465544500002193808932908),(1997,42540427933785061643122802844414836777),(1998,8301890615515527913607),(1999,67294560868462422296364261772089245700),(2001,92368641335345),(2002,1080987616902651957)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x204432c861b1811 0x20c40518611049e 0x17a404688ab1ea2 0x30401188af1252) (w 0xbc4ca84108147 0xa242f7827104e6 0x21844898b3710be 0x1a8c4dc8283114e)) (q (w 0x30406f421582b2 0x85230bc0a30e12 0x93c051870905d2 0x3047a888311156) (w 0xae44d84215811a 0x85442486f581ae 0x85606088111146 0x1c242f48c810821))) (q (q (w 0x20c4455824f0146 0x104604680c10506 0xf4c30b84091149 0xa0c20887071b1e) (w 0x3d4445388610dba 0x22ac12780a30046 0x157c0608831011a 0x35c2bf408d842a)) (q (w 0x8c04688490147 0xef421140238182 0xcfc59e8063014e 0x83c41d852508c6) (w 0xafc38282ff1c06 0x19b432b893b0bd2 0x18fc03f8ab50816 0x4dc7a08129024e)))) (q (q (q (w 0x13c4276872d0c36 0x9241818d7f09d6 0x21c419282390482 0x20dc414882705d2) (w 0x20ec40487df0266 0x1b3c29280230e5e 0x20fc3978acf18da 0xc22046c5250046)) (q (w 0x2e3c767815f149a 0xba443883250432 0x1bd441340c18d46 0x16e406042158ff6) (w 0x192c401879d042a 0x1cec5db8ddb0a62 0x23438484f316b6 0x20a429280230dba))) (q (q (w 0x2360998833106e 0x2894397840b1075 0x234257852f0a66 0x4cc292802308ce) (w 0xc265248704811b 0x43e087810d0511 0x2cf2204c06d01dd 0x2412208c0670692)) (q (w 0x14c22bfc61f06d6 0xae47a646179006 0x1425388570f1f 0x200e00284a70e92) (w 0x2ed45db86170f11 0x1e2635c81331bb6 0x8c0ea872f1005 0x143c488038a4a))))) (q (q (q (q (w 0x129c23c4789811a 0x1e2439d881f800a 0x1e2604685250046 0x1b3c3828a491275) (w 0xb6417682dd0652 0x93c73684010e76 0x12d43c4864b1696 0x376c2978531095e)) (q (w 0x16ec29280230266 0x233a16ec005011a 0x39b44634401976a 0xb7427988028f13) (w 0x1d6423c42dd811a 0x1d6636781330b76 0x1cec3ac840b103d 0x149401184a705ba))) (q (q (w 0x19aa16ec005011a 0xb6449a44a78106 0x2d6c5ff47599696 0x205430b82ed17ee) (w 0x234401c13309e6 0x22ec32588651166 0xb7429280230e5e 0x207e2798616902b)) (q (w 0x205446cc4f315f1 0x1494011872f1176 0x4cc3ac481585ba 0x1494011873b0d9e) (w 0x23416e88b7049e 0x19ba046c815159e 0x2ee478b8ce70c36 0xb7630185c70ab6)))) (q (q (q (w 0x18b638882210c59 0x27b41c38067069d 0x7445aa48158816 0x20541b28dab0c62) (w 0x1de43be87910f8e 0x142058dc50bb6 0x15ec2ad85d283a3 0xcfc2f481510af2)) (q (w 0x1a4566865d0366 0x32641c4481584a2 0x23de58783650856 0x1a2c2c081830c5d) (w 0x242e58783651556 0x2da41aa8047066d 0x2f40628463162e 0xb1c348828d0856))) (q (q (w 0xc9411d8bf51056 0x1a9c1748871144e 0x1564315855b08f2 0x1e2c3e7890b1182) (w 0x2084463879d0f42 0x1c243678ce31076 0x14046855f0d72 0x14bc25a8c690cda)) (q (w 0x11ba2acc53107f6 0x2c3c1b2868b1dca 0x20d437a82dc8c57 0xb763fd883f0c56) (w 0x37a438286d11e21 0x1bd44ce83511eda 0x171c2ad8c8b0ae6 0x200c4858825118a)))))) (q (q (q (q (q (w 0x1e743b987cf05ba 0x156439d84010c06 0x31a425a83f907f6 0x8c35c852f0a62) (w 0x19b4002808d0a4a 0x371430d8a1a85bb 0x157c36e883b0816 0x23467186cf000a)) (q (w 0x118c1aa87d28ab3 0x1fc70180bd144e 0x4a4093828d0ab6 0x4dc15f82711e82) (w 0x21c47b08ae717ea 0x11e458686a705d2 0x15640e887890f3a 0x75436e86cf19c6))) (q (q (w 0x19b4002808d0abe 0x13b427884f309d6 0x124c2c341d185ba 0x8ec5fa862f04e2) (w 0x1f3c35382e910e2 0x124c37a88568927 0x209446786b906ca 0x21c4667828a8927)) (q (w 0x54436686a705d2 0x124c4628c8b0dea 0x209432586030f3a 0x74439d8a25119e) (w 0xb7427984f109da 0x149401184670dba 0x19b4002808d0abe 0x2c347b0812883a3)))) (q (q (q (w 0x308c3f98085026e 0x8ec77a42dd8e5e 0x4a418183250652 0x1fdc3ce8085026e) (w 0xb7451288cf16da 0xfec27584f309da 0x14cc297840b081a 0x74425784d709be)) (q (w 0x149401184670cda 0x12d429741d1800a 0x8ec43342dd89da 0xcaa249c87117b2) (w 0x4cc0e8455995ce 0xa4c54c899883a3 0x180c6458f6d052e 0x19ac6f481ea8d9b))) (q (q (w 0x3e3404284190c6a 0x1b3438286d30da2 0x15cc1a88c8b026e 0x10343ef86030ab6) (w 0x31dc2978531095e 0x2340e88d210b3a 0x3d8c0e885c50266 0x2364401408d83a2)) (q (w 0x1cbc2e28a248cd7 0x119c0e8808d1ec6 0x582046c5250046 0x18745f54161818a) (w 0x1b367c788b083a3 0x1c0c17f81e71e95 0x23123c5c6cf126e 0xaec3b7881d0c56))))) (q (q (q (q (w 0x1e2c20088250f42 0x68435c846705ba 0x376c1418005011a 0x14bc257853107f6) (w 0x35406787cc8f17 0x4dc5178d1900fe 0x1e2c39787f70576 0x23429883f9081a)) (q (w 0x2b5c18b478b8266 0x30b4381837f01ae 0xc5e0d0894d0d9e 0x1fdc42b87491a81) (w 0x10340ea831706ff 0x1cbc1bf4317895e 0x14c4297840d062e 0x2343c5813303aa))) (q (q (w 0x30431586cc862f 0x2d6c5d7879d0ede 0x1ae45da864b0342 0x3066ed8617176e) (w 0x10cc3b78e230f41 0x2ed4587862b0d0e 0x1409980c086ff 0x1fbc06b8d408183)) (q (w 0x10341bf8f8f109a 0x1ae400285311bb6 0xc5c06081330342 0x22f2060c08d0dba) (w 0x37f218bc8cf0fb6 0x258c053873b0426 0x389409b825d062a 0x18ac46081931c3a)))) (q (q (q (w 0x1d416e87a10ede 0x208446387f30576 0x1ae463483fb081a 0x1404681a10a4a) (w 0x14c41fc8ddb0182 0x306099852f095e 0x28bc0a280850c91 0x516337813700ea)) (q (w 0x6844a6881d1099 0x9544158a3286ff 0x21c419282191c32 0x18ac1bf86a705d2) (w 0x1e343ba87850f8e 0x338c20083970efa 0xfec20684af096a 0x119c298852f1bb6))) (q (q (w 0x2c1c00281a10d72 0x234099864b1dee 0x26ec46a437f8182 0x156c2e489271262) (w 0xe5c3ba862b1182 0x12d477b88c70576 0x14bc6ed8c6907f6 0x140d086b90a62)) (q (w 0x304046837f0266 0xdfe7b988c48183 0x185e429893906e5 0x22f20a2c2630289) (w 0x3852324c5db1b42 0x3102366c5d90bb6 0x368454d877d043e 0xb647bd476f8c92))))))) (q (q (q (q (q (q (w 0x338c3978ab1095e 0xd3a3c2c6030d9e 0x1e2e1c583870052 0xe2c7518ee11b4d) (w 0x368454d85570c42 0x2302310c40b06ca 0x389430d81931b42 0x200e45b83151436)) (q (w 0x18843f781371e81 0x192627580050c92 0x158c2b08e1f1ba5 0x195c16382710516) (w 0x92419286311276 0x1f1c43882e90482 0x19b435386b90efa 0x1404681a10c42))) (q (q (w 0x30427684f109e6 0xb1e2058b6f0d4e 0x4dc71281931e81 0x202416387ed062a) (w 0x13ac0468ed91006 0x1922163c6cf0182 0x389430d81931abe 0x2cac42583151436)) (q (w 0x2c3423c84eb0342 0x13ac1638ed90d9e 0x3a8a163c08d0182 0x20741bf876f0aae) (w 0x209400284670c96 0x1a5c60345618576 0x3c6c4b18e2503b2 0x14cc46284af0326)))) (q (q (q (w 0x235439d840b0c42 0x209415d86a30ac2 0x149416388cf1176 0x13cc002808d0342) (w 0xb1e06084ed09e2 0xed43c587931c2d 0x289c7c84561870e 0x18445b38f790af2)) (q (w 0x3bdc7a5831502da 0x19b46e246218d9e 0x1436e8a1b0c36 0x1b3c2af84ed09e2) (w 0x30427586210816 0x14ca310c08d058e 0x5143fb45618ac2 0xd942b083f9081a))) (q (q (w 0x1734301881d06fe 0x233c2af800503aa 0x119c27982bb104a 0xd741b28c60828b) (w 0x5140d1856086ff 0x233c2af800503aa 0xb1c31084f306fe 0x299a060c0c1011a)) (q (w 0x4cc0604145862a 0x68e05e8a228183 0x161a163ced9118d 0x31ac060437f86ba) (w 0x18866df80c08ac3 0xf061e083bd0ae5 0x3dca318cb630181 0x16b446246499dee))))) (q (q (q (q (w 0x1e1609987848f8f 0x19bc0f7861b1e51 0x8e45c18ecf0f1a 0xc941cb879d07f2) (w 0x207c2988ddb0656 0x1a9c09982e905ba 0x1ae42798bb519b6 0x16741c287850f8e)) (q (w 0x1e1631886030182 0x376438280bd1dfd 0x62c0e3478d8d26 0x239c17d89991dde) (w 0x3bdc3c282b702e2 0x3042ce808d0c62 0x166458f46318c96 0x18c459980c10b3a))) (q (q (w 0x192c3188649011a 0x1e322ccc08d08ce 0x18c62b9857b02a2 0x18822b0c5990ac1) (w 0xc3447446218b32 0x24c41bd801916ce 0x378c4f1855b07e2 0x16742cc85610c42)) (q (w 0x236233808d0182 0x24041a484f91441 0xedc75088a710c2 0x341c35381590b4a) (w 0x306046864b0dba 0x2c3c34084351d25 0x1fc05487d88ac3 0xc0c387812915b2)))) (q (q (q (w 0x2a04337459989d6 0x16641918239034e 0x19c03487eb0ac2 0x210c1c3838907f2) (w 0x1ae41b2833f06aa 0x30445186030c62 0xb340934599811a 0x83c041891503d6)) (q (w 0x13ac310c0a7014a 0x19c03485610fd6 0x2044421838900c6 0x3acc145463186ca) (w 0x1a3c34584351742 0x1ae43538b0f0d02 0xd3c1268e7a8c93 0x1e843d587930826))) (q (q (w 0x1e161c583af0efa 0x18c03486210fd5 0x19a433386310f0a 0x218432581d50b32) (w 0xd940608811114e 0x192427b84f909d6 0x18860468f7705b2 0x4dc195824d0fd5)) (q (w 0x23416c8621025a 0x7ac03d8df28c43 0x29c0528083010a 0x204403180690fd6) (w 0x1e163c283888c63 0x166433486670c61 0x1e1403487eb026e 0x75432484f909ee)))))) (q (q (q (q (q (w 0x30445388610c96 0xba40468f7706ca 0x188438286d30da2 0x20c406088a30c06) (w 0x23401188491eee 0x4a413089148b33 0x106404280a50c43 0x18c03487eb026e)) (q (w 0x192427584f70f0a 0x16646c783d305d2 0x229c430864b03aa 0xd9441880c11022) (w 0x2340118f771092 0x13e427b87848183 0x23440886f48b33 0x2344528e090182))) (q (q (w 0x30fc3c240c18c2a 0x1664587868b0866 0x4b42758f408b33 0x1b3c174832b0c92) (w 0x23445288ab049e 0x8c39d88311092 0x18c60608f63011a 0x18c4141808d1bbd)) (q (w 0x304011873b0e12 0xccc2758cb08c63 0x36d4321883e8c93 0x30426d883b1066) (w 0x1d1c33946438c62 0x2e8403382c11c52 0xcac194868b086a 0x2b9c587868111ee)))) (q (q (q (w 0x1524096813d09d6 0x136c24587710aa6 0x190c00286b90f12 0x190e31880c11ec6) (w 0x183c6ae8d5b1cd1 0x136c684892b126e 0x199c324883e8ccf 0x192626d883b0916)) (q (w 0x122c26d81390f81 0x3e6c16c897e8cd3 0x19ce12786cf1256 0x154c7cd80991295) (w 0x3e9404cc4db0cf2 0x3caa3a3c48b10ae 0x32046b28beb03da 0x1d1c30e83e5072a))) (q (q (w 0x122c334824f0ce6 0x19242af84db0dba 0x23521cacf63000a 0x75442987f10b32) (w 0xe54321459986ca 0x3e8a1cac0c10c62 0x320404584eb1b9e 0xcdc58781051f1a)) (q (w 0xbec4cc85e906aa 0x10ac21d8439107e 0x199c12b88f518b2 0x20ec06b848b1982) (w 0x31f2045c4db0ff6 0x1a742b886498572 0x122c66088f518b2 0xa0c26d81d51272))))) (q (q (q (q (w 0xb644bf80988ccf 0x35c24582570ce6 0x25fa04cc24f09b6 0xfe45aa854f03fa) (w 0x35945f584eb0766 0x18741f283331902 0x22c333824f0132 0x157c26d86dd000a)) (q (w 0x3047b18643072a 0x109c41f408b8c62 0x2e1a12bc83b1066 0x13dc3878b8b1db6) (w 0x24042d28343140a 0x23540ac8d071b42 0xe565958853116e 0x316474480bd1bf5))) (q (q (w 0x56c2d2833f0bde 0x27f42ab81591a0e 0x1445d88570916 0xfe4245854a82b7) (w 0xccc6b284eb0272 0x141ca815b0c3a 0x2cac3c484db0dba 0x22c398836504ae)) (q (w 0x31ec31880c11ec6 0xecc3be415b8c62 0x9243b68c810cb6 0xc141838def030e) (w 0x2fac342804f11d6 0x18746cf8a530b0e 0x20dc41d883f07ca 0x95e1b286b91052)))) (q (q (q (w 0xfe409e8b73161d 0x367c6b287f70d16 0x1a6466243959abe 0xe1c2f4833f0ae6) (w 0x2e847aa4643945a 0x23dc3458433086a 0x152c2758b0f0d02 0x101420787f7027a)) (q (w 0xe5430f864307f2 0xd9426d86b90916 0xe56002878911aa 0x3c466280d519fd) (w 0xe2c1c38063067e 0x13ac2b0461f8916 0x16642a5806700ca 0x23435c861f07f2))) (q (q (w 0x1e241b2855f09b6 0x166609c848b000a 0x166406b82b900a1 0x3d8c39882570916) (w 0x2ac058811a8b33 0x7f40ff80dd09a2 0x1e1c5aa875d0f5e 0x35941d98185072e)) (q (w 0x3204529858717d6 0x166412783e50c3a 0x95c3c48005072a 0x1ae40ea86dd06ca) (w 0x157c3988f63011a 0x3042e9808b02b6 0x264426408b8c62 0x136c4628731061e)))))))) (q (q (q (q (q (q (q (w 0x22c4174885e8133 0x2f418d81888157 0x194055833f18b2 0x26dc0ac81b300ce) (w 0x93c45e88690d72 0x230445886a30132 0x31ec42640998916 0x18c404588350132)) (q (w 0x34fa04cc0c11ec6 0x28b419583f9025a 0x1cc449585e905b2 0x2ae12784db1a12) (w 0x2de47938e6f16d1 0xd9c17483230e1e 0x122c35c8d650c86 0x22f426d824f0d4e))) (q (q (w 0x2ae43480ab118a 0x1ec2bd803d02f5 0x10a47c6860f07a2 0x152c3f785110a0e) (w 0x4e405583f9081e 0x26426d85d3109a 0x3047b188351182 0x1ee318808b0916)) (q (w 0x105c052822704cd 0x1fbc040806d027a 0x1eb47c688071652 0x1a6421c833f06aa) (w 0x1ec06b8cc118b2 0x20d426d85d30916 0x18c404588c1102e 0x3d4a03dc0990182)))) (q (q (q (w 0x360a040c73113c2 0x37f4158408b825a 0x2a6c0c08e1d0c16 0x26604682bb1022) (w 0xc94338812f1a61 0x3874181860b04be 0x2a6c30d81810566 0xba415d88111b42)) (q (w 0x26604680991b1e 0x76454d81811c39 0x212406b82bd1352 0x228c04688110132) (w 0xecc5c34099811a 0xb22055cbad070e 0x9c41468325020e 0xd0c3ce8a75177a))) (q (q (w 0x2cc427b870b0156 0x389470e830303da 0x2a6c10f86270302 0x204445383651b42) (w 0x3ddc32586dd0d46 0x26604688a30132 0x212406b8d031351 0x23440882bb0132)) (q (w 0x23440889de8133 0x2ac6da88ae8157 0x1ec00280991156 0x2ae046892d1146) (w 0x228c060ccaf1535 0x2ac39d82bb011a 0x14046892d0132 0x2ae30a809980f6))))) (q (q (q (q (w 0x2a3407b80cf1401 0xaec245813900a2 0x26403d808101bb 0x36d43e940818156) (w 0x2a3407b80cf00de 0xaec245813900a2 0x3dc0678e10820f 0xaec09c8051151a)) (q (w 0x2ac040848b020e 0x26a2040c09900f6 0x25043ec895101a2 0x26640882b7163a) (w 0x204404c83111689 0x136c47c8a928133 0x1f62055c64b1dee 0x1844513857906aa))) (q (q (w 0x20447a58f7902da 0x22bc18a8b670d9e 0x41e03d8081011a 0x35746ad8f8d18b1) (w 0x136c49587310916 0x3ac20adcd090c22 0x35400d8f8d0756 0x56c6ae8d5b019e)) (q (w 0x136c49587310916 0x56e68486110c1e 0xaec24580751cb9 0x41c0ad80dc830b) (w 0x367a06ec07b0102 0x9f40a041078d0a 0x24c42b981eb1792 0x3de44a88a1515da)))) (q (q (q (w 0x180c2e6881116ce 0x33dc0e741418576 0x3bbc5b0816d067e 0xaec0a0830b122a) (w 0x2341b288110b9a 0x1fac0c08ed08283 0x22ac30e8d5f0b0e 0x23440883650282)) (q (w 0x1ae406e808100f6 0x2ae39a80aa8283 0x122c0288a8d14c9 0x62430e83a88313) (w 0xc0c1b282bb16ce 0x3a4c0598cc68313 0x2f42158a5d0092 0xcfc0148465198a))) (q (q (w 0x152c1fc838b070e 0x136c1b28b3109d6 0x1ae409c81890916 0x50405580dd0d4e) (w 0x3202024c07b0102 0x1db4124877d0bea 0x161c02781871bde 0x1ae41b283e514a6)) (q (w 0xc1c182861d17d6 0x50676a8d9e81bb 0x157c42480d718dd 0x1ec04085ad0092) (w 0xaf40a34187811a 0x1d2442b8afb02e2 0x18740a041898916 0x367c2ee80dc8283)))))) (q (q (q (q (q (w 0x62430b81410c3a 0x140d081d502b6 0x61c05585ad0092 0x3202024c07b0102) (w 0x20612482e7031a 0x1f5a055c73112d1 0x3dc54680cf00de 0x1ec15d813900a2)) (q (w 0x12404688a50916 0x165402f837a8093 0xba4386407b8b26 0x377c12788a3062a) (w 0x20c401188af1a9a 0x1c2404340dd811a 0x12404680dd030f 0x37604688110dea))) (q (q (w 0x2344578049028a 0x61e0468049030e 0x61c046809901b9 0x37618383228133) (w 0x23430a80ab0ea9 0x31ec055c0990092 0x4b42a541878132 0x35c15e80508313)) (q (w 0x61c05580990916 0x2ae37c8f148133 0x9f4019812105ad 0x99c1fc861b1452) (w 0x184432e865903d6 0x2ac38285e90c1e 0x1cbc367855b1e7e 0x11b474a8d108067)))) (q (q (q (w 0x49c21584eb0e36 0x48635c82cd1366 0xd5419b806d1865 0xbfc104820f0af2) (w 0x78c37c829b0242 0x2642ad8a270e5e 0x12404680df0d9e 0x10e47228a1a8243)) (q (w 0x15b432c84630c36 0x48438285e90c1e 0x4bc18187eb0066 0x21c441c80bf025a) (w 0x39bc36788110132 0x12406f8d4d049e 0x23441888490046 0xce04688310b8a))) (q (q (w 0x1fac090830915dd 0x4bc139830302ae 0xa341918289025a 0x229c43082e910e2) (w 0x93c36786a71022 0x8c02480df1a9a 0x23435c88311092 0x20c42e280330243)) (q (w 0x14843964033811a 0x18fc17483230606 0x4820c3c6cf1b1e 0x93c0c38033017a) (w 0x12442480df1a9a 0x23441885c50046 0x1c142b882a28047 0x204419880a28067))))) (q (q (q (q (w 0x8aa011c08d0046 0x23440880df0576 0x2642ad85c91262 0x1bc3ec40a38092) (w 0x28c15e83930fc6 0x23401185c902e6 0x15e2011c0490132 0x56c06f40a386aa)) (q (w 0x23604c8049011a 0x37e19b819b1331 0xcc06f82b915ad 0x10ec21c83551f1a) (w 0x330462c86950d3a 0x136c2ad848b01ae 0x28e0bc80a28067 0x26401180330119))) (q (q (w 0x158c0d940238092 0x102c1278b3d145a 0x12603381b28067 0x8bc2c883f10c89) (w 0x1cac34a8f5b0906 0xd14610408d8e52 0x16fc46340998b6a 0x232c1788b7481bf)) (q (w 0x171441b4121862e 0x71a06fc0df166a 0x2d0a0adc3b1056e 0x232c3988931061a) (w 0x17240ad884f1896 0x177c40d85d90ab6 0x4820adc1930a16 0x20dc090c789062a)))) (q (q (q (w 0x61e46788bd1c96 0x1b32090c121119d 0x3d3a0cdc8c70816 0x2c0c46741c7868a) (w 0x56c453420f8572 0x2dbc5a6840b0472 0x48441b819304ea 0x37c107884f0d4e)) (q (w 0x226446788bd1166 0x370c1a2888881bf 0x177c2ec8c4b1196 0x56e3518bdf067e) (w 0x312c4658b330335 0x48441b815b114e 0x226446785df0bb2 0x48645e80df0d46))) (q (q (w 0x213a0adc5b901bd 0x1a8c0ad8121030e 0x38ec15940df81be 0x60435b85888243) (w 0xd742ee85db1ce2 0x3b8a0adc50b1a02 0x543da4187897e 0x358460384dd0036)) (q (w 0x2d0c367881b1bf2 0x1cc4603420f8a16 0xfc4189820e844f 0x142c6cb87311686) (w 0x121423d420f958e 0x147c163422b886e 0x213c7368c4b1196 0x177c2ec82b9129e))))))) (q (q (q (q (q (q (w 0x231c2d3819a84af 0x99c32582c684cf 0x83a133c8cf0a3e 0x233c13388a70912) (w 0x56e244815a841f 0x1204738835d0641 0x147c35b85dd0bb6 0x12fc3558c7484cf)) (q (w 0x229c13384871112 0x95c10788cb02b6 0x37e44c88cf01be 0xae40adcc4b109d) (w 0x236a107c5df0bb2 0x2dd417b884f13d6 0x83c35085db0bbe 0x213a107c6b51196))) (q (q (w 0x122445388db0bc6 0x13ac0f2847d1112 0x1c2420082af0d3a 0x176c2ef89eb0d6a) (w 0x3bcc09442578d6a 0x360409c869d19f6 0x99e24489230e6a 0x229a09ac1351471)) (q (w 0x79444482670bc6 0x1c4c3c484eb0606 0xae44a7884f176a 0x177c35a820f04ae) (w 0x18d457f420f8bb6 0x226410780de84af 0x83e1378cf481bf 0x39fa133c9870891)))) (q (q (q (w 0x12ec3d04275849e 0x152a14dc0050e82 0x25ea163c50709a6 0x33e42a542c98a22) (w 0x170c6f842cd8a22 0xc261dd807885af 0x11b2187c3b70bf9 0xc5e61f83d70d16)) (q (w 0x34ac167826103d5 0x29547c08085024a 0xdf218dc13d082a 0x1962190c47f0a3a) (w 0x32c2198c5eb0b6e 0x324739434389aa 0xe560978c3886cf 0xea64eb89ab1095))) (q (q (w 0xec60a6814f0d3d 0x201a1ddc05f0569 0x7544234401868a 0x7543de4429908a) (w 0x64406847b8046 0x2eb2268c01d0026 0x1ad4450456d868a 0xbce17981648b13)) (q (w 0x16665fe81d50ded 0x170e1f3801b06f9 0xd0a2eec5091a29 0xf9c24045f58a06) (w 0x1a9435388448c2f 0x1bb433b86f08c3f 0x13d431187168c63 0x17cc2f58dec8c87))))) (q (q (q (q (w 0x248446f846c8c8b 0xbbc16f8dd08ccf 0x2e6c172877a8cd3 0x1b3628588508ce7) (w 0x1c1c38286cf0e75 0x3ab402f834c8ddb 0x1c1e26c845c8df3 0xbd47a1470b9f1a)) (q (w 0x1b0462a847c8e1b 0x3fc180473b8d2a 0x36742a540ff97ca 0x1bac19184af034e) (w 0x18cc38987cc8e8f 0x103c40a47558c36 0xf8c3e286008ebb 0x1f741198de08c03))) (q (q (w 0x35423b8c1d90332 0x24ea3c2c6c70d8a 0x13dc5874789986e 0xef46f3478d8866) (w 0x8c44147ab8732 0x1a844c247ad83aa 0x52c0a785968f5f 0x211c01184288f83)) (q (w 0x326c0f287bc8853 0x1d5438b868509d6 0x165430d8bdd0d6a 0x52c15a8303067a) (w 0x52c2cd4755829a 0xbac19147dd829e 0x1fb63018c8a8fc7 0x7435381590ea9)))) (q (q (q (w 0x25d23aac0190026 0x1d54401c7ff0572 0x1fb43dd87b91a42 0x16542cb81e114e6) (w 0x52c0a7847b0faa 0x64009801d0292 0x201e15d89748eab 0x1d521d8c4370761)) (q (w 0x317a3aac823100e 0x154240ac14d03b6 0x204428587310912 0xca416b83f9025a) (w 0x20543dc824f1aca 0x74009847b0faa 0x20846ba85bf0032 0x165430d87550c66))) (q (q (w 0x53c0a5814d1046 0x52c0a68d748eab 0x1fec3b38812902b 0x1ffc12789d1067e) (w 0x21b419189f513ee 0x204a415c4af05e2 0x3d944fd86190af6 0x20ac2a583f9083a)) (q (w 0x76c2858489027a 0x20541ae86dd0292 0x842cb81e114e6 0x186c410880b1abe) (w 0x740a5814f0b2a 0x204a0f0c0190026 0x26432b838718c6 0x78440881490816)))))) (q (q (q (q (q (w 0x2f74410859706ba 0x186c4058815125e 0x16fc0a5814f0b2a 0x186c4978bdd1042) (w 0x20540a5814f0b2a 0x16fc4978d268133 0x2a9a0f0c61b0b72 0x30f43fd48398a16)) (q (w 0x37c46b2838b0472 0x21460a581490816 0x208442888391021 0x78449787cd17ba) (w 0xd7430d88150132 0x53c0a585970b2a 0x1d5400e80190026 0x6404b4099902e))) (q (q (w 0x26404bc14f0296 0x12bc5754099902e 0x122c2cd83e70a96 0x13ac27988110272) (w 0x1ef40a7814b154a 0x208c2ce86a1001a 0x64009801d08f6 0x3b8c3608a1a83c3)) (q (w 0x743e6847b1046 0x20023aac0130032 0xea41cc4330922 0x2f14760403b876a) (w 0x17242e587bb1042 0x4c00e8bf50ff6 0x20143ce859d0032 0x19543c548519036)))) (q (q (q (w 0x4cc40846558bd6 0x19543e986710e66 0x8e44288dd70bd2 0x341788323064a) (w 0x201401d87a10f26 0x1f342cd835d1072 0x1a840a5814f102e 0x6423d88230b3a)) (q (w 0x21a640d8013003a 0x22c60a5814d1b0d 0xe8c0f3801d0255 0xfcc3aa88690606) (w 0x52c2cd83ef07ce 0x208c1788817029e 0x4c00e801908f6 0x35d40f041e787a6))) (q (q (w 0x205c0a5814d03ce 0x52c4068e390132 0x78600c8817029e 0x1ef4243873b0761) (w 0x79e00c801d0026 0x1f323aac6cf0761 0x4c3de81e719c2 0x5346ba8019003a)) (q (w 0x39c15141e78296 0xb6417583ed0ffe 0x1a54360847d1dc6 0x264a073c149029a) (w 0xe1c033806507f6 0xd144b98c5d13a2 0x192c2e58d270f72 0x12fc07387250e7a))))) (q (q (q (q (w 0x1f341ae881b0a4a 0x78440b87dd03ce 0x167400e80190026 0x204a073c6dd0132) (w 0xfe47b289fb0af2 0x2084415854b07db 0x23b41d587331c36 0x122449181391ac2)) (q (w 0x53c0a480e71022 0x147c40a844306ba 0x1f741b881e70f9a 0x6400981e1102e) (w 0x3cd43dc40e7803a 0xcfc40985c90af2 0x2084205838713f6 0x26446cb872f1022))) (q (q (w 0x1f3428f80e71046 0x79c1ae814f0292 0x2642ce88170fba 0x784009801d0032) (w 0x19740a1838681cf 0x1ee4410824f0816 0x4c00e85c90b8e 0x16740a781490032)) (q (w 0x2fdc0f88bfe8287 0x14ac29383250652 0x1f0c3dc85ff13a2 0x2e743e9879d0b96) (w 0xd141c3840b07f6 0x744ae81430f76 0x206c40280190026 0x20820a1c6b50b3a)))) (q (q (q (w 0x386c62b854b07da 0x358439d83ab09ba 0x2044244850d0272 0x52400988230286) (w 0x110c1b8835d029e 0x1cdc7b2896e87db 0x52400985c70af2 0x243427e452b829e)) (q (w 0x14ac3dd8e770bff 0x10ac1d589dd1c36 0x122449181391ac2 0x201400c801d1022) (w 0x4c22183711036 0x303c27586dd08ce 0x1b0c4978aa507c2 0x1a94073870907da))) (q (q (w 0x78440b87dd03ce 0x365a073c8150132 0x10742a541e18a16 0xfb66ba892e83cf) (w 0x204a295c14b029a 0x195c3fd85eb0b92 0x204420587dd9aca 0x1f343198d011042)) (q (w 0x64009801d0a56 0x3be2295c61b0b3a 0x1e643cd877d027e 0x20ae40d880506de) (w 0x93c4098ac90fa5 0x13402981b1143a 0xae43dc87e51056 0x202c0a18975100e))))))))) (q (q (q (q (q (q (q (q (w 0xec433b868709ea 0x2ce4389871712ba 0x204435a84670296 0x14ac412859d1cce) (w 0x186c04c8c4d102e 0x64009801d01ce 0xefc1d54143902a 0x4f42fa85510a9a)) (q (w 0x14021d5c7310912 0x20146bf83b19d96 0x17b438484671036 0x195c40b85c90f76) (w 0x16742058d650ff6 0x2d6400e80130032 0x1fec2e487bb068a 0xeac408840b1aca))) (q (q (w 0x1a946af80210a3e 0x18fc3aa88211016 0x14ac41181430c66 0x186c2ce801d0026) (w 0x2640738019189a 0x16743ee4143902e 0xd4436a8c348757 0x19642f485791f1a)) (q (w 0x742e487b9049e 0x53c0a480190026 0x1b14428452b8b3a 0x17ac43b86591bae) (w 0x10141fe852b0f76 0x18cc31f88210756 0x167400c8013003a 0xfb441243ab8c36)))) (q (q (q (w 0x1ef417886a10756 0x203423d800d1046 0x1674073861b0286 0x740a5814d0132) (w 0x26640b80190026 0x15d2073c2f116ed 0x9520a1c14f0292 0x4b4245812f0e8e)) (q (w 0x32e43c188110646 0x1e7427584f30e1e 0x18a43138bff14ea 0x36846da8a9b0bf2) (w 0xee42f481430f76 0x1b0c54f86e91072 0xbc41b2881b100a 0x16b4350800d0f7a))) (q (q (w 0x7400c847b1046 0x22c43e641438026 0x4c00e80190286 0x1e2c2058db08287) (w 0x1de43e787910c5e 0x200410f83e10f3a 0x1b1401d8d9f0b0a 0x18c434286870d86)) (q (w 0xd9440d88050dd2 0x1adc2d686a1001a 0x7400c847b1046 0x361c3e642558026) (w 0x19c19185610e1e 0x1f4c2e687b9034e 0x50c0a5814d0c9a 0xcfc1c4804b070e))))) (q (q (q (q (w 0xbc412a85e90af2 0xd94409814f0292 0x11ec41180990b5a 0x52e00e80190026) (w 0x13ac408848b054d 0x3b8c40084af0a4e 0xfe42c086850d16 0x17a42bc833f070e)) (q (w 0x53c0a482f104aa 0x16b400687bd1026 0x7400c847b1046 0x69e1b286b70026) (w 0x1a441c85271719 0x1a2c3dc8ee31002 0x1f4c2c285cd0d0a 0xc5c0d3864d0296))) (q (q (w 0xcfc1c383890766 0x204c12a85e90af2 0x206c402814f0292 0x1adc2d682f106ca) (w 0x2640a1847b1046 0x52e00c8013003a 0x3b3c24581891971 0x1e743b7881114ea)) (q (w 0x12bc41c85270bf2 0x206c4028ee30dd2 0x343de82f10afa 0xfe42ab8c371b42) (w 0x208c2d686a1062e 0x4c00e801908f6 0x62627583650d6e 0x15f436186c50edd)))) (q (q (q (w 0x17e45ff876e834f 0x3b8c37481891072 0x206c4028317034e 0x30dc17883650afa) (w 0x368454d821f0aae 0x208c35b85ad0d42 0x4c00e801908f6 0x53415e8c7c8313)) (q (w 0x10d439f414d8292 0x369c6ee876d08e6 0x12c0a687e5055a 0x6241c583870052) (w 0x173c10f81a10c96 0x155c6d08a9b0ba2 0xbc40a1814b0abe 0xd942d6800d0f7a))) (q (q (w 0x206c402847b1046 0x15f400c8013003a 0x792014c0990d6e 0x50e24384370642) (w 0x52e61f8361070d 0x4c3ea81430f79 0x26400c857d003a 0x6260178e88829b)) (q (w 0x15e20d3c4cd183d 0x174c0a781490c06 0x17fa10fc14f12ae 0xcfc1b342558c4e) (w 0x204c4368823043e 0x15f440387b91b22 0x64009801d0132 0x200c141814d0886)))))) (q (q (q (q (q (w 0xf6c49d40298052 0xfcc1fb8b4e8133 0x30c1d2414d8252 0x8c41f98124843f) (w 0xf9c1be42318902 0x53c0a48a42854f 0xab626389bc829f 0xaf62f48f8d0af1)) (q (w 0xc861a085f111c1 0x1c9a1d2c2f70fc9 0x216c37343ab8e7a 0xf241de80a687db) (w 0x134c2a643f786ae 0x15864fa8ab88a57 0x173e1f187b709f9 0x1a2c25789590ac9))) (q (q (w 0x193619c8e668ba3 0x4cc6f946778052 0xe6c1d083a70cee 0x132419047478052) (w 0x12246348df28643 0xe9c1d0839b0e8e 0xce424147478052 0x13ac3a347558676)) (q (w 0xcec19c847f0906 0x13ac7a347478052 0x1e0e24384808edf 0x2a3a3aac4eb0ea9) (w 0x57c77547cf817a 0x1f7635882d505ea 0x3b8a401c2011595 0x367a402cd930d12)))) (q (q (q (w 0x64c2ea48078c3a 0x11b2405c59b0b26 0xe92409c4331d52 0x14b21d2c48b1576) (w 0xe946f9840b09da 0xcdc36284bb0dd6 0x343de86a10676 0x2ff423d87cb0b7e)) (q (w 0xe9c1cd83a10e8e 0x1ff40d643a58052 0xb0c3dc8d51047a 0xcd43eb86910b92) (w 0x5443c5836508d2 0x385c4cb85790f26 0x2f3c2f485f109e2 0x286437586e70a5a))) (q (q (w 0xcb43da833d0c96 0x16fc00686a1066e 0x2ff435c847b0f96 0xe9c1cd83a10e8e) (w 0x131c20583a50052 0x1d1c5fe847b0f96 0xa41d3839b0742 0x37cc245845c8587)) (q (w 0x343de833b0586 0xe843a38bfd0b7e 0xa419b83a70736 0xcd42578976866b) (w 0x37cc2458abb0fca 0x1a8419d83370586 0x1f2c2df800d0f7a 0xe843a38bfd08f6))))) (q (q (q (q (w 0xb0e01483a70736 0x17ac5e781c10af1 0xcf417b86310bd2 0x11ec3e586a1066e) (w 0xe6c1d0874717fa 0xb0c3448029074e 0xcd624584e68383 0x1f9455d80d708c6)) (q (w 0x1ef419d83370382 0x2ff423d85bf001a 0xe9c1cd83a10e8e 0x1ef44cd81c18052) (w 0x1d1c5fe85bf001a 0xcec1d3839b0742 0x1f946928029066e 0x70425786e30372))) (q (q (w 0x1a843de82c30d12 0x11ec2df87cb001a 0xe6c19d874717fa 0xa41d383370742) (w 0x144409c80888383 0x1b5c30685928113 0x18cc2e586930daa 0x712161c73319b2)) (q (w 0xd0a15bc2b70322 0x188c7a343438e62 0x38cc3bf43a58bae 0x32c0b244699d9e) (w 0xb6c138828b051a 0x33406987d488f7 0x1b5e06b829e8c1b 0x1b8e24583451101)))) (q (q (q (w 0x2056038806d0fa9 0x205e03780730fa9 0x206e67a80c912c9 0x20862ab8e291745) (w 0x2db2415ca1f166d 0x111a428c417083a 0x95a0efc6af03be 0x15bc230425786e2)) (q (w 0x10602280408adf 0x1f8a42dc6050ae5 0x1c1c5b64869849e 0x10dc28485031f1a) (w 0x2f472787488e0f 0x11f2459c1511163 0x224421b84870e0e 0x103409b87f68e0f))) (q (q (w 0x12bc078812d0a66 0x22cc21b848708be 0x22f638388af1122 0x12041fa849d1815) (w 0x23541fc835d0cde 0x2cf41c683890472 0x117c0a8883f0366 0x15c419f856f1a36)) (q (w 0x22cc21b848708c2 0x18c38388af1122 0x2f2c3fb456f917a 0x118419f856f00ea) (w 0x22444598437090e 0x22f40318707115e 0x12741f78f8c8adf 0x1f1c2b8c75708fe))))))) (q (q (q (q (q (q (w 0x118422f80450ade 0x224421b8825090e 0x10dc2b8456f9166 0xfc41fa84808ae3) (w 0x1c1e34b80ba8cdf 0x1c62412c37114b5 0x22cc2438045086e 0x3aba2b7c8910ade)) (q (w 0x22c423048b389b2 0x22442b7843702a2 0x7f40fa832a8adf 0x2244243856e9163) (w 0x22f62ad85968adf 0x18c2463c5c5107d 0x1f3246cc2f90be6 0x5a40b7835b01fe))) (q (q (w 0x228401188570e92 0x1ba207fc8910ade 0x9c434481d71162 0x54446780ff0f5e) (w 0xc0c5b3832b0432 0x8c46b86a1064a 0xbc4448856f1142 0x2284448802311ae)) (q (w 0xa243a440ff8ade 0x23521adc151017a 0x24ea46fc83f1696 0xb7460682e507ae) (w 0x1a8426385330cda 0xf541eb880091c3 0x2d1a400c3b30826 0xd7c2af838b1616)))) (q (q (q (w 0xf8c3e2893b0bfa 0x5d40318c5091eb 0xedc45d838d02f2 0x200447a83ad186e) (w 0x1b1442b8bf50f4e 0x27d417286f10d0a 0x21f44678ee31cb2 0x8ec11c85c502a2)) (q (w 0x9343fb86a1048a 0x82c11a47a7907e 0x6bc75b8388846b 0xcfc11a80a700c6) (w 0x12bc26784bb08ca 0x122c09e84210f4e 0x1fdc1ad88e1115e 0x8e4126823b048a))) (q (q (w 0x237c32585c50656 0x233c17880ff107e 0x8c46b815110fa 0x29e448856f1142) (w 0x12bc26988510f4d 0x33c0d9845f049e 0x1b43e685c50876 0x20fc0a88063006e)) (q (w 0x122c01188d705e2 0xf403e4037915e 0x214052809f0402 0x13642698b6d10a2) (w 0x5ec03f8c2a81ff 0x33c06b87cd0016 0xdc07f804101e2 0x4cc3fb88af0916))))) (q (q (q (q (w 0x15bc4508891025e 0x22ba01bc0a7025a 0x4bc09987f7030a 0xde44880a7006e) (w 0x10143d0829b17e1 0x351a020c74107fa 0x3fe12680a785e2 0x112c224833f1e19)) (q (w 0x140c6b041858d66 0x7c40f782888403 0xa6e2868e06846b 0x1baa1adc7331755) (w 0x10cc362849b0212 0x131c70b87a10a5e 0x126e60688548213 0x1e22b7c4670852))) (q (q (w 0xbc408c86f103fe 0xe5c3b0875301fa 0x36f42b784ed0a52 0x21541fd84c705ca) (w 0x210442784670852 0x1d8407e811a80f3 0x15a41cb802d0056 0x1792015c3491bee)) (q (w 0xac03c41ff898e 0x462015c84f1082 0x46a03cc11d015a 0x14a458b80b116d2) (w 0xc003830900f2 0x4241cb87530056 0x17dc2fc81ff07f6 0x1bac37886850d8a)))) (q (q (q (w 0x1ae45968dbd05ca 0x212c354884f1082 0xefc2f34003898e 0x347a003c49d07d2) (w 0x134c2f3402b86a2 0x107420b85e680f3 0x2c634e8922815b 0x3592084c12f0fc1)) (q (w 0x214c58c811b8816 0x179a0ffc84d0b62 0x17d45438d571d5e 0x105420d85e68613) (w 0x15342a9850307d3 0x14a61ae8e668a07 0x399c2b7c3f312b5 0x22cc03c47538252))) (q (q (w 0x1e62428503150e 0x17bc64081ef1941 0x286442545038d46 0x1a7c25586da8bdf) (w 0x1c2c2f344ab85a6 0x2cb441282010db7 0x121621b8485070a 0x2d423e84a50d3d)) (q (w 0x117c2b88460816b 0x2d62ad8437016a 0x179c7c686050701 0x5cc3f280b504ae) (w 0x156c41388531c26 0x1ffc1c285c50b7e 0x12b205acb2d0b3a 0x3e3428b81010e0e)))))) (q (q (q (q (q (w 0x40621b845908ae 0x15cc42a85e90559 0x16b42dc8101146e 0x384c0b987e504ae) (w 0x214c2e288270b3a 0x2cb41c2855b0b7e 0xa040c740b5816a 0x40405a88568203)) (q (w 0x384c0b987e510d6 0x16fc2ad882710a6 0x1ffc1c28b2d0b8a 0x212205ac59d086e) (w 0x11fa05ac0b5090a 0x1c12080c7e506ee 0x344224173873e 0x1224245818f908e))) (q (q (w 0x10a400386168503 0xab424384e2855b 0x10a429283a3077e 0xab47338848855b) (w 0x2122156c42907ce 0xab46ab839f919a 0x3ab437c837a855b 0x108c1c28b2d08af)) (q (w 0x1216156839c88b3 0xb0c252ccf310ad 0x17142df882710a6 0x215400384af0ffe) (w 0x1214161c385055a 0xab41df84e6890b 0x6f442b44ad8586 0xfe425683a308b2)))) (q (q (q (w 0xb0c42483bf095e 0x6f624280b5108e 0x211a161cc030845 0x127c422800d1246) (w 0x6f41df85e709a6 0x212c2ad859a88b3 0x2a4432e81810ac6 0x94403481b10366)) (q (w 0x1e22128c853104e 0x1b1436382430496 0x17ac50c865d0d0a 0x156c2e485928487) (w 0x213c42082431096 0xf9c1f583d307f2 0x1f8412884170fc2 0x11641f583e7082e))) (q (q (w 0x214c0de84af07f2 0xefc16182ad10aa 0x33642524243855a 0x12bc2a283e90942) (w 0x90c1568855000e 0x1fc0924243873e 0xe742438481054e 0x149412182ad000e)) (q (w 0x10642f384a3025a 0x12bc1fc8533077e 0xf9c3c184e0824b 0x149409284250746) (w 0x49615683bf000e 0x399c1538daf00a9 0x92e6d78e0480ab 0x1e41f484a300a9))))) (q (q (q (q (w 0x15142a380070a82 0x15612181251092 0x129203cc24b054d 0x12bc2698079188e) (w 0xab442a8243000e 0x23b423a40798a8e 0x215c58c8d5e824b 0x170c1f587e1024a)) (q (w 0x151403c85e7015a 0x214c0de83bf000e 0xefc161824300aa 0xb0a003c2ad00aa) (w 0xefc02a80070a82 0x34e43f04007855a 0x233442484d3015a 0x3442282ad10aa))) (q (q (w 0x1560de8007108e 0x214c1cf84d307d1 0x211c006884500aa 0x492003c1bd000e) (w 0x1e2a02ac3eb07ce 0x399413240798f26 0x347338846824b 0x1f8409e8a6e837b)) (q (w 0x2444a6824f014e 0x804703869d0bce 0x142c14087ff08fa 0x111c4eb837706e2) (w 0x27d455c80bd0d42 0x133454f8857037a 0x246006884705e2 0x1a1436282650b01)))) (q (q (q (w 0x1adc46c82e50dd6 0x6f41ae8091109a 0x27d422383411082 0x24626686a105e2) (w 0x133404882691091 0x6f627584808123 0x10a414081390611 0x1984381424390aa)) (q (w 0x14742f3424b8e0a 0x10ac24142518a2e 0xab634e8482854f 0x2e42161c4eb09d1) (w 0x281a184c6390a36 0x171c12b439f8682 0x13d41fd849684af 0x1b743258841170e))) (q (q (w 0x13ac1ae8482884b 0x2e74215852d070e 0x7ec212886f097a 0x2d642148c9b0aca) (w 0x18b438a44258b72 0x1c441ee838688b3 0x2c4223ac4f507f6 0x212c4eb84250d16)) (q (w 0x1b407144259656 0x2d6c09681310fc2 0x52c2b481fb170e 0xf244268557175a) (w 0x4043f283ad077a 0x32b4067833f06b2 0x121c7ca845f08ba 0x21042128845086e)))))))) (q (q (q (q (q (w 0x2cac214884b0b72 0x38e36e86b50c96 0x38c42481130485 0x192c36e884b0b72) (w 0xd0c1f4854881c7 0x10a41408d570a16 0x301c5cb41018e5e 0x1b3c5c8863b0ffe)) (q (w 0x10a428f81138e5e 0x3252098c0e310ae 0x100c4d681df16b2 0x4cc297853307ae) (w 0x12bc7ca884513ae 0x215c08088490262 0x212c2dc884101c6 0x38e32586dd1656))) (q (q (w 0xe1c1c6804d06dd 0x13d41fd852c8203 0x1544003854c8263 0x90e7248854800f) (w 0xdbe26f8a6101c5 0x942242c9ef0fc1 0x946243843706de 0x345c1288cef10a9)) (q (w 0x215c0f28487086e 0x248c424425199c2 0x1a128c43704a2 0x263c22e436f8272) (w 0x6f4257835d092f 0x4cc2058c690a66 0x214c05a8487086e 0x3a2c42440b584a2)))) (q (q (q (w 0x13642f340b5816a 0x3b3c5c18328837b 0x127e0f8832884a3 0x12864b58ae3182d) (w 0x30920dac6a10369 0x1cbc61644a38daa 0x301c1198990894b 0x6f2256c6cf0e52)) (q (w 0x8cc32341bd89a6 0x156c2e4893089c3 0xfc1e4835689c7 0xc5e1ea8316807f) (w 0xf5621984351ead 0x1ab44e786890e19 0x151635c85888a83 0x11643658221134d))) (q (q (w 0x1b0c27b8beb191a 0xaa415a45478d7a 0x11f4240869d06ba 0xdec1f78c1a8553) (w 0x21e401188588ad3 0x156c0ba8abe8ae3 0x29e411982b48b13 0x353c2cb42338332)) (q (w 0x170e21f80170ab6 0x9dc16582ab053d 0x236c14b8abe8597 0x1a54008855b0172) (w 0x165205cc43f0876 0x2dc05c82cb0b86 0xa6449240b98ab6 0xb443a680d111b6))))) (q (q (w 0x156c05c869f05a6 0x3442c440b984ee 0x5d42ba82110546 0x9dc2ad819903d6) (w 0x4605c801d0022 0x1c842ba860709c1 0xac434f81eb0532 0x9dc05b8233056a)) (w 0x165c1f880b9003a 0x462ad80110b2a 0x5d42ba82110545 0x16f)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,68915413108903683971055668),(2,67),(3,77379554490087313092378676),(4,1148557009375469775),(5,98967322140813),(6,6980034645),(8,8560329707621383839891),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,657604719426961424),(17,16980287575),(20,163),(21,8449622214436684669076),(25,4169432590551452295176),(27,139649050722388),(29,57180846399558),(31,14228693133),(32,20771540473459822509276703501272006660),(36,468400752277356549),(40,123709555146900),(42,77380661294731738014687439),(60,119989724969925424771072070),(61,8781695141208057888974),(64,38387674926352963211771949),(67,9372085527155850346583),(68,15101190279),(69,10805035061),(70,9445881515600565166270),(72,6641390878618246881332),(75,127558852722851),(76,2150170653798176453410861072367660),(77,508967238281003105),(81,8707894651364685815941),(83,8389001233),(85,636377653311096785366848798888),(86,8302016732799110881332),(87,9408924972660920434886),(88,15101255859),(90,118211795648564),(91,70126147164347284642439316),(92,8560329707621786755219),(96,1148519066962272343),(99,6789194548878142374023),(108,8117526774614708363397),(110,69823015288879),(111,876630),(113,9335137994165380874292),(115,69827377897573),(124,7969822201690503389317),(127,8388943889),(128,98531291680774055686422596),(129,9224371956933029675195),(131,554003234286264407),(132,98965710602273),(135,51130847756321),(137,77078356138423477673033780),(138,55614941629327478018850879),(141,508967238012510249),(144,1035941177349095608),(145,4685981960860659916841),(146,20771540473461334662842051450836107308),(149,8191336257911895769230),(152,69825498677327),(154,53330340814865),(159,15089819494550180372486),(160,4685981958661636546622),(161,126458267345030),(162,17114652841),(163,950360688592978068),(165,4353900032388126859332),(166,9408839394920540651680),(167,127558718431395),(170,17614319690372888063741565640026431525),(173,810716660591591531),(176,522474738158051333),(177,5922750837791199965689772211765252),(178,10773348923201055662084),(179,10773348927599370608644),(185,9335178530961012564030),(189,810742502202318980),(190,1026915284316102788),(191,1026919682631049348),(194,633901773564567340621071032340),(195,563017030140862524),(196,17614360203194986091019809019274780693),(198,4280135550448905371693),(199,963886880570277940),(205,131948576833633),(207,1035923583082487942),(209,6789072919245294575648),(210,69826572460119),(211,828761845627920469),(218,69827377856572),(220,990909030104334517),(221,64877494984771),(222,8302030245798761365556),(223,279807395833728110513388732462),(224,80273342496881),(225,140754603163873),(227,468429893161099300),(232,572019281995980887),(234,16979255381),(235,4649056922773817245740),(239,3837377681477190844452),(240,1148557009174143191),(241,12685050031),(242,14899929301),(243,68010268698602297154076817),(244,6241632277),(245,102266259734690),(252,572024230804684847),(255,72544035489869415301152809),(256,123709756735703),(263,12013183029),(266,117109263073320),(271,14647097636781151133702),(275,631425893818020033223885963426),(277,1013431976379195590),(280,67103352950413652873314438),(281,1044962122512351407),(282,29140346839060),(289,1135028614212870196),(293,9335178533711067709628),(296,1000293939491269061230945730592),(298,21103746043025966528323443807335579714),(299,1085494519158989007),(301,8892168410377017901201),(306,279808000370424893023302664236),(307,4280059002999605207060),(308,7584096348),(309,131953274978448),(310,131956429430928),(314,62128917020713),(320,1013429225250422836),(324,32988905898004),(328,9445872508951536042172),(333,68010047315149914058571908),(339,122060220710995),(340,549710667369923732533521743975),(342,122060220711091),(347,6678514081137014407303),(350,69219342083160667550154861),(353,14966071381),(354,1135026966690889852),(355,8302021240249244057760),(356,8302025743848468381841),(358,8302025743848468627616),(362,563017031214342189),(363,508967237542346793),(366,53332421566496),(368,13429788191944442880044),(370,68727262117947),(377,88255274455431388676268036),(388,1148557009375387855),(390,140200551743650),(391,13429734148748914237484),(395,4353900032387388678223),(397,72846082666527504676823176),(399,626473225859204689792445423649),(400,563013732679721037),(403,1040455223410622626),(406,80273342496835),(408,4612194985665198686249),(409,572019281996005463),(410,9298154428528594690252),(411,887298196832829572),(412,896305396087570564),(413,950348591616016516),(414,124804368744580),(417,9408979012007554146520),(419,4685981960860726591535),(422,1148550411634647206),(423,11953940565911115702276),(427,116561924366468),(428,125358017388676),(429,77077913376038260135559344),(435,5704810549),(438,72846230123373860933148820),(439,9445746397715736461364),(441,125906229469332),(444,126458200178887),(445,117661570228358),(446,126457663250566),(447,7342335626572550955046),(448,1085497268072390852),(450,126455917649972),(457,125906229469331),(458,3557105681),(459,15053020595190753755202),(461,923326993851793540),(462,138553499295956),(463,522470888793849933),(464,932334193106534532),(466,4686036006805034360880),(467,986377388634980484),(468,564555063856147134707543736340),(469,77078319285477623713235134),(472,2555846084784015570761246197710914),(477,109414159106183),(480,1044961022799651021),(486,66800826099900788803485832),(490,18777495591306578706251749383349805062),(495,38387453479846891496267846),(497,1842030525603495980),(498,69826572378191),(500,8892344073304956895284),(502,567044849533374728412867756124),(507,64080337249461892902092932),(512,508962288934658065),(516,828750302299693191),(520,4169432590551452295173),(530,626470506071560215876713750580),(531,572019281996062790),(532,139102583685172),(544,981902380739747986),(550,50583239688212),(555,9408924972111030304974),(556,906210496653208166023113195598),(557,631416522428826782064926539846),(564,122106193763037307189280812),(565,131953475788852),(567,51682885550102),(570,38387896309800398572085316),(571,68725181481013),(572,140203839586356),(573,722992045481162557936541990952),(578,6641476438214268321824),(585,2353021977261412141439708679012358),(586,563017031416061997),(587,66498890031626623465947206),(589,1135006068654194740),(591,34088954470432),(592,6788973838407178182750),(593,77380661375804228358594766),(594,1148557009375371469),(595,8892267504412428337297),(596,468400752277372935),(597,9372081020809457844379),(598,9445881522747390787746),(613,7423676388583081296061342224465980),(616,16980295843),(624,1144046262788145343),(625,1139537714687090857),(626,76775645027646455489609894),(628,6510329941),(640,311992929939422362203222278210),(641,572019281996062765),(657,1139543211977121952),(660,15101255751),(661,77379554490088964776173728),(667,9335178524913900683425),(672,563012079385419817),(674,17047404663),(675,21104030011616605038841566175724806188),(684,1080943079432986656),(686,15436906723),(688,563000536660934676),(692,9408965495159814340742),(693,57177356402705),(694,4280131071041889673301),(695,15436669071),(696,68175560081475),(703,35667481111223211886567503),(716,9335034403677772824780),(722,4280131070491999150116),(743,2150173131189928875084352686768172),(744,5192923313018499665892159938781252),(747,508963938873499696),(750,77379554463065167384281233),(752,53330475032593),(753,6510256181),(754,6510313552),(755,981897982156111924),(759,68915413108917429611495476),(762,9445872500154771898583),(765,13429788193594314358860),(766,13429734148748914294828),(767,262472306053458114634320543810),(768,307042076882518952194490089516),(774,963869836059918422),(778,139104395993301),(780,1135039063399170220),(783,14228553845),(784,72845971783376340041998478),(789,88860401641707632199393320),(791,13503584177088541343790),(792,68726725247036),(801,572019281593229374),(802,170160459558590289102537251372722829803526),(803,1144046262788145326),(804,117110136520868),(806,8302003196159423725700),(808,4649079464411789738028),(810,6571810230749138825169522901172273),(819,4706091006520444934059429586460754),(820,2576175536713622981926657091674158),(821,38387527320871879890714665),(822,6510190624),(823,131406136795343),(825,119688268350342552749457440),(827,1013428123457339524),(828,9445746396616225054880),(829,171521921191263944284595012889902859173910),(831,9335137992517053178016),(832,56631157776406),(833,69825297104947),(870,1148557008301646014),(875,959370087072440498),(876,124259512541371),(877,4645228938148338070026940874915892),(881,8302012231942960496709),(886,9335133494965008302268),(887,972895729361166471),(890,14295670946),(891,981901280825409620),(892,1148550411634647175),(902,4612208465124576829481),(907,69826371108926),(908,8412688192243149996164),(925,1130522268155240510),(927,1769950938648330244),(928,1787965337157812228),(929,563017029805318204),(930,1751958533056086060),(931,968354193227153521),(932,1143996227424780340),(933,1842008532686258180),(936,99515802632276),(937,8486515705882772750496),(938,7932829615108083712095),(939,8523395679932774629508),(940,626473221911560921771516698656),(941,69827176415294),(942,72543998542330376241881105),(946,3219749),(947,1040457421158785193),(949,3350821),(951,122604070346862),(952,127558852477103),(954,3350823),(955,1769972931565568044),(956,14352044320389790793794),(957,1783483730447679532),(958,14499618272979467206722),(959,1819512527466643500),(960,120960709206197),(962,37783470270965980770877486),(963,14794766178158820032578),(965,97926828761958442332684358),(966,69825901322327),(967,1482900),(969,3252549),(970,3318085),(974,14942340130748496445506),(975,166077403523392643218638004635030149021740),(976,14610298737421724516418),(977,224307217989731),(978,633902378359568160582387876014),(981,5152328797761643523429053203087534),(982,139103254085719),(983,68723033915428),(985,105015844151461),(986,80273342496875),(988,756685010740740136),(989,1026900988382969956),(990,954843394345042004),(992,127558852591779),(995,139653412798569),(996,1031441426817859781),(997,1134987379439861884),(998,1143994578694602878),(999,972894630654484501),(1001,1080944183911415920),(1002,963850593599782998),(1003,1035908187637710950),(1004,1008886589873487968),(1005,1148557009375518910),(1006,563012082606710829),(1009,68723637919792),(1010,810728206269186100),(1014,1139543212379906212),(1016,17114833121),(1020,122056529264703),(1022,508963937866604583),(1025,1031448572636569773),(1026,563000534983155732),(1027,4685981958661636636759),(1028,9335178463333262827537),(1029,8855509139100794634438),(1031,490949539357368390),(1033,37783285817035493674246214),(1034,963850594338021462),(1035,963863238788849750),(1036,12349464742),(1037,63777379221557),(1038,8892371092702020051106),(1039,572010484829118496),(1040,4353900032388327923744),(1045,37783211962496406251806761),(1052,51133398310982),(1057,468422194566078471),(1064,9371959419221404950654),(1069,8892375604550803497156),(1071,3837377668281373466665),(1073,19275956037725488262696618093675855876),(1075,19275956037725488262696618095085256710),(1076,563012079989465129),(1078,8389304373),(1080,3557163040),(1081,563012082606710825),(1083,563017031214735420),(1085,70126220694607953212260484),(1087,77380144857964065217847501),(1093,4686036009552672604239),(1101,1085493419445690537),(1108,563013729055580196),(1112,7315234848),(1113,77380144799408472895103136),(1114,626467786025566774630070681732),(1118,1044962122512515238),(1119,1148550411231920273),(1123,139649252049001),(1124,4353900032388126547975),(1128,140204713058535),(1132,68727060791341),(1133,12752191669),(1134,572025880072405054),(1137,69825297276990),(1138,68725584339004),(1139,125906699329705),(1140,9372026980363983642793),(1141,572024230469492798),(1142,1153061708313116883),(1143,9408852910117267865652),(1144,1013432525396541492),(1145,51682885394454),(1149,572025879938170940),(1150,14631198875),(1151,626470506182461410585037144232),(1153,123709555146888),(1154,4353927054535982620742),(1155,990910679573217461),(1156,3020234784),(1159,977373484559269928),(1160,1148557009375428796),(1162,12819202210),(1163,508967237945262128),(1164,17114267814),(1165,140198471221390),(1166,31435797989182994966487072),(1167,17114267826),(1168,572025880072536158),(1169,15101255890),(1170,8560320698774942154901),(1172,1153061709319864508),(1175,69827377872958),(1177,101167015526432),(1179,1153061709319733421),(1181,262470492037476332793191841836),(1182,101167016517767),(1183,959370087072440467),(1185,47834460618772),(1186,891805644482478215),(1187,14905541230839514701856),(1188,140202229817554),(1190,12415565864),(1192,104465954103465),(1193,4280113056093489889316),(1194,12684083248),(1198,572022030372397118),(1199,77380587593335931865440464),(1200,14161477798),(1201,127005942497449),(1203,1148557008301629628),(1205,572019281996005438),(1206,1144045712428294318),(1208,15053034108739421585474),(1212,69827377766453),(1214,563012082607030332),(1216,954842291477291049),(1217,1017933926738911410),(1220,13540387581146570522690),(1221,2271904730338006202848682145497134),(1222,743151116342337574),(1224,1153061709319880926),(1225,32039670540121858879045636),(1226,2150190453584585897409895756611588),(1227,76171182117838041390874820),(1228,1139514621721690274),(1231,68727664967772),(1232,623994323909329235074650570885),(1233,4538421519069932724260),(1234,572010484829143110),(1238,3984965149814021595204),(1239,8892375605650314879142),(1241,137454121795771),(1243,3837377660034230853670),(1246,69827377856604),(1247,77078356138423477673042082),(1248,53332018872373),(1249,53330340872209),(1250,727944410248868926824579923974),(1251,62128917282848),(1252,9445818464106941382829),(1253,1148555905367113890),(1254,68723033899040),(1255,563017031416160301),(1256,55531511914578),(1258,414377898519330836),(1259,1026919676791791668),(1260,563000536660877332),(1261,314473646569920896649327657004),(1265,127008962560169),(1266,103366442524836),(1267,8523413691030668935335),(1268,140202162667718),(1271,53332488224785),(1272,13503584177088541343783),(1273,4612194982366663966773),(1274,68725651431484),(1275,563000536661000252),(1276,563013732344225877),(1277,508962288934977606),(1279,828761849185280148),(1281,887291047993581650),(1284,53332018872340),(1285,53332622876704),(1286,1148555359906652350),(1287,140203706245310),(1288,887272904441110610),(1289,1153061709319880894),(1290,1008923424519667808),(1291,8560320698775009263749),(1293,140204511707358),(1294,454892702174330888),(1299,137454121820307),(1301,88517196365904),(1302,508966138500743209),(1304,55531042127892),(1306,113260906021007),(1309,531486885349703759),(1310,101167217803412),(1311,172883050861813887459961357100005980274694),(1312,9445746397715198877729),(1314,544758907138607916221928480809),(1315,68010194893611054185111712),(1317,68727664713781),(1319,8449437547607555735699),(1320,68725315903541),(1323,572024230469492830),(1324,4026867729),(1326,56630687973398),(1327,118761685827731),(1329,35667148993257142550298631),(1332,4353927054535982620710),(1333,69827377668149),(1334,69827377668156),(1335,972865490375549061),(1336,109413756452999),(1337,1144046262788087982),(1338,314470321470415540720478142508),(1339,4353900032387120152614),(1340,1071984270167023791),(1341,1035943925121351814),(1342,972878685790273671),(1343,563017029469773901),(1345,38387933203293494263472198),(1346,77380144799411771631329440),(1347,77380144799408473029337248),(1348,1148519071996018850),(1350,118759605141637),(1353,9335178533710396661980),(1355,5192923313021008769871601545658436),(1357,56631627538470),(1358,8818075149170713051206),(1359,69827377725500),(1360,4353900032387388325910),(1361,549710364953677121268910669862),(1362,69827377741886),(1364,6788973845004180791383),(1365,468430992404308006),(1366,68725315903508),(1367,16913170549),(1368,9445872513900143747260),(1369,8855473099851636269140),(1370,959359089606967336),(1371,1044962122310688903),(1374,572025879736934494),(1376,1022418282630906004),(1377,118211795779765),(1378,130303671771268),(1379,1148541614534877382),(1384,127005942497415),(1385,4353927054535982506022),(1386,15369412741),(1389,12349513903),(1390,9335183005970720981154),(1391,1148541614534877394),(1392,12349390911),(1393,12348547111),(1394,4685981960860727042096),(1395,131951059410985),(1396,8523849813),(1400,56631627399206),(1401,77380661434328480975593634),(1402,55617155535884687716221063),(1403,2353021977261412141442458062061574),(1405,9335065929974743187604),(1406,9445746396616224137249),(1408,9445881516150320627874),(1412,1148557009174143166),(1414,2089141),(1415,56631157776466),(1416,55531847458898),(1417,15302557813),(1418,1035926876180766772),(1419,119990241451739539201769476),(1420,8855473082259450224692),(1421,1144039658134085701),(1423,139653278580841),(1424,125358553505876),(1425,7785354754356472332420),(1426,16913301621),(1427,9408924968811891458255),(1430,125356406022196),(1431,138553766936681),(1432,572013783833829438),(1435,454896551270432809),(1437,846777897163571333),(1438,508963939007627272),(1439,465521072037195040879723323460),(1440,382843355748802580),(1441,1153061709319749822),(1444,138003206561990),(1445,62126433837088),(1447,9408911456363406213310),(1448,39216871107069651019518920144064970920),(1449,53332018855968),(1450,307042076661112988414421516332),(1451,262463237744553761983627837444),(1452,522470889196527684),(1453,69825498669088),(1454,572010485097603104),(1456,1085493417432424617),(1457,15436906601),(1459,12752068743),(1460,12645793054724),(1461,9445881522749269713084),(1462,1144034165945630846),(1464,959382182504931349),(1466,138546250604604),(1467,572025879736918076),(1469,68727262240860),(1470,563013731270230075),(1471,572024230804594735),(1474,5192893616968061177324143782051902),(1475,307042983687519092713074475052),(1476,1044962122311188615),(1478,2271892347914856037619194541916176),(1481,140754603188446),(1483,1148557009375445182),(1485,563013731270107168),(1487,563007134804615245),(1488,4353900032388126400519),(1490,1144040764491153513),(1491,59380540940324),(1492,4353900032388126990415),(1496,9408979020803646857378),(1499,8523595835),(1500,76473450461726243993059496),(1503,8523309088),(1505,4686004472809871794208),(1507,69827377455136),(1508,108312969494662),(1511,1026940575633997924),(1512,77078319285472674971369662),(1513,60480052568102),(1514,4538430527368699109414),(1515,127006345150599),(1516,29140078297108),(1517,563003285440069692),(1521,698225990771489792647470661644),(1523,32039855016569794759639046),(1525,69826371084375),(1526,2271899778577775274351287710793772),(1527,9445818460806795624557),(1529,9408924972660920434854),(1530,1819512527466668073),(1531,69822142816288),(1532,1085495069049110703),(1533,1148557009375109293),(1534,981902380337037398),(1535,21103766325432849875462237062840041516),(1536,522468140417458244),(1542,8389402718),(1544,122408425186410819356295234),(1545,119688342092277903713206338),(1546,1004420928631717972),(1547,4685981958661636603942),(1548,121502545199136),(1551,6789217039383924539477),(1554,77380661420845722727334094),(1555,1144052860663341242),(1556,1013429776952729733),(1565,1148557008368713915),(1567,4353900032388126875727),(1568,14462814868921438027822),(1569,10847149425138585632807),(1570,119859586490514),(1573,68727664902197),(1574,131407277514886),(1575,101166613807143),(1577,123154966773793),(1579,9335178533710866424028),(1580,9335065929974743072916),(1581,9445872513900143747292),(1582,468429892288561160),(1587,6778708053),(1588,62128917299232),(1589,16108011625),(1592,1035946675981140102),(1593,118759605018759),(1595,15436415081),(1596,1148520720860758178),(1599,8191336258459906752654),(1600,572019282331623472),(1601,67102983902949884982067334),(1602,8892375604550803300525),(1603,56826302738915410263638101),(1604,131952670482472),(1605,1085497268072390820),(1606,572025878461734974),(1607,118761685950662),(1608,9445818464107209556049),(1609,9445818464103182475345),(1611,10810269458237556883522),(1614,9445872506202488479932),(1615,55531511914516),(1617,436899747497435168),(1618,522469789684899860),(1619,105016045478050),(1620,68725181661252),(1621,1126026915805282482),(1625,6510329948),(1626,69825498636373),(1629,15302156393),(1630,7010591474116767162388),(1631,77380661420846272550281435),(1632,1013430876733325493),(1633,123709958054086),(1636,3557179412),(1637,8449626711987856973988),(1638,8302034753247283642513),(1640,9335137992517187502225),(1641,81921401331762),(1642,563000534513369133),(1643,1031427680908943508),(1644,9445881521099398504670),(1646,6510067772),(1647,8389115936),(1648,17114521813),(1649,1148557009375502556),(1650,9445881516149313994914),(1651,626468994619173821209320996958),(1652,131957436235919),(1653,101165003055240),(1654,9445881516150522241214),(1656,1148550411231887568),(1658,5704687666),(1662,9335137994716412084412),(1663,70126147096801536703266948),(1664,140202833797318),(1665,12349464745),(1666,9408879933364501004454),(1667,463926291520200745),(1669,6789217039383924580437),(1670,62126568153129),(1673,633902378470176563582182523068),(1675,118761685926095),(1676,101166412365969),(1677,972894631594926228),(1678,34087612186641),(1681,70126147164364328817426564),(1685,8892344050210917433480),(1686,986407079945396372),(1687,4161142801),(1690,138003609223383),(1691,4161241105),(1692,8389533713),(1693,68725986951200),(1694,572025879736934462),(1697,118209647952019),(1698,77380661308244735987212496),(1700,77380144857966262831538351),(1701,98966851813428),(1704,309519165997544756919495245870),(1705,5704802357),(1706,522450546083667988),(1707,9335065932723052249140),(1708,8560329705974331154566),(1711,62129789796369),(1712,122060489294039),(1713,63775231590436),(1714,508967238012370985),(1715,1062977070777794597),(1716,1076417492459176023),(1717,62128916963369),(1718,128108541542441),(1719,12818587701),(1720,851277648030400656),(1723,14698610903),(1725,9335137996365679403184),(1726,12349390995),(1728,9445818456959444779153),(1730,68726725247029),(1731,17114218662),(1732,12818284592),(1733,522473088689184773),(1734,9445818460806795092077),(1735,9335061429123894853728),(1737,32988906012692),(1738,8597223168829962453044),(1741,1126026365982359730),(1743,495453140528414807),(1744,60480052568151),(1745,1148557008368713906),(1747,1324083581899038729),(1748,1837537923642941517),(1750,127554691563655),(1751,116560313360519),(1752,311992929976338370547801489474),(1753,121502545084448),(1754,572019281996062807),(1755,972878686729797779),(1756,53332488618001),(1757,6510313489),(1758,8389402641),(1759,16107995241),(1760,131951059804241),(1762,20605326119329653072614739004164243522),(1763,563017031415988269),(1764,17114243238),(1765,999917878961578119),(1766,9298172442926566744188),(1767,1013431972284997774),(1768,2576128491667288936085707345477676),(1769,55530706485316),(1770,7010591467518422188040),(1771,563013732343971899),(1772,1022438075987951764),(1775,123153758814260),(1776,1071984270166655142),(1777,130857387729065),(1778,1134986279256858705),(1780,8892402627796626940069),(1781,1319590975911280644),(1783,32038674249289998237229062),(1784,508967238012510256),(1785,1008926177124515936),(1786,262470492037476332790507159556),(1788,122060287959187),(1790,1153060608667254963),(1791,17047535735),(1792,1482927),(1793,14161494171),(1794,8191327264454791561351),(1797,38387896309805347112812623),(1798,531476438915366991),(1799,69824827506767),(1808,1556661),(1810,12752068774),(1811,9408915964910768808070),(1812,4353900032388126728239),(1813,77078245453459833969164448),(1814,3837377660034230853640),(1815,1071984270166999175),(1816,140754602934456),(1817,572019281391763503),(1818,574468258824014915266424414372),(1819,38387748713329811161399358),(1821,126457663250599),(1822,3136216737647807332357),(1824,7342632901535245418628),(1825,69826908110907),(1827,2535563671855448907461402672087084),(1828,14832099453),(1829,15503630505),(1830,71335183677961894102401192),(1831,3557064724),(1832,55528894308372),(1833,36876591452319023966339091),(1834,70126147164368727669645445),(1835,68726725189692),(1836,4612208486565724725284),(1837,277331515939669825596911108140),(1839,8389115952),(1840,1576329145255452749),(1841,262470492037476332790842802182),(1842,68727262249019),(1843,15101255878),(1844,981897982156013608),(1845,1148541065248735328),(1847,468400752277233669),(1848,999917878961963174),(1850,55531041890324),(1851,68726255476821),(1852,108862792409223),(1854,531488534885449778),(1855,6510051376),(1856,12349513894),(1858,4021858607171692167176),(1859,2109623158496576760461501847879684),(1860,2150190453584401461496005454520324),(1861,15101255893),(1862,29140078370836),(1863,140754602959032),(1864,11946811558),(1865,12645591728132),(1867,891803995416363143),(1868,160630891567252740476532354771047632150532),(1869,262463237744567271133242507268),(1870,468429889603969032),(1871,572024230804856911),(1874,62128917225504),(1875,62126568210473),(1876,563013732344258651),(1877,563013732343963701),(1878,1148550411634647238),(1879,77380144799410672119685280),(1882,2150158270771006118243477641109550),(1884,62126568210477),(1885,508967238012370989),(1887,436895898468458528),(1888,2292174755704676234238832587186220),(1889,262474119626695511910847709250),(1892,37783433390990833404936269),(1893,57180980633668),(1894,108308875436111),(1895,1819524075560099884),(1897,8191336255711127683214),(1899,76473007717346079250292900),(1900,140204713058526),(1902,468418346409451527),(1905,68727664771132),(1906,727944410248868925175312482327),(1907,1080990366486569012),(1908,631419243951253386574278500514),(1909,554006529867948068),(1910,68915413068368538411614260),(1911,1085469776657326242),(1912,594283460661206683534526627986),(1914,222108462850094),(1918,1153061709319626942),(1921,851279296895164548),(1923,1026919682362122292),(1924,1080962877890568244),(1925,65894242622850078675615876),(1927,5839167529),(1928,8892407130847169839230),(1932,77380661434356521609183406),(1934,62129789829200),(1937,314468809833471633322033012780),(1943,2150158270771006118239079124811820),(1944,131956831748201),(1945,105016045502636),(1947,168798831569560898580547595256961442349097),(1948,15503605935),(1949,38387564205351728073662512),(1951,1148545463832322223),(1952,9408965509455546138784),(1954,436900847075975229),(1955,69827377872990),(1956,9408979020803177095330),(1957,140199276650658),(1958,12349513876),(1964,77380587593326032837787810),(1965,16845881510),(1966,4169459613796068098093),(1967,15302197353),(1969,16107503721),(1970,116562259910788),(1973,15235268792),(1975,1035953270701236276),(1977,1085494518151979170),(1978,1085494515132022871),(1982,572024230805119023),(1983,999912929481719953),(1984,1013423728363831441),(1985,9335065932723455115348),(1986,9335083949870810767524),(1989,168799330070611756824142206481096799272996),(1990,1031444175731146949),(1993,468418896635412488),(1996,2150175606465544500002193808932908),(1998,8301890615515527913607),(1999,67294560868462422296364261772089245700),(2001,92368641335345)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4405b823303d5 0x9dc2ad801d0172 0x5d449280b68023 0x29c200ec2770ab6) (w 0x156c0ce85970572 0x3c3c3dc40b984ee 0x2e443d87bd0faa 0x2e60148ad50022)) (q (w 0x10e47c6885b0035 0xdec15a82d10d3e 0x32140f582770b22 0x2e404b855b17f2) (w 0xae44f340d18c6a 0x6742ad81790676 0x15dc50b8336852f 0x165c0ce82970533))) (q (q (w 0x156c642801101a2 0xa62068c0b9012e 0x164c0ce833902f2 0x25c008855b0b2a) (w 0x7043e942978172 0xb4614c81790597 0x5d405b84550aed 0x29cc390830d0d3e)) (q (w 0x6742cb8233056a 0x4413b855b05a2 0x34414b80b9012e 0x2f245614097852e) (w 0x156c04b80110532 0xddc5c440b78052 0xbec31a86188173 0xd4c1518575002a)))) (q (q (q (w 0x156c19b80431792 0x1ad43aa87108087 0x1f4c34f8f110d82 0x5e43a3839b0676) (w 0x7ac4c180430aee 0x1f040cc861b003a 0x4413b85970b26 0x156c04b80b9016e)) (q (w 0x26bc37986188087 0x10f40f5869f0332 0xd4c15180151306 0x5e42bb8575124a) (w 0x4413b801d0672 0xdc42ad80b9016e 0x348a008c0970086 0x440098149029e))) (q (q (w 0x156c04b80b9016e 0x4e26689bc8023 0x2b4200ec4df0e09 0xb2a021c2770572) (w 0x442e3804315aa 0x10e17885608023 0x463c780cd0021 0x25e41681d5105d)) (q (w 0x2de38085430e09 0x1c041e28f031dad 0x1b3c391871d095a 0x3c0c00e40d18c1e) (w 0x166c1bb84411f0a 0xad418684e301a2 0x674008855b1b46 0x12320a7c60f0d9e))))) (q (q (q (q (w 0x89a05bc0b7003a 0x3e142bc848d078a 0xc3427180b71e06 0x1b3c008855b0626) (w 0x2c2424642278c1e 0x156c2ba8f850b16 0x1b3c05b42338c1e 0x3c0c1048ee8852f)) (q (w 0xddc1138233052e 0x82630780110ab6 0x1c0405b871b0905 0x1c6c09340b78d9e) (w 0x15e408283c50dfe 0xacc07580b71e06 0x8244f1859b01a2 0x156c0a7869d04fa))) (q (q (w 0x183c367819d0022 0x1a9c6b140b78036 0x53e1788b4a81a3 0x34442a8853104e) (w 0x3ac568826f0413 0x1c8415a40eb825a 0x34408442278d3e 0xc5415980ed1d2e)) (q (w 0x89c137819d0412 0x4260ce859b089e 0x4241e88e7904d9 0x15e40a8800b0916) (w 0x278c00d80111f1a 0xa405b819d0ab6 0x21a444f41098596 0x211c119c89d105e)))) (q (q (q (w 0x258418187230906 0x1fa2136c19d0566 0x340444e8d5f1d2e 0x1046b24297801a) (w 0xb406182870c8a 0xbac2b08e590c62 0x12fc74b87ea8083 0x1060238d5f0082)) (q (w 0x4fc0a987c5061d 0x2f6c2b08e590c62 0x10441d88ab097e 0x106002804705d6) (w 0x234c41e811b1159 0x209c08d88488533 0xa5c14c804110a6 0x3406f826d01da))) (q (q (w 0x166c30d859d0abe 0x278c2ad85970c3e 0x10600882cb033a 0x22346af8e790fcd) (w 0xa405b81090082 0x166c30d85970b3a 0x106165819d0ab6 0x7ac186827d17ad)) (q (w 0x166c32080410c26 0xb2c00d819d0ab6 0x3e342b940418052 0x42663c81ea81db) (w 0x22344698a511139 0x414075891a8237 0x440a8817b03ba 0x10402e8029016e)))))) (q (q (q (q (q (w 0x3d6c1d540eb8596 0x15dc309858b061a 0x3e3424580eb0af2 0x2dc00d819d0ab6) (w 0x3ae16580410052 0x15d40a880d10501 0x9bc13e81eb0c26 0x165411380110ab6)) (q (w 0x6c0ce855b1e7e 0x3ac24684410052 0xb2c0208f6306ee 0x2234434888e81a3) (w 0x14ec3934105905a 0x8ca113cf5b0e5a 0x3d8c1408105001a 0x89c1818011091a))) (q (q (w 0x3ac24680d10b16 0xddc01480b7033a 0x36b2020c2cb0082 0x2de2e48f4b02da) (w 0x10616580290082 0x34618a85130255 0x23f448d812d0411 0x67402e8d8704de)) (q (w 0xa405b801102a2 0xf1438240eb8596 0x3c0c07586cf116a 0xa405b80110ab6) (w 0x15d4165801b0c26 0x156c165801b0c26 0x6740148f3f0212 0x2d4406d40eb8596)))) (q (q (q (w 0x3c404f83cf0792 0x41629f853d0a6a 0x15e401f8f65013d 0x1cf43078f85026e) (w 0x7ac11b826b020a 0x1cb4393869d04fa 0x5ec1868f5b056a 0x10400d80110ab6)) (q (w 0xa405b805d00b2 0x3ac2c582cb033a 0x3c40968558820b 0xb6410180db0142) (w 0xf141e480970dda 0x4263098351077a 0x2b9c078812d10e1 0x25c1df80db0142))) (q (q (w 0x2c00e8705031e 0x4242bc88031e06 0x104008855b0e62 0x3d8c02e805906ee) (w 0x4143098029016e 0x6747ad87270036 0x2e075858b0596 0x1c9c00580d10e79)) (q (w 0x162c0ce805d1eb6 0xb2c08281dd01d6 0xdd4682400b862a 0xd144d6401d833a) (w 0xf84248898a8083 0x1d6c389821b0c9e 0x1b745ba86b50646 0x23ec3618c4b0772))))) (q (q (q (q (w 0xe8202ec6a105d6 0x39a205bc0cf01aa 0x1eca068c4d309b2 0x4e416340eb84fa) (w 0x8641d9893a820b 0xb9419583250de2 0x19b449d41099736 0xee44c4412b977e)) (q (w 0x1a8454f86e90996 0x1bac24886c30d6a 0x2a941f086a10d86 0x27c44824209925e) (w 0x272a113c6b715e2 0x8961ad8cd9044a 0x1cb2119c7310959 0x8de3608685153a))) (q (q (w 0x355c135c3711ccd 0x804614426d8a96 0xa043ab826d052f 0x9b62df87ff0a1a) (w 0xf642fe8349070d 0xa662ed879d07ca 0xec4de83b3101d 0xf6476e87408547)) (q (w 0x10cc21a893b0532 0x1f14490846f08da 0x1dfc1f1877b1ba2 0x323411089208533) (w 0xb4626d8f82858f 0x39aa169c4db1b1d 0x14141a142fb8a26 0xc4e09d8f80861f)))) (q (q (q (w 0x1b8a1a1c6ad1d55 0x146c02a43758912 0xdde35589f880ab 0x31721d5c6bf0afd) (w 0x1abc2b643c58b72 0x536290814c8793 0x1c321e7c5d90c01 0x16a440343f18d5a)) (q (w 0x5062d481408883 0x1eaa208c5bd0821 0x1afc18b43c7878e 0x113e3568e58862f) (w 0x38da0efc34503bd 0x6ec58b44558d76 0x58635881608377 0x20aa18dc5110635))) (q (q (w 0x1acc23d44cb8d52 0xce2de803288f7 0x1952271cb7b0ce5 0x2dec08445358ca6) (w 0x14ee0d0875c8213 0x22e229ec5ad1185 0x2d8229fc8c30b42 0x230a2a1c16d1c6a)) (q (w 0x17a46b345598b4e 0xcfc2228d85089e 0x1564469456185d6 0x56e2ec815a8ab3) (w 0x34ba2b6c42d1951 0xce4756457f849a 0x2db400f801b002a 0x1ccc36a8cbe8b13))))))) (q (q (q (q (q (q (w 0xdcc501857a8b17 0x17a40da437382e2 0xdce473837305b2 0x2f3a2d0c0290619) (w 0x105420d85890b72 0x1674319858b1392 0x76e0ed87330e12 0x7240e782ab0e51)) (q (w 0x5401c86d50a0a 0x19d420a841b06ae 0x97c3038b6102da 0x16740ed8c7716c6) (w 0x144c58040398e66 0x3401c87330052 0x16fc08d40398886 0x16fc469411b8886))) (q (q (w 0x1d9c08d846a8393 0x3d8c6df8c6b03aa 0x46e006803908ce 0xe40ea856d0391) (w 0xe608d833f001a 0x21b42358a110ecd 0x13346358dbf1ec6 0x76e00a82ca8237)) (q (w 0xaae73e8ec30d21 0x7540e486a50235 0x3dd408dc42d001a 0x171441e40198032) (w 0x171441b8be68393 0x1714008882688d7 0xaac139846a8adb 0x250c224832f096e)))) (q (q (q (w 0x157c023857d0d4a 0x72444586c314fe 0x15b435c842d03aa 0x2dd41cb432f801a) (w 0x116434884f7050a 0x354c09f87d10f46 0x29fc445856d065e 0x10b435286b90d86)) (q (w 0x11c2be811b0c96 0x75400c81c90abe 0x3400c88c7001a 0x17459640198072) (w 0x15f45eb8e4b0606 0xaac13788651ebe 0x15f435285b910ca 0x13dc44586c314fe))) (q (q (w 0x2cbc2ce842d0cce 0x3d7c0ca86b903aa 0x640068039163e 0x3d7c65d8f728033) (w 0x46e08d800d08ce 0x342ce84671ab1 0x4fe08d855b0032 0x1b0c09f8a4b0ad9)) (q (w 0x20fa09fc00d0236 0x119c2e2813f1ab2 0x6401c800d0b3a 0x72209fc11b0ab6) (w 0x46c2ad84671ab2 0x4fc00c800d0b3a 0x21b41c2401983aa 0x16745b18c7706e6))))) (q (q (q (q (w 0x75429e86a5085a 0x6400680390f8e 0xe617c81b48033 0x46e44385af1059) (w 0x4fe19c833b08fd 0x6564518d071149 0x13dc0da8f7d1aa1 0xa1635c86c309f2)) (q (w 0xbe636284910dd5 0x3afa197c1d51109 0x1cd464e43738806 0xd4e1a9838088b3) (w 0x2a3407b80590535 0x16673384890272 0xa6e0ea8023110d 0x11ae20b85090a95))) (q (q (w 0x3d1a14dc29b112d 0x2a7a23fc3db07ba 0x3d1a085c10b021a 0x7aa25bc3d907ae) (w 0x3dac4a885899136 0x1a6c13e85888b87 0xabc13e85c28b13 0x20f4011882c8b87)) (q (w 0x87411085868bb7 0x14ae283852a8c03 0x38b202ac0550aa1 0x13642a946178b7a) (w 0xb1620d82c48c5b 0x247a30bc6171171 0x16ac57246358d2e 0x6465a88ac8b57)))) (q (q (q (w 0x3343e5464591ae 0x170c29f465581a6 0x208c0a283150ab2 0x72415d8645001a) (w 0x14643944145801a 0x37946dc41c98daa 0x1b43e5453f8fea 0x134c660455980e2)) (q (w 0x208c37a45c38872 0x2cc45718aaa8c8b 0x334720466789e6 0x1022339c27701a6) (w 0x10c45f34409826e 0x11262268449085e 0x2f407785590a7d 0x1a9446581310892))) (q (q (w 0x223c023801711ae 0x14346e546918c8a 0x1a44456848901ee 0x19144478145113e) (w 0x122426088ac8d23 0x223c0a2889f01ee 0x15c740469f8c8a 0x1a4615c86910d3e)) (q (w 0x13d45fb89090255 0x223a095c4e90266 0x19543c7469f8982 0x2b7a32acb0d0d22) (w 0x14fa348c489087e 0x4e409b88ad0982 0x14fe322888f0caa 0x113451883b91325)))))) (q (q (q (q (q (w 0xbc40844645868a 0x14bc29983d709da 0x1956578884a89db 0xe2a163c4f3058d) (w 0x189c73146b19f26 0x10cc1b285ad0546 0x23bc00346bf886a 0x892365c7331166)) (q (w 0x162c39583e91392 0xe1439987ff0c66 0x9946cf42258b3a 0x18c434286c50be2) (w 0x362439646e38dd6 0x1e1442682410c7e 0x1bac31886e30d82 0x1a8442088d905ca))) (q (q (w 0x211c25781bd07a6 0x214c0488845016a 0x212414080070e66 0xf744c98b10837b) (w 0x17b405a884513f6 0x10445168d6500ca 0x16dc427840b0066 0x1912019c8550852)) (q (w 0x19c03280f1017a 0x399c21443dd80c6 0x2f41d4441190aa 0xff403183dd01e2) (w 0x10441ae8387078a 0x213c1a28281027a 0x212435185b70abe 0x2d442240338066)))) (q (q (q (w 0xce42a84290066 0xea642a80b50851 0x1f841d484011089 0x1ffc19340338066) (w 0x8840aa85668753 0x21dc19186850d8a 0xcc41ec86a91bae 0x17ac5168b9f049e)) (q (w 0x210442782f10b6e 0x98412d40338066 0x96e36185ee82ab 0x1252198c03310a5) (w 0xfec29843d98d52 0x100617881b487bb 0x38e42580e30661 0x14ec3f0813d04d9))) (q (q (w 0x23fc21485c510a6 0x10a41358d5701c6 0xd4c3ab40e38342 0x179c3ff850d0c0a) (w 0x9b6244820104d6 0x9b44298f090121 0x21540d080b5108a 0x152a048c84901c6)) (q (w 0x2a7c3f084af0842 0x1c39b82f101fe 0x215c07188550272 0x1f92136c8450916) (w 0x33c34e833197ae 0xac36d830301aa 0x23c42888507154a 0x215442b826d09d6))))) (q (q (q (q (w 0x64422848b01c6 0x2464248091108e 0x3c403880ff0fc1 0x3924232426d81aa) (w 0x152c27589da86a7 0xe2426c841b06be 0x18c1a9833f06b2 0xd4e35a86c301e2)) (q (w 0x6741818f9d0569 0x3fc3f282090fc2 0x9b41a980cf05e2 0x2d44238139092a) (w 0x1b0c2be8841109e 0x212c01988530502 0x1a840d080911e0e 0x215c42480e310aa))) (q (q (w 0x1a425b8b8c8413 0x275c1e28dd31cee 0x12042f3835d075a 0x63c135850d0402) (w 0xcc1408209108a 0x2154048884b1e0e 0x2104427884901c6 0x2d6a048c1a110ae)) (q (w 0x213c071c12b0266 0x24442b88451082 0x10a4279849a8257 0x4ac104c0b5108e) (w 0x3232048c8570122 0x4ae27982b30606 0x378c6f0825b1b29 0x12fc18187130c36)))) (q (q (q (w 0x211c05a88450566 0x253435a86c30256 0x215c04888270326 0x10943b885888257) (w 0x211442b87ff0b96 0x25342148963016a 0x138212dc091104e 0xd74405848307ea)) (q (w 0x23a4205884b13f6 0x258434d825b10a6 0x2d442289630566 0x253409588550852) (w 0x4ae04888270326 0x2124048894d0751 0x39c425412b8256 0xacc40e885311d2))) (q (q (w 0x209c0c9894d0ffe 0x4ac21488550122 0x64c48c809190ae 0x1b2a095c1a1129a) (w 0x2124140825b9a96 0x211c178800286a7 0xd4c2af842910aa 0x16ec0c7803310a6)) (q (w 0xe048812b104e 0xd4e7c68ccb0bcd 0xd660f589cb1365 0x272c3038de90ae9) (w 0x115c0cc856907ce 0xd3437c85c71d5a 0x19c74943a98ab6 0x210c1ea838908e6)))))))) (q (q (q (q (q (q (q (w 0x265c3f2833f0152 0xdec1cc83d31342 0x164c2ca835d033a 0x156c4138841109e) (w 0x214c095856d031e 0xf1642386b90852 0x156c00e8f5b0ad1 0x212c1d483c50b1e)) (q (w 0x7604887ff0006 0x1cb439385050e79 0x5c007800b1eb6 0x10a42c7801d06f6) (w 0x1ffc04883a9078a 0x2632005c0031096 0xd6436a8353049e 0x209c3f2843b144e))) (q (q (w 0x15b40c783a910a6 0x6043ff80910256 0x2c2cd819d0332 0x5e001884b0ab6) (w 0x1b544e5817706a5 0xa04015401d8ffe 0xea421485e70e7a 0x7439380d50ffe)) (q (w 0x2c2cd8199002e 0x156c095856d031e 0xd4e04880031096 0xd4c21c849d08c5) (w 0x3541aa801d0e5a 0x15b40c78091002e 0x2c2cd81990256 0x5e001884b0ab6)))) (q (q (q (w 0x118c0bb84af07d9 0x1cb434a86c11396 0x1a843ff83550a42 0x1946f58166803b) (w 0x93c0d681b100ce 0x2a421d835903da 0x5c05b801d0fca 0x166c0c08199033a)) (q (w 0x1ffc1d488530016 0x215441380911082 0x15b40c7855b0852 0x2e001884b0256) (w 0x1b542f3861301d9 0x6742c687e5144e 0x5e048863f0ab6 0x212400ec13d1f39))) (q (q (w 0x357c3f282d70fc2 0x3d6c15a8a27049e 0x209c3ff8359002e 0x4ac2b6818f0ab6) (w 0x190430d80031096 0x244005863310a6 0x1a7421d8330802f 0x212c2b6818f002e)) (q (w 0x212200bc12b0006 0x195c72a840b0502 0xd542b985e90796 0x19c2c682b480cf) (w 0x156c34e84390bce 0x63c31988530c36 0x4ac001884b0ada 0x244005863f002e))))) (q (q (q (q (w 0x21242f4809a80cf 0x11840bb82810af2 0x3541aa806706b2 0x19043198853002e) (w 0x15b40c7800b0c36 0x1ffc001884b0ab6 0x1cf2001c12b0122 0x234396800b8d9e)) (q (w 0x102c6b2861b0a3e 0x214c04885c50a4a 0x5e09588270006 0x1a7439685910569) (w 0x142c6808adf0d2a 0x171400b88490502 0x4ac41380030122 0x12fc30f899e802f))) (q (q (w 0x211439587331092 0x1cb43608003016a 0x5c3ed88550c66 0xc048851f0122) (w 0x67a001c091062a 0x44c42a40178576 0x19e42b84af097e 0x2c6422a83030551)) (q (w 0x1a541ae8f4110ae 0x248c28681391cce 0x169c32586b70912 0x209a048c003109a) (w 0x161c0c08e2503fe 0x2c6442685a70d6e 0x253204dc0030c96 0x120c34e82af03fe)))) (q (q (q (w 0xb0c42440a98006 0x21342d3818f0122 0x3b0205bc4430006 0x190c0f68df1073e) (w 0xa9c181891512ba 0x210442787ff0152 0x63c04888490d4a 0x2c6472184430b4e)) (q (w 0xc42686b70c96 0xc0c04d40a9816e 0x2124054835d08aa 0x21342d3818f0122) (w 0x1f8204dc4430006 0x286c09b861b1abe 0x23439e86cf1e82 0x26c42b83150a3e))) (q (q (w 0x192c2d3818f0122 0x2462218003109a 0x26e09681370909 0x1a7448f80171b0d) (w 0x18e431d837d0906 0xdf45a740178a3e 0x1f8403f8017029a 0x19c04d81291b76)) (q (w 0x147c18a809110a6 0xdba00bc00310ae 0x19e28f87330912 0x215c03380171091) (w 0x209a00bc09110a6 0x1ce4649406781c6 0x275c21283c9070e 0x26e42487091096)))))) (q (q (q (q (q (w 0x17345b083c70a85 0xc2c48a8eef0136 0xd74221884d0ffe 0xaec681870912da) (w 0x162432a409b8006 0x26c1578e250302 0xc42687ff06ba 0x3bb204dc2bb1a06)) (q (w 0xabc48a889b0982 0x120c34e842b0d32 0x1a943ff82bb0136 0x19c4248443031e) (w 0x214c420884f1092 0x110c0c780170122 0x1cd4121854a80cf 0x80409c800707d2))) (q (q (w 0x24442980670912 0x1e221818f002e 0x13ac28684e91091 0xe14221818f000e) (w 0xc140a040078006 0x21041788333050a 0x2d42148855108e 0x5e429884d108a)) (q (w 0x7d43c580a70825 0x1de401c87910f52 0x2c546d082a31ba2 0x1c4c27c8307070a) (w 0x213c721892117d6 0x211c42686b71082 0x2d421488550d86 0x5c292864b108a)))) (q (q (q (w 0x1afa01cc003000e 0x1a04587868b1742 0x19e35b8841109e 0x1f8454d80691b4d) (w 0xfe4210878b0716 0x12bc14081390a96 0x1de447d87730f22 0x13ac27b86690f3a)) (q (w 0xe1458a82a300ce 0x21543508841109e 0x211405a88470852 0x21343138629000e) (w 0x1c00b80390006 0x13cc60640178006 0x1c10488448073 0x19c00b884880cf))) (q (q (w 0x328c1fd8108802f 0x4cc27640678a66 0x1a844238841098e 0x211405a842910aa) (w 0xc5c1cb4091800e 0xbc408485328137 0x24442440a9898e 0x122c257845c8123)) (q (w 0xcac04a87e0816f 0xfe42a582f1027a 0x2dc19f83870712 0x12bc27580910916) (w 0x211c1b2842910aa 0x16b40038845016a 0x125a04ac003109a 0x2de2d6854b07f2))))) (q (q (q (q (w 0xd9404a812d0502 0x211425780b5108e 0x16b42758091000e 0x2da04ac003109a) (w 0x2d4245884706ca 0x13ac0488007108a 0x2de0968003109a 0x215c05b82f10379)) (q (w 0x13ac0488525002e 0x4b4001884d0b5a 0x42626d8232816f 0x9043428a3b0f09) (w 0x44e19586eb0c62 0x90449d83e31b51 0x196420282648257 0x1b8451d812b0cba))) (q (q (w 0x75a095c6850d8a 0x3a2c4234141909e 0x1adc0a08601162a 0x2dc3508b9b05ca) (w 0x244275810910aa 0x1c422801710ae 0xc42685ad0ffe 0x8ac4234141812a)) (q (w 0x138a0b3c35d162a 0xca412085350f26 0x4ac37385f10282 0x1adc420884f0226) (w 0x1a845cd82e50a4a 0x1ffc0848855016e 0x59c04a884d0b5a 0x5c42b809109d6)))) (q (q (q (w 0x44e0018007108a 0x4ae10b821b0b0d 0x1adc2ab8ba9044d 0xf5c6d841418b5a) (w 0x1f142fe878b1d52 0x2e6c1f187d10282 0x1a84271879305ca 0xf8c3db8e610b5a)) (q (w 0xb942928841109e 0xca20a0c6a11736 0x50435b86010256 0x215405b81130b5a) (w 0x25442687ff0212 0x215c04884eb02ce 0xc0038845002e 0x211c0018b14812b))) (q (q (w 0x2de0038845016a 0x426245852504b5 0x42442985eb0249 0x24143438433092a) (w 0x212c7b780b708da 0x143c2f386db075a 0x213435b88410a0a 0x25400b88570006)) (q (w 0x1a8442380910916 0x211405a842910aa 0xc5422d4109800e 0x3b9c1b28b0f0d16) (w 0x211c04a801710ae 0xc42686b70212 0x44e0038845016a 0x1a2c66f830308b5))))))) (q (q (q (q (q (q (w 0x8940968365161e 0x1adc08481130d96 0x5c42b8003109a 0x211c048848b012a) (w 0x211405a842910aa 0x1cc07a4017800e 0x209c4a68b2301aa 0x211400b843b0ffe)) (q (w 0x114467f4095800e 0x4f4056854b04da 0x10e42e9853b0fc2 0x10a442a8ee70916) (w 0xcc42581a1086e 0x11b4275809510a6 0x211c215884d0d6e 0x21142458017086e))) (q (q (w 0xc58a8003000e 0x211400b8437108e 0x114c2a54033800e 0x3fc3f0813d01e2) (w 0x122c21b842910aa 0x3fc17c8b8c815b 0xe241eb83af05e2 0x13ac05680630716)) (q (w 0x213c04a85af161e 0x10ac001884d1082 0x10a442a86a1108e 0x192c2458525086e) (w 0x5c21c803307d2 0x24405b8007108a 0x14b41d986e68007 0x272c50d40078986)))) (q (q (q (w 0xce09980a8802f 0x2a2048c2131589 0xbc417c853307ae 0x2a65dc8290812b) (w 0x224a056c3a30945 0x1cd44af40b589d2 0x4262878a84816f 0x10543958ca70ce1)) (q (w 0x13745fe850f0c72 0x2a4c3018ab109aa 0x2ff2089c6cf101a 0x2ff2092c4d509ba) (w 0xcba095c5050a1e 0x9045f641418046 0x2a0c52b41679276 0x63e13b864882ef))) (q (q (w 0x67644f8145111d 0x2232056c5150159 0x132a0dec02303aa 0x6f446941ff895e) (w 0x8261398e52837b 0x225a109c2f70369 0x2202112c6b90d6e 0x6437b422790da)) (q (w 0x64443422b97fa 0x1bd40014233912e 0x96e1a1893a8487 0x6d4132c1fb0511) (w 0x1eb4449426d85ea 0x5060a088948503 0x52142c3eb0845 0x5ec302827d1306))))) (q (q (q (q (w 0x312a148ce4d03d6 0x75444942a78d12 0xb0e60889468553 0xa32142c3c30509) (w 0xa5c2a542d7854e 0x39a2197c50d052f 0x7fc5224331883a 0xcce439889e83ff)) (q (w 0x276c1a9c35f0531 0x17ac2f8816686b3 0x59e124863105ca 0x321a12dc2d504b5) (w 0xaa444142d58b6a 0x7c3a385988553 0x137426d80150036 0x19e4282833086df))) (q (q (w 0xcc609e854d0aa6 0x312a1bdcb3f0005 0x20b21c2c6a91346 0x5478543a9868a) (w 0xf16178883c875f 0x29404f820500f9 0x7c00d81da840b 0xf5636485fe83b7)) (q (w 0xf5e31f851b1321 0x1ba21d7c01b075d 0x63635682f5031a 0x40e21e85170205) (w 0xa1f3c86d1059 0x14847bf43e99676 0x154c28780d087d7 0x14142a643ed8aa2)))) (q (q (q (w 0xfb420a80d11cd2 0x17d473443ed9166 0x20b4006882e8823 0x2f1c4588dd08827) (w 0x2ffa211c3b9025e 0x2edc09788b106a6 0x7e447d83b90846 0x1b0c00182eb1896)) (q (w 0x1f7c41f848f0b86 0x106c21087331cd2 0x20dc414854b0a9a 0x3443258443121e) (w 0x148c41e86a10d72 0xa1a9c8310272 0x10ac14c8907031a 0x1b0c707847f0d1e))) (q (q (w 0x1db431544258d72 0x12ec214c77d1316 0x20f432588371052 0x10ae1d681390a46) (w 0x151a200c4250801 0x10cc54f8dc7161e 0x20a420084290856 0xeb4361864b106e)) (q (w 0x24845528305060e 0x4e4291883d0d42 0x141c41f8e690d72 0x243c1a984eb0a26) (w 0xd4e41880d10886 0xf12200c3c5153d 0x6441744258dba 0x39a426e8eae8853)))))) (q (q (q (q (q (w 0x3524393442b950e 0x147c58044518c76 0x120402f8a7a88a7 0xf7202fc47d1ce2) (w 0x4dc537447f89e2 0x125628a8d60890b 0xa24bc51d1cd1 0x3cbc146427b84f6)) (q (w 0xc94195821917b2 0x59e0b3883a8433 0x7220c6c68f0319 0x2dfc32d449b862a) (w 0x3cec19444a38c4a 0x232c011888889c3 0x13b60fd8c8089c7 0xcac62581ef1dd5))) (q (q (w 0x13c617386a71162 0xa27bc4af117d 0xa74001416982d2 0xa861508002853b) (w 0xa283c8db0005 0x35c001429f853e 0xa96152800281af 0xa06dc28301b5)) (q (w 0x34c00140cd819a 0x5be0b7800281a7 0xa15cc2b90005 0xa0c17f427784ee) (w 0xa4e149800285ff 0xa14ac2950005 0x5c4001427984f2 0x5d60ba800282e3)))) (q (q (q (w 0x5ea0bcc1790005 0xa0c0bf417b8506 0xbf617e800282ff 0xa287c9e50005) (w 0x2c34001451b9e9a 0x150e56180028a43 0xa2a3ca970005 0x2664001455193fe)) (q (w 0x162657980028ad3 0xa2c6cadb0005 0x293c00145b79582 0x179e5d880028b87) (w 0xa2f6cbfb0005 0x335c00145ef9e92 0x187e6a180028c27 0xa315c7510005))) (q (q (w 0x1e04001463b947a 0xe4e1c980028c7f 0xa321cdb70005 0x307c00140f981f2) (w 0x19561418dae8c93 0xa06cc0d90005 0x2b54001465d9c02 0x78e14181e28cd3)) (q (w 0xa33ccd0b0005 0x372400146a995ba 0x1b2e4df80028d7f 0xa1b6c36d0005) (w 0xa0c72646db91ce 0x1b9e1418bb88dc7 0x21a378c2831e65 0xa0c05540878506))))) (q (q (q (q (w 0x28e05180028157 0xa379cf590005 0x1b5c00146f59c42 0x6e60dc80028daf) (w 0xa15bc2b70005 0xa0c0ad46f7927e 0x46008800282b7 0xa054c2830151)) (q (w 0x14fc00146f99d02 0x51e0a380028a7f 0xa339c6730005 0x63c00141a7834e) (w 0x18363068002831f 0xa141c2830521 0xb5400142918f1e 0xb5624484948007))) (q (q (w 0x1c1e0658e3d0511 0x1b0c1bb8e0b04b5 0x1c2e6088abc84b7 0x3aa41608b7f1d69) (w 0x24bc0da8e0b0cb2 0x1a8435a8ec91242 0x2c395470d8d86 0xf2c2bc400b8e5a)) (q (w 0xd4434e829308c6 0x118e33e8bd48527 0x3b3a38dc2f10e85 0x4cc3ce8cdd1212) (w 0xb5e35682d68e3b 0x952390c029027d 0x2a7c4978aa50976 0x9542678a9e84ab)))) (q (q (q (w 0x2c4c4a9425585e2 0x14543924723910a 0x7540a247258daa 0x1cae05882b4828b) (w 0x3e23a1c86d0021 0x142c02a40f9827a 0x1df43d884fa80ab 0x99e359826689f7)) (q (w 0x17f23a3c1531d09 0x1bac625874d8772 0x2bf23a8c2eb0d5a 0x5440e3475d895e) (w 0xbac2b08bda8ec3 0xa823b3c4bf13b2 0x2743f4477382a2 0x15aa3c0c239049a))) (q (q (w 0x1f5420487e90b8a 0xa9437b815102f2 0x4d43f4478381ae 0x3cc09c81371126) (w 0x1e263c182d901ae 0x18c0d78ae319b9 0x4d43f4813701de 0x1e2424588930b8a)) (q (w 0x1e0c16c80d702a2 0x122c4e18892826b 0x12bc4f788928f13 0x3cc22f812d0272) (w 0x10243f4824d0f12 0x1bf4180478f8faa 0xd5405180d90422 0xa8413c827b0f1e))))))))) (q (q (q (q (q (q (q (q (w 0xb6409a85b7028e 0x186209ac0d70f06 0x3641b682110dfa 0xa4c0a383550146) (w 0x28e0b885b70542 0x227c11c80c70ad1 0x4e44498dbd0f12 0x346407780f50fd2)) (q (w 0xb6440b80a30faa 0x20bc0b886130726 0x28e06b880d026a 0x1f54204856b0fd1) (w 0xa7c0a8817904f6 0x31e2e282d9054a 0x12340448ad106f1 0x6043f48e9718e6))) (q (q (w 0x6cc0d6806300d2 0x18342e28151052a 0x31c05182d90a1e 0x31cc695848c81b3) (w 0x22743f4881500fe 0x36411c824f049a 0x28c063860d019a 0x31c36d882e818f)) (q (w 0xc0c5b340c785b2 0x8e415b40d98646 0x5c4063860d01b2 0x5c431d8393102e) (w 0x6bc13d877281b3 0x4d60778063102a 0x24403e81750af1 0x27405283f70786)))) (q (q (q (w 0x1544627813480fb 0x9dc406806d0c1a 0x225c2d78a590fd2 0x31c06c882f0022) (w 0xe6420b8204826b 0x22743fc8ea6828f 0x15e20d7c4210a72 0x6b418181511ed6)) (q (w 0x8e401f80910646 0x6040d780a5013e 0x16bc0a3837900c2 0x1e0201fc0f7112e) (w 0x1304195811d00ee 0x1fc01f88930266 0x4d407780bd0c1a 0x29643f488810cd2))) (q (q (w 0x31c06c882f0022 0x29643f481370146 0xfe06380d9105e 0x22a41a181590e99) (w 0xf14033406183a6 0x19e350882f1062 0xa0203bc4b51f31 0x10e41d7409189b6)) (q (w 0x1984506409f8876 0x5d42bd40a38392 0xc3439340c78c0e 0x20a4033883c81b3) (w 0x131c033c8310266 0x20d208ec525107a 0x5142ed41358022 0x3d7c2ad807a828f))))) (q (q (q (q (w 0xb341a9859d18ee 0x186c18184af0272 0x119c4908c8d11f6 0x20c435c81470d42) (w 0xfb203dc443121e 0x6be41f87330272 0x3034418890f00f6 0x1ee221814705e2)) (q (w 0x20fc3628cf102cd 0xf1454f83230dd6 0xb2418984af0606 0xf4c0118829106e) (w 0x3a2c41781470d42 0x33b20b3c13d082e 0x12ec79141b38e66 0x6cc41f8a9f099e))) (q (q (w 0xc9441d82470606 0xf1469c812f014e 0x8161e98829106e 0x3a2c41781470046) (w 0x1f7a0b3c1670fbe 0x6d40fc84210846 0x13ac77181390a96 0x20dc36183c500f6)) (q (w 0x51c01186b91052 0x59c0688e8b105e 0x9c6fa407b835e 0xcfc1c3838d06be) (w 0x1f7c20e809f08ba 0x34e426784bb04e6 0x11c4028289051a 0x2f42128ab501ae)))) (q (q (q (w 0xfe40688829106e 0x84604f845e835f 0x3440d78465077a 0x1ec7b181671076) (w 0x3a2c41781470d42 0x152c2898736835f 0x59c068813d0aa6 0x34e43ef8023035e)) (q (w 0x20ec745882f028e 0x1b0c1ac407b80f6 0x1ee245807a81a3 0x4720a3c04d0e95) (w 0x1ec418802308ce 0x25741108f46823b 0x1f0c5f687451822 0x1b942fe81310f7e))) (q (q (w 0x145c24b41678d6a 0x9e6670883e835f 0x1ad46648bc30431 0xba4353813316b6) (w 0x2f468d81ae84f7 0x20dc10a827b08fa 0x20bc24384371052 0x20c4099866d023a)) (q (w 0x474417827900f6 0x37bc040827680f7 0x1a241818053056a 0x1c5c0bb8181043a) (w 0x169c60b8bb714ae 0x1ec41688370d4a 0x1962040c61d0d76 0xb9c124828b03f6)))))) (q (q (q (q (q (w 0x14e0298dee823b 0x399c39582cd1c75 0x122455283030272 0x1ec4168019105e) (w 0x12fc7a2875a82ef 0x1b0c0bb8831030e 0x20b20bbc07b105a 0x248a0d7c07b09d2)) (q (w 0x6bc4188c570d2a 0x51441e882f0c06 0x15f403d882d02ee 0x59a040c0811076) (w 0x26f400382c103fa 0x1b0c46e8187097e 0x142c25640078d4a 0x1ec3fd80970e62))) (q (q (w 0x1b04266871a82ef 0x20b40bb883d184a 0x7f61cc850b00f6 0x7f420d84890a91) (w 0x39a20fec57d0a16 0x85624482d5164e 0x81424483310fbd 0x7f410a80ad1cd2)) (q (w 0x2b60bb883d0afa 0x4f424a846b1cd1 0x122409e81e70912 0x142c41e8d390fbe) (w 0x391c3628ee283cf 0x79c41d41fd9276 0x5dc05681e78e66 0x6bc4188081107e)))) (q (q (q (w 0x81603d83e68103 0x6bc41880810851 0x38ca040c07b105a 0x1cd42a741af860e) (w 0x2a411486f2842b 0xf0439a8d7b016e 0x20ba054c55b0b8e 0x1ec41680190a1a)) (q (w 0x1ccc43f8e68816f 0x95c2e386330b16 0x1ec4168019105e 0x4a4197808e8453) (w 0x2fe405c81390eae 0x1fec46e80b70606 0x95c35a85c70ab6 0x20b400c882f0912))) (q (q (w 0x23e040883500f6 0x20f439a80a90821 0x20bc12b8489011e 0x1ec41687fb0032) (w 0x20c2047c081106a 0x20b404780a989d2 0x12fc659408f80f6 0x20f4418807b105a)) (q (w 0x23c41f8ce30452 0x20b2047c081106a 0x20441a807b0e86 0x1b0431182aa816f) (w 0x3ae2124c70519ce 0x188c124893b05b2 0x6bc38b868311c6 0x152c2c783c0835f))))) (q (q (q (q (w 0xc0c28681390e56 0x8041358e690ab6 0x1b240d742498912 0x92473341af8e2a) (w 0x2edc1d6860f035e 0x20fc1008e690d6a 0x20dc0bb848904d6 0x20ec352855f1052)) (q (w 0x104c05b883d105a 0x20441a808f1ec6 0x1ec41680a900f6 0x20b43b380108103) (w 0x37c2047c83d00f6 0x1efc0fa85fb0b7e 0xd5c1d6877916aa 0x17a42b98575008a))) (q (q (w 0x102c78e40a98abe 0x20b42f1856c816f 0x15f4233810100f6 0xeb43be8799067e) (w 0x15cc3f6804506ae 0x2a405b883b0c06 0x20dc41486dd09de 0x13d4047855b00f6)) (q (w 0x7b414141af8102 0x1a1c3898ecf0022 0x30440d78527088e 0x11419f8357075a) (w 0x18dc30187ed0ae6 0x2a405b883b04ae 0x20dc35a84ef09ea 0x1a9404088290ff6)))) (q (q (q (w 0x186c36e807b105a 0x15a2022c55b011e 0x195c2f486ed0156 0x12b441d8f630816) (w 0x11441f86330c82 0x20427587fb0c36 0x11604785250ab6 0x130422680c90021)) (q (w 0x20b42ad8573067e 0x29e40f540a980f6 0x183c73486d10206 0x164c1b880a90c22) (w 0x156c3fd808f008a 0x1c34312825a808b 0x39a2047c6b50546 0x184430781eb0db2))) (q (q (w 0x195a054c55b0ff6 0x23c27d83e107fa 0x2a441e83770642 0x20ec7b1801114f2) (w 0x119c0408829106e 0x11403d882d0d4a 0x156c2c9837106ba 0x4c41f408f8bd2)) (q (w 0x23c3018229107a 0x20c403d882d0bd2 0x12246fc4013808a 0x4c2b985751792) (w 0x114418808109d6 0x11f2009c55b1c5e 0x1b9c67e408f8912 0x195c2f486e28153))))))) (q (q (q (q (q (q (w 0x152c32383f903b2 0x357c3ef813d08d6 0x2a441d8f630912 0x13ac102883d02ee) (w 0x114418855b0102 0x4e00880130c36 0x178c41e81771061 0x4403d882d10da)) (q (w 0xc7c41e4045907e 0x122402e83230e76 0x103c6af84e10e1e 0x2a641487df1f46) (w 0x122409e82970ead 0x15f441d80450152 0x443fd84eb0b8e 0x4e009859d0102))) (q (q (w 0x20b400985e31061 0x1aa009c01100f6 0xe1c012809306d2 0xdcc3a7844d167a) (w 0x37143bb84bd0682 0x2dc6f88d5103ea 0x20dc20584ef09ea 0x16a403d882d1052)) (q (w 0x1dda022c8350c3a 0x1ec432d865703ea 0x20dc2ff84fd080a 0x18742d484671052) (w 0x103c66687de80d7 0x24e04084eb07f2 0x7d41e7831903f9 0x1c4c049865b0cae)))) (q (q (q (w 0x20dc03583910932 0x18742d486bb1052 0x157c04080451062 0x1ec4168013106a) (w 0x195c2f48572808b 0xff4035c33f0aaa 0x174c0228ecb1752 0x16a432586bb0102)) (q (w 0x11600988350c3a 0x2a641a86bb1c85 0x118a055c8350c3a 0x102c081c4a30ffa) (w 0x20d430e85a90d76 0x187435d8102835f 0x20d42d480930207 0x2ac02281af1062))) (q (q (w 0x85c4aa40458026 0x1b0423186030e0a 0xc1c4978713107a 0x18a4022883b0d76) (w 0x5ca049c013106a 0x462055c7130d82 0x4dc09380fb0982 0x24ec0f982470fbe)) (q (w 0x20a441b831d06e6 0x39fc181807b105a 0x6041bf40fb85b2 0x1c1434a8f5b0906) (w 0x2a4055830301f6 0x2a641a85ad0d76 0x2ae1a08403070d 0x24ec099849f0649))))) (q (q (q (q (w 0x20dc241835d0156 0x20d42d684eb1052 0x13d4277807b105a 0x146a07dc6950e1e) (w 0x74c23d894d0ce6 0x2ac608876901f6 0x20dc34a848306ba 0x16b427588290ff6)) (q (w 0x5cc03d882d106a 0x13bc27580a90e1e 0x32413340a989ea 0x2042af80a88157) (w 0x4c41a85ad0126 0x24e022883b0c06 0x32467a868f0309 0x3ee2448d348153))) (q (q (w 0x13ac04988311526 0x116022883b0102 0x1ec41684cd0801 0x118a022c045107a) (w 0x24e35d8b7f042e 0x46625884bd0a01 0x20dc28083c505f1 0x20b441e86ab1052)) (q (w 0xe44019417380f6 0x20f40b981858d56 0x11423380811052 0x20ea0b9c07b105a) (w 0x20fc0b98ce304d2 0x20a441b8119008a 0x20b402284670102 0x1ac765411980f6)))) (q (q (q (w 0x3cc42e986b71476 0x4c41a8ce31076 0x2041f08045107e 0x1792035c11907f6) (w 0xfec035883d097e 0x1ae03d882d0232 0x20fc03580ad1061 0x79c0098835008a)) (q (w 0x20fc035883102ee 0x12fc0334013808a 0x51404b80191062 0x1ec4168013105e) (w 0x1ec021882c8027 0xcea021c013095e 0x38142f4857902f2 0x4e4318833f0d32))) (q (q (w 0x142c34889f71292 0x12242128a9f107e 0x1fec4368043017a 0x644178013095e) (w 0x152021c07b105a 0xc0c192812d0912 0x6441786cd0e62 0x20ea022c07b105a)) (q (w 0x17741ae873508aa 0xc9409787df1cce 0x20b400c882f0912 0xc0c3a9405580f6) (w 0x142441a8c7700aa 0x11441f8019105e 0x11603d882d1cd2 0x20b400c826b105d)))))) (q (q (q (q (q (w 0x137426a8e6900f6 0x1560098043107a 0x135402a81390089 0x10c41e801309ba) (w 0x122433781e0808b 0x64661882e80ab 0x17a033c07b105a 0x122403383710572)) (q (w 0x39a4284804505d2 0x10c41e84dd09aa 0x1ec4168019105e 0x18a449740438026) (w 0x120a022cecf0efe 0xd0464b405f887e 0xc60188165085e 0x17f429682410bad))) (q (q (w 0x1d143bc87c507f6 0x16740b287630ed6 0x1d9c227839f1b0a 0x61c34386c50d8e) (w 0x32c17586ab0abe 0x1a2466a406793b2 0x19e175818700ce 0x59a035c6b70269)) (q (w 0x371c0c280450e16 0x1b0c54f89bd0262 0xe72040c6ab05ca 0x1ec02180130dba) (w 0x180c2288568812f 0x102c41d872f1562 0x1fec099853307f2 0x10c4188013095e)))) (q (q (q (w 0x25e04b883d0d9e 0x2b606482e904cd 0x12bc04b807b105a 0x87c22440978026) (w 0x4c401840cb8d66 0x99c0fb89c1089a 0x20a441b80c913aa 0x20c400984af0abe)) (q (w 0x20fc03d882d0086 0x2dfc1944031812e 0x20dc0998ecf1dea 0x1a1c018806b05da) (w 0x10bc22683410f3a 0x12bc09888371412 0x20b402188310026 0x20a404b883f00f6))) (q (q (w 0x3f4099811680d7 0x3b3c66e40fd83a6 0x1d7c03580fd022f 0x10bc1a087870f3a) (w 0x20dc504844d0862 0x4c25781311052 0x25c41f80431062 0x146a009c07b105a)) (q (w 0xc400980bd129a 0x2f6c2b1844e8027 0xc625f82eb1b0a 0x1b2460084910e21) (w 0x195c32d8241037e 0x1d2a021c6af1c86 0x9c32281630186 0x1d942aa81c70aca))))) (q (q (q (q (w 0x4043cc879b0b26 0x10c30d861d106a 0xe341c3804d06ba 0x20b43578829106e) (w 0x20cc2da846700f6 0x143466640278026 0x1362fa842a8087 0x104c035c0131ebd)) (q (w 0x27da04bc46700f6 0x17bc41e83c5099a 0x1abc3fd883f1036 0x20cc1d48097105e) (w 0x30e03d882d0026 0x20f424481390099 0x1ec41680c315d2 0x2e1a026c097105e))) (q (q (w 0x77c5ac81fb0066 0x10429983fb0806 0x1abc41483a900d6 0x20b426080131066) (w 0x192c019c13300f6 0x13401988308083 0x10441840338c96 0xf14536883e8083)) (q (w 0x20b439a8733107a 0xce020803300f6 0x1ec41684c104d1 0x25f2020c0331076) (w 0x4c419883d078a 0x20f426680331076 0xdba026c07b105a 0x1cc418784ad00aa)))) (q (q (q (w 0x13441d87fb0a16 0x10441880330912 0xa02ac097105e 0x177425786fb129a) (w 0x103c3ef813d199a 0xf4c284802707f2 0x122402685d51076 0xcc1d486af1036)) (q (w 0x1ec41680131066 0x25c41780411062 0xe02a883f0d6a 0x9a035c4d506dd) (w 0x20bc2078d5f0c46 0x20cc1d4883b012e 0x322403d80130baa 0x15441f86b50066))) (q (q (w 0x20bc2948386804f 0xea40208831012e 0x4c41980331912 0xfe4021401380f6) (w 0x1ac01387df0026 0x104418804d0006 0xcc41d8097105e 0x4e2e284a88007)) (q (w 0xd141bd85d10a8d 0xce05e8cc8804f 0x357a020c0d70521 0x78c38140438c3a) (w 0x3742026c6cf1e32 0x2af47648e43060e 0x1b0c4e7861d1a7a 0x1e845c6807880ab)))))))) (q (q (q (q (q (q (w 0x189c27c83de80d7 0x3bd408b4079896e 0x25e0cb8e9080f7 0x23aa061c24f0359) (w 0x355207ec61d08c6 0x40616f82e5088a 0x51a08cc5a30791 0x961c68387004a)) (q (w 0x228209ac4c70d3d 0x165a0a3c89103aa 0x7fa0b1c5951c4e 0x7543f441678b7a) (w 0x88c15a41738fce 0x19c42e681551ae2 0x19fc5fe841b10fe 0x1c5438883030c36))) (q (q (w 0x37f436086d10da6 0x2284301880d18b6 0x44e39a81130a8a 0x19c4054863d0ad1) (w 0x49420a832b0472 0xb6439a8603101a 0x854275811282ab 0x1b4433f8bfd0836)) (q (w 0x22040aa811398b6 0x44a0aac5230e6a 0x2ac2b441138e6a 0x105409787e9094e) (w 0x44c25784dd024a 0x20340aa85231102 0xfa089c13905b2 0x1cd405481258572)))) (q (q (q (w 0x180c08984591102 0x32473a88948227 0x55608985231102 0xae4013858d0ad1) (w 0x185444087350b72 0x203408988950d46 0x206a013c13902aa 0xa0aac3450d46)) (q (w 0x69c4514177839e 0xc2e188a282f3 0xa0c2c5c50b72 0x2744448417182e2) (w 0x65e54f89f51176 0x22444468ab31be1 0x1ef42dd800c835f 0x170400641c78f76))) (q (q (w 0x77e2d3800c839f 0xa0f1c7c70019 0x72c001406f80de 0x79e0ac83848397) (w 0x7de28e85171be5 0x7ee24e83cb17f9 0x7f624e84df17f9 0x1f9a102c1330fb1)) (q (w 0xac210ac7e90032 0xae4111c27700ae 0x362c0a586448453 0x22542ab83750aca) (w 0x31dc35280df007e 0xc11280190466 0x1f42758620807f 0x1a2c2aa8ab3161e))))) (q (q (q (q (w 0x2bc42c28587110a 0x221c08d86b906ca 0x60401f88810e92 0x85403f8e97128a) (w 0x3dc05e80d7025e 0x1641bc822901de 0x3c023808915a2 0xae4290812d04ee)) (q (w 0x64306400f8052 0x3dc3158489007f 0xfa02cc2b901de 0x334072862b0e42) (w 0x24546ea403f81a6 0x9dc31d855102a2 0x346400185c500fb 0x122c244812f042a))) (q (q (w 0x164031803f00a2 0xa415c812d001e 0x1c40998c52801f 0xae409680d301de) (w 0x61403e403f801e 0xa411187d900c6 0x3bc68c80030572 0xfc09787eb0572)) (q (w 0x14fa02cc00f025a 0x1f644182a915d2 0x984072c20b15e9 0x3f42b488ab0a1e) (w 0x24542d882550a7e 0x141c00181810606 0x119c49e86f9012e 0x81456888a500fa)))) (q (q (q (w 0x1fac02c80d7019a 0x9dc45388af025e 0x1415c8521025a 0x4cc01f800f0052) (w 0x24a477e81fa801f 0x1684488872f0bce 0x1b3c5b5403f89a2 0x1f6014833680b3)) (q (w 0x34204bc7331a89 0x1af45db829906ca 0x3f626387d881a3 0x46e0148487027d) (w 0x1f2c08d80230fa9 0x4fe0a285708237 0x4aa0a5c14509c5 0x14340fb412b8a16))) (q (q (w 0x7de5568144830b 0x56a0fdc59f0755 0x1ab4454415b8bbe 0x4ee09d82c8840b) (w 0x19ca111c6bd058d 0x176472d42298572 0x28e36a80a28493 0x24a12ac5d917d9)) (q (w 0xbac16b40938436 0x8de33e823684af 0x1e20fcc6c303f1 0x17c429a407986d6) (w 0x986535814484b7 0xa12ec25d0005 0x5ac001425f84be 0x5a60b4800282d7)))))) (q (q (q (q (w 0xa134c5cd0005 0x172c00142798b92 0x98e131800284f7 0xa12cc2590005) (w 0x1cc001407580ea 0x5be0b7800280e7 0xa141c2bb0005 0x64c001418b8316)) (q (w 0x5b60b680028327 0xa0dbc1b70005 0x71400141918322 0xe0e68002838b) (w 0x5f20cfc1a1033d 0x6840bd417d8342 0x15635d805482f7 0x14ea0d0c6b51709))) (q (q (w 0x19342cc41cd8c96 0xa41cd83a1074e 0x13a2149c7cb0236 0xe841d385990eaa) (w 0x46c3de80290736 0xe9c1498df30f96 0x46e014839b0742 0x1e27580070309)) (q (w 0x37cc3e684bf0101 0xcb43da8e6713d2 0xe9c1cd833b0672 0x1f32040c11b0742) (w 0x157c0404293937a 0xb2c2e387d70f7a 0xbd43a381b48103 0xb2c2e38142852b)))) (q (q (w 0x25e43e640818102 0x120c00387bc852f 0x70419687b50286 0x27a43e6839b0236) (w 0x15f435b833b0672 0x1dbc24140078abe 0x3ab42c987cd0c36 0xce408d82cb067a)) (q (w 0x1f5a040c0810676 0x15da003c081000e 0x8340bd408182e2 0x15da0e0c5770ae6) (w 0x122c3ec429984d2 0x12bc26380bd08ca 0x1f4175844f0512 0xa860b481510236)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,8560118009300832550952),(2,67),(3,8449577148749100138628),(4,1148557009375469775),(5,9408920472359358152894),(6,6980034645),(7,426017),(8,15504023604),(9,26391030841351),(10,119860593524869),(11,9408911456360654536866),(12,15100207189),(13,119860593524871),(14,1013414381776674951),(15,119860593524883),(16,657604719426961424),(17,16980287575),(18,123616502338688522714783762),(19,1139543211977130070),(20,163),(21,8449622214436684669076),(24,563005485268770869),(25,9999654962),(27,139649050722388),(28,69827377766487),(29,57180846399558),(31,631425893485929082707751125044),(32,1744948),(33,572019282063187985),(34,122106193817080503321706540),(36,468400752277356549),(38,633902378470248625024443858997),(40,123709555146900),(41,32039153918680209994088487),(42,2576175539736601699333672138367042),(44,1153061709319610556),(46,4686036000755170132021),(47,122060220711059),(48,901258131811768876678404022313),(51,4644981316286167174668517500166184),(53,1248986028123281797710471682032414700171968528),(55,9195020328),(57,9195003944),(58,9731907624),(59,262472608211071987804788867116),(60,572025879065714767),(61,14905541226990619967532),(62,108311694327940),(64,8560320698773867495464),(67,9372085527150213128245),(68,15101190279),(69,10805035061),(70,9445881515600565166270),(71,123709958054098),(72,1139532216122646624),(73,572014334193311791),(74,37783211944483659157356576),(75,77077913344507014826090704),(76,2150170653798176453410861072367660),(77,8275485593014081778220100504617026),(79,117112150016204),(81,1148550412037218494),(83,8389001233),(84,9445872508951534936117),(85,50583239622709),(86,6174711861),(87,9408924972660920434886),(88,15101255859),(90,1008923970584100949),(91,62129789829217),(92,1044962122311327879),(96,1148519066962272343),(97,508963935249285156),(99,8892375604548789968948),(101,982956431121395484359301439494),(102,10000425012),(104,1416267479901558024829593918536735382055534636),(105,10000310324),(107,14295408692),(108,9445881521099196694690),(109,954845044417790005),(110,69823015288879),(111,876630),(113,4685950429614746124329),(114,455615738150025919562897301639),(115,69827377897573),(117,105015374389413),(118,71335183677961896652873934),(124,8302007711853611884596),(125,138003810599127),(126,8264798944243613671517),(127,8388943889),(128,4612208482718038057013),(129,4685981958661636489263),(130,1013430327178862800),(131,554003234286264407),(132,77380661380305078804144288),(133,69827377242133),(135,51130847756321),(137,9335137994716412035158),(138,55614941629327478018850879),(139,14905541226990620082220),(140,59380540940373),(141,80273342496892),(142,35063018228438041597722669),(144,1035941177349095608),(145,4685981960860659916841),(146,125908443381812),(149,1148541615004549206),(152,69825498677327),(154,138552692973661),(157,1013430876934627473),(159,8322211907),(160,139103523487844),(161,126458267345030),(162,8322211925),(163,1144053407936053374),(165,8322375767),(166,1148536116372553888),(167,68727060373536),(170,6778691637),(173,8389484597),(176,57181383073797),(177,77077581330138584218648710),(178,10773348923201055662084),(179,65289853135170858488602665),(180,95118829191208),(181,95118829854760),(182,125905692565544),(183,90718635196456),(184,125905154768936),(185,1139528367697166352),(186,125905692565556),(187,8560118009300698333224),(188,68917036688109942193430580),(189,774709854475821097),(190,1026915284114505769),(191,1026915284114505781),(194,122609976574048),(195,563017030140862524),(196,17614360203194986091019809019274780693),(197,11745419304),(198,563017029201076269),(199,14295531572),(200,11208286248),(201,15503515688),(202,69521647351997886754103337),(203,9371972926716114599996),(205,131948576833633),(206,138552828133500),(207,1035923583015108649),(208,633898146602546530435076145214),(209,6789072919245294575648),(210,69826572460119),(211,828731057691598900),(215,628946083992607151607748657200),(217,1148550411231813822),(218,69827377856572),(219,128104313167912),(220,990909030104334388),(221,14647246270964298858500),(222,131949717749847),(223,279807395833728110513388732462),(224,70126147164355527891656745),(225,140754603163873),(226,6789194543930004275240),(227,68916593795120337542373417),(228,140754602909886),(229,8560118003803140194344),(230,1031386444054470673),(231,62128246136873),(232,572019281995980887),(234,16979255381),(235,4649056922773817245740),(237,131956026753228),(239,62129319895125),(240,1148557009174143191),(241,1144040757645729877),(242,14899929301),(243,4612172464368526991401),(244,6241632277),(245,102266259734690),(251,5839167508),(252,572025880072126511),(253,508963389520404559),(254,76472786333895349449113686),(255,534854476883333206077973372969),(256,123709756735703),(258,68723436593188),(260,36876591452319023966363667),(263,12013183029),(264,8117540287063529193620),(265,69827377856565),(266,1013427578130792464),(268,19275956097152051163223445301614608404),(271,14647097636781151133702),(273,572025878663061551),(274,15436791927),(275,963886876879142965),(276,109412279820340),(277,8302016735550037934284),(280,67103352950413652873314438),(281,1035951623716372582),(282,29140346839060),(283,77077212210552893074104390),(289,14295515188),(292,33853944789819433645621292),(293,9335178533711067709628),(296,1000293939491269061230945730592),(298,277331515718263861816842534956),(299,68726724927508),(300,132503030849576),(301,97927603583770077453402161),(302,97318390079528),(303,132503030833192),(304,69824827531317),(305,132503030603816),(306,490925348289355796),(307,414377898989232148),(308,132506789388328),(309,127008694264015),(310,572025875709927444),(314,62128917020713),(315,1466420),(316,128108608659496),(317,132506789404712),(320,139103255052384),(321,1515560),(322,1080995317242536077),(324,32988905898004),(328,1212468),(329,76772176598353402007486556),(330,38388006927186405009727496),(331,76772176598353402007396405),(332,8892362092100640342056),(333,139103657705574),(334,846777896962129972),(335,846777896961998900),(336,64381683211102718916591656),(337,572025879132741702),(338,846777896022474804),(339,68726724927539),(342,122060220711091),(348,1515572),(350,69219342083160667550154861),(353,2576145826152753955805151369797664),(354,76171218979794942963597436),(357,131951194325124),(360,1139534415615606868),(361,1139532216055480416),(362,140202833830103),(363,563009331076177940),(366,53332421566496),(368,13429788191944442880044),(370,68727262117947),(377,88255274455431388676268036),(380,563013731471810620),(381,140202699489376),(382,139100905906228),(383,103916332482613),(388,1148557009375387855),(390,140200551743650),(393,123708951216273),(395,468430991934496847),(397,8892344067254488539272),(403,1040455223410622626),(406,80273342496835),(407,68010194893611051030552709),(409,76170222351147474696445993),(410,9298154428528594690252),(412,896305396087570564),(413,950348591616016516),(414,124804368744580),(417,68726724976693),(419,4685981960860726591535),(422,1148550411634647206),(423,11953940565911115702276),(427,116561924366468),(429,77077913376038260135559344),(435,5704810549),(441,53332018831392),(446,126457663250566),(448,1085497268072390852),(458,3557105681),(459,15053020595190753755202),(461,923326993851793540),(464,932334193106534532),(466,4686036006805034360880),(467,986377388634980484),(472,2555846084784015570761246197710914),(477,109414159106183),(483,628946386297930151885222052014),(486,66800826099900788803485832),(487,37480722248663321169739820),(490,2576170584953502769928000296812610),(491,9445881522747994726607),(492,68727664844845),(494,53332622827552),(497,1842030525603495980),(498,69826572378191),(500,846777896961876020),(501,1148531717184946321),(504,562979093835259945),(531,572019281996062790),(544,572019281996038231),(548,35062759892945772688343046),(551,563000534983155748),(552,77380661420846272885686447),(553,9445881516149850865826),(554,4685981958661636407358),(555,9408924972111030304974),(557,631416522428826782064926539846),(564,122106193763037307189280812),(567,51682885550102),(570,38387896309800398572085316),(571,68725181481013),(572,140203839586356),(575,53332153065504),(578,118757189099653),(585,2353021977261412141439708679012358),(589,17181958363),(592,6788973838407178182750),(594,1148557009375371469),(597,9372081020809457844379),(598,9445881522747390787746),(603,69827377635407),(613,4612140932571314167849),(626,76775645027646455489609894),(628,6510329941),(630,4685981958108189401125),(632,68723033874464),(635,1148550411231305821),(641,572019281996062765),(647,103366442385460),(653,12349243444),(656,2089012),(661,9445746396066469290144),(667,9335178524913900683425),(670,138553901154409),(671,16912449588),(672,563012079385419817),(673,118211795779636),(674,17047404663),(684,1134987380178100348),(686,15436906723),(688,70126146709430938404036629),(692,1139514621251829812),(693,57177356402705),(695,15436669071),(703,4161085457),(708,77380661434328480975437876),(720,17114325164),(722,4280131070491999150116),(725,4685981960860659482665),(743,2150173131189928875084352686768172),(747,508963938873499696),(752,53330475032593),(753,6510256181),(755,9408979020803646701620),(758,1148557009375043636),(759,9408979020803176939572),(767,262472306053458114634320543810),(768,4353900032386247680047),(774,963852242866847796),(779,76170738909494743635664904),(783,118207835955252),(789,81922609545268),(790,77379554463064067940130976),(791,13503584177088541343790),(794,17114816696),(797,101166076821556),(799,120960709206068),(801,972878685320405044),(804,6788964824610048221236),(808,4649079464411789738028),(810,116558232870965),(814,1433652),(819,6788973833459308699735),(821,38387527320871879890714665),(822,6510190624),(823,131406136795343),(827,1013428123457339524),(828,6788964824610383765556),(829,171521921191263944284595012889902859173910),(832,56631157776406),(852,9335183005970116919348),(856,57179772600328),(863,17114120244),(869,77078356138423477672886324),(875,959370087072415796),(887,972895729361166471),(888,105016045436981),(890,1556532),(891,959370087072161844),(892,12349390900),(899,46733271146501),(908,8412688192243149996164),(910,2576128492271862535370161540005929),(913,68916593605952107541200932),(914,1153061708313092311),(927,1769950938648330244),(928,1787965337157812228),(932,1143996227424780340),(933,1842008532686258180),(936,110016861820450416187842604),(940,626473221911560921771516698656),(942,9445746394409080692769),(944,743151119899574357),(946,3219749),(947,8560320643241886785589),(952,127558852477103),(954,3350823),(955,1769972931565568044),(957,1783483730447679532),(959,1819512527466643500),(962,37783470270965980770877486),(963,14794766178158820032578),(965,97926828761958442332684358),(966,69825901322327),(969,3252549),(970,3318085),(974,14942340130748496445506),(975,166077403523392643218638004635030149021740),(976,14610298737421724516418),(978,633902378359568160582387876014),(983,68723033915428),(986,80273342496875),(989,1026900988382969956),(990,954843394345042004),(996,1031441426817859781),(998,1143994578694602878),(999,972894630654484501),(1002,963850593599782998),(1003,1035908187637710950),(1004,1008886589873487968),(1005,1148557009375518910),(1006,563012082606710829),(1009,68723637919792),(1014,1139543212379906212),(1016,17114833121),(1026,563000534983155732),(1028,9335178463333262827537),(1033,37783285817035493674246214),(1036,12349464742),(1039,572010484829118496),(1040,4353900032388327923744),(1052,51133398310982),(1057,468422194566078471),(1064,9371959419221404950654),(1071,3837377668281373466665),(1073,19275956037725488262696618093675855876),(1075,19275956037725488262696618095085256710),(1076,563012079989465129),(1078,8389304373),(1080,3557163040),(1081,563012082606710825),(1112,7315234848),(1113,77380144799408472895103136),(1118,1044962122512515238),(1119,1148550411231920273),(1124,4353900032388126547975),(1128,140204713058535),(1138,68725584339004),(1142,1153061708313116883),(1145,51682885394454),(1149,572025879938170940),(1150,14631198875),(1153,123709555146888),(1154,4353927054535982620742),(1156,3020234784),(1160,1148557009375428796),(1162,12819202210),(1163,508967237945262128),(1164,17114267814),(1166,31435797989182994966487072),(1167,17114267826),(1168,572025880072536158),(1175,69827377872958),(1177,101167015526432),(1179,1153061709319733421),(1181,262470492037476332793191841836),(1190,12415565864),(1200,14161477798),(1203,1148557008301629628),(1205,572019281996005438),(1208,15053034108739421585474),(1212,69827377766453),(1216,954842291477291049),(1226,2150190453584585897409895756611588),(1234,572010484829143110),(1243,3837377660034230853670),(1250,727944410248868926824579923974),(1251,62128917282848),(1252,9445818464106941382829),(1254,68723033899040),(1258,414377898519330836),(1273,4612194982366663966773),(1274,68725651431484),(1275,563000536661000252),(1285,53332622876704),(1287,140203706245310),(1289,1153061709319880894),(1290,1008923424519667808),(1293,140204511707358),(1294,454892702174330888),(1301,88517196365904),(1306,113260906021007),(1311,172883050861813887459961357100005980274694),(1312,9445746397715198877729),(1314,544758907138607916221928480809),(1315,68010194893611054185111712),(1326,56630687973398),(1327,118761685827731),(1329,35667148993257142550298631),(1332,4353927054535982620710),(1338,314470321470415540720478142508),(1339,4353900032387120152614),(1342,972878685790273671),(1348,1148519071996018850),(1350,118759605141637),(1357,56631627538470),(1359,69827377725500),(1360,4353900032387388325910),(1361,549710364953677121268910669862),(1362,69827377741886),(1364,6788973845004180791383),(1365,468430992404308006),(1367,16913170549),(1369,8855473099851636269140),(1371,1044962122310688903),(1379,1148541614534877382),(1385,4353927054535982506022),(1391,1148541614534877394),(1392,12349390911),(1403,2353021977261412141442458062061574),(1405,9335065929974743187604),(1408,9445881516150320627874),(1415,56631157776466),(1421,1144039658134085701),(1424,125358553505876),(1426,16913301621),(1427,9408924968811891458255),(1435,454896551270432809),(1440,382843355748802580),(1441,1153061709319749822),(1444,138003206561990),(1445,62126433837088),(1449,53332018855968),(1450,307042076661112988414421516332),(1451,262463237744553761983627837444),(1452,522470889196527684),(1453,69825498669088),(1454,572010485097603104),(1457,15436906601),(1460,12645793054724),(1464,959382182504931349),(1466,138546250604604),(1467,572025879736918076),(1470,563013731270230075),(1475,307042983687519092713074475052),(1481,140754603188446),(1483,1148557009375445182),(1488,4353900032388126400519),(1490,1144040764491153513),(1491,59380540940324),(1499,8523595835),(1507,69827377455136),(1512,77078319285472674971369662),(1513,60480052568102),(1515,127006345150599),(1516,29140078297108),(1517,563003285440069692),(1521,698225990771489792647470661644),(1527,9445818460806795624557),(1529,9408924972660920434854),(1530,1819512527466668073),(1531,69822142816288),(1534,981902380337037398),(1535,21103766325432849875462237062840041516),(1542,8389402718),(1544,122408425186410819356295234),(1545,119688342092277903713206338),(1546,1004420928631717972),(1548,121502545199136),(1555,1144052860663341242),(1565,1148557008368713915),(1567,4353900032388126875727),(1568,14462814868921438027822),(1569,10847149425138585632807),(1570,119859586490514),(1573,68727664902197),(1574,131407277514886),(1580,9335065929974743072916),(1587,6778708053),(1588,62128917299232),(1589,16108011625),(1592,1035946675981140102),(1599,8191336258459906752654),(1601,67102983902949884982067334),(1605,1085497268072390820),(1607,118761685950662),(1608,9445818464107209556049),(1615,55531511914516),(1618,522469789684899860),(1621,1126026915805282482),(1630,7010591474116767162388),(1633,123709958054086),(1636,3557179412),(1640,9335137992517187502225),(1641,81921401331762),(1644,9445881521099398504670),(1646,6510067772),(1647,8389115936),(1648,17114521813),(1649,1148557009375502556),(1650,9445881516149313994914),(1652,131957436235919),(1653,101165003055240),(1658,5704687666),(1664,140202833797318),(1667,463926291520200745),(1670,62126568153129),(1673,633902378470176563582182523068),(1675,118761685926095),(1677,972894631594926228),(1678,34087612186641),(1686,986407079945396372),(1691,4161241105),(1692,8389533713),(1693,68725986951200),(1704,309519165997544756919495245870),(1705,5704802357),(1706,522450546083667988),(1711,62129789796369),(1714,508967238012370985),(1716,1076417492459176023),(1717,62128916963369),(1718,128108541542441),(1719,12818587701),(1723,14698610903),(1726,12349390995),(1728,9445818456959444779153),(1730,68726725247029),(1731,17114218662),(1733,522473088689184773),(1734,9445818460806795092077),(1737,32988906012692),(1741,1126026365982359730),(1743,495453140528414807),(1744,60480052568151),(1745,1148557008368713906),(1752,311992929976338370547801489474),(1753,121502545084448),(1754,572019281996062807),(1757,6510313489),(1760,131951059804241),(1766,9298172442926566744188),(1767,1013431972284997774),(1768,2576128491667288936085707345477676),(1772,1022438075987951764),(1775,123153758814260),(1776,1071984270166655142),(1783,32038674249289998237229062),(1785,1008926177124515936),(1788,122060287959187),(1790,1153060608667254963),(1791,17047535735),(1793,14161494171),(1794,8191327264454791561351),(1797,38387896309805347112812623),(1798,531476438915366991),(1812,4353900032388126728239),(1813,77078245453459833969164448),(1816,140754602934456),(1821,126457663250599),(1825,69826908110907),(1831,3557064724),(1832,55528894308372),(1835,68726725189692),(1839,8389115952),(1842,68727262249019),(1843,15101255878),(1847,468400752277233669),(1855,6510051376),(1859,2109623158496576760461501847879684),(1860,2150190453584401461496005454520324),(1861,15101255893),(1862,29140078370836),(1863,140754602959032),(1865,12645591728132),(1868,160630891567252740476532354771047632150532),(1869,262463237744567271133242507268),(1870,468429889603969032),(1871,572024230804856911),(1874,62128917225504),(1875,62126568210473),(1878,1148550411634647238),(1885,508967238012370989),(1894,108308875436111),(1895,1819524075560099884),(1897,8191336255711127683214),(1900,140204713058526),(1905,68727664771132),(1906,727944410248868925175312482327),(1912,594283460661206683534526627986),(1914,222108462850094),(1918,1153061709319626942),(1927,5839167529),(1932,77380661434356521609183406),(1947,168798831569560898580547595256961442349097),(1948,15503605935),(1952,9408965509455546138784),(1965,16845881510),(1966,4169459613796068098093),(1973,15235268792),(1982,572024230805119023),(1989,168799330070611756824142206481096799272996),(1990,1031444175731146949),(1999,67294560868462422296364261772089245700)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2749055 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5fc2a18a9b0fa9 0x6043dd807d0542 0xa8627381b882ff 0x17a4153c2a70f5d) (w 0x5fc07680810553 0xcf408d81930fae 0x6dc1d083a702a2 0x822076c07d0292)) (q (w 0x3a244ca828b0dc2 0x17e40a187d51536 0x5646c58ba7040a 0x46c35087b5065a) (w 0x5262ab86b70afa 0x50c14180c10fa9 0x1f415081490afa 0xe9c1cd833b0dba))) (q (q (w 0x168415940c18236 0xa6414180ed02da 0x3b619e807d0596 0x5262278b710511) (w 0x181c37486c101b1 0x15e42f486650cbe 0x3b40e0814902a2 0xb2c06082e90f76)) (q (w 0x1494350833d00fa 0xa5c014833b0236 0x54415440d98236 0xb2c13482990ae6) (w 0x3b608d833d00fa 0xb2c06080af0fad 0x1f52057c339067a 0x1f341418aa90286)))) (q (q (q (w 0x46c29287d70182 0xa5a060c0ed0f76 0xb2c060827b015e 0x46c29280ed0f76) (w 0x1f3425b8218815f 0x8448f838d025e 0x9bc2fb85630976 0x95c402806300ea)) (q (w 0x2f44818289051a 0xbdc3da832d00a2 0x46c2dc86a10506 0xa405787d90916) (w 0x59a010c0ed0f76 0x8408d80af85ee 0x1a060c7d5090e 0x1f5406087bb0052))) (q (q (w 0x132c24580fc8183 0x1f5a076c11b03fe 0x1f40e085c701b2 0x36601082cb067a) (w 0xa3474681571d31 0x118417b80bd0512 0xd9406c87d90916 0x171c01487d70676)) (q (w 0xb2c3da832d0382 0x46c350833d00fa 0x30435c80210b8a 0x46c17b80ec8183) (w 0x8406087bb0b8a 0x3060328e9a8043 0x36613b82b90dad 0xe9c23083350371))))) (q (q (q (q (w 0x35c014833b0736 0x46c36e807d0042 0x3b613480808043 0x46c01086490f79) (w 0xcf407687bb129a 0x8aa076c2cb00fa 0x12fc07ec7d91cce 0x46c01087bd01da)) (q (w 0xe841d3839b0672 0x19dc3ea40ed8052 0x3b4010855f038e 0xd141788bda8287) (w 0x843de81430fb2 0x3ab414941438236 0x16bc2b987d70bd2 0x1f6400684bf0b3a))) (q (q (w 0x1eec003822b0faa 0xe9c1d080ed0286 0x46c01483390736 0x1ef419e807d0596) (w 0xc43dd407d8042 0x1f52003c11b000e 0x1f4014800718ce 0x1f32076c0210f7a)) (q (w 0x16b43eb8ead04c2 0x1f5400680ed0f76 0x1f401087bd000e 0x3f416580290672) (w 0xce41cd83a70742 0x2fca003c0210052 0x159a010c19304f6 0xa3c144868d0dca)))) (q (q (q (w 0x254297407d8d5a 0x1cc6be8006812b 0xac207ec28301db 0x644003411b8506) (w 0x1cb42c88cc28287 0x9640f5414997a2 0x3044db416784be 0x15ea060c5bd143a)) (q (w 0x67a0bfc60506a2 0xf40bd41b780fe 0xf62bc83d10416 0x5ee44f81b51141) (w 0x2a7c0dcc4bb1aa1 0x37642bc41c18426 0x8260378006838f 0x5920e0c2f70381))) (q (q (w 0x9c4102828d005a 0xb63b2877705c6 0x4820b2c1910565 0x48621b8c8f1a2e) (w 0x38ea115c07501ed 0x5bc152425987de 0x64c07e416f81a6 0xa2e1748d3684c3)) (q (w 0xacc15880eb0005 0xacc0c581ea81d7 0xa3e544830d04fa 0x45630e811508a9) (w 0x2f1c1728061001d 0xf64053806a8527 0x1f0c149804517ea 0xd943c682a30f3a)))))) (q (q (q (q (q (w 0x15403c800d0d86 0x22b435088a710c2 0x63a022c4670502 0x9540fa89cd02e2) (w 0x32420fac8611146 0x12c15f838b02ce 0xf644e2861b14ea 0xd943618a9b1b42)) (q (w 0x1ac09781f48097 0xbc40da85e90096 0x1c2439c88831022 0x1e43c683970eea) (w 0x22ac02283650546 0x1ae4453886100aa 0xa04456800d0d42 0x18ea022c5ad08ce))) (q (q (w 0x2b8402e404b82e2 0x22940c9828310c2 0x64c14186f880ab 0x11402a8045114a) (w 0x1562338281115a 0x220a076c06f01d9 0x228c2dd800d0486 0x229402a88110022)) (q (w 0x30c4554011808a 0x15e41c085c502a2 0x220a061c55b06aa 0x312c2f480c310da) (w 0xc0c15a81810d86 0x154430801100ba 0x22942338281115a 0x21b400840c3808a)))) (q (q (q (w 0x59e2338281115a 0x285421d84ab0175 0x30c00381671106 0xc0c5eb87090ab6) (w 0x2294430801100ba 0x119c14088ad008a 0xf646e880d08177 0x312c1dc85bb10e6)) (q (w 0x30e36182eb1dc6 0x93c2e083a50381 0x2ec13783f10492 0x7e41dc80c31146) (w 0x17462583051dc6 0x218402a801105d6 0x22b436186b9114e 0x4602284670502))) (q (q (w 0x220a022c07501dd 0x15605e80d703ee 0xa02ec0111bbd 0xa3a05dc19304f6) (w 0x228c134817702da 0x1d405d88a517a6 0x90411f88ab0fd6 0x204411c821b042e)) (q (w 0x1cc07740c38506 0x9bc13f8033000e 0xc0c159891f0322 0x30c4e68323025a) (w 0x6c2061c2eb0506 0x2f4467440d18b8a 0x1b5450780a30252 0x15d41a88f8d05f6))))) (q (q (q (q (w 0x160c45240a38aee 0xfac05185550ab6 0x3444180690fd6 0x1ae423382810b8a) (w 0x113a0b3c011115e 0x228c0b38151021e 0xc0c06889cd025a 0xa0445682eb0646)) (q (w 0x16ec4db416788ce 0x196424d82bc8383 0x171c2ad88ab0e7a 0x1fac1f58ad3114a) (w 0x6b4441815100d2 0x228c0b3859d001a 0x87411080d10382 0x2734191812d0606))) (q (q (w 0x17417580c30476 0x119c14088ad0d72 0x2b4a061c011115e 0xb8c6aa40d18d72) (w 0x6b61a7884282cf 0x70623983db08e1 0x2c3c01683e11881 0x4445380d11536)) (q (w 0xa0445686a10186 0x8445241f588ce 0x192c34d827703ea 0x228a010c011115e) (w 0x285454d81f50096 0xac40c98191114a 0x34441864b0042 0x22bc141828f03da)))) (q (q (q (w 0x3782010c8110022 0x12e13d86330326 0x7d60088919115d 0x7d40c08a770041) (w 0x22bc02588a506ca 0x8635c82830022 0x6040c98aa11149 0x16b4452404b8d72)) (q (w 0x3b400141f78326 0xa0c010859d03ee 0xa0405388ac8007 0x98c11c87eb08ce) (w 0x67c6c340038006 0x115c041807f0d36 0x4dc1f581290146 0x3fc3f5817f05f6))) (q (q (w 0x22bc2338281115a 0x22ba010c0030022 0x36c203fc011062a 0x17a41dc85791d9a) (w 0x116c62586eb0aaa 0x2c3c27582f9046e 0x842e388a506ca 0x1a8435c88a710c2)) (q (w 0x119c14088ad05d6 0xc2e28011115e 0x92408784f08043 0xa9c22782050772) (w 0x157c03f802102a2 0x22b4175864b0186 0x8644184670502 0x9cc1a485f916ad))))))) (q (q (q (q (q (q (w 0x217c0f38a63040a 0x21842dd8159166e 0xbac35c80c3114e 0x1fe2338281115a) (w 0xc03f80211145 0x30fc1b5878a8043 0x1e743ca88a50b8a 0x17a41dc87c31916)) (q (w 0x1bac3a881511146 0x1ebc1f88b371896 0x1a3c343868b0866 0x192c45388610042) (w 0xbac35086b90006 0x862338281115a 0x1fe0a982870f3d 0x9240cc81ed002d))) (q (q (w 0x204436f807f040a 0xc8a00bc8a50d42 0x39940a981ab03ae 0x11b42758017054e) (w 0x3ab44fb835d0992 0x22942b08633069a 0x16742dd85af1146 0xbac010800d085a)) (q (w 0x30c00888af114e 0x1a8435c80030c96 0x5e2338281115a 0x5e00b80bd0521) (w 0x59c0ac83b90491 0xa247468257100a 0xc00b805d05d6 0x22b406186a10c96)))) (q (q (q (w 0x219a001c4670502 0x1e5c1a78843021a 0x1a84453886107c6 0xbac5a585410186) (w 0x22ac2f885c1039e 0x119c14088ad0006 0xfac7c681c6802f 0x5c1388cd30936)) (q (w 0x4445786a10bd2 0xbac5a5812d0e7a 0x7343f588690606 0xa0445681cf1106) (w 0xc45585c108ce 0x12bc0ab81511146 0x8408682568043 0xbac00188ab1696))) (q (q (w 0x862338281115a 0x3b8c3c285d71c19 0x1ae417589f51b0a 0xa24737801680ff) (w 0x1fc01082a7040a 0x30c430824f0b82 0x22b417580031156 0x1f8a00bc4670502)) (q (w 0xa9c2f9820503ae 0x64c13c88bc8043 0x96c6cf835d114a 0x119c14088ad001a) (w 0x194c00188ab0c9e 0x17cc1f187970042 0x1ebc15382050d1a 0x22ac0618011114e))))) (q (q (q (q (w 0x119c14088ad0006 0x193c34286e88043 0x12c1b280d11dca 0x167413c8181114a) (w 0x1ae41418177038a 0x119c14088ad0d42 0x94c3f580750472 0xb43b680031156)) (q (w 0x30c35088a703de 0x119c14088ad05d6 0x228c00b802102a2 0x64c3d287288043) (w 0xabc15981d90d2e 0x1f8c1818283051e 0x22bc40880170042 0xc39e88ad0022))) (q (q (w 0x18ea008c4670502 0x4402a8171129a 0x3c0a740179146 0x22ac4568011002e) (w 0x4623382810006 0x7ec452819303e9 0xa0c1da86c51276 0x27cc6c28c4b0fba)) (q (w 0x229c430805d10e6 0x17ac2d98e650186 0x1a8400188ab0022 0xe2338281115a) (w 0x262008c0eb0395 0x1c4c48289211c52 0x1b0c35d855714ea 0x17e40af8566802f)))) (q (q (q (w 0x14546f940218d5a 0xa0440885ee805b 0xefc228404b915a 0x182402c86ff0ad2) (w 0x62472840558d9e 0x65459b8bd300b3 0x229445388611146 0x135c441405d85d2)) (q (w 0x7b402e8ce30152 0x1c9466c861b1602 0x1b3c14088110a2a 0x56405488a280bb) (w 0x129444180c91c9e 0xa04184805d1be6 0x12b2025c8ad0096 0x204425282d3005a))) (q (q (w 0x554451402d8612 0xa04016805d9106 0xb444180a9115a 0x37e2016c8ad0502) (w 0x3f40038a5f04b2 0x1fe037807301d2 0x5400d801f000d 0x6e26e84d5002b)) (q (w 0x12b200fc2290521 0xa41eb80998036 0x2c9c16240a38a16 0x25e24482d5012e) (w 0x9a4303825f0ce9 0x5c42bd40a79602 0x14142a740a984d2 0x20c0db40c389a6)))))) (q (q (q (q (q (w 0x294142809c8107 0x186c67489170472 0x29628f8f40813b 0x46c38f81811545) (w 0x1a6c34c85551ed6 0x15d2068c2830d6e 0x368a074c61102da 0x1a076c27f087e)) (q (w 0x5da037c06f00e6 0x29207ec207041a 0xab20a9c73d0d9e 0x247c50d8165189a) (w 0x1cf4367851f062a 0x5ac0a141558506 0x37046d940eb81d6 0x5dc101825d0e0a))) (q (q (w 0x3f436780ed01d6 0x31ac0688029051e 0x3a402e82830e7a 0x1cf463580d102aa) (w 0x4b40148283051e 0x3a94443405d80fe 0x4b402e88a51182 0x9fc037405d82a6)) (q (w 0xa0c48f80f700ff 0x178c404888c81a3 0x1234068813702e6 0x1b3c635805d0502) (w 0x5a4287405d8e7a 0x3ae066851a81a3 0x146c35f80d30285 0x174076c94d01d6)))) (q (q (q (w 0x25340c886f880bb 0x253417e80d081fb 0x76418a8f1881a3 0x1740148283051e) (w 0xa0c28f8e308287 0x19c44a415380ba 0xc600684bf0062 0x38c407b84eb1455)) (q (w 0xd94205838b00c6 0xc4443888d1102 0x56c1418c6b000a 0xc4494031833a) (w 0x54c246803100cf 0xc6290805d0286 0x17628f83150119 0x4dc30d8d5f0fd5))) (q (q (w 0x147c4558e2b0e5a 0x17ba046c0031126 0x30646fe41438052 0x1cbc5cb82af09d6) (w 0xc9416c870082a7 0xa3c30581530606 0x1cbc36780290506 0x50c2c4803e82a7)) (q (w 0x2534014872f0bda 0x14fc25f8094807f 0x1a9401885e3007e 0xfe099800d000a) (w 0x14cc27583f9014d 0x1cbc67184af09d2 0x14f2053cb630052 0x3b42ce80a70ece))))) (q (q (q (q (w 0xc401f813316c6 0x29e0ad88ca807f 0x1cb202ac0550029 0x1a4c229830d0cc2) (w 0x147c04080a9018e 0x4cc0a9408184d2 0x131c04a40a98062 0x31e0998859012b)) (q (w 0x2a4076caaf111e 0x1cbc016403f807e 0x2a6436802d915a 0x13344fb833f0101) (w 0x14fc0bc881105e2 0x224c054894d0286 0x220c45285ad001a 0x672018c031007e))) (q (q (w 0xa0c07b403f8fe2 0x144c31a8f408103 0x223a054c1390506 0x2a401841438fe2) (w 0x54e013819c8153 0x520aac2831d1d 0x56e39981b30392 0xc4054873302a9)) (q (w 0x2a639e805c8063 0x5560b3824904ad 0x13fa0afc86d0339 0x5ae36284710382) (w 0x7e014801f1a01 0x22720b8c2f11cad 0x5e60ea829b0b4e 0x2e1a0bfc13305b9)))) (q (q (q (w 0x2e9c39188b1076e 0x77c449418990b2 0x9840084195914a 0x156c05c81930506) (w 0xa0c48c40b984f2 0x19a0ccc0310326 0x1cc405141ab8bc6 0x2adc14180108147)) (q (w 0x64c2ad827902c6 0x142c398809882c7 0x1ccc00480548133 0x1562f481708013) (w 0x1b3c2f183150119 0x652046c1990b8a 0x1cf42f188ab00ba 0x20c51a405d811a))) (q (q (w 0x2940a681291eb6 0x6642858139062a 0x8bc0cf408380ba 0x2361dd872d056a) (w 0x1cc45a183031a19 0x536116819e814b 0x20c02e87f102bd 0x99c25c8b5480bb)) (q (w 0xff40648e511d1a 0x186c6b286590766 0x354c75383030016 0x6642e082e9049e) (w 0x1b74054400b8a3e 0x2a610f88628107 0xff403283630715 0x2e041800a82e3)))))))) (q (q (q (q (q (q (q (w 0x2e00585e31155 0xc540a4c1490569 0x142c04786950d3a 0x2e005805d0146) (w 0x73c00585e31125 0x144c052405d8332 0x2c02e815f0332 0x174787889c80bb)) (q (w 0x24ca005c1990016 0x93c13b82b9001e 0x2d2a02ec00b0332 0x1a5404640a3801e) (w 0x2362858adf158e 0x2e02e800b08f1 0x2c44682751105 0x1d6202ec2e90332))) (q (q (w 0x220c2e0805d001e 0x1b3c0cc888d049e 0x20c02ec00b111e 0x78433780988107) (w 0xc0c0a4808c8133 0x1a7404c888f10d2 0x122400f808f0d2a 0x20c285888d0052)) (q (w 0x9d2041c00b0332 0x664446805d05e2 0x1fc402ec00b1106 0x532046c00b111e) (w 0x3d047ad809980b6 0x2cc66440a58252 0x210c5b487410167 0x36c43c981bb069e)))) (q (q (q (w 0x19641d983fd0f42 0x123c507861b1aca 0x5262e086b90e12 0x2ce5b480b31d25) (w 0x1a3c47984bb0cf5 0xbac35c8cc9100a 0x1bac3d8816a829b 0x2fc086873f13ea)) (q (w 0x60400980b3029a 0x23f40ed82b5075a 0x273435087090292 0x21a4181887305d6) (w 0x55c02440b38d72 0x49c18985c10166 0xc0c69c87e70a26 0x22244e68869025a))) (q (q (w 0x174046852510b2 0x66444680831102 0x664446824f0016 0x28a005c5210016) (w 0x662024c54105de 0xa42f3405d8b8a 0x39fc01640838016 0x2442016c00b05d2)) (q (w 0x20c19582d91a26 0x377c29f81330e5e 0x21b4016800b0e12 0x1324124402d8a42) (w 0x1ca2041c6eb0dd2 0x2c399850b01f6 0xfc0168303011b 0x290437540a3805a))))) (q (q (q (q (w 0x1b0417880b38656 0x144c0ad81c30836 0x2c39983030d4a 0x22b2051c0a3005a) (w 0x232025c04b0e5e 0x340a9802d062a 0x28c72f802d0016 0x178c025402d80ba)) (q (w 0xe22025c00b0332 0xee412a81a906c2 0x39941728101040a 0xbac4728d53048a) (w 0x2a434288c8811b 0x8ec046877b0106 0xbac3838d53048a 0x12e436804a8107))) (q (q (w 0x1482046c30319bd 0xb8c5be404b8096 0x9c41a58f8a8147 0x56459b885f0d1a) (w 0x25e67180968153 0x2c04b84af0159 0x2e4c45c40978096 0x12c2858733012e)) (q (w 0x179c29f40978016 0x142c04b800b0052 0x44c0ce40978096 0x640058097112a) (w 0xba405440978096 0x2fba054c23b0c96 0x3ee2af81191ada 0x179c46187f50842)))) (q (q (q (w 0x8e435280290152 0x664126800b0e66 0x12c2858097005a 0x18cc476808e812f) (w 0x12c399850b012e 0x174025803f0016 0x12c00f886d007f 0x22540418124803f)) (q (w 0x226411c864b01f6 0x1ccc00c86a5044a 0x93410a8421007e 0x8cc005802d0332) (w 0x19c202ec04b003e 0x8e402e863300aa 0x854210803f0e66 0xb40cc824d003e))) (q (q (w 0x8ca01fc00b0096 0xfc2ce85af06b6 0x93400f82150842 0xb411c800b0332) (w 0x3b64076401f8096 0xb600f88830016 0xfe00f8709182a 0x1cbc2758d691425)) (q (w 0xc54005801f111e 0x13ac606801f110e 0x7c4408883005a 0x2344076402d807e) (w 0x7c005802d1106 0xb400f8142805b 0x2cc45f8980807f 0x56c375841b095e)))))) (q (q (q (q (q (w 0x144c0e183150d82 0x1ccc353803f05d6 0x7c0cc800b005a 0x2428285e6807f) (w 0x1bac27b87e68013 0x70c36082f101fe 0x223c55781990e66 0x2c016803f0012)) (q (w 0x6642e2801f0052 0x1e2a005cce10013 0xa0c090401f8f2a 0x135c00a402d890e) (w 0x12e0998094807f 0x2c9402540558d4e 0x74c12a834280bb 0x25606a80068107))) (q (q (w 0x224204bc5e31121 0x310c53440a98982 0x25c45aa8775084e 0x24c05b8ebb098a) (w 0x13040d788871566 0x31a429980a909ea 0x120a059cdff0816 0x1124275804706fa)) (q (w 0x13040648a0b0262 0x10f41d1888d11aa 0x2de353800b0336 0x2dc2058d3b0165) (w 0x14ca05bc48f0016 0xb0a06ac00b0152 0x66c241835d0076 0x354634853309d6)))) (q (q (q (w 0x22da06ac43d0816 0x13040648c9f0172 0x1405b80d5111a 0xe2c1ae805e816f) (w 0x166a02fc06300de 0x258434d848307ea 0xdc414181930236 0x235405489c681ab)) (q (w 0x35405940ed8016 0x31a42998491098e 0x2ce002800b0816 0x2cc06ac5e31119) (w 0x31a2059c0b7002a 0x66c06a80050586 0x2ce05983ad01da 0x2ffa05bc28301dd))) (q (q (w 0x3563ce86b504a2 0x99a04bc00b012d 0x32464f89d505e6 0x2d4c29380cb0002) (w 0x143ce8c130ed2 0x25c27784f506e6 0x6505846701be 0x2ec2af8189110d)) (q (w 0x7bc1a7828300be 0x3b3c05f80c5004a 0x21c419282190472 0x13ac4bc864b05d2) (w 0xe5c60987931822 0x2d6c444885909ea 0x1a9c00588910cda 0x2fc0f98be2804b))))) (q (q (q (q (w 0x86429383051d9e 0xba44388025064a 0x304427a87870ebe 0x2d6c33688591112) (w 0x9600588910d4e 0x2f6409b80bd016d 0x2d6c42c888901aa 0x1f9c03a800b1122)) (q (w 0x94298840d07f6 0x2cc000866d0c96 0xb9c48a8cbc8003 0x2012c02903da) (w 0x2e444340018266 0x42f18b210b5a 0x359432888688003 0x1e541a7847480bf))) (q (q (w 0x2cdc3e1815704aa 0xd0c1718061040a 0x130c36181d304e2 0x9f415740978966) (w 0x2ce014891503d6 0x2e620b841d0029 0xacc074818b0165 0x4f411540bb9ed6)) (q (w 0x1a7404c82b48197 0x7aa04cc56f0906 0xa42b440d58052 0x3b6014833a81d3) (w 0xc9a07dc0290d51 0xa436541018052 0x46601489148227 0x8a2090c0290635)))) (q (q (q (w 0xa467241258052 0xa6014828e8263 0x1ba04cc0990251 0x31fc04c4143819e) (w 0x12246fc82010272 0xd5a04cccc30ade 0x5dc2bd8073078e 0xc4408c825f02da)) (q (w 0x180c14182690176 0x60c04981b080e7 0x1b403880ec8127 0xac403f801080db) (w 0x46141827b0326 0x5da038c0cf0129 0x286c778825f0cc6 0x9f434b80291c62))) (q (q (w 0x64c18a82af04fe 0x1fe14189190316 0x14404ac14301ed 0x2ee24582830272) (w 0xd1a00ec01d17ad 0x16aa067cb55047a 0x93c30e81d11e6e 0x50e20f801481db)) (q (w 0x52674e8e89166d 0x6cc31c89c90b41 0x54e0f88f5c829b 0x28a0adc29b1185) (w 0x57e35381670f9e 0x24ea0b5c4331b61 0xf544b540cf819e 0xc1c7be83fd080a))))))) (q (q (q (q (q (q (w 0x40e35b85bf0206 0x5de11a84ed0511 0x14e2c080530b05 0x54e30e815302ed) (w 0x24ba0bbc6a7147d 0x9b453a893b0c02 0x16b403c878d0546 0x1a9c0b383650d6e)) (q (w 0x1a347be80528307 0x62630e86b70d12 0x2da4239816b08dd 0x8740d880130706) (w 0x17c0eb83fd080a 0x21a42a086b9000a 0x225a0b5c24f1cde 0x225a0cac8a50002))) (q (q (w 0x22ba0ccc8c50016 0x66e00488910bc6 0x67e46b800b113d 0x6a617a85f90369) (w 0x6be449800b115d 0x6c616d82711b25 0x6ce17a826505ad 0x2d6c60883dd0f39)) (q (w 0x45c0dbc1330cda 0x155c010411785d2 0x1e7476781e88043 0xa8c3c68a9f0306) (w 0xbac2d6836500f2 0x1b0c0c689a48377 0x42e0858182831b 0x28a01fc4df007d)))) (q (q (q (w 0x171435386b5012e 0x171c20a814c812f 0x1dfa0a6c73308ae 0x17140068223012e) (w 0x1a4049893a812f 0x1714151806b0106 0x56410280168107 0xa8c3ce80970106)) (q (w 0x1714006878d00f2 0x204c04d401786ca 0x3435c82490f16 0xf8c3cb83650d4e) (w 0x1f0c18b801e8107 0xec41c806104aa 0x1a9c00680a30686 0x1aa00fc3650b8a))) (q (q (w 0x8414a818d00d2 0x1e3403c82a3002e 0x5e1b285c5001a 0x1f44375862f020d) (w 0x20c1f1838f0076 0xd942e286a7003e 0x16459b4017802e 0x5e00b8d071536)) (q (w 0x7e45d800b1129 0x8644e800b11a9 0x51a01dc14b1131 0x1bc402640598012) (w 0x1860048890809b 0x1a635381b302a9 0x9e0338027113d 0xaba03cc2830201))))) (q (q (q (q (w 0x1fbc14583030162 0x20e24482830196 0x2ec440820f0561 0x225c03381930506) (w 0x24c03c80828127 0x20e1758b7680f3 0xc0c019808b016d 0x35f4159826f00de)) (q (w 0xce14181930236 0x139203cc079114a 0x9e414181930ee2 0x122c082408b8ab6) (w 0x1e405d80028127 0x25c008888c812f 0x26e03c80030032 0x119c04180870339))) (q (q (w 0x25c44280790e12 0x1e400180190136 0x6405d80608107 0x20e03c80030106) (w 0x3ca045c1630115 0x440454095812a 0x4603c84670106 0x4400180bb0465)) (q (w 0xaca008c07908ce 0x152041c2831ade 0x22e0088055800a 0x14ac45981090029) (w 0x25e399848b0272 0x15404dc0bb00cd 0x2a6c0c080828163 0x1bc275807e816f)))) (q (q (q (w 0x60413f816d1556 0xa0c041891f0052 0x8c46b80b71172 0x2c429e815b0136) (w 0x224a014c0230066 0x1fe01480550176 0x24dc17f855d1875 0x7f4125809f19c6)) (q (w 0xc0c5a18a131dfa 0x129439782e919ba 0x4dc04e40838d9e 0x31a418184eb0e5a) (w 0x1d409982e919ba 0x8420588090fd2 0x6642d685250106 0x1fc44f86cf0066))) (q (q (w 0x13204ec0291142 0x2443988967126e 0x227c04e8893004e 0xa4450803300fe) (w 0x6ec08588b08053 0xa0c554404d836a 0x1fe014808b0136 0xa0c01486670135)) (q (w 0x8c03f853d02b6 0x1d4675407f8066 0x2f6412380bd0fd2 0x14099811710e2) (w 0x1fc14188990052 0x227402187e88117 0x224c013848b0196 0x2c414180290116)))))) (q (q (q (q (q (w 0xcc03f88970b5a 0xc40f188908053 0x31a021c0330052 0xa435382eb030e) (w 0x13203fc0430d86 0x641758889000a 0xa403f801100ce 0x16b433340118086)) (q (w 0x56c021804d8506 0x3b3a03fc0110066 0x4bc1958325048e 0x101c1ff879d05d2) (w 0x18c03a838b02e6 0x16b43c6803b000a 0x10c019815b06ca 0x1d60148011033a))) (q (q (w 0x13c749815d1bdd 0x367c2c28a5d0c52 0x3324346868f04e6 0x6c41b285ad1c9e) (w 0x4e403a80ef017a 0x56c0218283044a 0x1fc140803b0066 0x460148011033a)) (q (w 0x10e0088029044d 0xa400885e31101 0x32940a985ce809f 0x45425080c907b6) (w 0x220400286a70206 0x227430e8e431132 0x10c0278283004e 0x444508225112e)))) (q (q (q (w 0xc601980290062 0xc40bc85e3004d 0x67400888810066 0x792008c0430052) (w 0x121c04a802d023e 0x4414180330002 0x3d409681a28003 0xa614186a70102)) (q (w 0x1bbc037843f18e1 0xa0c01982e90052 0x1cc455402d8022 0x6c414688a30312) (w 0x2d0401288ad068a 0x220c17480c910da 0x1e40168489090e 0xcc00586a70002))) (q (q (w 0x4423380df0506 0x224424380288003 0x9bc13f8cf500de 0x9617480110016) (w 0x6bc3fb84890195 0xc0c1928cdd025e 0x41748025055e 0x44141800b08ce)) (q (w 0x121c2d681948003 0x4423380330912 0x45a000c02d0002 0x400281331212) (w 0x119c012c0df0023 0x79468d81848053 0x8ec06e402d886e 0x3a7c1c540318002))))) (q (q (q (q (w 0x2bdc49d806506c6 0xd0434484b90062 0x33d413381b11d1a 0xb444180c906ce) (w 0x119c06f800505d2 0xa400086a70d6a 0x1fb461f88a4805b 0x382c1b188ab0716)) (q (w 0xd0425c893b0067 0xd9c13388ad05c2 0x1f1450a888310da 0x2bdc1f1804700ca) (w 0x1a2434688a302a2 0x33247288e4f0062 0x2f40d88e8d05d2 0x1a9c35a8029005a))) (q (q (w 0x119c06f8001000a 0x224405480aa8053 0x22440548266805b 0x345c68d80148087) (w 0x22bc174802d086e 0xb60148d770016 0x1a9c03880470925 0x119c06f8001000a)) (q (w 0xba402182e9017a 0x22bc01680bd0266 0x66a014c00b0052 0xa42338487004a) (w 0x24ec0328032804b 0x54425c88a3079e 0x3944456834115ee 0x1a2434682711d1a)))) (q (q (q (w 0xd9c018828904ce 0xba467a80c910da 0x435a80050d4e 0x121c0cd80251106) (w 0x9623380df0052 0x152c00a841b0e6d 0x12240058a470a9a 0x2014c50d1cce)) (q (w 0x2b4447402d872a 0x80401484af11f6 0x4e424482e91d16 0x320a014c6a7004a) (w 0x264622826b1e72 0x3c4702806d0462 0x8046fc81390002 0x1434047869d0912))) (q (q (w 0xad41f98a348067 0x37e41188c450252 0xf34042801a8087 0xd4021832f0172) (w 0x1a74019865501b6 0x3a2c6fc808f0402 0x4e473384890052 0x67a014c0250a1a)) (q (w 0x12bc042801b100a 0xd41978851079a 0x2f432a80db0086 0x23c01982010d3a) (w 0xa41748e8b1bf2 0x119c73381390a1a 0x171401284890016 0x4ec108401b8002))))))))) (q (q (q (q (q (q (q (w 0x57c05e84af06a2 0x122c35381670146 0x9e013889c804b 0x226400840298036) (w 0x20a008c01b00ce 0xba419283030fb6 0x227400888a10266 0x6c0338881113e)) (q (w 0x6c00080671ad6 0x31643e48afa8023 0x1c402381768067 0x29140a08033017a) (w 0x1ad401687e90276 0x122c44c8001000a 0xa4440889f09b6 0x6c00882e90a4a))) (q (q (w 0xcc3f888a08067 0x4600d889f0022 0x33a019c01b0356 0x99c0b883b50972) (w 0x3944746817706ce 0x33d406482e904e2 0x151401985250052 0x44221800900b2)) (q (w 0x22640008005113e 0xa602a80118036 0x892019c0af1129 0xd600d8545029a) (w 0x2f4021c02b17f9 0x133c034813b0126 0xbdc54f81f9095e 0x10842af848b0022)))) (q (q (q (w 0x19c01a802d0fd2 0xd600d889d0052 0x3604095813d1165 0x1fa401a88a10e66) (w 0xa4033848b005a 0x4019801b113a 0xa4033848b0022 0x3fc00840338036)) (q (w 0x6c423440358002 0x43425d85ff0f3a 0x2a7c1d285f10be6 0x14450817b0656) (w 0xbdc36e801b1132 0x11e000824f0022 0xfe403880930085 0xc4c052805f003a))) (q (q (w 0x12418a8513004a 0x4f4325848b1132 0xccc44a80350fd2 0x19c00886dd0002) (w 0xcc02387090036 0x11dc44040258052 0x6c00882f7004a 0x22cc06180148023)) (q (w 0x6b2012c7330212 0x2fc138874b166e 0x86449d8793018a 0x11fc11d83970f42) (w 0x29c438866d1212 0x140bf82e90266 0x8c00086a7001a 0xa6008801b00ce))))) (q (q (q (q (w 0xce45d8c8b1189 0x4344848bc70491 0x2a7c0fc84cf00d2 0x400886b90426) (w 0xc140dc403585ee 0x84c54f81f9074a 0x1ae443482f7000a 0x10e000824f0022)) (q (w 0x181422e86990079 0x400a8f8d09b2 0xd940ad403d8916 0x118419f8cab0712) (w 0x15646e78e0304fe 0x1c41858c2700c6 0x4ec2888121010a 0x6c01e80890626))) (q (q (w 0x122c09e80250126 0x8c01687f50842 0x3a1a012c0290022 0x30453180630292) (w 0x2fc347827101e2 0x5847288b37017a 0x4f401288b902b2 0x1401682e90fea)) (q (w 0x122c01180010d72 0x6c01d80110052 0x96008802311a6 0x181c11d80170065) (w 0xc0c08c832303da 0xdc0118b75000a 0x7fc01a88bb001a 0x4417b80290916)))) (q (q (q (w 0xc4c01280010d4e 0x22ec2108093007a 0x7fc01a802d0fee 0x417b80290916) (w 0x5e0148097004a 0xae0158d2d0029 0x294093801d00e2 0x4f418a83eb0a26)) (q (w 0xb401a87f311aa 0x122c0ff8017116e 0x401282f70052 0x37343168014802f) (w 0x185a012c48b0a56 0x1c407880630056 0x144c0528127003a 0xc0c18980250e6e))) (q (q (w 0x2d2c75387f5025a 0x401682e9049e 0xa424580110046 0x5aa00ec0170c96) (w 0xa429288050146 0x8c00082f716ea 0x7402186a70022 0x4c3a04025802e)) (q (w 0x9cc1fe821d0f42 0x6c4664805f03ae 0x133c087810d02ae 0x2d2c02180250976) (w 0x15040028869049e 0x7417b8b75002e 0x1a9c00880230002 0x207c03b852e8027)))))) (q (q (q (q (q (w 0xba409980311212 0x13cc5db8889000a 0x2244000801b00ce 0x4400680130012) (w 0x2e840628e92802f 0x1a3c34584351992 0x4435c8b0f0d02 0x48403186b0803b)) (q (w 0x13e4668806b05a2 0xb40b9801d09d6 0x21c11983650f1a 0x224400d80050abe) (w 0x223444788890012 0x1494008800d0026 0x10846c6401d802e 0x35b40b98da10b4a))) (q (q (w 0x564043856b0466 0x149439a801d110a 0x1a9c00d888d002e 0x4c44780090002) (w 0x47200ec011001a 0x2acc22080ed0d1a 0x157c04383e50466 0x4353801b000a)) (q (w 0x4c44780091122 0x743258011001a 0x8ca012c0170a4a 0x9444280871b6a) (w 0x223c00e80170a4a 0x4c00488910036 0xd200bc011001a 0x2444880170abe)))) (q (q (q (w 0x6e008800d0026 0xbc34782731f3d 0x2cdc03e82050efe 0x140ac81a910be) (w 0xbac37581f91112 0x4c00488910d86 0x1a9c00886b9001a 0x6a00ec0170002)) (q (w 0x5c00e88850086 0x3400980091122 0x600085c50022 0x102008cef50e39) (w 0x242403d40138002 0x414e4017836e 0x76000829e8037 0x332012c0010549))) (q (q (w 0x406940298002 0xb600082768057 0x143a017c00102e9 0x428d40318002) (w 0xd600080e88067 0xfa201dc0010bd9 0x430f403d8002 0x10e000863e8083)) (q (w 0x19e2023c0010c85 0x407d40498002 0x1560008112809f 0x1bd202fc0010e91) (w 0x437b40638002 0x19e00080d680cb 0x492034c0010df1 0x40d3406b8002))))) (q (q (q (q (w 0x1be000818e80db 0x1832038c0010a7d 0x431540738002 0x1de00082b880eb) (w 0x3a03cc00101f1 0x40b4400f8002 0x1f6000865c80f7 0x5ba03fc00101b1)) (q (w 0x407540818002 0x21600080d08107 0x2282000c00101f9 0xc0d740878012) (w 0xc401780b28113 0xbe03b807d006a 0x3c045c08d00c5 0xbe0178070811b))) (q (q (w 0xba047c6c10341 0x10640a1402f811a 0x1640ce40918142 0x19401e800680b3) (w 0xa0c033803280cb 0x2fdc00280168127 0x12c0384017801e 0x37c00b8092812b)) (q (w 0x4d41788196802f 0x2660178085111e 0xcc01880e500e9 0x1f9c09b8077005a) (w 0xb6419485e10472 0xc0c08c8099064a 0x5c007870900c6 0x64401a8064802f)))) (q (q (q (w 0x21408c82b30316 0x220a032c283005a 0x1c200bc0170026 0xb645a58b7700ca) (w 0xbc44a800f00fe 0x26625e891c80cb 0x1c415780850231 0x14352802d0096)) (q (w 0x1ec06a409b8506 0xa40208025059e 0x3b4a012c081000e 0x16c0ee80e1087a) (w 0x1c0be84810906 0xd4015806b0062 0x1f403480830066 0x26a014c02f00ee))) (q (q (w 0x5c06f800501c6 0xd403680708083 0x1dc4518001004a 0x96017807d00c6) (w 0x16c10585170121 0xc4003817d00ae 0x1c40148083007a 0xb6445587eb19be)) (q (w 0xc9411c824f049a 0x1a418180250652 0x3c016807700c6 0x5c0208025805e) (w 0xd4039801c8083 0x464159818b0322 0x1a940258071010a 0x15e42e8077005a))))))) (q (q (q (q (q (w 0x2d427a8c110021 0x15c2dd8bf70132 0x2d7444c889510ba 0x1040178893001e) (w 0x64c1584011802e 0xb4026815b002f 0xe400884670506 0x62c40c40418022)) (q (w 0xa0c0b2404d8506 0x44011807080af 0x222442c866a80b7 0x44020814500b6) (w 0x10401c80108083 0xbc0a088b88073 0x440d280388083 0x142001c0110006))) (q (q (w 0x19c001848b0506 0x3dc54682088023 0x12241418139008e 0x1a028c0030073) (w 0xac29b805b94fa 0xa40348b49006a 0x1f4019808300d6 0xa6001848900ee)) (q (w 0xc39a808f0e01 0xa601480508057 0xc2928071004e 0xce1818062804f) (w 0x366a013c08d004d 0x10fc6be804f0326 0x4042803d000e 0x6017802d0506)))) (q (q (q (w 0x3ca003c18b0069 0x13e09c848b00ce 0x46400e805700e9 0xb40ce8085006a) (w 0x13c007808b009a 0xa0c001801908ce 0x834015401d804e 0xf400d842102fa)) (q (w 0x15fc16c823902e6 0x119c00183250652 0x3c019802f0046 0x9c038802d00ee) (w 0x223200dc01d011a 0xc00c801d8026 0x112a00dc01b004e 0xc92013c4470222))) (q (q (w 0xc5528a9f0eba 0x1a2c3b0402b85e2 0xd1416c80270062 0x1fa40398044804f) (w 0xc0c12980570272 0x9c1928b4b0656 0x16fc03286a31102 0x1dc007801b0006)) (q (w 0xbc0148027912a 0x18c181802a8053 0x9a015c0030912 0x1cdc038802b005e) (w 0x6c32587090052 0x140c7218052804f 0x1ad430e85571042 0x6fc09140298036))))) (q (q (q (q (w 0xa40fd81d11c86 0x52c09f86bd1042 0x6c30e80410b66 0xa60138467001e) (w 0x56c0168283002d 0xa601384670052 0x3c12780330651 0x2212014c0290036)) (q (w 0x9c00180190022 0xa400d80e7005e 0xa400d800f029e 0x5428c80548007) (w 0x1cbc01d8131007e 0x1c08d4011894a 0xb404980590002 0x92000c00300e2))) (q (q (w 0x18404380390092 0x4141801f0126 0x32000c02f0006 0x24c0308009174a) (w 0xc017857d0002 0x231404980088003 0xa0c01680170006 0xc03040018002)) (q (w 0x5602581bc800f 0x12bc6dd84850fed 0x10dc24380430e32 0x25200bc02f0006) (w 0x1a8c00b88a10046 0xc45d88af10fa 0x5e001805f005e 0x225435180110129)))) (q (q (q (w 0x2e017800b000a 0x2c011805d00e1 0xc00280170112 0x160018061005e) (w 0x52005c0030041 0x2c45b88750d46 0x1601780051156 0xc448803700dd)) (q (w 0x2c04b80068017 0x1fa002c01d000a 0x40078b4b05b2 0x160018061000a) (w 0x13a4099866d0761 0x2c6c5ac887d119e 0x22ec2dd800d0d5e 0xbc00080050006))) (q (q (w 0x22ec2dd800d035e 0xbc0008003000a 0x1e4023805a800f 0xc0c68e87f7027a) (w 0x3c03b806300d2 0x16ec00680870912 0x400180071176 0x2401780050026)) (w 0x26 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h14 h15 h28 h32 h36 h44 h60 h64 h76 h79 h91 h96 h100 h122 h123 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u91 (R u79 (R u76 Z544 76) 79) 91)
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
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
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3989,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1103 85),Z2019,Z2778⟩,⟨⟨Z333,Z4114,Z333,Z333⟩,(R u121 Z1280 121),(R (R Z2221 u75 75) u123 123),(R u57 Z2921 57)⟩,⟨(R u79 Z657 79),(R (R Z1550 u78 78) u96 96),(R Z2408 u15 15),(R Z3206 u122 122)⟩,⟨Z936,(R u36 Z1822 36),(R Z2615 u179 179),Z3525⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4010,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1144 21),Z2057,Z2813⟩,⟨⟨Z402,Z4132,Z402,Z402⟩,(R Z1338 u122 122),(R u101 Z2310 101),(R u60 (R u57 Z2947 57) 60)⟩,⟨(R u79 Z765 79),(R (R u32 (R Z1627 u28 28) 32) u160 160),(R u79 Z2428 79),Z3252⟩,⟨Z989,(R u101 Z1894 101),(R u60 Z2649 60),Z3665⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4036,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u32 Z1191 32),Z2112,Z2850⟩,⟨⟨(R u14 Z466 14),Z4150,(R u14 Z466 14),(R u14 Z466 14)⟩,(R u21 Z1449 21),(R u14 Z2342 14),Z3105⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z1723 36),Z2472,Z3321⟩,⟨Z1033,(R u101 Z1934 101),(R u60 Z2665 60),Z3813⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4085,(R Z139 u75 75),(R Z139 u75 75)⟩,Z1224,(R Z2167 u122 122),Z2887⟩,⟨(R u76 Z604 76),(R u14 Z1506 14),Z2376,Z3167⟩,⟨Z903,(R u36 Z1771 36),Z2548,Z3449⟩,⟨(R u85 Z1065 85),(R u37 Z1972 37),(R u101 (R u85 Z2736 85) 101),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3995,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1107 85),Z2025,Z2793⟩,⟨⟨(R u79 Z344 79),Z4118,(R u79 Z344 79),(R u79 Z344 79)⟩,(R (R Z1309 u28 28) u154 154),(R u76 Z2256 76),(R u57 Z2925 57)⟩,⟨(R u14 Z674 14),(R (R Z1579 u15 15) u27 27),Z2413,Z3211⟩,⟨(R Z962 u27 27),(R (R (R u36 Z1842 36) u44 44) u164 164),(R Z2620 u179 179),Z3610⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4020,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1159 85),(R Z2063 u100 100),Z2824⟩,⟨⟨Z406,Z4136,Z406,Z406⟩,(R u91 Z1369 91),(R u101 Z2320 101),(R u57 Z2951 57)⟩,⟨(R u79 (R Z775 u75 75) 79),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2444,(R Z3260 u123 123)⟩,⟨Z1001,(R u101 Z1901 101),(R u36 Z2653 36),Z3689⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4041,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u32 Z1197 32),(R (R Z2140 u44 44) u170 170),Z2858⟩,⟨⟨(R u14 Z478 14),Z4155,(R u14 Z478 14),(R u14 Z478 14)⟩,(R Z1470 u157 157),Z2346,(R u57 Z3117 57)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z1728 36),Z2482,Z3326⟩,⟨Z1038,(R u101 Z1938 101),Z2677,Z3821⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4089,(R u36 Z160 36),(R u36 Z160 36)⟩,(R Z1232 u96 96),Z2181,Z2903⟩,⟨(R u76 Z609 76),(R u32 (R u14 Z1512 14) 32),(R Z2381 u78 78),(R (R Z3180 u64 64) u190 190)⟩,⟨Z920,(R u36 Z1775 36),(R Z2565 u178 178),Z3495⟩,⟨(R u85 Z1073 85),(R u101 Z1986 101),Z2753,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4000,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1111 85),Z2031,Z2797⟩,⟨⟨Z353,Z4123,Z353,Z353⟩,(R (R Z1314 u28 28) u154 154),(R u37 Z2278 37),(R (R u57 Z2929 57) u185 185)⟩,⟨(R u14 Z690 14),(R u91 (R u79 Z1596 79) 91),(R u79 Z2417 79),(R (R Z3232 u64 64) u191 191)⟩,⟨(R u91 Z970 91),(R u37 Z1875 37),Z2639,Z3632⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4025,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1169 85),(R u57 Z2074 57),Z2832⟩,⟨⟨(R u1 Z417 1),Z4141,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R u91 (R Z1391 u75 75) 91) u123 123),Z2330,(R u57 Z2955 57)⟩,⟨(R u14 Z792 14),(R u37 (R u1 Z1672 1) 37),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3293⟩,⟨(R (R Z1014 u28 28) u148 148),(R u37 Z1907 37),(R u36 Z2657 36),Z3752⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4045,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1201,Z2148,Z2869⟩,⟨⟨Z495,Z4161,Z495,Z495⟩,(R u85 Z1488 85),Z2350,(R u121 Z3137 121)⟩,⟨Z883,Z1755,Z2486,Z3357⟩,⟨(R u21 Z1044 21),Z1957,(R (R Z2697 u100 100) u124 124),Z3825⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4093,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u57 Z1242 57),(R (R Z2193 u44 44) u171 171),Z2909⟩,⟨(R u76 (R Z613 u75 75) 76),(R u32 (R u14 Z1516 14) 32),Z2387,(R (R Z3184 u64 64) u190 190)⟩,⟨Z924,Z1808,Z2586,Z3503⟩,⟨(R u21 Z1078 21),(R u101 Z1996 101),Z2767,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4006,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1131 21),Z2047,Z2803⟩,⟨⟨Z386,Z4127,Z386,Z386⟩,Z1328,(R u37 Z2290 37),(R u121 Z2942 121)⟩,⟨(R (R u14 Z695 14) u142 142),(R u32 Z1608 32),(R u79 Z2424 79),(R (R Z3236 u64 64) u191 191)⟩,⟨(R u91 Z980 91),(R u101 Z1889 101),(R Z2645 u123 123),Z3644⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4029,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1182,(R u121 Z2096 121),Z2840⟩,⟨⟨(R u65 Z450 65),Z4146,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u91 (R u76 Z1423 76) 91),(R u14 Z2336 14),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u79 (R u76 Z810 76) 79),(R u101 (R u65 Z1698 65) 101),Z2466,(R (R Z3313 u96 96) u124 124)⟩,⟨Z1020,(R u37 Z1913 37),(R u60 (R u36 Z2661 36) 60),Z3769⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4081,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1215,Z2158,(R (R Z2881 u64 64) u184 184)⟩,⟨Z505,Z1500,Z2366,(R u121 Z3150 121)⟩,⟨Z898,(R Z1761 u100 100),Z2511,Z3427⟩,⟨(R u85 Z1060 85),(R u37 Z1961 37),(R u37 (R u21 Z2710 21) 37),Z3871⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4099,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u121 Z1268 121),Z2207,(R u57 Z2917 57)⟩,⟨(R u76 Z617 76),(R u14 Z1520 14),Z2399,Z3199⟩,⟨Z929,(R Z1812 u100 100),(R Z2592 u122 122),Z3519⟩,⟨(R u21 Z1082 21),Z2011,Z2771,Z3981⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3990,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1104 85),(R u36 Z2022 36),Z2790⟩,⟨⟨(R u79 Z334 79),Z4115,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1288,(R (R Z2222 u75 75) u123 123),(R u57 Z2922 57)⟩,⟨(R u79 Z660 79),Z1553,Z2409,(R Z3207 u122 122)⟩,⟨Z943,(R u36 Z1825 36),(R Z2616 u179 179),Z3550⟩⟩,⟨⟨⟨Z35,Z4014,Z35,Z35⟩,(R u85 Z1156 85),(R Z2058 u100 100),Z2814⟩,⟨⟨Z403,Z4133,Z403,Z403⟩,(R Z1339 u122 122),(R u101 Z2311 101),(R u60 (R u57 Z2948 57) 60)⟩,⟨(R u79 (R Z771 u75 75) 79),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2429,Z3257⟩,⟨Z990,(R u101 Z1895 101),(R u36 Z2650 36),Z3666⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4037,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1192,Z2117,Z2851⟩,⟨⟨Z469,Z4152,Z469,Z469⟩,(R u21 Z1452 21),Z2343,(R u57 Z3106 57)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z1724 36),Z2473,Z3322⟩,⟨Z1034,(R u101 Z1935 101),(R u36 Z2666 36),Z3816⟩⟩,⟨⟨⟨Z141,Z4086,Z141,Z141⟩,Z1227,(R Z2168 u122 122),Z2890⟩,⟨(R u76 Z605 76),Z1507,(R Z2377 u78 78),Z3168⟩,⟨Z904,(R u36 Z1772 36),Z2560,Z3488⟩,⟨(R u85 Z1066 85),(R u37 Z1974 37),(R u101 (R u85 Z2742 85) 101),Z3904⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3996,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u85 Z1108 85),(R u36 Z2028 36),Z2794⟩,⟨⟨Z345,Z4119,Z345,Z345⟩,(R (R Z1310 u28 28) u154 154),(R u76 Z2262 76),(R u57 Z2926 57)⟩,⟨(R u14 Z683 14),(R u91 (R u79 Z1591 79) 91),Z2414,Z3225⟩,⟨(R u91 Z967 91),(R (R (R u36 Z1843 36) u44 44) u164 164),Z2626,Z3611⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4021,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1166 85),Z2064,Z2827⟩,⟨⟨(R u1 Z408 1),Z4137,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u91 Z1372 91),(R u101 Z2322 101),(R u57 Z2952 57)⟩,⟨(R u79 (R Z776 u75 75) 79),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2450,(R Z3262 u123 123)⟩,⟨Z1002,(R u101 (R Z1904 u69 69) 101),Z2654,Z3690⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4042,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1198,(R (R Z2141 u44 44) u170 170),Z2859⟩,⟨⟨Z479,Z4158,Z479,Z479⟩,(R u85 Z1475 85),(R u14 Z2347 14),(R u57 Z3118 57)⟩,⟨(R u85 (R u65 Z868 65) 85),Z1729,Z2483,Z3327⟩,⟨Z1039,(R u101 Z1939 101),Z2680,Z3822⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4090,(R Z162 u12 12),(R Z162 u12 12)⟩,(R Z1233 u96 96),Z2188,Z2906⟩,⟨(R u76 Z610 76),(R u32 Z1513 32),Z2382,(R (R Z3181 u64 64) u190 190)⟩,⟨Z921,Z1782,(R Z2567 u178 178),Z3496⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1987 101),Z2764,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4002,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1112 85),Z2035,Z2798⟩,⟨⟨Z370,Z4124,Z370,Z370⟩,Z1319,(R u37 Z2281 37),(R u121 Z2939 121)⟩,⟨(R u14 Z691 14),(R u91 Z1597 91),(R u79 Z2418 79),(R (R Z3233 u64 64) u191 191)⟩,⟨(R u91 Z971 91),(R u37 Z1878 37),(R Z2641 u123 123),Z3635⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4026,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1170 85),(R u57 Z2076 57),Z2837⟩,⟨⟨(R u1 Z420 1),Z4142,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R u91 (R Z1392 u75 75) 91) u123 123),Z2332,(R u57 Z2956 57)⟩,⟨(R u32 (R u14 Z793 14) 32),(R u37 (R u1 Z1677 1) 37),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3298⟩,⟨(R (R Z1015 u28 28) u148 148),(R u37 Z1908 37),(R u60 Z2658 60),Z3753⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4046,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u32 Z1202 32),Z2150,Z2872⟩,⟨⟨(R u76 Z499 76),Z4163,(R u76 Z499 76),(R u76 Z499 76)⟩,(R u85 Z1490 85),Z2356,(R u121 Z3138 121)⟩,⟨Z894,Z1757,Z2487,Z3380⟩,⟨(R u21 Z1046 21),Z1958,(R (R Z2698 u100 100) u124 124),Z3854⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4094,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u57 Z1245 57),(R (R Z2194 u44 44) u171 171),Z2910⟩,⟨(R u76 (R Z614 u75 75) 76),(R u14 Z1517 14),Z2388,Z3193⟩,⟨Z925,Z1809,(R Z2588 u122 122),Z3505⟩,⟨(R u21 Z1079 21),(R u101 Z1997 101),Z2768,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4007,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1133 21),Z2051,Z2806⟩,⟨⟨Z389,Z4128,Z389,Z389⟩,Z1331,(R Z2299 u173 173),(R u121 Z2943 121)⟩,⟨(R (R u14 Z696 14) u142 142),(R u32 Z1609 32),Z2425,Z3245⟩,⟨Z981,(R u101 Z1890 101),(R Z2646 u123 123),Z3651⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4030,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u32 Z1187 32),(R u121 Z2100 121),Z2841⟩,⟨⟨(R Z455 u75 75),Z4147,(R Z455 u75 75),(R Z455 u75 75)⟩,(R u91 (R u76 Z1428 76) 91),(R u14 Z2339 14),(R u57 Z3010 57)⟩,⟨(R u79 Z812 79),(R u101 (R u65 Z1703 65) 101),Z2467,(R (R Z3315 u96 96) u124 124)⟩,⟨Z1021,(R u37 Z1915 37),(R u60 Z2662 60),Z3773⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4082,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1218,Z2161,(R (R Z2884 u64 64) u184 184)⟩,⟨(R Z510 u78 78),(R u32 Z1501 32),Z2367,Z3155⟩,⟨Z899,(R Z1762 u100 100),(R u121 Z2516 121),Z3428⟩,⟨(R u85 Z1061 85),(R u37 Z1969 37),(R u37 (R u21 Z2716 21) 37),Z3898⟩⟩,⟨⟨⟨Z289,Z4100,Z289,Z289⟩,(R u121 Z1271 121),(R Z2217 u123 123),(R u57 Z2918 57)⟩,⟨Z618,Z1533,Z2403,Z3200⟩,⟨Z930,(R Z1813 u100 100),(R Z2593 u122 122),Z3521⟩,⟨(R u21 Z1083 21),(R u36 Z2016 36),Z2774,Z3982⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3991,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 Z1105 85),(R u36 Z2023 36),Z2791⟩,⟨⟨(R u79 Z335 79),Z4116,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1294,Z2250,(R u57 Z2923 57)⟩,⟨(R (R Z669 u69 69) u78 78),(R u32 Z1557 32),Z2411,(R Z3209 u122 122)⟩,⟨Z946,(R u36 Z1831 36),(R Z2618 u179 179),Z3551⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4016,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1157 85),(R Z2059 u100 100),Z2815⟩,⟨⟨Z404,Z4134,Z404,Z404⟩,(R Z1340 u122 122),(R u101 Z2316 101),(R u60 (R u57 Z2949 57) 60)⟩,⟨(R u79 (R Z772 u75 75) 79),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2435,(R Z3258 u123 123)⟩,⟨Z992,(R u101 Z1896 101),Z2651,Z3668⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4039,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u32 Z1193 32),Z2135,Z2855⟩,⟨⟨(R u14 Z476 14),Z4153,(R u14 Z476 14),(R u14 Z476 14)⟩,(R u21 Z1456 21),(R u14 Z2344 14),(R u57 Z3111 57)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z1726 36),Z2475,Z3323⟩,⟨Z1036,(R u101 Z1936 101),(R u60 (R u36 Z2667 36) 60),Z3817⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4087,(R u36 Z151 36),(R u36 Z151 36)⟩,(R Z1229 u96 96),(R Z2169 u122 122),Z2896⟩,⟨(R u76 Z606 76),(R u14 Z1510 14),(R Z2378 u78 78),Z3178⟩,⟨Z906,(R u36 Z1773 36),(R Z2562 u178 178),Z3489⟩,⟨(R u85 Z1068 85),(R Z1983 u167 167),(R u101 (R u85 Z2745 85) 101),Z3905⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3998,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1109 85),(R u36 Z2029 36),Z2795⟩,⟨⟨(R u79 Z346 79),Z4120,(R u79 Z346 79),(R u79 Z346 79)⟩,(R (R Z1311 u28 28) u154 154),(R (R Z2270 u100 100) u124 124),(R u57 Z2927 57)⟩,⟨(R u14 Z684 14),(R u91 Z1592 91),(R u79 Z2415 79),Z3226⟩,⟨Z968,(R (R (R u36 Z1844 36) u44 44) u164 164),Z2627,Z3612⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4023,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1167 85),(R u57 Z2067 57),Z2829⟩,⟨⟨(R u1 Z411 1),Z4139,(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R u91 Z1389 91) u123 123),Z2325,(R u57 Z2953 57)⟩,⟨Z777,Z1659,(R (R (R Z2456 u44 44) u64 64) u176 176),(R Z3263 u123 123)⟩,⟨(R (R Z1011 u28 28) u148 148),Z1905,(R u60 (R u36 Z2655 36) 60),Z3694⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4043,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u32 Z1199 32),(R (R Z2143 u44 44) u170 170),Z2862⟩,⟨⟨(R u76 Z488 76),Z4159,(R u76 Z488 76),(R u76 Z488 76)⟩,(R u85 Z1481 85),(R u14 Z2348 14),Z3129⟩,⟨(R u85 (R u65 Z873 65) 85),Z1732,Z2484,Z3328⟩,⟨Z1040,(R u101 Z1940 101),Z2686,Z3823⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4091,(R u76 Z172 76),(R u76 Z172 76)⟩,(R Z1234 u96 96),(R (R Z2191 u44 44) u171 171),Z2907⟩,⟨(R u76 Z611 76),(R u32 (R u14 Z1514 14) 32),Z2383,(R (R Z3182 u64 64) u190 190)⟩,⟨Z922,Z1785,Z2579,Z3500⟩,⟨Z1076,(R u101 Z1988 101),Z2765,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4003,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1129,Z2045,Z2799⟩,⟨⟨Z372,Z4125,Z372,Z372⟩,Z1322,(R u37 Z2284 37),(R u121 Z2940 121)⟩,⟨(R (R u14 Z692 14) u142 142),(R u91 (R u79 Z1598 79) 91),Z2420,(R (R Z3234 u64 64) u191 191)⟩,⟨Z972,(R u37 Z1882 37),(R Z2642 u123 123),Z3639⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4027,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1171 85),(R u57 Z2080 57),Z2838⟩,⟨⟨(R u65 Z440 65),Z4143,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R u91 (R Z1393 u75 75) 91) u123 123),(R u14 Z2333 14),(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u32 Z797 32),(R u37 (R u1 Z1678 1) 37),Z2464,Z3304⟩,⟨Z1016,(R u37 Z1910 37),(R u36 Z2659 36),Z3756⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4048,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1205,Z2152,Z2875⟩,⟨⟨(R u76 Z500 76),Z4164,(R u76 Z500 76),(R u76 Z500 76)⟩,(R u85 Z1493 85),Z2358,(R u121 Z3143 121)⟩,⟨Z896,Z1758,Z2488,Z3424⟩,⟨(R u21 Z1057 21),(R u37 Z1959 37),(R (R Z2699 u100 100) u124 124),Z3866⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4095,(R u76 Z184 76),(R u76 Z184 76)⟩,(R Z1256 u27 27),(R (R Z2195 u44 44) u171 171),Z2911⟩,⟨(R u76 (R Z615 u75 75) 76),Z1518,Z2390,Z3194⟩,⟨Z927,Z1810,(R Z2589 u122 122),Z3506⟩,⟨(R u21 Z1080 21),(R u101 Z1998 101),Z2769,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4008,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1140 21),Z2052,Z2811⟩,⟨⟨Z400,Z4129,Z400,Z400⟩,(R Z1336 u122 122),(R u101 Z2304 101),(R u121 Z2944 121)⟩,⟨(R (R u14 Z697 14) u142 142),(R u32 Z1614 32),(R u79 Z2426 79),Z3246⟩,⟨(R u91 Z982 91),(R u101 Z1891 101),Z2647,Z3661⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4032,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1189,(R u121 Z2102 121),Z2842⟩,⟨⟨Z459,Z4148,Z459,Z459⟩,(R u76 Z1434 76),Z2340,(R u57 Z3011 57)⟩,⟨(R u76 Z821 76),(R u101 (R u65 Z1704 65) 101),Z2469,(R (R Z3316 u96 96) u124 124)⟩,⟨Z1022,(R u101 Z1932 101),(R u36 Z2663 36),Z3774⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4083,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1220,(R Z2164 u122 122),(R (R Z2885 u64 64) u184 184)⟩,⟨(R (R (R Z533 u12 12) u15 15) u27 27),(R u32 (R u14 Z1503 14) 32),Z2369,Z3158⟩,⟨Z900,Z1765,Z2537,Z3430⟩,⟨(R u85 Z1062 85),(R u37 Z1970 37),(R u37 (R u21 Z2719 21) 37),Z3899⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),Z4101,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R u121 (R u91 Z1274 91) 121),(R (R Z2219 u75 75) u123 123),(R u57 Z2919 57)⟩,⟨(R (R Z644 u5 5) u15 15),Z1544,(R Z2404 u15 15),Z3204⟩,⟨Z932,(R Z1814 u100 100),Z2594,Z3522⟩,⟨(R u21 Z1085 21),(R u36 Z2017 36),Z2776,Z3983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3992,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1106 85),(R u36 Z2024 36),Z2792⟩,⟨⟨(R u79 Z343 79),Z4117,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1296,(R u76 Z2253 76),(R u57 Z2924 57)⟩,⟨(R u14 Z672 14),(R u32 Z1562 32),(R u79 Z2412 79),(R Z3210 u122 122)⟩,⟨(R Z957 u27 27),(R (R (R u36 Z1839 36) u44 44) u164 164),(R Z2619 u179 179),Z3560⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4017,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1158 85),(R Z2062 u100 100),Z2823⟩,⟨⟨Z405,Z4135,Z405,Z405⟩,(R u91 Z1368 91),(R u101 Z2317 101),(R u60 (R u57 Z2950 57) 60)⟩,⟨(R u79 (R Z773 u75 75) 79),(R (R (R u32 Z1630 32) u64 64) u160 160),Z2437,(R Z3259 u123 123)⟩,⟨Z995,(R u101 Z1898 101),(R u60 Z2652 60),Z3670⟩⟩,⟨⟨⟨Z88,Z4040,Z88,Z88⟩,(R u32 Z1196 32),(R (R Z2138 u44 44) u170 170),Z2856⟩,⟨⟨(R u14 Z477 14),Z4154,(R u14 Z477 14),(R u14 Z477 14)⟩,(R u21 Z1462 21),(R u14 Z2345 14),(R u57 Z3112 57)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z1727 36),Z2476,Z3325⟩,⟨Z1037,(R u101 Z1937 101),Z2674,Z3820⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4088,(R u36 Z157 36),(R u36 Z157 36)⟩,(R Z1230 u96 96),Z2170,Z2902⟩,⟨(R u76 Z607 76),(R u32 Z1511 32),(R Z2379 u78 78),(R (R Z3179 u64 64) u190 190)⟩,⟨Z908,(R u36 Z1774 36),(R Z2563 u178 178),Z3491⟩,⟨(R u85 Z1069 85),(R u101 Z1985 101),(R u101 (R u85 Z2746 85) 101),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3999,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1110 85),(R u36 Z2030 36),Z2796⟩,⟨⟨(R Z349 u69 69),Z4122,(R Z349 u69 69),(R Z349 u69 69)⟩,(R (R Z1312 u28 28) u154 154),Z2276,(R u57 Z2928 57)⟩,⟨(R u14 Z687 14),(R u79 Z1595 79),Z2416,Z3231⟩,⟨Z969,(R u37 Z1873 37),Z2630,Z3613⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4024,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1168 85),(R u57 Z2070 57),Z2830⟩,⟨⟨(R u1 Z414 1),Z4140,(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R u91 (R Z1390 u75 75) 91) u123 123),Z2329,(R u57 Z2954 57)⟩,⟨(R u32 (R u14 Z791 14) 32),(R u37 (R u1 Z1666 1) 37),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3292⟩,⟨(R (R Z1013 u28 28) u148 148),(R u37 Z1906 37),(R u60 Z2656 60),Z3746⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4044,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u32 Z1200 32),Z2144,Z2863⟩,⟨⟨(R u76 Z489 76),Z4160,(R u76 Z489 76),(R u76 Z489 76)⟩,(R u85 Z1487 85),(R u14 Z2349 14),(R u121 Z3132 121)⟩,⟨(R u85 (R u65 Z875 65) 85),Z1737,Z2485,Z3352⟩,⟨Z1041,(R u101 Z1941 101),(R (R Z2694 u100 100) u124 124),Z3824⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4092,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1235,(R (R Z2192 u44 44) u171 171),Z2908⟩,⟨(R u76 (R Z612 u75 75) 76),(R u32 Z1515 32),Z2385,(R Z3183 u190 190)⟩,⟨Z923,Z1791,Z2583,Z3501⟩,⟨(R u21 Z1077 21),(R u101 Z1995 101),Z2766,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4004,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1130 21),Z2046,Z2802⟩,⟨⟨(R Z379 u136 136),Z4126,(R Z379 u136 136),(R Z379 u136 136)⟩,Z1325,(R u37 Z2287 37),(R u121 Z2941 121)⟩,⟨(R (R u14 Z694 14) u142 142),(R u79 Z1599 79),(R u79 Z2421 79),(R (R Z3235 u64 64) u191 191)⟩,⟨(R u91 Z979 91),(R u37 (R Z1888 u5 5) 37),(R Z2644 u123 123),Z3641⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4028,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1180,(R u121 Z2093 121),Z2839⟩,⟨⟨(R u65 Z441 65),Z4144,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u91 Z1422 91),Z2335,(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u79 (R u76 Z808 76) 79),(R u101 (R u65 Z1692 65) 101),Z2465,(R (R Z3312 u96 96) u124 124)⟩,⟨Z1019,(R u37 Z1911 37),Z2660,Z3757⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4049,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1214,Z2154,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R u76 Z501 76),Z4167,(R u76 Z501 76),(R u76 Z501 76)⟩,Z1496,Z2361,(R u121 Z3144 121)⟩,⟨Z897,(R Z1760 u100 100),(R u57 Z2490 57),Z3425⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1960 37),Z2700,Z3868⟩⟩,⟨⟨⟨Z247,Z4096,Z247,Z247⟩,(R u121 (R u91 Z1265 91) 121),Z2201,(R u57 Z2915 57)⟩,⟨(R u76 (R Z616 u75 75) 76),(R u14 Z1519 14),Z2394,Z3198⟩,⟨Z928,Z1811,(R Z2591 u122 122),Z3517⟩,⟨(R u21 Z1081 21),(R u101 Z2000 101),Z2770,Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4009,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1142 21),Z2053,Z2812⟩,⟨⟨Z401,Z4131,Z401,Z401⟩,(R Z1337 u122 122),(R u101 Z2307 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨(R u79 Z760 79),(R u32 Z1620 32),(R u79 Z2427 79),Z3247⟩,⟨Z985,(R u101 Z1892 101),Z2648,Z3663⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4033,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u32 Z1190 32),(R u121 Z2106 121),Z2849⟩,⟨⟨(R u14 Z465 14),Z4149,(R u14 Z465 14),(R u14 Z465 14)⟩,Z1447,Z2341,(R u57 Z3013 57)⟩,⟨Z830,Z1712,Z2471,Z3319⟩,⟨Z1028,(R u101 Z1933 101),(R u60 (R u36 Z2664 36) 60),Z3810⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4084,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1221,(R Z2166 u122 122),Z2886⟩,⟨(R u76 Z603 76),(R u32 Z1504 32),Z2372,Z3166⟩,⟨Z901,(R u36 Z1770 36),Z2541,Z3446⟩,⟨(R u85 Z1064 85),(R u37 Z1971 37),(R u37 (R u21 Z2720 21) 37),Z3900⟩⟩,⟨⟨⟨(R u79 Z331 79),Z4102,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u121 (R u91 Z1277 91) 121),(R (R Z2220 u75 75) u123 123),(R u57 Z2920 57)⟩,⟨(R u79 Z656 79),(R (R Z1547 u78 78) u96 96),(R Z2406 u15 15),(R Z3205 u122 122)⟩,⟨Z934,(R u36 Z1819 36),Z2613,Z3524⟩,⟨(R u21 Z1086 21),(R u36 Z2018 36),Z2777,Z3984⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
