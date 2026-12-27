import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s2610571 : Store4 := (node (node (node (node (node (lf 57349) (lf 14631420108) (lf 57349) (lf 57349)) (node (lf 1315079681179164676) (lf 9076870068535266394310) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 16040452239) (lf 69827176546398) (lf 16040452239) (lf 16040452239)) (node (lf 68723839311917) (lf 3350935) (lf 68723839311917) (lf 68723839311917))) (node (node (lf 10134560903) (lf 663631) (lf 10134560903) (lf 10134560903)) (node (lf 10847144912193109417990) (lf 16980484269) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 797232803100295312) (lf 3326211) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 69823216705591) (lf 3162467) (lf 69823216705591) (lf 69823216705591))) (node (node (lf 6493974569610265067656) (lf 761947) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1044931881915957412) (lf 2023651) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 33538661720085) (lf 3326231) (lf 33538661720085) (lf 33538661720085)) (node (lf 140200551833775) (lf 1179664) (lf 140200551833775) (lf 140200551833775))) (node (node (lf 1237127) (lf 6308986912) (lf 1237127) (lf 1237127)) (node (lf 11879686309) (lf 8523833435) (lf 11879686309) (lf 11879686309)) (node (lf 855784546461073558) (lf 3260711) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1153027620096835744) (lf 105565196386356) (lf 1153027620096835744) (lf 1153027620096835744)))) (node (node (node (lf 9798992004) (lf 6241755205) (lf 9798992004) (lf 9798992004)) (node (lf 11611218085) (lf 9076870068535266164902) (lf 11611218085) (lf 11611218085)) (node (lf 3288719401) (lf 9445881521099733975230) (lf 3288719401) (lf 3288719401)) (node (lf 106115557187765) (lf 3342661) (lf 106115557187765) (lf 106115557187765))) (node (node (lf 1188959098322862084) (lf 6241689621) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 100616656707719) (lf 13503584176538181550126) (lf 100616656707719) (lf 100616656707719)) (node (lf 3557187603) (lf 3293449) (lf 3557187603) (lf 3557187603)) (node (lf 106115691405495) (lf 3342691) (lf 106115691405495) (lf 106115691405495))) (node (node (lf 1220629) (lf 8389369933) (lf 1220629) (lf 1220629)) (node (lf 385069) (lf 1728691) (lf 385069) (lf 385069)) (node (lf 32988905898004) (lf 3244321) (lf 32988905898004) (lf 32988905898004)) (node (lf 35738356260913) (lf 1474612) (lf 35738356260913) (lf 35738356260913))) (node (node (lf 155037179789339) (lf 23757373539) (lf 155037179789339) (lf 155037179789339)) (node (lf 15906218125) (lf 17114816699) (lf 15906218125) (lf 15906218125)) (node (lf 1107989974220062870) (lf 3195179) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1613957) (lf 105565330604086) (lf 1613957) (lf 1613957)))) (node (node (node (lf 2483200005) (lf 6376005711) (lf 2483200005) (lf 2483200005)) (node (lf 1368103) (lf 1908967) (lf 1368103) (lf 1368103)) (node (lf 26941055115281) (lf 3162371) (lf 26941055115281) (lf 26941055115281)) (node (lf 139101174472877) (lf 3293511) (lf 139101174472877) (lf 139101174472877))) (node (node (lf 11342585993) (lf 6375923735) (lf 11342585993) (lf 11342585993)) (node (lf 1384489) (lf 60480388137040) (lf 1384489) (lf 1384489)) (node (lf 12550840499) (lf 3227925) (lf 12550840499) (lf 12550840499)) (node (lf 12953575607) (lf 3309935) (lf 12953575607) (lf 12953575607))) (node (node (lf 12147925139) (lf 1040479) (lf 12147925139) (lf 12147925139)) (node (lf 3288703013) (lf 2007221) (lf 3288703013) (lf 3288703013)) (node (lf 1098977826827436180) (lf 3195173) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 35738289143856) (lf 2064508) (lf 35738289143856) (lf 35738289143856))) (node (node (lf 158333969637392) (lf 1062977070576468132) (lf 158333969637392) (lf 158333969637392)) (node (lf 7449485359) (lf 68727664771132) (lf 7449485359) (lf 7449485359)) (node (lf 8254906427) (lf 3326251) (lf 8254906427) (lf 8254906427)) (node (lf 1468229558850871302) (lf 126456722931776) (lf 1468229558850871302) (lf 1468229558850871302)))) (node (node (node (lf 4764803079) (lf 7449862223) (lf 4764803079) (lf 4764803079)) (node (lf 56628540153895) (lf 1941613) (lf 56628540153895) (lf 56628540153895)) (node (lf 4362477585) (lf 3227907) (lf 4362477585) (lf 4362477585)) (node (lf 69823350956091) (lf 3244363) (lf 69823350956091) (lf 69823350956091))) (node (node (lf 11745222791) (lf 6376104027) (lf 11745222791) (lf 11745222791)) (node (lf 468396903785332744) (lf 1007667) (lf 468396903785332744) (lf 468396903785332744)) (node (lf 12550824083) (lf 3211543) (lf 12550824083) (lf 12550824083)) (node (lf 17114341567) (lf 3219847) (lf 17114341567) (lf 17114341567))) (node (node (lf 3691175943) (lf 6376103969) (lf 3691175943) (lf 3691175943)) (node (lf 3020201997) (lf 2056315) (lf 3020201997) (lf 3020201997)) (node (lf 34088551858214) (lf 3326245) (lf 34088551858214) (lf 34088551858214)) (node (lf 141300197744817) (lf 105564391079976) (lf 141300197744817) (lf 141300197744817))) (node (node (lf 1351717) (lf 1892455) (lf 1351717) (lf 1351717)) (node (lf 11879702695) (lf 9445872513900345131196) (lf 11879702695) (lf 11879702695)) (node (lf 68723839311931) (lf 3277117) (lf 68723839311931) (lf 68723839311931)) (node (lf 647245) (lf 139653412798566) (lf 647245) (lf 647245))))) (node (node (node (node (lf 155653) (lf 1679437) (lf 155653) (lf 155653)) (node (lf 1315079681447600132) (lf 9076870068535266394278) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1450033) (lf 69827176546366) (lf 1450033) (lf 1450033)) (node (lf 68723570810925) (lf 3178821) (lf 68723570810925) (lf 68723570810925))) (node (node (lf 11208302727) (lf 663629) (lf 11208302727) (lf 11208302727)) (node (lf 100617059377319) (lf 138554371571884) (lf 100617059377319) (lf 100617059377319)) (node (lf 1466419) (lf 3350935) (lf 1466419) (lf 1466419)) (node (lf 69823216672815) (lf 3195235) (lf 69823216672815) (lf 69823216672815))) (node (node (lf 1543675923) (lf 8389369947) (lf 1543675923) (lf 1543675923)) (node (lf 1044928033423917192) (lf 2023603) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 32988906012708) (lf 3162395) (lf 32988906012708) (lf 32988906012708)) (node (lf 17114325175) (lf 138548129792016) (lf 17114325175) (lf 17114325175))) (node (node (lf 1499287) (lf 6308888608) (lf 1499287) (lf 1499287)) (node (lf 12685025453) (lf 8523833403) (lf 12685025453) (lf 12685025453)) (node (lf 1107989974220161190) (lf 3309863) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1613893) (lf 126455917625396) (lf 1613893) (lf 1613893)))) (node (node (node (lf 1089541) (lf 7315497029) (lf 1089541) (lf 1089541)) (node (lf 12148088997) (lf 1908841) (lf 12148088997) (lf 12148088997)) (node (lf 4362477615) (lf 9408965512754617893054) (lf 4362477615) (lf 4362477615)) (node (lf 139101174472891) (lf 3162439) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 1188972292462395396) (lf 753732) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 127005875314855) (lf 140203773452495) (lf 127005875314855) (lf 127005875314855)) (node (lf 3959873587) (lf 3326217) (lf 3959873587) (lf 3959873587)) (node (lf 12953575611) (lf 3260781) (lf 12953575611) (lf 12953575611))) (node (node (lf 3556941843) (lf 1826911) (lf 3556941843) (lf 3556941843)) (node (lf 483373) (lf 9224480056518695862450) (lf 483373) (lf 483373)) (node (lf 846776247694688404) (lf 3277089) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 35738356260897) (lf 1490998) (lf 35738356260897) (lf 35738356260897))) (node (node (lf 999903581619536014) (lf 1892579) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 1433647) (lf 2072701) (lf 1433647) (lf 1433647)) (node (lf 4228358203) (lf 3244331) (lf 4228358203) (lf 4228358203)) (node (lf 1630279) (lf 126456051843126) (lf 1630279) (lf 1630279)))) (node (node (node (lf 4630683653) (lf 6375989319) (lf 4630683653) (lf 4630683653)) (node (lf 30239724216359) (lf 15638257833) (lf 30239724216359) (lf 30239724216359)) (node (lf 3288703017) (lf 3187075) (lf 3288703017) (lf 3288703017)) (node (lf 139100905971885) (lf 3342663) (lf 139100905971885) (lf 139100905971885))) (node (node (lf 1384585) (lf 770118) (lf 1384585) (lf 1384585)) (node (lf 26940786663461) (lf 60480119504944) (lf 26940786663461) (lf 26940786663461)) (node (lf 12148170899) (lf 3277077) (lf 12148170899) (lf 12148170899)) (node (lf 140200686117047) (lf 3252619) (lf 140200686117047) (lf 140200686117047))) (node (node (lf 12147925125) (lf 8523604059) (lf 12147925125) (lf 12147925125)) (node (lf 4094042157) (lf 17114783975) (lf 4094042157) (lf 4094042157)) (node (lf 1098981675319459988) (lf 3227941) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 35738289143840) (lf 2080894) (lf 35738289143840) (lf 35738289143840))) (node (node (lf 1319057) (lf 1099005867595432100) (lf 1319057) (lf 1319057)) (node (lf 3154436111) (lf 563017030879117372) (lf 3154436111) (lf 3154436111)) (node (lf 12819341499) (lf 3178813) (lf 12819341499) (lf 12819341499)) (node (lf 15503843527) (lf 138551351017536) (lf 15503843527) (lf 15503843527)))) (node (node (node (lf 2617434119) (lf 16040714439) (lf 2617434119) (lf 2617434119)) (node (lf 56627600613383) (lf 8389501005) (lf 56627600613383) (lf 56627600613383)) (node (lf 106114751783081) (lf 3252619) (lf 106114751783081) (lf 106114751783081)) (node (lf 35738356211759) (lf 3293515) (lf 35738356211759) (lf 35738356211759))) (node (node (lf 927837190414786694) (lf 8255152219) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 468400752277372936) (lf 8188084274) (lf 468400752277372936) (lf 468400752277372936)) (node (lf 1482805) (lf 3227927) (lf 1482805) (lf 1482805)) (node (lf 140200551866551) (lf 3277179) (lf 140200551866551) (lf 140200551866551))) (node (node (lf 1252030384766599174) (lf 6376005665) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 7315234853) (lf 8523849851) (lf 7315234853) (lf 7315234853)) (node (lf 34088551858198) (lf 3162407) (lf 34088551858198) (lf 34088551858198)) (node (lf 869299194305052832) (lf 138549740404776) (lf 869299194305052832) (lf 869299194305052832))) (node (node (lf 29140078370853) (lf 56631493189671) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819243183) (lf 9445872513900345000124) (lf 12819243183) (lf 12819243183)) (node (lf 68723570860085) (lf 3326269) (lf 68723570860085) (lf 68723570860085)) (node (lf 745549) (lf 139654889193596) (lf 745549) (lf 745549))))) (node (node (node (node (lf 155655) (lf 5436448837) (lf 155655) (lf 155655)) (node (lf 99517413531813) (lf 8781695141208057757862) (lf 99517413531813) (lf 99517413531813)) (node (lf 35737416622121) (lf 69827176415294) (lf 35737416622121) (lf 35737416622121)) (node (lf 11658630518499585720364) (lf 3260741) (lf 11658630518499585720364) (lf 11658630518499585720364))) (node (node (lf 11208351879) (lf 663569) (lf 11208351879) (lf 11208351879)) (node (lf 96218610196615) (lf 1957999) (lf 96218610196615) (lf 96218610196615)) (node (lf 3691421747) (lf 3178761) (lf 3691421747) (lf 3691421747)) (node (lf 11732417495893935570990) (lf 3228003) (lf 11732417495893935570990) (lf 11732417495893935570990))) (node (node (lf 3422724115) (lf 761933) (lf 3422724115) (lf 3422724115)) (node (lf 1044931881915957384) (lf 2056371) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 32988906012692) (lf 3326235) (lf 32988906012692) (lf 32988906012692)) (node (lf 17114325167) (lf 139647641436176) (lf 17114325167) (lf 17114325167))) (node (node (lf 12282159239) (lf 6174670880) (lf 12282159239) (lf 12282159239)) (node (lf 15906250925) (lf 13946306041455445753914) (lf 15906250925) (lf 15906250925)) (node (lf 1107989974220161174) (lf 3326247) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 178125984538628) (lf 138550545711156) (lf 178125984538628) (lf 178125984538628)))) (node (node (node (lf 1409359877) (lf 5167947789) (lf 1409359877) (lf 1409359877)) (node (lf 11342749829) (lf 860263) (lf 11342749829) (lf 11342749829)) (node (lf 3288719377) (lf 141304359002305) (lf 3288719377) (lf 3288719377)) (node (lf 139100906021045) (lf 3211591) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 11342520455) (lf 753684) (lf 11342520455) (lf 11342520455)) (node (lf 127004935774343) (lf 140203773452463) (lf 127004935774343) (lf 127004935774343)) (node (lf 3691405331) (lf 3244301) (lf 3691405331) (lf 3691405331)) (node (lf 140200686117051) (lf 3309933) (lf 140200686117051) (lf 140200686117051))) (node (node (lf 3556941829) (lf 778331) (lf 3556941829) (lf 3556941829)) (node (lf 163831125229612) (lf 2072821) (lf 163831125229612) (lf 163831125229612)) (node (lf 1098981675319574692) (lf 3326241) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 35738356162593) (lf 1572928) (lf 35738356162593) (lf 35738356162593))) (node (node (lf 1318945) (lf 1099008067021586628) (lf 1318945) (lf 1318945)) (node (lf 3288719399) (lf 68727664902236) (lf 3288719399) (lf 3288719399)) (node (lf 8254890043) (lf 3260715) (lf 8254890043) (lf 8254890043)) (node (lf 6912860231) (lf 138550679928886) (lf 6912860231) (lf 6912860231)))) (node (node (node (lf 4630814725) (lf 7449731143) (lf 4630814725) (lf 4630814725)) (node (lf 56628003282983) (lf 15638257833) (lf 56628003282983) (lf 56628003282983)) (node (lf 4362477609) (lf 3195139) (lf 4362477609) (lf 4362477609)) (node (lf 1564735) (lf 3162443) (lf 1564735) (lf 1564735))) (node (node (lf 1207006484530044932) (lf 770070) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 22542605918217) (lf 59380607877168) (lf 22542605918217) (lf 22542605918217)) (node (lf 12550856883) (lf 3293461) (lf 12550856883) (lf 12550856883)) (node (lf 12953575599) (lf 3187075) (lf 12953575599) (lf 12953575599))) (node (node (lf 1237015) (lf 8523604047) (lf 1237015) (lf 1237015)) (node (lf 7315267629) (lf 17114783927) (lf 7315267629) (lf 7315267629)) (node (lf 34638307680295) (lf 3260709) (lf 34638307680295) (lf 34638307680295)) (node (lf 35738289045536) (lf 98967321215016) (lf 35738289045536) (lf 35738289045536))) (node (node (lf 1581217) (lf 1099008066618687652) (lf 1581217) (lf 1581217)) (node (lf 7449468967) (lf 68726725247036) (lf 7449468967) (lf 7449468967)) (node (lf 1548349) (lf 3195197) (lf 1548349) (lf 1548349)) (node (lf 15503777927) (lf 139650862661696) (lf 15503777927) (lf 15503777927)))) (node (node (node (lf 4764917767) (lf 16040714383) (lf 4764917767) (lf 4764917767)) (node (lf 56628540203047) (lf 1639378441399271468) (lf 56628540203047) (lf 56628540203047)) (node (lf 106114751766697) (lf 3293443) (lf 106114751766697) (lf 106114751766697)) (node (lf 69823350956087) (lf 3342667) (lf 69823350956087) (lf 69823350956087))) (node (node (lf 1187857) (lf 8255168603) (lf 1187857) (lf 1187857)) (node (lf 468400752277356552) (lf 2007267) (lf 468400752277356552) (lf 468400752277356552)) (node (lf 33538661834773) (lf 3277079) (lf 33538661834773) (lf 33538661834773)) (node (lf 17114325179) (lf 3309947) (lf 17114325179) (lf 17114325179))) (node (node (lf 1237139) (lf 6241787937) (lf 1237139) (lf 1237139)) (node (lf 4094009357) (lf 8389615707) (lf 4094009357) (lf 4094009357)) (node (lf 30239925518358) (lf 3211559) (lf 30239925518358) (lf 30239925518358)) (node (lf 1153027620231151776) (lf 139649252048936) (lf 1153027620231151776) (lf 1153027620231151776))) (node (node (lf 29139809902597) (lf 61029808136231) (lf 29139809902597) (lf 29139809902597)) (node (lf 16040468655) (lf 9335178535360133824700) (lf 16040468655) (lf 16040468655)) (node (lf 35738221977645) (lf 3162431) (lf 35738221977645) (lf 35738221977645)) (lf 745551)))) (node (node (node (node (lf 141838207991812) (lf 6241787981) (lf 141838207991812) (lf 141838207991812)) (node (lf 95119098552453) (lf 9076843046387410583718) (lf 95119098552453) (lf 95119098552453)) (node (lf 26941189333009) (lf 69826371108926) (lf 26941189333009) (lf 26941189333009)) (node (lf 11658900736126696767532) (lf 3293509) (lf 11658900736126696767532) (lf 11658900736126696767532))) (node (node (lf 7305658333200028598407) (lf 14698569875) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 127005338443943) (lf 8523735143) (lf 127005338443943) (lf 127005338443943)) (node (lf 3959857203) (lf 3211529) (lf 3959857203) (lf 3959857203)) (node (lf 11732696719620923932718) (lf 3309923) (lf 11732696719620923932718) (lf 11732696719620923932718))) (node (node (lf 225194276496244755) (lf 1024093) (lf 225194276496244755) (lf 225194276496244755)) (node (lf 1044931881915941000) (lf 1859763) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 29140413874196) (lf 3178785) (lf 29140413874196) (lf 29140413874196)) (node (lf 1581121) (lf 1376296) (lf 1581121) (lf 1581121))) (node (node (lf 87970997764232) (lf 1859683) (lf 87970997764232) (lf 87970997764232)) (node (lf 15906218149) (lf 17114833147) (lf 15906218149) (lf 15906218149)) (node (lf 1107986125593821334) (lf 3162411) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1679557) (lf 139650057355316) (lf 1679557) (lf 1679557)))) (node (node (node (lf 4630585349) (lf 5436465223) (lf 4630585349) (lf 4630585349)) (node (lf 12148056197) (lf 860201) (lf 12148056197) (lf 12148056197)) (node (lf 35737416605737) (lf 17249042624) (lf 35737416605737) (lf 35737416605737)) (node (lf 139101174472885) (lf 3227975) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 11342520453) (lf 557076) (lf 11342520453) (lf 11342520453)) (node (lf 127005875364007) (lf 139654017433774) (lf 127005875364007) (lf 127005875364007)) (node (lf 12282405043) (lf 3178773) (lf 12282405043) (lf 12282405043)) (node (lf 106115691372719) (lf 3285391) (lf 106115691372719) (lf 106115691372719))) (node (node (lf 1243022085866012676) (lf 778319) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 12483674284) (lf 16980549813) (lf 12483674284) (lf 12483674284)) (node (lf 1098981675319574676) (lf 3178789) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 35738221944865) (lf 1884262) (lf 35738221944865) (lf 35738221944865))) (node (node (lf 4362346513) (lf 1099008067021586596) (lf 4362346513) (lf 4362346513)) (node (lf 4228259887) (lf 68727664902204) (lf 4228259887) (lf 4228259887)) (node (lf 4228341787) (lf 3309867) (lf 4228341787) (lf 4228341787)) (node (lf 6912794631) (lf 139650191573046) (lf 6912794631) (lf 6912794631)))) (node (node (node (lf 1543577607) (lf 5302181903) (lf 1543577607) (lf 1543577607)) (node (lf 30239321546759) (lf 1908905) (lf 30239321546759) (lf 30239321546759)) (node (lf 3288670225) (lf 3219847) (lf 3288670225) (lf 3288670225)) (node (lf 35738356244535) (lf 3195211) (lf 35738356244535) (lf 35738356244535))) (node (node (lf 9731956871) (lf 573462) (lf 9731956871) (lf 9731956871)) (node (lf 468400752277372964) (lf 1007715) (lf 468400752277372964) (lf 468400752277372964)) (node (lf 12282388627) (lf 3326229) (lf 12282388627) (lf 12282388627)) (node (lf 140200686117039) (lf 3195259) (lf 140200686117039) (lf 140200686117039))) (node (node (lf 3691175955) (lf 6376104017) (lf 3691175955) (lf 3691175955)) (node (lf 4094009381) (lf 16577781943) (lf 4094009381) (lf 4094009381)) (node (lf 34638307581975) (lf 3309861) (lf 34638307581975) (lf 34638307581975)) (node (lf 35738154827808) (lf 100066832859176) (lf 35738154827808) (lf 35738154827808))) (node (node (lf 12953329809) (lf 1099008067021340836) (lf 12953329809) (lf 12953329809)) (node (lf 4228243471) (lf 141304224653501) (lf 4228243471) (lf 4228243471)) (node (lf 35738222026805) (lf 3244349) (lf 35738222026805) (lf 35738222026805)) (node (lf 1044949476048404616) (lf 138553901154406) (lf 1044949476048404616) (lf 1044949476048404616)))) (node (node (node (lf 4765048839) (lf 1712209) (lf 4765048839) (lf 4765048839)) (node (lf 10847144907794660253702) (lf 16980484301) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 97318390276241) (lf 3318163) (lf 97318390276241) (lf 97318390276241)) (node (lf 69823350956079) (lf 3318163) (lf 69823350956079) (lf 69823350956079))) (node (node (lf 2951695233922430500872) (lf 1810525) (lf 2951695233922430500872) (lf 2951695233922430500872)) (node (lf 792726454291169416) (lf 2007219) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 29140480991253) (lf 3293463) (lf 29140480991253) (lf 29140480991253)) (node (lf 12819292335) (lf 3342715) (lf 12819292335) (lf 12819292335))) (node (node (lf 12282159251) (lf 6308986960) (lf 12282159251) (lf 12282159251)) (node (lf 3984766962290204639244) (lf 8389615675) (lf 3984766962290204639244) (lf 3984766962290204639244)) (node (lf 34088551759894) (lf 3227943) (lf 34088551759894) (lf 34088551759894)) (node (lf 1153027620231053472) (lf 100067638165556) (lf 1153027620231053472) (lf 1153027620231053472))) (node (node (lf 1315075283132653572) (lf 495453140528414758) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 16040583343) (lf 2089087) (lf 16040583343) (lf 16040583343)) (node (lf 68723839311925) (lf 3326271) (lf 68723839311925) (lf 68723839311925)) (lf 181425459019852)))))
set_option maxRecDepth 65536 in
private def p2610571 : Prog := (q (q (q (q (q (q (q (q (q (w 0xff60f6824f0465 0x5a21f5c28d07d5 0x54a0b0c1610586 0x5920a5c14b057e) (w 0xb6c1824153825e 0x6b40db80ce82d3 0x9c415e8276835b 0x68c0498158836f)) (q (w 0xd3c1b5807f019a 0xc4418c83130636 0x40401d4271800e 0xb0c16382828077) (w 0x9de15c815a8203 0xd821ffc12502b5 0x6d40674361875e 0xc3417d41ab8356))) (q (q (w 0xebc1d541b585ce 0x63c16781b485f7 0xeae0e18160836b 0x100616a81c302c9) (w 0x16a201c19d0609 0x47406744058672 0x3dc0798158880f 0x3de092814681e7)) (q (w 0xe6a18fc31f067d 0x3340ff836f073e 0x102610b8232867f 0x102e03a81b903bd) (w 0xdc6066832306e1 0xcea206c0a902c1 0x4bc0a7433b8766 0xd061918340881f)))) (q (q (q (w 0x6ec067441180b6 0xdbe1b780cc8377 0xbc2209c1250285 0x94411944158572) (w 0x10660928158882f 0x1c1b583b30631 0x9cc07382a28837 0x64c067441d84da)) (q (w 0x5405c418d831a 0xc5418b84048327 0x78c1154317800e 0x107e14f826c880b) (w 0xb2a190c3230641 0xe0c0f24323826a 0x7fc1ca84218626 0x109609a80ce8847))) (q (q (w 0x33a213c19d0831 0xc6400342e985d2 0x101413943198636 0x101610582ec8637) (w 0x596057842502c9 0x33a212c12f0299 0x106c06640a7814e 0x10a615c81448837)) (q (w 0x332215c1390595 0xe640ff436b86d6 0x47e08f80ce8733 0xc12216c2a104dd) (w 0xc44003442f8572 0x108418843138626 0x70c1854311800e 0x105620a81448843))))) (q (q (q (q (w 0xf021a1c3b50685 0x23c0a84431844a 0x10ce1538300811f 0xaba21ac2ad019d) (w 0x9ac141421b8436 0x10e616d8300886f 0x10ee16a81b302c5 0x53221ec29904e9)) (q (w 0xa1a21fc2bd058e 0xb1c0a8444185a6 0xc8400342bd857a 0x23e168808e8643) (w 0x5820ddc1c10375 0xc2a0e0c091032a 0x14c0474443854a 0x6cc16a8152811f))) (q (q (w 0x8c0128040888b 0x4bc0318400804b 0xee10e803a8083 0x59210ec2cd0859) (w 0x954204416585ae 0xc7618e80068813 0x332003c315000d 0xda4066431586ce)) (q (w 0x3361b680cc86cf 0x7fa1b4c39503fd 0xe6c0ff436d872e 0x7fe1ce81fe872b) (w 0x9a21cbc3a504d1 0xe8c134439b8752 0xe8e1d38268873b 0xb92134c3a104d1)))) (q (q (q (w 0xefc17243a18776 0xe9e1db82e4874b 0xdf2172c3bd05c9 0xed41ad437d876a) (w 0xe2e1da838a86b7 0xda218ac3b50629 0xed41344369876a 0xd461dc835084d3)) (q (w 0x1a1bac3b906e9 0xee41b340078772 0xdb61dc836c86cf 0xe9a1cec3b90739) (w 0xecc19843a78772 0xd4e1d983528663 0xe3a1afc3b306bd 0xecc1cb438f8766))) (q (q (w 0xd561d78354872f 0x3321c2c3af0709 0xe7c19440cd875e 0xcd61cf83348653) (w 0xe421c3c39f070d 0xe7c18e4391873e 0xe561cf8394863b 0xd621bfc38106fd)) (q (w 0xe041a243598702 0xd961c08364868b 0xcda195c3810655 0xe041bd43378702) (w 0xd361c0834c86f7 0xa1a0b2c16502c1 0xf221c0c0ab05ae 0x26c20d439f82fe)))))) (q (q (q (q (q (w 0xb9c184409b812a 0x88411181fe8753 0xe541d6829c875f 0xece096815a875b) (w 0x2da1dac2410455 0x6e41f743b78142 0xc341d443b98362 0xef611182648777)) (q (w 0x5b418a83730309 0xaea176c2f505da 0xb7c17843bf8256 0x3bc07883068837) (w 0x10b60e183a881e3 0x111e07780ed02bd 0x106a224c0d305e9 0x63c1e8417982f2))) (q (q (w 0xb3c0c7840e8897 0x69e0b881a6889b 0x2e2227c2e30609 0x82c0ff44518022) (w 0x112606a844888a7 0xbc222ac2050455 0x43c1b742dd85ba 0x2740ac4105820a)) (q (w 0xa9413f409d8336 0xbc416c82b70616 0x115e1538306821f 0xc2a22cc2bd04e5) (w 0x75a01dc2c50076 0x8b222dc1810892 0x49415d445d8472 0x33606683a088bf)))) (q (q (q (w 0xb4c15581f30501 0x52e045814a8503 0xbe2155c16d077d 0xa8416682e70322) (w 0xbe61a9807e8543 0x19a1dfc07503b9 0x100a230c0730062 0x1102201c25105b6)) (q (w 0x2b60fa826b015a 0xaca0fac26b04e5 0x91c1154441822a 0x108616a842088c7) (w 0x59a0d9c1b302c1 0xb440a841678156 0xaba232c08b025e 0x4c40a640fd81fa))) (q (q (w 0x7b420b41318116 0x46e08d8406829b 0xc8a0b1c2d702c5 0x9ac1c042af85ae) (w 0x12c02683208647 0x119e0318160880f 0x4940948015062d 0x11a611481450292)) (q (w 0xe92191c2930645 0x51411a8407047a 0xbd2235c27b0576 0xdbc124846d81b6) (w 0x12c203831d03fe 0x11ac0a28143009a 0x9ec15d823d0426 0x332235c235046e))))) (q (q (q (q (w 0x8f4235817d02fe 0x8d411b827b0576 0x60c2368142819b 0x57400f8236847b) (w 0x83c0f8446b80b2 0x10de057843688db 0xbf2195c32b0051 0x75c11f829902ea)) (q (w 0x1bc237c265056a 0x8b208cc119044a 0x6240984471848e 0xb4033418985a2) (w 0xcc033447380ca 0x11de1c681f088eb 0xef223cc07104c5 0xe141bc43bd848a))) (q (q (w 0x10da1bcc18703ca 0xc34150443785ae 0x4c616881308543 0xa1614282c10511) (w 0x7fa144c24908a9 0x10b2160c241048a 0x3e408f442d85aa 0x22c09880c3018e)) (q (w 0xfb402083fa823f 0x90c115445587ca 0xc84188847b83fe 0x15c096815c88fb) (w 0x924202822a825b 0xaa607a82a8880b 0x11fe189832f009d 0x11fa240c0d10105)))) (q (q (q (w 0xeb2241c05700b2 0x35615882b301aa 0x982242c39303e1 0x312103c263040e) (w 0xa0a243c02d0152 0x122613580ab0526 0xd5a245c3130649 0xc1a246c07f063a)) (q (w 0x944183448f84aa 0x4121d0c2bb0742 0x12460e981d7032e 0x10f616382bf0879) (w 0x50c0a280110919 0x124e021847e891b 0x1256127824d0731 0x12220b3c2d702cd))) (q (q (w 0xe3c0f8449785ae 0x2640ac438f8732 0xc842424499824a 0x56621781588937) (w 0xa224ec07d0179 0x16411b448b8916 0x12c18b41ef83de 0x128603c8142893f)) (q (w 0x1a2177c2db05dd 0x6641b7416f82de 0x8540ff4199833e 0x10cc15b827e833f) (w 0x2cc0a1427f854e 0x13418c40b38832 0x6400f80ba854f 0x844159443383e2))))))) (q (q (q (q (q (q (w 0x7424942118432 0x8da10cc2350466 0xa6c15a44a38426 0x8e411542898512) (w 0xa6e1c481ff03ca 0x108c1c38199091d 0x79423d44a583ca 0x11b4119447b8712)) (q (w 0xb7612182dc88db 0x98410782410731 0x81e1318233040e 0xf32253c18f0799) (w 0x11161e983cb088a 0xfcc16b81b102a5 0x2820a9c3f707da 0x6c605c80bd01da))) (q (q (w 0xc02254c01f0171 0x28216cc2fd05b2 0x120404180bb0192 0x71c22240a18362) (w 0x12ae17282ba888b 0x2ea256c20503c9 0xbb2240c0b90902 0xbb615a81090892)) (q (w 0x7fa257c00f0621 0x94c12a82db080a 0x956102831084a7 0xc14183823b033d) (w 0x16a0ccc31d0332 0xc7c02d419f8676 0x2640c98310863f 0xd640504193895e)))) (q (q (q (w 0x7941c1838906b6 0xd5c1c381e48143 0x66619081988677 0xd660f68095067d) (w 0x108c1a0800300b5 0x55c24743418582 0xe3c00a82150172 0x15c0c984af0622)) (q (w 0x8241a0435b803a 0xcac1c443418482 0xf4a050c1e50142 0x854220432b8082) (w 0xc0c944b1841e 0x12c4211838f0682 0x8cc00e8209079a 0x482258c241046a))) (q (q (w 0x76c0d280e501d6 0x1b40ca817105b2 0x123c180803d059e 0xdf4050815304c6) (w 0xe0c1fe820f042a 0x7402a81e50846 0xf6119835b038e 0xe3a050c1610795)) (q (w 0x654183821504fa 0x5405c80910142 0x154225803d001e 0xf24119801d06b6) (w 0xa7417d834a807b 0x44c050c2b100e2 0x85405e8263022e 0xc441c78015041e))))) (q (q (q (q (w 0x111402b8193095e 0x8cc00e820900aa 0x71c1238241046a 0x8d4258803d0792) (w 0x91c1208209047e 0x115a01ec22d045e 0x1142075c27f0382 0x4405e4121801a)) (q (w 0xc7c0824153801a 0xfb4168840e834b 0x7418b41c18896 0xa7611a823304ff) (w 0x522083c10706d5 0x10ba158c07b02fa 0x51c0a480bd0392 0x127a0e4c00f002a))) (q (q (w 0x7240cc42d9809a 0x66611782b10412 0x5220e4c0130935 0x7fa17dc07b01a6) (w 0xc1c182821505c2 0x7402b831085c3 0x8bc10482350466 0xc7e07b807d045a)) (q (w 0xd2e00e804d062d 0x9c21adc1a1089d 0x61a138c12500f6 0xdcc0d8827d0872) (w 0xbec1b5831506be 0x2e405e812701da 0x1f400781470292 0x8bc11a8233003a)))) (q (q (q (w 0x60c0d1836a8293 0xff40d8416982d2 0xce419e836d06c2 0xd641af81b08673) (w 0x16a0d8c0b906d6 0x8ac1da82450672 0x86400680130022 0x8d40218233003a)) (q (w 0xce612a825e80b7 0xb84171811306e1 0x3c40ab8245060a 0x440a980b90456) (w 0x16c10c800d0026 0x16e1198235007a 0xc12078c3fd0845 0xe3a0b5c2e302d6))) (q (q (w 0xde2171c2450482 0x5ac1718215094a 0xa74094814501e2 0x8cc00e807d00f6) (w 0x914120822f046a 0xa72182c22d048e 0x51c09481990292 0x8cc00e822d060a)) (q (w 0x8cc00e82d9046a 0x34c05b4149846a 0x6660ce8157030e 0x126418382150935) (w 0x9c40a181690332 0x13418c837706b6 0x5240928057063e 0x8d4119801d00b6)))))) (q (q (q (q (q (w 0x5260e083e480b7 0x5a600e807d062d 0x9fc00781a50179 0x740b48147024e) (w 0x8bc104831082d3 0x4241b54199845a 0x90c1cc41098226 0x44408341a58492)) (q (w 0x3b424580b8820f 0x44618c836b020e 0xd2a0e0c1bb02c1 0x44405b42438086) (w 0x9ec05b409b8136 0x61c1d280d30576 0xc641bb809b0306 0x44612182328137))) (q (q (w 0xdaa124c043062d 0xe92138c0b70126 0x2da11dc23b02da 0x1f407b427f8126) (w 0xc160cc829d809a 0x5f40bb810504e1 0xbd2138c1250286 0x69423e822b0416)) (q (w 0x9a41d0431f8632 0xe0c1c281770396 0x8540f2814504c6 0xc09483fd041e) (w 0x8cc00e81690682 0x8a41228241046a 0x7402b830482d3 0x8a4119823502d2)))) (q (q (q (w 0xc44257849c82d3 0xaec07883a284d3 0x1ec1bd818702da 0x5140a38389070e) (w 0x3c6001812903ca 0x2e409380ed0361 0x1f414e82fb028e 0x3c418884af04d2)) (q (w 0x8cc00e822902d2 0x1f61228241046a 0x2ec0a0815703a1 0x1bc18b848b04e2) (w 0x13418e8319040e 0x8d4119801d0086 0x3b603e822f022a 0xd405a803f08f1))) (q (q (w 0x5c406581430832 0x49415d83a50476 0x83c10b83a30492 0xd24196831d07fa) (w 0x8cc00e80430632 0x8ec0b880b2806b 0x92409282bb074a 0xb041fe80350746)) (q (w 0x134203831d01da 0x91403e822f0086 0x8d4119801d0482 0x10c0268338806b) (w 0x7401a822d0456 0xd602d82350466 0x101c107820508f5 0x8b4115825f009a))))) (q (q (q (q (w 0x8cc00e8035048e 0x45405e4035846a 0xf410c800d0022 0x6d41e9407d806a) (w 0xf7c15081c08167 0xf340a480b307ce 0x85405082628167 0x44c08b838f041e)) (q (w 0x8cc04880b30132 0x3400880bd0172 0x8d410c80550002 0xf412282410092) (w 0x91c11f807d006a 0x4c10c400d80b6 0x3401a803d0456 0x4600c84a8801b))) (q (q (w 0x8dc00d80170171 0xb541e540118022 0xeb412b82b4806b 0x8bc22e82b10412) (w 0xf608a8211045a 0x81402dc20b0569 0x16c0ff407d8846 0x82c1d6405b875e)) (q (w 0x5040eb825b056a 0x16c203801100f6 0x93401e81150422 0x75c0a0801080f7) (w 0x8ac1608259080e 0xf408a821100f6 0xeea03dc00d007b 0x10841f44035806a)))) (q (q (q (w 0xfa2050c2e7061a 0xee401a40b3885a 0xc341e640358166 0xf4412583d3006a) (w 0x34128807b001a 0x2ce02b804680f7 0x82405ac24f0845 0xa74116822f08ba)) (q (w 0x7f40fd829a81db 0xad408b807081e3 0x814105803d077a 0x93c24a82c10456) (w 0x101c1898319068e 0xa7400680ed0096 0xf603d812508d6 0xc4203dc21103fd))) (q (q (w 0xae411482f30416 0x13409f8011027a 0xc5c25140ed8096 0x1340088319034a) (w 0x4fc076822b0096 0x82c03d40ed88e2 0x5e408282dd05ea 0x26c24d407b82fe)) (q (w 0xc7c11b814102f6 0x7940fc81fb062e 0xc741c4825300f6 0x3b4025804d080e) (w 0x108a04dc4710452 0x93c12682f50416 0x8a404d80110282 0x3401e8471009a)))))))) (q (q (q (q (q (q (q (w 0x3c204dc03d08c6 0x11ac2388407053a 0x9fc1b740ed824a 0x1c40a0817b020e) (w 0x82c132823d05ea 0x3c609281ff040a 0x3b407881f903c9 0xd1c123822b00f6)) (q (w 0xc4c18e83190712 0x34238804b080e 0x494235829d007a 0xcec240403d8136) (w 0x84c11b80170036 0x600084230002 0x5e06a81c30885 0xf9c1ef82e705aa))) (q (q (w 0x1ee08a846e8037 0xa9403d80a10069 0xb3c1e982e701aa 0x95c12c82450036) (w 0x934127824b045a 0xf4006825108aa 0xd60a9807c8037 0x8aa03ec0130845)) (q (w 0x110408a8257006a 0xeec18583e1054a 0xf7c17382d50386 0x944127824b07ce) (w 0x45401a409b849a 0x1ea01ac24d049e 0x95c12c83d305ce 0xb3c12880350456)))) (q (q (q (w 0x1041fa40358136 0xc340ee407b889a 0xfbc1dc818f00ea 0x26c01a807b07d2) (w 0x94422a82510092 0x6e01e800d0036 0x2e201ac0570765 0x4b41908015001e)) (q (w 0x6600c8480801f 0x6411b407b812e 0xd440038059012e 0x26e08a82b48033) (w 0x422050c39103e1 0x1ec219812b06a6 0x640e4838d08d6 0x4c23f40198026))) (q (q (w 0x2e6058803d00f7 0x2e402c8019046d 0x93c175801b007a 0xaea00cc0b1001a) (w 0xe741bf80b9834e 0x24c0f8838d0726 0x1140968035046e 0x6c00c800500ae)) (q (w 0x34128824f05d6 0x7bc23f40ed8162 0x4c04c803d025a 0x3b405882eb0036) (w 0x3c617580d481db 0x41e0968121009d 0x3c604c82a901e1 0xda41d8832f020e))))) (q (q (q (q (w 0x8ac12b8245072a 0xbac00d803d01da 0x341268251049e 0x3c400740ed8162) (w 0xe5400082c10762 0x8b41178257048a 0xbac00d803d01da 0x341268251049e)) (q (w 0xe9c15d40ed8162 0x8dc0cb8477073a 0x1402b8045006a 0x93c175801b0032) (w 0x2c4006824d04a2 0x55415d401981da 0xaac08282e503aa 0xe8c248810701e3))) (q (q (w 0x9141608395066e 0xf400c822b04b2 0x944076824d049e 0x2c400682eb0036) (w 0x1244078800e8033 0xb041ca80010746 0x8b41178259048a 0xbac00d803d0032)) (q (w 0x341268251049e 0x11fa00cc0ed0162 0x9140c940ed8242 0x7bc076822d045e) (w 0x6c00c8099025a 0x66058803d05d6 0x78c10182910839 0xd2078c26b05a2)))) (q (q (q (w 0xc8404980450172 0x24e1bf8013001e 0x7fc24a83970002 0x2e61268251049e) (w 0x3c61f280f107ed 0x120c0498485046d 0x101415c82b708d6 0x93c00c803d01e2)) (q (w 0x4c058800d04a2 0x2c401e800d0172 0x112406b83b68127 0xdd41b281850192) (w 0x8dc0f8838d0726 0xd5404140b98926 0x4402780d70666 0xbd416f80b9000a))) (q (q (w 0x6c03e820b080a 0x934127803d0126 0x4c11480b1001a 0x24c23183d08127) (w 0x82c17640198032 0x91c231807d040a 0x34126824f007a 0x7bc07640938162)) (q (w 0x24c00d8099025a 0x6600c80b1007a 0xaa406a409388e2 0x3c04cc3b10132) (w 0x9141608001072a 0x934116822f04ae 0x34049801b049e 0x94400c80b1007a)))))) (q (q (q (q (q (w 0x10ca00cc0b1001a 0xd9c1c58093812a 0xa411b8327064a 0x4405b80bd0492) (w 0x8dc04980ba8023 0x13c00280430052 0xe2c18a8329066a 0x44041834f06ae)) (q (w 0xbd40378181039e 0x1f4102820b04ca 0x34126824f007a 0x64058824702f2) (w 0x1ea008c4630026 0xa601a815f012e 0xbd2041c24d0169 0x81410582650396))) (q (q (w 0x4424180290106 0x3412384630026 0x11c400c80b1007a 0x8b403e822a8023) (w 0x2c4006824d049e 0x814105809a8053 0x6600c822b0052 0x3a014c3950131)) (q (w 0xa4083822f0002 0x95c12282c1066e 0x93c128824d0032 0xf400680110036) (w 0x49423540018162 0x108a007c407001b 0x10f417a4011877a 0x22c168817502a2)))) (q (q (q (w 0xb4422c40198296 0x78408e81ac8037 0xa24211402983ba 0x41e3403d8026) (w 0xf44081803c8107 0x4403681b903b6 0x1c2049c22b0026 0xcfc1a68095821a)) (q (w 0x112416f820b03fe 0x4401e82f105ea 0x16a008c22b0026 0x50c203848d01a2) (w 0x12c0008125001a 0x5d400883d0807b 0xf4c127824d0126 0xb141844011845a))) (q (q (w 0xb5403181c30802 0xd2404a836a8127 0x118401d806a812b 0x11cc03181c30802) (w 0x441e6403b85aa 0xa40c5811a8023 0xc3403a80298816 0x26608d81de812f)) (q (w 0x20a014c30d0051 0xf341e98011012e 0xc6402c84468023 0x25e0cd803503aa) (w 0x26e0bc845b06dd 0xa6415c84a1036d 0x93c03e40b585e2 0x71c187407d849a))))) (q (q (q (q (w 0x8f417c40b78022 0x82c15c84950286 0xf540bf82f505e2 0x3bc0e940b987b6) (w 0x2ee0bf809b03ae 0xf9205ec3df07da 0x2f400780970136 0x25e116822b0026)) (q (w 0x244055810f07c5 0x18c0e183ab073e 0xf4204dc2d507ca 0xe5404b809b0176) (w 0x81412d849503fe 0x2e4126824f0496 0x4115822d0026 0x26e03e822a812f))) (q (q (w 0xfb405ec17f05e9 0x72c13b40c987be 0xf94241840505ea 0x356115820b0026) (w 0xbd40e5848304ed 0x814105840504ca 0xf6c04983d700fa 0x8ac009824b0002)) (q (w 0x1f605b8011045a 0x12404582970035 0x1f411581e3045a 0x65c066401b8276) (w 0xffc0ae81c90336 0xf0c2308055046e 0x12c0068125017a 0x26c10580c901aa)))) (q (q (q (w 0x93c04b826500de 0x4c00d80b90092 0x4008822b045a 0x6e05b824b0126) (w 0x3c02d81cf0079 0x78c0248018807b 0x661fd83dd0456 0xf9c00784530179)) (q (w 0x6c1fd83ef0032 0x934115822d0002 0xf7200cc011049e 0x124000801b08ca) (w 0xf1202dc019045a 0x18c05d846100de 0x12400d83fb07ce 0x4c02d80b90032))) (q (q (w 0x4008822b045a 0xe5410580bc8033 0x6c00c83fb07ce 0x93c126822b00b6) (w 0x66c0af40198022 0x11fc197801f062a 0xa4c0fa401b809e 0x123406881d080b7)) (q (w 0x9ec04f40638286 0x8c40ad815d0336 0x5dc0be836e80df 0x1bc0cb84aa80fb) (w 0x140228035046e 0xad2002c04f0906 0x8141058265039a 0x8ac00980350846))))))) (q (q (q (q (q (q (w 0x73406f4045845a 0x53c00d826502ea 0x814105820d0102 0xd54091812b02be) (w 0xccc235801f0846 0x8dc022804f00f6 0xb3c09d80010906 0x8b411580130092)) (q (w 0x44127824d0796 0x7141d4401b8032 0x52c0a8818d0586 0x9d200fc08b059e) (w 0x52c00f82bd05ee 0xf7200fc2cf0116 0x6fc23340418082 0x53c0c680410146))) (q (q (w 0xb3c000822d0092 0x6e00c801b025e 0xcc41af800f0009 0x93c24a839503fe) (w 0xf41324041849a 0xf2c1e48041040a 0xbac000824f049a 0x8b411580130032)) (q (w 0xf02008c0110036 0x994112801980e6 0xec1e3401b80da 0x8b400d80490496) (w 0x461e980110002 0x6d4253814b07b1 0xb9c08c80188037 0x2201dc01b059e)))) (q (q (q (w 0x1402e80610016 0xec1e583c708ea 0x402483d10036 0x8e41ca8247047e) (w 0xb0419b8365048a 0xf32002c24f0022 0x7c1e3400b836a 0x91c11781e307a2)) (q (w 0x6e00080110496 0x2140748025017d 0x634067810305fa 0x6540e281bd03aa) (w 0x641e0803700d6 0x24030802d0232 0xf1c00d805100a6 0xf4417382cf0016))) (q (q (w 0x8fc1258001000a 0x160088259048e 0x12005c08b0849 0x15411b40058656) (w 0x1600283c88037 0x4200fc0650819 0x5bc0594025848e 0x8bc00a8319006a)) (q (w 0x34092800f028e 0x9141cc83cb068a 0x4411c824f0582 0xb9c00b4005800a) (w 0x91400282d507a2 0x8e4125824f04ae 0xfa002c0250022 0x2a008c0d901a2))))) (q (q (q (q (w 0x141e9400b85a2 0x9840368474800b 0x20c00bc22d0092 0x98a012c23500aa) (w 0xa403680770862 0xf3400083c707a2 0x97a012c025048e 0x140124029895a)) (q (w 0x8d402a8016804b 0xd600a8198802f 0x95201bc22f01ee 0x97c11580430026) (w 0x8d4119801d045a 0x29401c80268077 0x63414b811e804f 0x1440298009004e))) (q (q (w 0x641e084750062 0xf1c1e482cf0232 0x15400083d105ce 0x91c11a823303d6) (w 0x6600280250076 0x42c0e6809f0831 0xa5c0fb40278566 0xd02018c263043e)) (q (w 0x11a40e782b3042a 0xc4117801d04ba 0x7ac088822f03c6 0x6411982350066) (w 0x20c00280250076 0x83c10a80268063 0xb04103835d07fa 0x1342038319000e)))) (q (q (q (w 0x640188057006e 0x8d4119801d0076 0x160028001004a 0x661178035028d) (w 0xf4a012c1a9019d 0xb1c1c04005800a 0x12013c29502ce 0x46c063403184a2)) (q (w 0xd60458189052e 0x4740d5402d805a 0x9201bc3bf03c2 0xb40044025835e) (w 0x15423a805100a6 0x20c0188075046a 0x27a016c3c9079a 0x2841b1403981ea))) (q (q (w 0x85413e80f5013e 0x40ce830702b2 0x1411a8233003a 0x1b40cf82068077) (w 0x7402a804308ea 0x20c01882350466 0x98c1078340807b 0x8b4117847500da)) (q (w 0x8cc00e8055007a 0xf60418031046a 0x7c1e7819508ad 0x14c1e58009004e) (w 0x154041803d00a2 0xc411981eb046a 0xb4018803b000a 0xc8c10d8488807b)))))) (q (q (q (q (q (w 0x1044160404185ae 0xf5401383e3029a 0x7ac02a83df0002 0x8bc0218233003a) (w 0xc4002822b046a 0x8a400b4043807a 0x8b200bc00107aa 0xf8c0f680170682)) (q (w 0x740f58055004e 0xf541ef8233046a 0xc4021803d0002 0x5c128803a802f) (w 0xf3a00bc005005a 0x8cc07581eb004e 0xc4002823500aa 0x9e00083c70796))) (q (q (w 0xb620c8039060d 0xc641b581a305c1 0x5ac00a80d70642 0x8bc0a381450412) (w 0x34c01f4039824a 0x440a1403d81ba 0x98c1b58071007a 0x83c20481a30342)) (q (w 0x49412282c105c2 0x4601583490466 0x3c18c8313064a 0x8d402b8039009a) (w 0x401882330076 0x9c00b8005001a 0xe2401880288003 0x8ac116804d001e)))) (q (q (q (w 0x601380170002 0x33a002c0890439 0x634098843f043a 0xa5c06180c701f2) (w 0xc0a00bc08b0066 0xa94142402781ea 0x3140f980fc8053 0xee02484748063)) (q (w 0xa201ec46d04bd 0x764243402983d6 0x10d4080401f803e 0x2b2021c163026a) (w 0xd0c1a74045852e 0x5dc03f824100d2 0xc02b804702fa 0x640a28147045a))) (q (q (w 0x9f40164003824a 0x662138417060e 0x6440c581ab0131 0x16a016c075006e) (w 0xe4a01bc07903c6 0x11e116803d080e 0x13e000828f078d 0xab4141402d805a)) (q (w 0x46c05380c080a7 0x9ac0c4808b000a 0x9402f816480bb 0x7a4046805a804b) (w 0x15c01d803880bf 0x105c11a804700aa 0x1d4128812508d6 0x7c01280088073))))) (q (q (q (q (w 0xb3402f80390796 0xf24145826b000a 0xb402e830d07a6 0xf3c000828b009e) (w 0x961468000803f 0x4401e401f803e 0xc641c98251064e 0x134025800f000e)) (q (w 0xdc07b4011801a 0xfc41668011045e 0xa3c1ec83e1051a 0x125a008c01f0002) (w 0xfc405583230062 0xcc00883e9051a 0x414783d90516 0x14a008c01f05fe))) (q (q (w 0xb616980cf014e 0x804018c1e7083d 0xb409c82cb044e 0x17c00480050502) (w 0xb3402282d304d6 0xfd4173828d07e2 0xa2c14783d90022 0xf62008c01f0002)) (q (w 0x4008828f002e 0x2440144011803e 0xa6097808e803f 0xc1c16c81cb0851) (w 0x83c10a82630602 0x94411a8417003a 0x741718046806f 0x94420b8037046a)))) (q (q (q (w 0x56400f8306803b 0x7e0ce8251082e 0x76000828b003a 0x3fc0f5801b02c9) (w 0xb5c0578437050e 0xde13580010516 0x18a01cc01f07bd 0xee0ce8125001a)) (q (w 0xb2001c00d0005 0x6ec0b182c7026a 0xa341e7403d8156 0xf8a029c001008f) (w 0xf40204055851a 0x14000828b006e 0x13c000828b04d6 0x2201bc001008e))) (q (q (w 0x1141658201044e 0xfbc17382d30502 0x3dc0a38123003a 0x23403c82790022) (w 0x9b414f804f00b6 0xb34135822f03c6 0xdc1e480010516 0x24113842a807b)) (q (w 0xb4020c0450402 0xfbc17382d30502 0x4400e805f0062 0x9ac0028279059a) (w 0x76000828b009e 0x11606581770919 0x7ec12081e50455 0x117c0228047874a))))))))) (q (q (q (q (q (w 0x3400783890736 0x13400e801f024a 0x414582eb0096 0x4401b804f0162) (w 0x10200ec03d04f2 0xb402f80310502 0xe41f382e705a6 0x140088037059a)) (q (w 0x4145804f04d6 0x99c22f4005803a 0x1e40fd8273074a 0xec0a181e30622) (w 0x274160807d0456 0x114000828b07fa 0x12c026831d024a 0x94400c401d8006))) (q (q (w 0xe6c22f8047033a 0x1c1c4835d003a 0x12c026800f008a 0xfac092800d0006) (w 0xbac01b800500aa 0x13c05880110002 0x5c0274003859a 0x3ec06740038006)) (q (w 0x1e14683f0800b 0xa9a007c1e70545 0x12c11640118096 0x661478000802f) (w 0x76001824707f5 0x160b980e30009 0x78c11480b50179 0x36c209401f82fe)))) (q (q (q (w 0xaba016c18305de 0x97a018c0cf05d2 0xf4201bc221049e 0x106a01cc00308e2) (w 0x840b0403b82f6 0x7c11540218046 0x7e123817f082a 0xf22011c1330791)) (q (w 0xb441e4403d82a2 0x11602883c88083 0xf22023c08b0791 0xa41e44051887e) (w 0xd601a83c88053 0xf42005c00b0791 0x9c20c40558006 0x2c1e340278346))) (q (q (w 0x11e02383c68017 0xf202bc0c7078d 0xd2011c0450046 0x118c02a40358066) (w 0xd601a804e807b 0xf1a022c0c3078d 0x21c1e3404f823a 0x17614983c680b7)) (q (w 0xf1a019c033078d 0x2ac1e3402f805e 0x18605483c680bf 0xf1a031c0c1078d) (w 0x3141e34069817e 0x104023827280d7 0x1be019804480db 0x1a2039c05f0875))))) (q (q (q (q (w 0x1840d9405b80b6 0xbc02d406580ca 0x4dc0188009009e 0x17c15f82c70592) (w 0x3da017c07300ca 0xa0a009c0150026 0x17c15682c700ba 0x56169802f00e6)) (q (w 0xbe07280e700ad 0x14c02e801f00a9 0x3840dd8042803f 0x174019806f00d6) (w 0x25401f403180be 0x83401580f300e2 0x5ec1b783bd0446 0xc741888349064a))) (q (q (w 0x12c0088313091a 0x8ac11e80130072 0xc41f48125001a 0x7c00183f3048e) (w 0x541e5400d80a6 0x19a008c00d00a6 0x124025849b0036 0xe401b801300ea)) (q (w 0x91c019846b007a 0x9e402a8011024a 0xc6a006c00d00a6 0x17413580470082) (w 0x14c02a82470023 0xec1b5400d801a 0x32009c0170632 0x561e9800d8032)))) (q (q (q (w 0xe4123804d0025 0xb4128823500b2 0x15400a82db004e 0xe412182348027) (w 0x54009841704a2 0x56028826e8027 0x18c02280050041 0x100c1e5400580c2)) (q (w 0x441fc401780aa 0x3400b801d004a 0x52006c0190026 0x15c02080e3005e) (w 0x9bc0078013008e 0x9ac023803300da 0x414580070032 0x4c02080350006))) (q (w 0x4c0204003801a 0x360098028800f 0x8a007c013008d 0x4c00540118026) (w 0x3400880088017 0x14001800f000e 0x2c00780010516 0x190006))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2610571 : (runProg 5 (evenMask 217) (s2610571,get4 s2610571 0) p2610571).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h28 h36 h41 h44 h58 h59 h64 h76 h78 h79 h92 h108 h114 h120 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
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
  have u17 := (R (R Z3941 u14 14) u78 78)
  have u81 := (R (R Z3942 u14 14) u78 78)
  have u33 := (R (R Z3947 u14 14) u78 78)
  have u97 := (R (R Z3948 u14 14) u78 78)
  have u100 := (R (R (R Z3949 u14 14) u36 36) u78 78)
  have u53 := (R (R Z3955 u14 14) u78 78)
  have u117 := (R (R Z3956 u14 14) u78 78)
  have u56 := (R (R (R Z3957 u14 14) u78 78) u120 120)
  have u107 := (R u108 (R u100 (R u76 Z2258 76) 100) 108)
  have u106 := (R u108 (R u100 (R u76 Z2264 76) 100) 108)
  have u112 := (R u108 (R u100 (R u76 Z2267 76) 100) 108)
  have u124 := (R u108 (R u100 (R u76 Z2269 76) 100) 108)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u42 := (R (R (R Z3950 u14 14) u78 78) u106 106)
  have u43 := (R (R (R Z3951 u14 14) u78 78) u107 107)
  have u48 := (R (R (R Z3952 u14 14) u78 78) u112 112)
  have u60 := (R (R (R Z3958 u14 14) u78 78) u124 124)
  have good : Claims4 f s2610571 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z907 u17 17) u50 50),Z2641,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R u85 Z1171 85),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨Z1515,Z3613,Z1515,Z1515⟩⟩,⟨⟨(R u65 Z116 65),(R u56 (R u48 Z2019 48) 56),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z962 u17 17),(R u114 Z2797 114),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R Z1231 u120 120),Z3327,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z1566,Z3765,Z1566,Z1566⟩⟩,⟨⟨Z400,(R u48 (R u42 Z2330 42) 48),Z400,Z400⟩,⟨(R Z1037 u92 92),(R u121 Z2936 121),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1305,Z3430,Z1305,Z1305⟩,⟨Z1597,(R (R Z3896 u14 14) u78 78),Z1597,Z1597⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u85 Z1103 85),(R u57 Z3117 57),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R Z1388 u92 92),Z3503,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R Z1658 u92 92),Z4035,(R Z1658 u92 92),(R Z1658 u92 92)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u37 Z1910 37),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u114 Z922 114),Z2645,(R u114 Z922 114),(R u114 Z922 114)⟩,⟨(R u56 Z1189 56),Z3260,(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨Z1527,Z3641,Z1527,Z1527⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),(R u42 Z2135 42),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z970,(R Z2832 u53 53),Z970,Z970⟩,⟨(R u57 Z1245 57),Z3357,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z1580,Z3774,Z1580,Z1580⟩⟩,⟨⟨Z459,(R u42 Z2346 42),Z459,Z459⟩,⟨(R u21 Z1044 21),(R u121 Z2944 121),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z3471,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩,⟨Z1608,(R (R Z3944 u14 14) u78 78),Z1608,Z1608⟩⟩,⟨⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),(R (R (R Z642 u5 5) u14 14) u15 15),(R (R (R Z642 u5 5) u14 14) u15 15)⟩,⟨(R u85 Z1112 85),(R u121 Z3144 121),(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨(R Z1392 u92 92),Z3519,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u114 (R u100 Z1754 100) 114),Z4050,(R u114 (R u100 Z1754 100) 114),(R u114 (R u100 Z1754 100) 114)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u37 Z1960 37),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z936,(R u114 (R u100 Z2676 100) 114),Z936,Z936⟩,⟨Z1194,Z3317,Z1194,Z1194⟩,⟨Z1541,Z3649,Z1541,Z1541⟩⟩,⟨⟨(R u76 Z184 76),(R u43 Z2188 43),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z989,(R (R (R u56 Z2880 56) u64 64) u184 184),Z989,Z989⟩,⟨(R u121 Z1268 121),Z3415,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u79 Z1585 79),Z3824,(R u79 Z1585 79),(R u79 Z1585 79)⟩⟩,⟨⟨(R u76 Z488 76),(R u48 (R u43 Z2388 43) 48),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u21 Z1077 21),(R u121 (R u114 Z2981 114) 121),(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨(R Z1338 u92 92),Z3489,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R Z3959 u14 14) u78 78),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R Z1628 u28 28) u64 64) u160 160)⟩⟩,⟨⟨(R (R (R Z798 u12 12) u14 14) u15 15),(R u114 Z2590 114),(R (R (R Z798 u12 12) u14 14) u15 15),(R (R (R Z798 u12 12) u14 14) u15 15)⟩,⟨(R u21 Z1133 21),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨(R u21 Z1462 21),Z3525,(R u21 Z1462 21),(R u21 Z1462 21)⟩,⟨(R (R Z1788 u33 33) u36 36),Z4072,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u37 Z1972 37),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z945,Z2753,Z945,Z945⟩,⟨(R u56 Z1202 56),Z3321,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z1557,Z3665,Z1557,Z1557⟩⟩,⟨⟨(R u79 Z343 79),(R u37 Z2278 37),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1013 u28 28) u148 148),(R u57 Z2925 57),(R (R Z1013 u28 28) u148 148),(R (R Z1013 u28 28) u148 148)⟩,⟨(R u121 Z1280 121),Z3424,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u79 Z1589 79),Z3868,(R u79 Z1589 79),(R u79 Z1589 79)⟩⟩,⟨⟨(R u43 Z532 43),(R u48 Z2439 48),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u21 Z1082 21),Z3105,(R u21 Z1082 21),(R u21 Z1082 21)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),Z3496,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩,⟨Z1641,Z4019,Z1641,Z1641⟩⟩,⟨⟨Z883,Z2594,Z883,Z883⟩,⟨(R u85 Z1156 85),Z3206,(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨Z1504,Z3602,Z1504,Z1504⟩,⟨(R u37 Z1873 37),Z4153,(R u37 Z1873 37),(R u37 Z1873 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1905,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z908 u17 17) u50 50),Z2642,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1182,(R (R (R Z3233 u59 59) u64 64) u191 191),Z1182,Z1182⟩,⟨Z1518,Z3632,Z1518,Z1518⟩⟩,⟨⟨(R u65 Z117 65),(R u56 (R u48 Z2025 48) 56),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z967,(R (R Z2803 u117 117) u120 120),Z967,Z967⟩,⟨Z1235,Z3328,Z1235,Z1235⟩,⟨Z1571,Z3767,Z1571,Z1571⟩⟩,⟨⟨(R u1 Z408 1),(R u42 Z2335 42),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1039 u92 92),(R u121 Z2938 121),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z3441,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩,⟨(R u79 Z1598 79),Z3916,(R u79 Z1598 79),(R u79 Z1598 79)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u85 Z1104 85),(R u57 Z3118 57),(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨(R Z1389 u92 92),Z3505,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z1712,Z4043,Z1712,Z1712⟩⟩⟩,⟨⟨⟨Z35,(R u37 Z1911 37),Z35,Z35⟩,⟨(R u114 Z924 114),Z2647,(R u114 Z924 114),(R u114 Z924 114)⟩,⟨(R u56 Z1191 56),Z3263,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z1530,Z3642,Z1530,Z1530⟩⟩,⟨⟨(R (R Z165 u12 12) u36 36),(R (R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58) u170 170),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z971,Z2849,Z971,Z971⟩,⟨(R u57 Z1248 57),Z3359,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u79 Z1582 79),Z3814,(R u79 Z1582 79),(R u79 Z1582 79)⟩⟩,⟨⟨(R u42 Z469 42),Z2382,(R u42 Z469 42),(R u42 Z469 42)⟩,⟨(R u21 Z1046 21),(R u121 Z2945 121),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R Z1335 u92 92),Z3472,(R Z1335 u92 92),(R Z1335 u92 92)⟩,⟨Z1609,(R (R Z3945 u14 14) u78 78),Z1609,Z1609⟩⟩,⟨⟨(R u79 Z775 79),(R u121 (R u114 Z2516 114) 121),(R u79 Z775 79),(R u79 Z775 79)⟩,⟨Z1129,Z3158,Z1129,Z1129⟩,⟨(R u21 Z1449 21),Z3521,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z1765,Z4058,Z1765,Z1765⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u37 Z1969 37),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z941,(R u114 Z2677 114),Z941,Z941⟩,⟨(R u56 Z1195 56),Z3318,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z1544,Z3651,Z1544,Z1544⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),(R (R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59) u171 171),(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,⟨Z990,(R (R (R u56 Z2884 56) u64 64) u184 184),Z990,Z990⟩,⟨(R u121 Z1271 121),Z3417,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1586,Z3854,Z1586,Z1586⟩⟩,⟨⟨(R u76 Z499 76),(R u43 Z2394 43),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u21 Z1078 21),(R u121 Z3036 121),(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨(R Z1340 u92 92),Z3491,(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R Z3960 u14 14) u78 78),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R Z1629 u28 28) u64 64) u160 160)⟩⟩,⟨⟨(R u79 (R u76 Z808 76) 79),(R u114 Z2591 114),(R u79 (R u76 Z808 76) 79),(R u79 (R u76 Z808 76) 79)⟩,⟨(R u21 Z1141 21),(R (R Z3183 u58 58) u190 190),(R u21 Z1141 21),(R u21 Z1141 21)⟩,⟨(R u85 Z1475 85),Z3598,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u100 Z1797 100),Z4077,(R u100 Z1797 100),(R u100 Z1797 100)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u101 Z1996 101),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z946,(R u56 Z2767 56),Z946,Z946⟩,⟨Z1213,Z3322,Z1213,Z1213⟩,⟨Z1558,Z3668,Z1558,Z1558⟩⟩,⟨⟨(R Z349 u69 69),(R u37 Z2284 37),(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R (R Z1014 u28 28) u148 148),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u185 185),(R (R Z1014 u28 28) u148 148),(R (R Z1014 u28 28) u148 148)⟩,⟨Z1288,Z3425,Z1288,Z1288⟩,⟨Z1592,Z3870,Z1592,Z1592⟩⟩,⟨⟨(R (R Z533 u12 12) u15 15),(R u48 Z2444 48),(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,⟨(R u21 Z1083 21),(R u57 Z3106 57),(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),Z3498,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩,⟨(R Z1653 u92 92),Z4032,(R Z1653 u92 92),(R Z1653 u92 92)⟩⟩,⟨⟨Z894,Z2610,Z894,Z894⟩,⟨(R u85 Z1157 85),Z3207,(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨Z1507,Z3604,Z1507,Z1507⟩,⟨(R u37 Z1875 37),Z4167,(R u37 Z1875 37),(R u37 Z1875 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u37 Z1906 37),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z920,Z2643,Z920,Z920⟩,⟨Z1187,(R (R (R Z3234 u59 59) u64 64) u191 191),Z1187,Z1187⟩,⟨(R Z1521 u14 14),Z3637,(R Z1521 u14 14),(R Z1521 u14 14)⟩⟩,⟨⟨(R u65 Z126 65),(R u56 (R u48 Z2031 48) 56),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z968,Z2806,Z968,Z968⟩,⟨(R u57 Z1239 57),Z3351,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z1574 u15 15),Z3769,(R Z1574 u15 15),(R Z1574 u15 15)⟩⟩,⟨⟨(R u1 Z414 1),(R u48 (R u42 Z2340 42) 48),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1040 u92 92),(R u121 Z2941 121),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z3449,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩,⟨(R u79 Z1599 79),Z3917,(R u79 Z1599 79),(R u79 Z1599 79)⟩⟩,⟨⟨(R u76 Z546 76),(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u85 Z1106 85),(R Z3129 u53 53),(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨(R Z1390 u92 92),Z3506,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R (R Z1735 u33 33) u36 36) u50 50),Z4048,(R (R (R Z1735 u33 33) u36 36) u50 50),(R (R (R Z1735 u33 33) u36 36) u50 50)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u37 Z1912 37),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u114 Z925 114),(R u60 (R u56 Z2652 56) 60),(R u114 Z925 114),(R u114 Z925 114)⟩,⟨(R u56 Z1192 56),Z3294,(R u56 Z1192 56),(R u56 Z1192 56)⟩,⟨Z1533,Z3644,Z1533,Z1533⟩⟩,⟨⟨(R u76 Z175 76),(R (R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58) u170 170),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z972,Z2850,Z972,Z972⟩,⟨(R u57 Z1251 57),Z3375,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z1583,Z3816,Z1583,Z1583⟩⟩,⟨⟨(R u42 Z479 42),(R u48 (R u43 Z2383 43) 48),(R u42 Z479 42),(R u42 Z479 42)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u121 (R u114 Z2977 114) 121),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1336 u92 92),Z3475,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z1614,(R (R Z3946 u14 14) u78 78),Z1614,Z1614⟩⟩,⟨⟨Z777,(R u114 Z2588 114),Z777,Z777⟩,⟨(R u21 Z1130 21),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨(R u21 Z1456 21),Z3522,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R u43 Z1782 43),Z4063,(R u43 Z1782 43),(R u43 Z1782 43)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u37 Z1970 37),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z943,(R u100 Z2683 100),Z943,Z943⟩,⟨(R u56 Z1200 56),Z3319,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z1553,Z3661,Z1553,Z1553⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R (R (R (R u43 (R Z2193 u41 41) 43) u44 44) u59 59) u171 171),(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,⟨Z992,(R (R (R u56 Z2885 56) u64 64) u184 184),Z992,Z992⟩,⟨(R u121 Z1274 121),Z3418,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u79 Z1587 79),Z3866,(R u79 Z1587 79),(R u79 Z1587 79)⟩⟩,⟨⟨Z512,(R u43 Z2399 43),Z512,Z512⟩,⟨(R u21 Z1080 21),(R u121 Z3038 121),(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨Z1352,Z3493,Z1352,Z1352⟩,⟨(R (R (R Z1631 u28 28) u64 64) u160 160),Z4017,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z1631 u28 28) u64 64) u160 160)⟩⟩,⟨⟨(R u79 (R u76 Z809 76) 79),(R u114 Z2592 114),(R u79 (R u76 Z809 76) 79),(R u79 (R u76 Z809 76) 79)⟩,⟨(R u21 Z1142 21),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨Z1500,Z3599,Z1500,Z1500⟩,⟨(R u100 Z1801 100),Z4078,(R u100 Z1801 100),(R u100 Z1801 100)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u101 Z2000 101),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z954,(R (R Z2778 u50 50) u53 53),Z954,Z954⟩,⟨Z1219,Z3325,Z1219,Z1219⟩,⟨Z1560,Z3670,Z1560,Z1560⟩⟩,⟨⟨Z353,(R u37 Z2290 37),Z353,Z353⟩,⟨(R (R Z1015 u28 28) u148 148),(R u121 Z2932 121),(R (R Z1015 u28 28) u148 148),(R (R Z1015 u28 28) u148 148)⟩,⟨Z1294,Z3427,Z1294,Z1294⟩,⟨(R u79 Z1595 79),Z3871,(R u79 Z1595 79),(R u79 Z1595 79)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R u48 Z2450 48),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u21 Z1084 21),(R u57 Z3111 57),(R u21 Z1084 21),(R u21 Z1084 21)⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),Z3500,(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z1365 u28 28) u59 59) u155 155)⟩,⟨(R Z1655 u92 92),Z4033,(R Z1655 u92 92),(R Z1655 u92 92)⟩⟩,⟨⟨Z897,Z2613,Z897,Z897⟩,⟨(R u85 Z1159 85),Z3209,(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨Z1511,Z3606,Z1511,Z1511⟩,(R u37 Z1879 37)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u37 Z1907 37),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z921,Z2644,Z921,Z921⟩,⟨Z1188,(R (R (R Z3236 u59 59) u64 64) u191 191),Z1188,Z1188⟩,⟨(R Z1524 u14 14),Z3639,(R Z1524 u14 14),(R Z1524 u14 14)⟩⟩,⟨⟨Z139,(R u121 Z2109 121),Z139,Z139⟩,⟨Z969,(R u56 Z2811 56),Z969,Z969⟩,⟨(R u57 Z1242 57),Z3352,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z1577 u15 15),Z3773,(R Z1577 u15 15),(R Z1577 u15 15)⟩⟩,⟨⟨(R (R Z429 u41 41) u137 137),(R u48 (R u42 Z2341 42) 48),(R (R Z429 u41 41) u137 137),(R (R Z429 u41 41) u137 137)⟩,⟨(R Z1041 u92 92),(R u121 Z2943 121),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z3469,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z1606,(R (R Z3943 u14 14) u78 78),Z1606,Z1606⟩⟩,⟨⟨(R (R u76 Z612 76) u92 92),Z2488,(R (R u76 Z612 76) u92 92),(R (R u76 Z612 76) u92 92)⟩,⟨(R u85 Z1109 85),(R u121 Z3132 121),(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨(R Z1391 u92 92),Z3517,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u114 (R u100 Z1750 100) 114),Z4049,(R u114 (R u100 Z1750 100) 114),(R u114 (R u100 Z1750 100) 114)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u37 Z1959 37),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u114 Z929 114),(R u60 (R u56 Z2665 56) 60),(R u114 Z929 114),(R u114 Z929 114)⟩,⟨Z1193,(R (R (R Z3316 u112 112) u120 120) u124 124),Z1193,Z1193⟩,⟨Z1539,Z3645,Z1539,Z1539⟩⟩,⟨⟨(R u76 Z181 76),(R (R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58) u170 170),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z980,(R (R Z2856 u117 117) u120 120),Z980,Z980⟩,⟨(R u121 Z1265 121),Z3412,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1584,Z3823,Z1584,Z1584⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),(R u48 (R u43 Z2387 43) 48),(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u121 Z2979 121),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z1337 u92 92),Z3488,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z1620,(R (R Z3954 u14 14) u78 78),Z1620,Z1620⟩⟩,⟨⟨(R u48 Z797 48),(R u114 Z2589 114),(R u48 Z797 48),(R u48 Z797 48)⟩,⟨(R u21 Z1131 21),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨(R u21 Z1461 21),Z3524,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u43 Z1785 43),Z4064,(R u43 Z1785 43),(R u43 Z1785 43)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u37 Z1971 37),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z944,(R u114 (R u100 Z2689 100) 114),Z944,Z944⟩,⟨(R u56 Z1201 56),Z3320,(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨Z1554,Z3663,Z1554,Z1554⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R (R u43 (R Z2194 u41 41) 43) u44 44) u59 59) u171 171),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R Z1011 u28 28) u148 148),(R u57 Z2923 57),(R (R Z1011 u28 28) u148 148),(R (R Z1011 u28 28) u148 148)⟩,⟨(R u121 Z1277 121),Z3420,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1588,Z3867,Z1588,Z1588⟩⟩,⟨⟨(R u43 Z528 43),(R u48 Z2437 48),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨(R u21 Z1081 21),(R u121 Z3040 121),(R u21 Z1081 21),(R u21 Z1081 21)⟩,⟨Z1358,Z3495,Z1358,Z1358⟩,⟨(R (R (R Z1632 u28 28) u64 64) u160 160),Z4018,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z1632 u28 28) u64 64) u160 160)⟩⟩,⟨⟨(R u76 Z820 76),(R u114 Z2593 114),(R u76 Z820 76),(R u76 Z820 76)⟩,⟨(R u21 Z1143 21),Z3199,(R u21 Z1143 21),(R u21 Z1143 21)⟩,⟨Z1501,Z3601,Z1501,Z1501⟩,⟨(R u100 Z1867 100),Z4152,(R u100 Z1867 100),(R u100 Z1867 100)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z2011,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z959 u17 17),(R u114 Z2796 114),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨Z1220,Z3326,Z1220,Z1220⟩,⟨Z1562,Z3756,Z1562,Z1562⟩⟩,⟨⟨(R Z376 u136 136),Z2329,(R Z376 u136 136),(R Z376 u136 136)⟩,⟨(R Z1036 u92 92),(R u121 Z2934 121),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1296,Z3428,Z1296,Z1296⟩,⟨(R u79 Z1596 79),Z3872,(R u79 Z1596 79),(R u79 Z1596 79)⟩⟩,⟨⟨(R u76 Z541 76),(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R Z1102 u150 150),(R u57 Z3112 57),(R Z1102 u150 150),(R Z1102 u150 150)⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),Z3501,(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z1366 u28 28) u59 59) u155 155)⟩,⟨(R Z1657 u92 92),Z4034,(R Z1657 u92 92),(R Z1657 u92 92)⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),(R (R Z2616 u59 59) u179 179),(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R u85 Z1170 85),Z3211,(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨Z1513,Z3612,Z1513,Z1513⟩,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2610571 ok2610571)
