import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2599016 : Store4 := (node (node (node (node (node (lf 57349) (lf 1433647) (lf 1540282755446358038) (lf 3260747)) (node (lf 9731956871) (lf 1396149973036711974) (lf 15101321431) (lf 3473791)) (node (lf 10268893331) (lf 12953575607) (lf 2023639) (lf 10268893331)) (node (lf 1319057) (lf 5436465223) (lf 3195163) (lf 1319057))) (node (node (lf 13221601413) (lf 16040583343) (lf 123159866671256) (lf 3359067)) (node (lf 7674638256168252850312) (lf 94905178124558541550665754) (lf 141302345474265) (lf 7674638256168252850312)) (node (lf 18143619768341) (lf 1153027620231053472) (lf 1711436586065559612) (lf 18143619768341)) (node (lf 123708011454617) (lf 8781650092566125265038) (lf 3506473) (lf 123708011454617))) (node (node (lf 13355835527) (lf 1466419) (lf 68725987057749) (lf 3342691)) (node (lf 46732801155093) (lf 68723570810925) (lf 8389501005) (lf 46732801155093)) (node (lf 1269907) (lf 14430101703) (lf 17249042656) (lf 1269907)) (node (lf 12282355879) (lf 123159329751244) (lf 3408183) (lf 12282355879))) (node (node (lf 84122371432583) (lf 33538661720085) (lf 14832804045) (lf 3506547)) (node (lf 12147925125) (lf 139100905971885) (lf 202317522370640) (lf 12147925125)) (node (lf 14966546575) (lf 14631420108) (lf 3211535) (lf 14966546575)) (node (lf 3288703013) (lf 51132995510293) (lf 3547567) (lf 3288703013)))) (node (node (node (lf 1089541) (lf 4228243495) (lf 8191327264458147414166) (lf 3375445)) (node (lf 11745222791) (lf 135802505322663) (lf 1008928926708973774) (lf 1245208)) (node (lf 14429659287) (lf 864796144299327662) (lf 1024123) (lf 14429659287)) (node (lf 12953329817) (lf 5302181903) (lf 3211553) (lf 12953329817))) (node (node (lf 1105927) (lf 401455) (lf 6376087635) (lf 3293533)) (node (lf 1812127763) (lf 12819325083) (lf 9445746397716005191840) (lf 1812127763)) (node (lf 1261021641035644936) (lf 5167947781) (lf 141304224653533) (lf 1261021641035644936)) (node (lf 3557072901) (lf 6510223439) (lf 3244331) (lf 3557072901))) (node (node (lf 1122313) (lf 3959873587) (lf 12839492374438441861196) (lf 3285391)) (node (lf 10268876947) (lf 12953559227) (lf 16980484301) (lf 10268876947)) (node (lf 12550627475) (lf 117661570228358) (lf 3187075) (lf 12550627475)) (node (lf 1333091880531165192) (lf 5704933395) (lf 3522871) (lf 1333091880531165192))) (node (node (lf 83572548509830) (lf 1387141674136010772) (lf 1826911) (lf 3219847)) (node (lf 7822230218758660702340) (lf 1564735) (lf 202317387923504) (lf 7822230218758660702340)) (node (lf 999903581619568790) (lf 7315529805) (lf 3490065) (lf 999903581619568790)) (node (lf 7315234853) (lf 1531274456545656852) (lf 3211591) (lf 7315234853)))) (node (node (node (lf 4630683653) (lf 11879702695) (lf 9076798001593970114710) (lf 3490133)) (node (lf 18143082831881) (lf 1107986125593821334) (lf 1585320401457348688) (lf 1736788)) (node (lf 12282159251) (lf 1441187619047702560) (lf 1007675) (lf 12282159251)) (node (lf 15101075617) (lf 14027448519) (lf 3326241) (lf 15101075617))) (node (node (lf 4764917767) (lf 4362477613) (lf 14967070875) (lf 3408225)) (node (lf 14161240211) (lf 9224227824150620029082) (lf 2900067) (lf 14161240211)) (node (lf 7969714099905612644488) (lf 117111747289221) (lf 1139548160517701820) (lf 7969714099905612644488)) (node (lf 11611185285) (lf 5436448785) (lf 3457327) (lf 11611185285))) (node (node (lf 1140924421) (lf 12148170899) (lf 15101305051) (lf 3457393)) (node (lf 14295408787) (lf 16980091067) (lf 1957999) (lf 14295408787)) (node (lf 846764701211852940) (lf 180324605132808) (lf 3260675) (lf 846764701211852940)) (node (lf 162730942431240) (lf 14698586323) (lf 3277119) (lf 162730942431240))) (node (node (lf 11611021453) (lf 99517749035156) (lf 6510338135) (lf 3441021)) (node (lf 30238247673863) (lf 4362592311) (lf 1666398938913718322) (lf 30238247673863)) (node (lf 35736342700049) (lf 14027432133) (lf 3211543) (lf 35736342700049)) (node (lf 11879686285) (lf 990910679573217428) (lf 3408201) (lf 11879686285)))) (node (node (node (lf 11074084997) (lf 12819226791) (lf 123709622493337) (lf 3424599)) (node (lf 114908697043081) (lf 4228358203) (lf 123710025212121) (lf 114908697043081)) (node (lf 14429642887) (lf 869299194305052832) (lf 2072701) (lf 14429642887)) (node (lf 12953329809) (lf 13893165199) (lf 3375401) (lf 12953329809))) (node (node (lf 11208302727) (lf 4362477585) (lf 53332555817045) (lf 3514795)) (node (lf 46730922074131) (lf 68723570860085) (lf 15839297700) (lf 46730922074131)) (node (lf 1269787) (lf 1630279) (lf 210014909087806) (lf 1269787)) (node (lf 3691372583) (lf 663569) (lf 3473717) (lf 3691372583))) (node (node (lf 1677860873) (lf 1482805) (lf 139103322218709) (lf 3359091)) (node (lf 14295441557) (lf 12953559213) (lf 16040706222) (lf 14295441557)) (node (lf 990895282853150860) (lf 181425459019852) (lf 3449251) (lf 990895282853150860)) (node (lf 1532077) (lf 981902380739747986) (lf 3440961) (lf 1532077))) (node (node (lf 13758734477) (lf 34638307680295) (lf 12913153249393756520526) (lf 3359103)) (node (lf 47832446984199) (lf 11732417495893935570990) (lf 2056403) (lf 47832446984199)) (node (lf 1297071879269580816) (lf 13758931085) (lf 3424537) (lf 1297071879269580816)) (node (lf 12684992653) (lf 1761367) (lf 3539273) (lf 12684992653))))) (node (node (node (node (lf 141838207991812) (lf 3288719399) (lf 1540278906820018198) (lf 3293515)) (node (lf 96216999387271) (lf 1396149973036711958) (lf 15101321423) (lf 3506559)) (node (lf 100615582834835) (lf 12953575599) (lf 2023607) (lf 100615582834835)) (node (lf 1581217) (lf 6376005711) (lf 3293467) (lf 1581217))) (node (node (lf 11074183301) (lf 16040452239) (lf 1794139) (lf 3440987)) (node (lf 7674638256168252833928) (lf 12819341499) (lf 141302345441489) (lf 7674638256168252833928)) (node (lf 13745439023113) (lf 1153027620096835744) (lf 1711436585126035516) (lf 13745439023113)) (node (lf 123708011454609) (lf 1712209) (lf 3522857) (lf 123708011454609))) (node (node (lf 13355901063) (lf 3691421747) (lf 68725987057741) (lf 3178861)) (node (lf 46732801122309) (lf 11658630518499585720364) (lf 8389500973) (lf 46732801122309)) (node (lf 1532059) (lf 118211393151111) (lf 17249042624) (lf 1532059)) (node (lf 11745419399) (lf 1728595) (lf 3424567) (lf 11745419399))) (node (node (lf 84122371432581) (lf 1387141674136125476) (lf 16980353237) (lf 3252619)) (node (lf 14295408773) (lf 16980091061) (lf 202317522370608) (lf 14295408773)) (node (lf 14966841499) (lf 1679437) (lf 3244303) (lf 14966841499)) (node (lf 4094042157) (lf 1531274456545771588) (lf 3178821) (lf 4094042157)))) (node (node (node (lf 1409359877) (lf 7449468967) (lf 9076798002144061571222) (lf 3391829)) (node (lf 13892706439) (lf 855784546461073558) (lf 1843297) (lf 1474612)) (node (lf 100615582834823) (lf 1581121) (lf 8389615707) (lf 100615582834823)) (node (lf 15100813465) (lf 7449862223) (lf 3244321) (lf 15100813465))) (node (node (lf 1543577607) (lf 4362477615) (lf 6376087579) (lf 3211615)) (node (lf 82814444134824463330082835) (lf 16845889723) (lf 9445746397716005126304) (lf 82814444134824463330082835)) (node (lf 1261025489527685128) (lf 5704818693) (lf 1153060609606910172) (lf 1261025489527685128)) (node (lf 1315079681447600132) (lf 53331750412305) (lf 3260715) (lf 1315079681447600132))) (node (node (lf 1677795335) (lf 3691405331) (lf 12839492372788973043788) (lf 3375473)) (node (lf 99516071190675) (lf 139101174472891) (lf 16980484269) (lf 99516071190675)) (node (lf 14698373275) (lf 4765294601) (lf 3195139) (lf 14698373275)) (node (lf 162730942447652) (lf 6107619411) (lf 3391803) (lf 162730942447652))) (node (node (lf 83572548509828) (lf 103915996881045) (lf 53332690034775) (lf 3375485)) (node (lf 1237015) (lf 35738356244535) (lf 1007699) (lf 1237015)) (node (lf 999903581619568782) (lf 6241755205) (lf 3358995) (lf 999903581619568782)) (node (lf 7315365933) (lf 119311307530389) (lf 3293511) (lf 7315365933)))) (node (node (node (lf 4630814725) (lf 12819243183) (lf 123709622509781) (lf 3539285)) (node (lf 26940249612297) (lf 1107989974220062870) (lf 1585320401457348640) (lf 1753174)) (node (lf 14429642899) (lf 1441187619047604256) (lf 16980599003) (lf 14429642899)) (node (lf 10805780625) (lf 14966989007) (lf 3227941) (lf 10805780625))) (node (node (lf 4765048839) (lf 4362477585) (lf 14698569883) (lf 3440993)) (node (lf 7748434236364146507923) (lf 1548349) (lf 1941701) (lf 7748434236364146507923)) (node (lf 972865490711134356) (lf 13758931077) (lf 1153060608667254972) (lf 972865490711134356)) (node (lf 12148056197) (lf 6510223437) (lf 3375413) (lf 12148056197))) (node (node (lf 1677795333) (lf 12550856883) (lf 14832853205) (lf 3482023)) (node (lf 117110136283283) (lf 106115557138605) (lf 909391) (lf 117110136283283)) (node (lf 990879889287708812) (lf 180325276237832) (lf 3293443) (lf 990879889287708812)) (node (lf 385069) (lf 14295916691) (lf 3350935) (lf 385069))) (node (node (lf 13758505101) (lf 846776247694688404) (lf 6510338127) (lf 3473789)) (node (lf 47830433718279) (lf 4362592303) (lf 2056439) (lf 47830433718279)) (node (lf 53328528744465) (lf 15906513101) (lf 3277079) (lf 53328528744465)) (node (lf 15906250925) (lf 972894631594852500) (lf 3424585) (lf 15906250925)))) (node (node (node (lf 13221568645) (lf 11745419407) (lf 123159866687700) (lf 3473751)) (node (lf 6493974569610265067656) (lf 4094124083) (lf 123710025179345) (lf 6493974569610265067656)) (node (lf 14429905047) (lf 1153027620231151792) (lf 68726792364093) (lf 14429905047)) (node (lf 15100813457) (lf 16040845519) (lf 3408169) (lf 15100813457))) (node (node (lf 13355786375) (lf 106114751783057) (lf 68725987057755) (lf 3539297)) (node (lf 46732801122323) (lf 35738221977645) (lf 1630375) (lf 46732801122323)) (node (lf 155035032051730) (lf 5839118407) (lf 210014908956734) (lf 155035032051730)) (node (lf 3154436103) (lf 6510223377) (lf 3506485) (lf 3154436103))) (node (node (lf 1677860873) (lf 33538661834789) (lf 15101305045) (lf 3391859)) (node (lf 99516071190661) (lf 139101174472877) (lf 7449976913) (lf 99516071190661)) (node (lf 10403111055) (lf 1695949) (lf 3514795) (lf 10403111055)) (node (lf 1532079) (lf 1744981) (lf 3473729) (lf 1532079))) (node (node (lf 918828891648401540) (lf 34638307680279) (lf 123710025195735) (lf 3383707)) (node (lf 10256632912558071889926) (lf 106115691405495) (lf 2056371) (lf 10256632912558071889926)) (node (lf 1297089471455625232) (lf 15906480269) (lf 3473689) (lf 1297089471455625232)) (node (lf 15906349229) (lf 52232641470535) (lf 3162443) (lf 15906349229))))) (node (node (node (node (lf 1106053) (lf 4228259887) (lf 1540282755446259734) (lf 3342667)) (node (lf 11745239183) (lf 1396146124410372118) (lf 14967070935) (lf 3539327)) (node (lf 10268893319) (lf 12819325111) (lf 16577650871) (lf 10268893319)) (node (lf 1843361) (lf 6375989319) (lf 3326235) (lf 1843361))) (node (node (lf 13221666949) (lf 1450033) (lf 6376104027) (lf 3178845)) (node (lf 1204243) (lf 12685107355) (lf 141302345441441) (lf 1204243)) (node (lf 18143619751945) (lf 1613893) (lf 141304224768237) (lf 18143619751945)) (node (lf 1351717) (lf 6510223439) (lf 3162411) (lf 1351717))) (node (node (lf 13356032135) (lf 3959857203) (lf 68725718556749) (lf 3309933)) (node (lf 10182836929063844724740) (lf 11658900736126696767532) (lf 7315497005) (lf 10182836929063844724740)) (node (lf 1794203) (lf 13893165191) (lf 17248813248) (lf 1794203)) (node (lf 12282290311) (lf 5839167571) (lf 3473719) (lf 12282290311))) (node (node (lf 79174032212100) (lf 1387141674136125460) (lf 16980353229) (lf 3449251)) (node (lf 14295670933) (lf 16980091053) (lf 1657385143260282928) (lf 14295670933)) (node (lf 855771900466610318) (lf 5436448837) (lf 3440913) (lf 855771900466610318)) (node (lf 7315267629) (lf 1531274456545771540) (lf 3227973) (lf 7315267629)))) (node (node (node (lf 4630585349) (lf 7449600047) (lf 9076770979996205891734) (lf 3424597)) (node (lf 13892968591) (lf 1107989974220161190) (lf 53332690051105) (lf 1490998)) (node (lf 118207768879239) (lf 35738356260897) (lf 8389615675) (lf 118207768879239)) (node (lf 12953329809) (lf 7449731087) (lf 3277089) (lf 12953329809))) (node (node (lf 4764803079) (lf 4362477613) (lf 104576584825608357357961242) (lf 3318163)) (node (lf 10134659219) (lf 12550824091) (lf 9445746397715736690848) (lf 10134659219)) (node (lf 1261025489527668744) (lf 1459212463857246212) (lf 1153060609606910140) (lf 1261025489527668744)) (node (lf 99517413499013) (lf 6510223437) (lf 3309867) (lf 99517413499013))) (node (node (lf 1677795335) (lf 12282405043) (lf 123709890978005) (lf 3408241)) (node (lf 117108257235091) (lf 12685107381) (lf 15906480301) (lf 117108257235091)) (node (lf 10403094669) (lf 180325276237892) (lf 3227907) (lf 10403094669)) (node (lf 162730271342600) (lf 5839151123) (lf 3178813) (lf 162730271342600))) (node (node (lf 1155085) (lf 103366241173668) (lf 6510338139) (lf 3391869)) (node (lf 30238247673875) (lf 4362592315) (lf 1007667) (lf 30238247673875)) (node (lf 999903581619536014) (lf 7315497029) (lf 3178773) (lf 999903581619536014)) (node (lf 11879686309) (lf 119311307415701) (lf 3342663) (lf 11879686309)))) (node (node (node (lf 9463472261) (lf 11879702671) (lf 119311441764505) (lf 3359063)) (node (lf 82209907429028706310520840) (lf 9076653868811560468630) (lf 1585320401457250336) (lf 1835104)) (node (lf 118209782145171) (lf 1441187618913386528) (lf 16980598971) (lf 118209782145171)) (node (lf 12953329817) (lf 16040730831) (lf 3309863) (lf 12953329817))) (node (node (lf 9597689991) (lf 532529) (lf 9224371956933029675162) (lf 3473761)) (node (lf 1220629) (lf 35738222026805) (lf 1941669) (lf 1220629)) (node (lf 972865490711134344) (lf 14295801989) (lf 7449862207) (lf 972865490711134344)) (node (lf 98967590576260) (lf 794705) (lf 3391797) (lf 98967590576260))) (node (node (lf 1677795333) (lf 12282388627) (lf 16980353243) (lf 3506545)) (node (lf 10268876933) (lf 12953559221) (lf 909359) (lf 10268876933)) (node (lf 990895282853200020) (lf 180325276221448) (lf 3326211) (lf 990895282853200020)) (node (lf 163831125229612) (lf 14698602707) (lf 3375425) (lf 163831125229612))) (node (node (lf 11610988677) (lf 103366241058964) (lf 6376087639) (lf 3506557)) (node (lf 47832447000599) (lf 4228341815) (lf 2023635) (lf 47832447000599)) (node (lf 53330676293657) (lf 14027432077) (lf 3375385) (lf 53330676293657)) (node (lf 12684992677) (lf 990909030104334484) (lf 3457353) (lf 12684992677)))) (node (node (node (lf 10000375941) (lf 16040452263) (lf 119311374647448) (lf 3490135)) (node (lf 7674566190327676371080) (lf 8254890043) (lf 141302345490649) (lf 7674566190327676371080)) (node (lf 118209782145159) (lf 1153027620231151776) (lf 1711436586065690716) (lf 118209782145159)) (node (lf 15101075617) (lf 14966972559) (lf 3424553) (lf 15101075617))) (node (node (lf 10134610055) (lf 106114751766673) (lf 68725718605909) (lf 3228003)) (node (lf 29138736029701) (lf 68723839311925) (lf 135255903748262) (lf 29138736029701)) (node (lf 155037179535378) (lf 5839052807) (lf 210014103650366) (lf 155037179535378)) (node (lf 3691307015) (lf 123709085573265) (lf 3522869) (lf 3691307015))) (node (node (lf 139273) (lf 33538661834773) (lf 15101305037) (lf 3424627)) (node (lf 117108257235077) (lf 16980123837) (lf 7449976881) (lf 117108257235077)) (node (lf 12819062935) (lf 1794253) (lf 3547567) (lf 12819062935)) (node (lf 12483674284) (lf 51132995624981) (lf 3506497) (lf 12483674284))) (node (node (lf 1216014781417381894) (lf 30239992635415) (lf 15101321435) (lf 3408255)) (node (lf 10256777027746147745798) (lf 12953575611) (lf 1728691) (lf 10256777027746147745798)) (node (lf 1297089473536073744) (lf 8707854109071898083468) (lf 3490073) (lf 1297089473536073744)) (node (lf 15906218125) (lf 52232641372183) (lf 3195211) (lf 15906218125))))) (node (node (node (node (lf 9798992004) (lf 7449485359) (lf 9076798002144061571270) (lf 3359055)) (node (lf 13892722831) (lf 1396149973036613654) (lf 14967038159) (lf 1179664)) (node (lf 12282175639) (lf 12819292335) (lf 2056315) (lf 12282175639)) (node (lf 10805780625) (lf 7449731143) (lf 3178785) (lf 10805780625))) (node (node (lf 7231862348606289805445) (lf 3288719377) (lf 6241869907) (lf 3277149)) (node (lf 1543675923) (lf 16845873339) (lf 8302034753247350751392) (lf 1543675923)) (node (lf 1261025489527685140) (lf 5704884293) (lf 141304224768189) (lf 1261025489527685140)) (node (lf 3557138469) (lf 663631) (lf 3195179) (lf 3557138469))) (node (node (lf 7305658333200028598407) (lf 3557187603) (lf 12839366271999406669900) (lf 3342701)) (node (lf 10182981044251920580612) (lf 106115557187765) (lf 1639378441399271468) (lf 10182981044251920580612)) (node (lf 12550627475) (lf 14430036103) (lf 3162371) (lf 12550627475)) (node (lf 3288637449) (lf 6107603027) (lf 3506487) (lf 3288637449))) (node (node (lf 83572078723204) (lf 1387137825643986964) (lf 9298167940976811344076) (lf 3187075)) (node (lf 117110136283269) (lf 9298023808194401697964) (lf 202317522141232) (lf 117110136283269)) (node (lf 999887088542466190) (lf 6241787981) (lf 3457297) (lf 999887088542466190)) (node (lf 4094009381) (lf 1531270608053633044) (lf 3162439) (lf 4094009381)))) (node (node (node (lf 2483200005) (lf 91277957943850287122137102) (lf 9076798002144061472918) (lf 3473749)) (node (lf 927837190414786694) (lf 1107989974220161174) (lf 53332689952801) (lf 1572928)) (node (lf 118209782161559) (lf 1441187619047702576) (lf 1007707) (lf 118209782161559)) (node (lf 15100813457) (lf 100949364644900102929432590) (lf 3293473) (lf 15100813457))) (node (node (lf 2617434119) (lf 401453) (lf 14832853147) (lf 3375457)) (node (lf 14161207443) (lf 16845856923) (lf 9445746396616225063072) (lf 14161207443)) (node (lf 720660063086346376) (lf 14295867589) (lf 1153060609606779068) (lf 720660063086346376)) (node (lf 12148121765) (lf 663629) (lf 3326251) (lf 12148121765))) (node (node (lf 73735) (lf 12550840499) (lf 139103322218715) (lf 3441009)) (node (lf 12147925139) (lf 139100906021045) (lf 138554371571884) (lf 12147925139)) (node (lf 12684845205) (lf 1477224662940811272) (lf 3252619) (lf 12684845205)) (node (lf 162730942447624) (lf 14430150867) (lf 3211583) (lf 162730942447624))) (node (node (lf 9731940485) (lf 103366241173652) (lf 53332690001999) (lf 3416479)) (node (lf 47830433718291) (lf 35738356211759) (lf 679987) (lf 47830433718291)) (node (lf 1318945) (lf 7315628109) (lf 3227925) (lf 1318945)) (node (lf 12685025453) (lf 990910679573217476) (lf 3375433) (lf 12685025453)))) (node (node (node (lf 10000343173) (lf 16040468655) (lf 123709622509721) (lf 3408215)) (node (lf 82209907429036952849055752) (lf 1531963) (lf 1585320401323032608) (lf 2064508)) (node (lf 12282159239) (lf 141300197744817) (lf 138555311210682) (lf 12282159239)) (node (lf 15100813465) (lf 14966972615) (lf 3326247) (lf 15100813465))) (node (node (lf 10134560903) (lf 401425) (lf 1810525) (lf 3490145)) (node (lf 29138736029715) (lf 68723839311931) (lf 15906414757) (lf 29138736029715)) (node (lf 972865490711117960) (lf 116561924366468) (lf 210014909087838) (lf 972865490711117960)) (node (lf 1368103) (lf 6510223377) (lf 3424565) (lf 1368103))) (node (node (lf 73733) (lf 12550824083) (lf 123709890928845) (lf 3539313)) (node (lf 12147957909) (lf 139101174472885) (lf 16040714415) (lf 12147957909)) (node (lf 990895282853200012) (lf 647245) (lf 3350935) (lf 990895282853200012)) (node (lf 1433773) (lf 14430134419) (lf 3408193) (lf 1433773))) (node (node (lf 13758472325) (lf 1499191) (lf 6376054863) (lf 3539325)) (node (lf 47832446984211) (lf 4228309039) (lf 2023603) (lf 47832446984211)) (node (lf 53330676293649) (lf 14832738501) (lf 3408153) (lf 53330676293649)) (node (lf 11611185293) (lf 990910679573102740) (lf 3490121) (lf 11611185293)))) (node (node (node (lf 11074117765) (lf 12819226767) (lf 123159866687640) (lf 3539287)) (node (lf 7674638256168252850316) (lf 4228341787) (lf 141302345490641) (lf 7674638256168252850316)) (node (lf 1253401) (lf 9445602264933595480224) (lf 1711436586065690684) (lf 1253401)) (node (lf 106113677861009) (lf 16040714383) (lf 3457321) (lf 106113677861009))) (node (node (lf 11208351879) (lf 97318457409680) (lf 53332555767885) (lf 3309923)) (node (lf 46730922074117) (lf 68723839311917) (lf 1941613) (lf 46730922074117)) (node (lf 155037179789339) (lf 1468220762757849094) (lf 141304224555201) (lf 155037179789339)) (node (lf 1324087980348203014) (lf 123709085556881) (lf 3359031) (lf 1324087980348203014))) (node (node (lf 204809) (lf 29140480991253) (lf 16980386013) (lf 3473779)) (node (lf 117110136316053) (lf 12685058221) (lf 7449747505) (lf 117110136316053)) (node (lf 12819062927) (lf 1794255) (lf 3383707) (lf 12819062927)) (node (lf 1417261) (lf 46734814781461) (lf 3522881) (lf 1417261))) (node (node (lf 1216014783430647814) (lf 34638307581975) (lf 123710025162959) (lf 3441023)) (node (lf 10256777044238822162438) (lf 106115691372719) (lf 137455463973042) (lf 10256777044238822162438)) (node (lf 1319065) (lf 1695823) (lf 3522841) (lf 1319065)) (node (lf 8707709976289488437388) (lf 1540282755446358086) (lf 3244363) (lf 8707709976289488437388))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa4a34cc4630a61 0x18ca145c28b09ee 0x1a6e2bc82938cca 0x3840d682df04e9) (w 0x1a76126828e835b 0x100234fc5090a75 0x13ac1f146a1878a 0x13ac29d46a38a3a)) (q (w 0x1a9e1bc807a8d4b 0x1aa612180c104c9 0x1852355c2d504dd 0x19ec2df46ad8cf6) (w 0x19b2358c5750d5f 0x1ad631886b38cde 0x6e414046b78a3a 0x153c2d481d505ee))) (q (q (w 0x23a35cc0030a9a 0x1ab42ba46bb8446 0x14ec27682828d7b 0x156c33f85c70d7f) (w 0x1b0630c861d0ab2 0x1b0e241847d06c1 0xfc2362c4ef0801 0xa0a363c52b09f2)) (q (w 0xf141f246c98486 0x1b3633d86788d97 0x33c0a846cf8cd6 0x13d420746d18282) (w 0x1acc32644098812 0x1b4e270851d081f 0x1b5617e830303b9 0xfc236bc1890269)))) (q (q (q (w 0x64434746d981be 0x19bc2eb46db8d2a 0x1b7e33485fc8dbb 0x403f83590ac2) (w 0x1fe33d862e8003 0x1b8624a85618cf2 0x157e2af865909e1 0x182a32cc6650b6d)) (q (w 0x1b9631886e38cde 0x18da03fc07f0c29 0x18de2ee86158c72 0x1b742da46e7892a) (w 0x1bae282828e8dd3 0x14da376c6650c19 0x1bc61ff86ef89d6 0x1752379c2f10a75))) (q (q (w 0x19a42c046f58cf6 0x3ee2b880fa8b03 0x5922b8c6af0ba9 0x13dc13746f782fe) (w 0x1bee0bf81668df3 0x99a37ec07902ad 0x19ec32546ff8486 0x1c0e27d852c8e03)) (q (w 0xd642d6862d0c05 0x944137470583aa 0xe241c686f08e0f 0x7542ab85ae8713) (w 0x16be1e783f0871b 0x772378c2e30a5d 0xba418947098a2a 0x1c3623183f08e17))))) (q (q (q (q (w 0x16d2387c1ed03b9 0x18e42dd47118cde 0xf9c13387138c22 0x1c5e171826e8e2b) (w 0x184237ac6f50cf1 0x143c29d47198c72 0x13d427e82908e37 0x1c7e27783e68e3b)) (q (w 0x19e22d6c5ad03a9 0x1a9420046798e02 0x1c5e12687168e03 0x1c860ca82dd0645) (w 0x19c22b8c5710621 0x1c8e29086598cb2 0x148414086af0cd5 0xa02392c50905e2))) (q (q (w 0x15c4140472785e2 0x1b74336457185e2 0x16d4337859a8cdb 0x167433285d88dbb) (w 0xe5c21884888e53 0x992395c16d02ca 0x199430c472d89de 0x17ca397c67f0c33)) (q (w 0x1cce31987318cca 0x170a39ac49506a6 0xa042e1c67f0cca 0x153239cc53b0e6f) (w 0xc2d4873b8cc6 0x1cfe17081dc8e7b 0x193c3a0c6650b39 0x1d1621b83f48e87)))) (q (q (q (w 0x17fa39fc2cf0e7d 0x1cee1ac80030e76 0x110c35bc6b70921 0x1ad635a85208e8f) (w 0x90c1314749892e 0x1d3612682708e97 0x17c23a7c47107fd 0x10d2305c60b0cde)) (q (w 0x115421a4751828a 0x90c1404753828a 0xb4417281dc8eab 0x59c154830885a3) (w 0x155c2aa42a982da 0x155e12880b28aab 0x9bc18281f503b9 0x1d5e126869d04e2))) (q (q (w 0xa3a3acc25309fd 0x18e430e475b8602 0x1c1a3aec5c70c3b 0x94c0ee4707819e) (w 0x1d8617887548ebf 0x14823b1c51309fd 0x19c428e47658a12 0x1d9e1f2860d0ab2)) (q (w 0xc423b4c3c507fd 0x125a3b5c2650dd2 0x304365476d876a 0x1d763ae82848edf) (w 0x17da3b8c4c30a3d 0x1dce2d085f78c72 0x4b42bfc55d0afd 0x1dde16c86d48eeb)))))) (q (q (q (q (q (w 0x1de60c183230642 0xf923bdc3bb0929 0x19c4308852109d6 0x16dc2dd85590ab6) (w 0x153c2a680028ab7 0x156430683e48a9b 0x1484132867109de 0x5cc24b454f8ab6)) (q (w 0x16de0a181688ab3 0x153a306c0590255 0x1472308c0c1057a 0x1d7c147477d86da) (w 0x934136475f8382 0xa4e149859c8eff 0x73c2cec55d0b45 0x17262ae85c88b47))) (q (q (w 0x17c3c0c3b506a5 0x1e160a181568f07 0x16f237fc0c10dfd 0x1cf40ea45bd8aba) (w 0x1e1e0d7877e8e7b 0x15623c4c733092d 0x156c1324559876a 0xaf4060855b89da)) (q (w 0x16a40ea46118c22 0xf94275851c8b53 0xd623c5c6090cd6 0xb1c0ee45ff8bfe) (w 0xb7c16681dc8f1b 0x1e4633685228f1f 0x18d4328c6530ca1 0x1bc427d82728f27)))) (q (q (q (w 0x16d433785768f2b 0x13a42ae86568b6b 0x7d4137455d8bbe 0x1e6606082668f2f) (w 0x15ec2fac6530be9 0x7fe03881fe8f37 0xf9a3cec79b0259 0x13b4379479f8c16)) (q (w 0x1e8e03781588f43 0xc4a3d2c4cb0a61 0x1e743c047a78bb2 0x13b429d479d80be) (w 0x1eae37185768f53 0x10fc1f147ad87ce 0x15242a380028f5f 0x1526329859e8a8f))) (q (q (w 0x1d74201459f8af6 0x1ece078812a8f63 0xd823dac5cf05f1 0x19942bc47b7828a) (w 0x99a3dcc5d90af3 0x13bc20145b58b6a 0x1ef602f812a8f77 0xc543dfc7b90255)) (q (w 0x1f0e0c181588f83 0x102a3e2c0bd0259 0x5040aa47c788d2 0x1f2e038809e8f93) (w 0x1f36202807f0929 0x1d3a3cdc79b0255 0xcd41fb47cf80fe 0x1f4e02f812c8fa3))))) (q (q (q (q (w 0x1f5613280b507e9 0x1f5e1e9825509fd 0x3443ecc1410165 0x1dd63ba863a8fb7) (w 0x166231bc637092d 0x1c322dfc5bf0cf6 0x5140aa47dd87a6 0x1f860bf816c8fbf)) (q (w 0xab615782ad09fd 0x1f8e26182c10a3d 0x18ae1ac86df0c55 0x23a152c2a505cd) (w 0x8cc18a42e78436 0x1e36169878c8dbf 0x1eda3f2c1b304e1 0x1b0c0b681690732))) (q (q (w 0x1fa63b983508fcf 0x4b23f5c32507ed 0x1fb602f81cf0b3e 0x9b23f7c05f039d) (w 0x7cc29684fb03da 0x1fce1dc83528fe3 0x14dc3fac67909cd 0x1fe630583548fef)) (q (w 0x101a3fdc1b3000d 0x1a3fec3d508f6 0xb640ee47ff822a 0x11414848018592) (w 0x7dc0ac40458086 0x2016332864e9007 0x1fda403c64b09cd 0xce425e47f78a12)))) (q (q (q (w 0x4ca405c4d11013 0x9d2406c135002e 0x20142f9480f81ae 0xee41aa84e90be7) (w 0x8f436a480580ba 0x9ba408c31d0646 0xa32409c52f09f6 0x50c15848158382)) (q (w 0x20660a18154902f 0x93c387c2130e1d 0x206e191826f04ea 0x147440ec40f09d1) (w 0x20861928354903f 0xa411c3b906a9 0x142440f45558aaa 0x20960f984b8903f))) (q (q (w 0xc72413c05d06a9 0xa42414c2b305d2 0x2140b6482b838a 0x87610e828c905b) (w 0x93434e82190521 0x17ce2f98352905f 0x1a72418c5031029 0x1e5c13848338a06)) (q (w 0x20d63cf83508f2f 0x5b22efc5e10bbd 0x1786183828b0436 0x56241bc2110515) (w 0x20bc3ab4839803e 0x20ee04383a08eaf 0x77241ec45907e1 0xc8241fc2db0596))))))) (q (q (q (q (q (q (w 0x12f2190c2ff106e 0x1743f9483789a2 0x210e28485389083 0x206e16b881b0639) (w 0x1a9a35dc39f0d75 0xfc17346a78042 0x1aae06b86aa85cf 0x1d7a3f8c2e10fe1)) (q (w 0x6143f3475f8a06 0x20460c688108fcf 0x20121c4c4770711 0x154c0014805846e) (w 0x152e2a580028aa7 0x2aa001c5510005 0x16940ea40ab8ad6 0x15ae2d381d48aa3))) (q (q (w 0x83a0eac5ab03a9 0x172c150420f8b62 0x16962fd83588543 0xd622d3c5fd06b1) (w 0x180c1ac45ab8c02 0xd6630283588b63 0x10b21c7c607071d 0x188c21645cb8c42)) (q (w 0x17ee31e84b0885b 0x12c22fec6410961 0x196c27844b18c7e 0x180e32e84f08c03) (w 0x13c2302c66109e1 0x19ec05544f18cbe 0xe3e33d838e8157 0xa822e5c67b0b95)))) (q (q (q (w 0x19bc30042a18cde 0x159e32985668c03 0x180a107c653041d 0x18e42b446038cca) (w 0x15f631c857c8ad3 0x15422f3c6670bcd 0x199c2d245518cce 0x152e334854a8b4b)) (q (w 0x169a2b5c6690ad5 0x198c2b745a78cd2 0x164e33185928adf 0x17ea2f2c6630bc9) (w 0x192400145fb8cc6 0x75632481d48007 0x160a2d5c6490b55 0x18b42c745838c5a))) (q (q (w 0x17ae31685ea8b1f 0x154a303c62d0c51 0x18b42d845538c5a 0x16162e985848b63) (w 0x16422cbc5d30b2d 0x1d7c14545918ba6 0x91c122873c8ba7 0x188613482650352)) (q (w 0x40e0858103000d 0x1a14311c5c90505 0xf3419e854c8c53 0x1a316c401080a) (w 0x1b04350463987a6 0x18fe3a184e88c7b 0x141c25e84d10a71 0x19260ba876c8c83))))) (q (q (q (q (w 0x194e109821f0135 0x1cea011c02304d9 0xd5232dc3c9078e 0x1e241aa465d876a) (w 0x1b8c38f82648cbf 0x7cc38446618e22 0x153a331c5330a5e 0x8ec0ee454f8ab6)) (q (w 0x3b42a6455b847a 0x199e17483188ccb 0xd62334c46d0e35 0x4f2337c3a90766) (w 0x13e420640a98152 0x19ee1278816827b 0x1c2618f855b0a2a 0x1d4a38dc2350629))) (q (q (w 0x1c7e289848507aa 0x9441eb81130165 0xd6239ec0cf0282 0x156c34347438872) (w 0xe00185728ea7 0x191426340ff81fe 0x158424945738b62 0x191621c846d0cd2)) (q (w 0x3b43afc24b0505 0x10e423684928f13 0x211e26884e6908b 0xd82424c08102d9) (w 0xa12425c487090a 0x1c404d484d837a 0xece1d984968137 0x1d12332c0f10cc9)))) (q (q (q (w 0x1b3435f4745816a 0x1afe31d862f0b92 0x1022161c5cd0585 0x1434290484f890e) (w 0x214e230836090a3 0x21560898119000d 0x14e208ec11d0ffd 0x4b2103c205040e)) (q (w 0x93413747ff816a 0x21660f1852290af 0x4b242dc2b710a1 0x1dfa42ec053017e) (w 0x2e4225477f85ae 0x17fc2d5854d0c4e 0x2186288853a90bf 0xd4a431c3cf07e9))) (q (q (w 0xbb4188486580be 0x1ece02587b290cf 0x218a42cc1e510b1 0x167c0e84869864a) (w 0x21a2436c12d10d7 0x3941fa4869816a 0xba429d486f879e 0x21ce08d829490e3)) (q (w 0x3ac19c84690811 0x21de239853a90eb 0x9ba43cc5110a71 0x219a43dc2830482) (w 0x1ccc1aa4867856e 0x102a43ec4950e67 0x218a08ec505023a 0x18ec192857f0ffe)))))) (q (q (q (q (q (w 0xf8a3ffc49510fa 0x1ee4096487f878e 0x119422a83609103 0x221628a85309107) (w 0x1abc36687a10505 0x221e366853a8f43 0x27a444c2f70b59 0x2204189488b80de)) (q (w 0x11cc23685b0911b 0x11cc23685fe911f 0x167e2cf812a9123 0xe441e04893839e) (w 0x225634d84948783 0x1ccc2484897825a 0x175435782828e67 0x130c3c883149133))) (q (q (w 0x5140a84791857e 0x1e8617887a09137 0xc4a3d3c5790f4d 0x1e8617887a10baa) (w 0x227624986e507c9 0x1a011c02304dd 0x142429b489f87ae 0x228e03981589143)) (q (w 0x2052452c085013d 0x158434f4815860e 0x229e1ca84d88ac3 0x101a454c0e504e5) (w 0xaf428f48ab8672 0x2be05783d8915b 0x1dea457c3b50921 0x140c41548b182e6)))) (q (q (q (w 0x207640e851e9167 0x100245ac10f0265 0x1fc20048b789d6 0x12cc1f7407f8926) (w 0x43c38e840c9173 0x139c3c984969177 0x4cc01b81368f27 0x22fe0f98530917b)) (q (w 0x9d2460c23d0631 0x12dc1fa48c3835e 0x9bc27d84fd0a62 0x23163568400896f) (w 0x231e06a8063025d 0x1f9210ec2210439 0x156c3bc48c981ce 0x3041f248cb8592))) (q (q (w 0x3bc0798554919b 0x17fc1ac862d119f 0xcec1c4838e91a3 0xe2636686ad09a6) (w 0x1f921c7c8cb1021 0x156c18c48cb81c2 0x104c2d748d3831a 0x235602d88228b5f)) (q (w 0x1e1a46bc5ef06a5 0x216418a48d985be 0x10a41f24859857e 0x3d42014429884a) (w 0x2376121826491b7 0x237e1f7802507e1 0x1b02470c175024d 0x12a2471c47105e2))))) (q (q (q (q (w 0x1c4c13248e58316 0x1b6620c86d88e27 0x1032473c08d02d9 0xb7429948e98a02) (w 0x23b624188e691d7 0x14c2311c6230c3d 0x5409848ef8992 0x1032478c0d502b2)) (q (w 0x9921cbc40b072e 0x23d62af88f38b66 0x23de15e88990621 0x1bca47cc2330625) (w 0x90c30048fb8a12 0x23fe22b83f691fb 0x240620380430815 0x240e08c83430811))) (q (q (w 0x5b2482c1190821 0x23ea483c18b020a 0xd0c208490988e2 0x105406c870c8687) (w 0x1b5418c490b879e 0x67416a8154921b 0x24461e983f0921f 0xf9a489c1fd099d)) (q (w 0xafc3b847138e26 0x11740c284a68ee3 0x245e1788282922b 0xee427349198486) (w 0x7ec267491b8472 0x10d62288434923b 0x73c48fc1b70979 0x139a490c5f90b3a)))) (q (q (q (w 0x19442724923846a 0x1b86370853c89cb 0x1cfe39f87a503b9 0x24961ea84850815) (w 0x22ea385c70b0529 0x22ee28280390076 0xac2493c0d90265 0xaf418841498292)) (q (w 0x24a636282848563 0x10242058347113d 0x1cc0a9489f8a02 0x1ce2496c45d1257) (w 0x14242b88725091a 0x85c26c457185e2 0x24be281828c8e4b 0x1c123acc5030eb1))) (q (q (w 0x2212498c2f505ee 0x1552442c1dd05a2 0x155a499c0bb0186 0x1cfa49ac3d301a6) (w 0x77239fc307060a 0xb0429042a38546 0xd041ce8410926f 0x106c099408f811e)) (q (w 0x24ee26684b89273 0x154c426c0f91099 0x7a4291493d8b5a 0x1acc38882c104c6) (w 0x25062388700927f 0x223602c82331119 0x4b2377c6ef0801 0x22ec09a494380b2)))))))) (q (q (q (q (q (q (q (w 0x251627e82709177 0x139a3aec75d0801 0x11c429b4947876a 0x19f437949498a12) (w 0x253622086ca9297 0xeca4a7c3b7092d 0x13e41fa43b3887e 0xe4e1c984ae92a3)) (q (w 0x205a4a9c50f0c01 0x202c377495584a6 0x1194295480b880a 0xf3c209883c92af) (w 0x51428b84fe907b 0x244e1bd891292b3 0x24b240ac5031029 0x5c4446492d8336))) (q (q (w 0x23e280808e911b 0x1e42320c4f30c81 0x11dc1c447918462 0x1c260c187088713) (w 0x1a6034800500d5 0x1c22035c3a70711 0x1d0c1f1438985ba 0xe94027865b1266)) (q (w 0x30c1a68351075a 0x10e421f83588e13 0x256e2fd85a88e87 0x14dc0f5820d0532) (w 0x1804341851d0d3e 0x1a8430b861d0d66 0x25761e2824b01ee 0x7ac10682990b51)))) (q (q (q (w 0x1a0c28e869f0a6e 0x100c30b861d0d66 0x15bc2a3833d01f2 0xa64444456f8ada) (w 0x1a0c28e869f03d6 0x222630b861d0d66 0x19ac28e81eb0b51 0x9ec14c82f70abe)) (q (w 0x180412e80c492bf 0x17f44af853b0cfa 0x3e407a854d0aaa 0x4ec216456f8ade) (w 0x14dc14c84d30b62 0x222434185830d3e 0x15bc350861d0c32 0xc9c19583c512ba))) (q (q (w 0x15542fe855e885b 0x1a7c19e80f704f6 0x1ab436683ff0802 0x148421683e48adf) (w 0xcac2b7866b0c12 0x256c302442d878a 0x9ec14c82f703d6 0x100434f851d0a42)) (q (w 0x1c6435686cd0cea 0xf1421683e30c12 0x15be3fc83e2885b 0x1a0e28984550de1) (w 0x1bc635786ad1251 0x1a82444c41d0951 0x4a235ec1270d7a 0x3bc200492981ea))))) (q (q (q (q (w 0x11143be83e292b7 0x3124aec6b30dc6 0x6aa062c5470ada 0xaf42b841e183c2) (w 0xe4c25445718486 0x3dc07c80c48727 0xcac32d495f81ea 0x146c26083e507d2)) (q (w 0x258e22f853092c3 0x80e101820b09cd 0x138427381e50ae5 0x90c44c830e83cb) (w 0x7e4151489985e2 0x1bec0a98155043e 0xbc07e41f982d2 0x102207ec2830502))) (q (q (w 0x14f210fc0370076 0x11d429b42a38fea 0x63c0b346fb8a1e 0x11d423b87048feb) (w 0x259e2ef830e92cb 0xef41b049698cee 0x124a4b6c3bf12d7 0x1c124b7c49506ce)) (q (w 0x10543494971874a 0x35400349738d12 0x16ac31349758192 0x25e6499835892ef) (w 0x22724bdc3b50545 0xd324bec46b0872 0x14aa4bfc3a50676 0x7ec0ac498189f6)))) (q (q (q (w 0x43c14741fd83fa 0x111a4c1c4fd09ea 0xc7a312c5a50c4a 0x17f20fdc1fb03e6) (w 0x3ea4c2c33d1266 0x29c06240fb8a96 0x261e06d87e4818b 0xfd24c4c3270e75)) (q (w 0xcdc25c498b81ce 0x20260db8808931b 0x263e12180f50505 0x17fa4c8c03b0691) (w 0xd1c48249938bf6 0x26561a484bc920b 0x265e28484710859 0x4a24ccc0c10251))) (q (q (w 0x130c382499b8afe 0x267e2fd8600933b 0x257a4d0c0f70801 0x1e824d1c3e30022) (w 0x1e86238817501ea 0x1a4d2c45b0955 0x42409749a781c2 0xad415d838c9353)) (q (w 0x55c00e81549357 0x1ba6374830e803b 0x17b24d6c4410c21 0x5d418949af8aaa) (w 0x26ce2c985a89363 0x26d6285843d0a39 0x2724dbc05f03a1 0x2ec07d49b980de)))))) (q (q (q (q (q (w 0x26f613083149377 0xed44dfc4710921 0x231607588c49383 0x18a2440c8810629) (w 0x23ec314c6c10d8a 0x227a4e1c2f101ea 0x27160c58109101a 0x21924e3c24504c5)) (q (w 0x10f443f49c98672 0x95408887da90ff 0x2e409447db87a6 0xd541b584969397) (w 0x199409349cd875a 0xd642c8817c939f 0x274e26984e693a3 0x15324eac05f06a9))) (q (q (w 0x1c124ebc5a9037a 0x8d418749d98a22 0x143415c851e93b7 0x277e26a85a893bb) (w 0x278615f8231061d 0xac24f1c66f0929 0x189c22442b182ea 0x107c38644498b56)) (q (w 0x1c361b384e88c4f 0x27961c183850699 0x279e17982ed0b59 0xfda4f4c3c512b9) (w 0x117c47549eb8036 0x38c3e848eb8a7e 0x24e606b89388fa3 0x27b62a885cd0589)))) (q (q (q (w 0x3f24f7c0f90a99 0x9543ec40038006 0x27c619583e881fb 0x249a4f9c1eb09d1) (w 0x5dc47c49f5832a 0x27de061854c91f3 0xe0e1c5838309cd 0xb8c4b184b504e5)) (q (w 0x140c180869c93f3 0x27f602c81d093f7 0x147a4ffc0330399 0x89418f450d8a1a) (w 0x7340f081ce9403 0x100c1a5812883c3 0x28160a181649407 0x280e1e28a0307cd))) (q (q (w 0x67429f845f1111 0x282612485ac940f 0x1cea505c0d70e2d 0xc8a506c32b0676) (w 0x157a507c2d70a7e 0x21c4147429d853a 0x742438c4f30a0e 0x11a508c00b001e)) (q (w 0x9a2509c08100c2 0x26ea50ac1a70576 0x143c1ac49bb8186 0xe1e29e853b070e) (w 0x28344c2850f0abd 0x261605d83c5064e 0x3ea50bc3010639 0x218207dc0310186))))) (q (q (q (q (w 0x69c35c486185ea 0x15542fe46b98486 0x286e04080469433 0x287628882990a75) (w 0x287e11782290b51 0x17fa510c36f098d 0x271a511c445087a 0x29c07d49c78572)) (q (w 0x165c0df40fb87fe 0x14722cbc33b06b2 0xcf45064a2589da 0xb44ff4a27864e) (w 0xbc01581cc93ff 0x13a2015c9ff0806 0xdbc386436d86da 0x1c361c184250892))) (q (q (w 0xdb6337836d06b1 0x27fe19e804f06a1 0x13a23afc0f70ebd 0x164c50f4a29846a) (w 0xa76124829c9457 0xc620d5c1e90355 0xbbc2d641e9844a 0xb0e2a882c2945b)) (q (w 0x9a517c0eb0265 0xb42014a3180de 0x28d627682629467 0x28de15a82bb0b59) (w 0x100a51aca350a41 0x77251cc0f9067a 0x5640aa80710286 0xc140ee4a3b85a2)))) (q (q (q (w 0xf6c5034a3d860e 0x24e60bf8938940f 0x246a51fc14103f1 0xbec0ee491b89a2) (w 0xb4440c81dc85f7 0x233c1c083589033 0x2fc24a884512de 0x28fa1c0c4710242)) (q (w 0xbfc17d4a3f8202 0x24e6075893885f7 0x15524c4c32b1311 0x14e2520c0b9017e) (w 0x17f44a94a4389aa 0x14e426e830e92a7 0xaf428f87e313ce 0x16dc0ee4a458a12))) (q (q (w 0x81c18745b7947a 0x292626a84e2948f 0x254a3dac56b0f69 0x254e19589890aaa) (w 0x45c525c111000d 0x293e008865c949b 0x1854350838107fd 0x1a1c0c3c50c3a)) (q (w 0x4060808a51820a 0x1a824a7c177129d 0x280a529c47111c6 0x171c371857d0c3a) (w 0xcec46b4a038b82 0xb8c40748d780d6 0x295626581dc901f 0x265a52bc21302d9))))))) (q (q (q (q (q (q (w 0x1e3c13a49978882 0x177c32b4a5981ae 0x297637289c094b7 0x29223e7c7cf1381) (w 0x266c30f4a49840e 0x2676260899c9337 0x297e228845d06c1 0x14e252dca5b0625)) (q (w 0x1e9c095420b8416 0xc4a3d3c05b0472 0xc9c2244a618456 0x29962fa835294c7) (w 0x1b523d3c1710f4d 0x299e296831d0996 0xcec47d872f0ed1 0xbcc523472f88ee))) (q (q (w 0x29a60268128948f 0xd62535c33907fd 0x280c4c74a6d919e 0x264c3004a6f81ea) (w 0x29ce022800694e3 0x29d6222843d0e09 0x197424a805102f1 0x183c37185f50c62)) (q (w 0x1644499855507ce 0x10fc21c8743141a 0x14619d83b5078a 0x1b3e3b286cf1211) (w 0x5c402d82391101 0x283618382949103 0x1b961f286e50921 0x2d43cfc79f0cb9)))) (q (q (q (w 0x15762ae830e94ef 0x298e1f38a6307c9 0x1a8253cc439144d 0x1b9c47c46238c46) (w 0x278a53dc3bb02ee 0xaec186838d12fa 0x11c434a49e3878a 0x4a253ec68f0a7e)) (q (w 0x3cc2bb86171466 0x29fe3718a629467 0xd441d7805514d9 0xf9c30785f5069a) (w 0xff407783c51312 0x2a0633e853a94db 0x562175c2eb1459 0x79c4f64a2d8566))) (q (q (w 0x1122542c2991507 0x2862224c3e3075e 0x2a1e38988f50656 0x1ae2544c6d50639) (w 0xf8424846b98352 0xc7410986629517 0x289c3a747798ef2 0x2a1c2d9850f0d5a)) (q (w 0x1c4e1e282650e26 0x1d3c1f28a7907cd 0x16cc2dd86ad0e32 0xa7435c4a79878a) (w 0xa7630986090b92 0x289c302861d07fd 0xf9c16284390a22 0x17f42e6829d07ca))))) (q (q (q (q (w 0x79c0d485550a8e 0x3e43898a7904ce 0xf14121847101ee 0x9945418266858b) (w 0xbd417b861f0b7a 0x90c16286230d42 0x286414e42c588e2 0x16f413282670352)) (q (w 0x1ec214ec2430c26 0xd222e6c1bd067a 0xe7c15446058082 0x15ba1cfc4d70736) (w 0x65450b461d864a 0x1ec602e88228c47 0xf92411c3b7104d 0x1e0250bc3c514ba))) (q (q (w 0x1fc436a4a1980ba 0x18323f8ca0f063a 0x5cc4a1460d82e6 0x5cc3bd869b141f) (w 0x29760608a6e8ef7 0x29aa4cdc99b0d41 0x21ac0944a6b8d5a 0x3cc077898890d7)) (q (w 0x11c402f899a94df 0xea442f4a798182 0x12541d988450096 0x2fc1e2812b00fe) (w 0x1ab4317861f0afe 0x2a2203fc4710d42 0x1ae413343a98322 0x2a1e289852e908b)))) (q (q (q (w 0x77240bc81703b9 0x6f43ae4a898112 0x714003475d81f2 0x18bc4628132951b) (w 0x285c24888c5816a 0xc741098663086e 0x6541da82dd0e42 0xf6c20d8471078a)) (q (w 0x1c8634483f90916 0x1741dc84370c39 0x7b434386630972 0xea440882130996) (w 0xf1416e831d0646 0x204608383208753 0x1c8434a81a10751 0x135438243a98d12))) (q (q (w 0x27044628a168e43 0x23f434648c5878a 0x17ec27d8507102a 0x12fc2ff8531110a) (w 0x19444a384e909a6 0x22161da86170c36 0x1442e980f70d19 0x1d3c200833d01d6)) (q (w 0x10fc21b83c5110a 0xc9453b40518872 0x1d4c25c815900ba 0x76426581ed03e2) (w 0x89418b805105ba 0x654462843705ba 0xfe41ed841b078a 0xea453e853f0d2a)))))) (q (q (q (q (q (w 0x2d451740518d12 0xc0434682c50c7a 0xb74028831905d2 0x1a5453e8689032a) (w 0x14fc1ed841b0a32 0x1fea028c3f90752 0x35c4078707117a 0x144345818905ae)) (q (w 0x1a241d4853f0836 0x2042028c3f907b6 0xc0434642c58312 0x60c18e82e914ba) (w 0x2d40c1881a862f 0xa540e088168753 0xbf433d441b8a06 0xc0452688328cf7))) (q (q (w 0x1a2c16e83168ff7 0x235c537431780a2 0xf1402f899b0f3e 0x30450b8439076a) (w 0x1443458a7d0d2a 0x266a18bc3170a7e 0x1e7e07a805f0752 0x11a42388a070d29)) (q (w 0xc5c08f83f90f3e 0x5bc436479f80a2 0xbec18d831d044a 0x69402f82d7035e) (w 0x1e7c34683a90efe 0x27521d4c31700a2 0x1ab42fa862f1516 0x3d4350899b0c36)))) (q (q (q (w 0x8c3fd477f80be 0xb5c3bf868d049a 0x14fc53e8695076a 0x1a3c18b80510752) (w 0xc5e51e841a80a3 0x5640a2807906c1 0x1ea413343a982aa 0x1dfe4aa81dc8837)) (q (w 0x115628984550a61 0x186c37185f50e11 0x1d0c19d874f0c2e 0x3dc389893307c2) (w 0x11c4121875d14a6 0x1ab40154709878a 0x174a015c9330b3a 0xeac24a4713947a))) (q (q (w 0x1e7e08381348757 0x28da3fdc9e70545 0x2952407c1b90aa6 0x28f43bf48118a2a) (w 0x255a3bfc5310996 0x12c4cd48178992 0x2884272488581e6 0x2274321866f0c6a)) (q (w 0x15441c689e312fa 0x14641e282f3061a 0x14415a82bb08e2 0x134c3a1889c89cb) (w 0xaec272830d071a 0xbcc1768471078a 0xda42b944e580a2 0xc4a1b4c92309c6))))) (q (q (q (q (w 0x17540e4807d0122 0x17143578549041e 0x158c26a81b90ec2 0x8d42a9854d146e) (w 0x12c095407d85e2 0x79c0df81c88123 0x154c179859513ce 0x3cc0918313062a)) (q (w 0x2fc03f85dd0b42 0x5d41c087a10172 0x11c402882350a32 0x5d402f889680ff) (w 0x83e0ba879c837f 0xb4429788110a65 0x15461da81be8703 0x1c122b1c4bf1451))) (q (q (w 0xbb42de806b142a 0x28a42ae86570c96 0x14ac29784bf0566 0x28541b4452b846a) (w 0x184c30785bd0ca2 0x11d45318369846a 0x704506455d88ee 0x177c29a830e8b2b)) (q (w 0xda611a861306d2 0x15fc5198a6d0251 0xf1453186130dc6 0x261412189ba8c87) (w 0x1b8c35683e30d42 0x1f3c318862f067a 0x11c406083c51382 0x4fe215813e8cdf)))) (q (q (q (w 0x10e44ff897f12f1 0x1e02215c3e1087e 0x11ac4c48a27009e 0x10ac1f1849108de) (w 0x195437187310c2a 0xed41e2864d0c9e 0x26243d6446f8176 0x25f409683a501de)) (q (w 0x5d40df8a79110a 0x1d861e2847100be 0x1b3403586fb14c5 0xf14326864b0dc6) (w 0xc9c37d87048f3b 0x1984366806b142a 0x192c17682f30b7a 0x139c15186570c9a))) (q (q (w 0x69c0154661846a 0x15cc1ac85f90bde 0x10fc21c842b09a6 0x11bc337892309d2) (w 0xed411a8519078a 0x134c403402b80a2 0xd32215c3a700d6 0x8ac51b446f875e)) (q (w 0x1e863b9865c8cdf 0xc523d6c45f0701 0x69c13147cf8dce 0x1e8e06a87a2900f) (w 0x14428c83c50ab9 0x1ab407d86a08abb 0x4c402481d10b32 0x30405a83c5020e))))))))) (q (q (q (q (q (q (q (q (w 0x3ee060868904ee 0x10fc21c872112f5 0x10ac2388a1709ca 0x139602882b50576) (w 0x1a140db859d0fdd 0x1dfc27d88710522 0x266c075871303ae 0x117c159868900be)) (q (w 0x14411a84e50d2a 0x138a350c5030d16 0x1f9c25e84d10f3a 0x12fc26483070382) (w 0x117c28c89630efe 0x140c2ca47218a06 0x140c41589748b2b 0x7dc03a898c8f3b))) (q (q (w 0x1e740ac407980f2 0x1eb40ee852500f2 0x1c8427d85150b2a 0xf6c0c286a1020e) (w 0x139434a845f0566 0x1a86028868b046a 0x2c6058843307b1 0xc4c41389d502f5)) (q (w 0x17d42c78327075e 0x183c51b89650bbe 0x298c26a85350c26 0x10ac28c84750aba) (w 0xf1427282b50576 0x252a15dc051046a 0xf9c53189530a1e 0x1d7431e80f7053a)))) (q (q (q (w 0x1a84346824305e2 0xf14272842b0a32 0x1a2c02882bb046a 0x41c27d8594853b) (w 0x1a341c084d50a56 0x10dc21f84390d12 0x1d8438485450cc2 0x122c23883b5142e)) (q (w 0x259a15dc0510616 0x21c4147868505d2 0x75c172877f09f6 0x17c4cd80eb0e26) (w 0x117c28182350d12 0x14414e82bb0d2a 0x20dc37d43d98d16 0x1c641ff8a630672))) (q (q (w 0x16cc2dd86ad0d9a 0x7042ca824104ca 0xf14083872105a2 0xffe281842b0a32) (w 0x1b3438887a904c9 0x10ce18785d50bae 0x1e4272c97502b1 0xb440ee81c50a4a)) (q (w 0x14542ca82950f5a 0xba408383ff09f6 0xf6c1ec81970866 0x1a5422f8503046a) (w 0x1a2c028829d0576 0x11d41b48a6287b3 0x10ac1e2851907b2 0x14414e82bb046a))))) (q (q (q (q (w 0x13c0e742bb8d16 0xbc4374826486d3 0xaec34643d98486 0x8d4345829d07b2) (w 0x239c1b0429d80a2 0x1dfc264849d060e 0xaee22f85310a5e 0x1eb40ee852500f1)) (q (w 0x1a1ffc4fb0b2a 0x4c403d843380c2 0xaec26584c911e2 0x5040a283ff0a62) (w 0x65c0aa8159020e 0x140c15682bb88be 0x1a240cb81550162 0x1a5422f82b30182))) (q (q (w 0xf6c1fc80b50056 0x14ae07c85cc8163 0x8d421583c500fa 0x1f4058868c80fb) (w 0x30c028825d04c2 0x1f6345829d0176 0xf6c0aa81430575 0x1fea058c19708be)) (q (w 0xa434385530772 0xde41998007013e 0x12e42688223042e 0x26440d281a7097a) (w 0x127c24e813101f6 0x120c1b084c9102e 0x70411a83f908fa 0xac34a81970a06)))) (q (q (q (w 0x165412a84fb016a 0x2ec0608689020e 0x265207dc0510186 0x23604680890446) (w 0x2340b6846901f5 0xb941688a3d0382 0xfe428181070162 0xac34a8197016a)) (q (w 0xe1a058c0c10d12 0xd441aa870d075e 0x1cc4328804907c6 0x24cc4a986cd0dc6) (w 0x175c2ec85db025e 0xc3c07580f90baa 0x1a3412182f11132 0x2d428c83c50162))) (q (q (w 0x8d4215807d0176 0x1440158695032e 0x1a2c14e80c10d12 0x2c6126898680fb) (w 0x23207dc4811389 0x1424216408d8436 0x7e60bf81f884bb 0x165a15dc3a711ad)) (q (w 0x118c25b442d867a 0x127e17180e504ea 0x28fa07dc41701f5 0xb443bf44b78192) (w 0x163e02f89288abb 0x165e17180d70df1 0x17361d780570e75 0xa52330c1711285)))))) (q (q (q (q (q (w 0x1a22350c4f309f6 0x14434a84710aa2 0x1544505829c8aa3 0x32c54645518d1a) (w 0x7ae0f584e28dd3 0x1bee51e882d0b6d 0x1774384c1b70e15 0x1af42be87ed01d6)) (q (w 0x93428187d3046a 0x248c1d789648d7b 0xbb4179853503ce 0x19442ee8313062a) (w 0x17c2bd857d10da 0x1af4385c7d3046a 0x1a2414e868d00a2 0xa540b184a68d7b))) (q (q (w 0x1c19b81c506e2 0x55c0d780e10972 0xffc0ee86d102b2 0x15743d685150a4a) (w 0x266c07585030b2a 0xf6c1fc841d049a 0x17c2a8845f02de 0xa7434686bd05c6)) (q (w 0x2140b543ff8d12 0x144c0a2873f0aba 0x129c1de83bf06c2 0x1a1c22f83ff08d2) (w 0x107435e816f02e2 0x1441ed83f90d12 0xffe2a8868d053a 0x40c3ab86e90521)))) (q (q (q (w 0x2c612685030162 0xffe14e868d07fe 0x1a2407a82f10c79 0x294a292c3ff00a2) (w 0xf6c1fc86951272 0x1442388525053a 0x190a2a8c3ff0d2a 0x1a24292805f08ea)) (q (w 0x10ac2a8848b0a32 0x73a292c051046a 0x186413e87690696 0x19f433f859d12a6) (w 0x262428786f30d0a 0x18f407c80f7078a 0x35c4fc427d85e2 0x15be02b856e8c87))) (q (q (w 0x6dc25e84f70c85 0xce4283828109a2 0x1da437987a90a7a 0x18242e486ad0d9a) (w 0xf1413e83e70c26 0x149411a842b05e2 0x14414e83ff0aa2 0x17d4237835884fb)) (q (w 0xf9c02b860f0aaa 0x3e41fe8989106a 0x1702237c3c501ee 0xebc2b746bd94fe) (w 0xce432086428adf 0x182435686cd0806 0x6dc0de898907ce 0x1d7c14182870482))))) (q (q (q (q (w 0x9f423a846f0d7a 0x122c17883c50a32 0x10ac14e83ff0aa2 0x9f62928051046a) (w 0xa761a685cd06a1 0x99a1ffc7110835 0x1b341ff441b8352 0x1a221ffc59b0b32)) (q (w 0x1a2a03fc27d00fe 0x2842015c27d0056 0x8d41da83550ee6 0x3e406280110016) (w 0x282c34682f10c7a 0x1fc08f802b04b2 0x9f434a847100a2 0x1463d081d08057))) (q (q (w 0x5dc1dd863711f1 0x316031813080ff 0xaa2237c3bd0955 0x1b0c255452594ae) (w 0xb8c4094551830a 0x1a24060845f0d16 0x1736015827d016a 0x132403d896b0aa1)) (q (w 0x1e5429981590366 0x1eb4171868303ae 0x2d40c5807d08be 0x62e2e6802b04fa) (w 0x17361268a4d0b29 0x1a3417880f510f5 0x7442cc86af0b9a 0x5540a1805f03ba)))) (q (q (q (w 0x6940d781b3030a 0x1a2422f82e304ea 0x1a3c11a827d016a 0x1f4015818b0a7e) (w 0xd5428784488b9b 0x1b8c36685f70a76 0x28442cd85990b42 0x18f44af80110016)) (q (w 0x1e2224c42b078a 0x19442e240798996 0x12fc1418a290a1f 0x1a1c25c82410772) (w 0x1bc010895f04e6 0x96405a80090366 0x2c3f48a108c6f 0x29c4af83fd1312))) (q (q (w 0x165e2cb84bc8017 0x186c34385f51081 0xce401d84030142 0x165e0cb84a30b2e) (w 0x129c04c837500f5 0x84c00585970262 0x2240e189070442 0x18dc08080070052)) (q (w 0xf141ed807903ba 0x5540a1814102b2 0x117c05a82e3032e 0x112423a84690856) (w 0x1734505868d05e2 0x1a3c11a807d04b2 0x146413e848b0a7e 0xe32005c02b0316))))))) (q (q (q (q (q (q (w 0x1f62015c2310456 0x3cc200407987a6 0x266521896480fb 0x6fc10184250859) (w 0xed43f68649139a 0x194431d8235041e 0x4b42bd857f0bea 0x18b2098c17500be)) (q (w 0xa2c2d4870b01d6 0xc4c15a82e90412 0x6a435685dd062a 0x15d42be81b7034e) (w 0x17c3e987ed10da 0x141c04c418b846a 0x75c1a9855d075e 0x3ac1ff871307fa))) (q (q (w 0x9a409482b5061a 0x1b342be85f7142a 0x166c2cc85a10e22 0x26611a805f03a2) (w 0xfd440c84fd1029 0x1c4c526833501c6 0xd841de84a6837f 0x56419783ed0d86)) (q (w 0xb9403884550972 0x2640d281bf0996 0x62c0b781710d0e 0x1a44098869508b2) (w 0x1a24345868d0016 0x4c606887dc8133 0x62e02f83b5112d 0xa5429884fd1171)))) (q (q (q (w 0x293400381c50d42 0xb7420f81310fa2 0xfe4245830108c6 0x264347800b0d22) (w 0x198a098c68d0a06 0x12e2101c31f0476 0x83e19281a5097e 0xee43d8886d09d2)) (q (w 0x80a109c05f046e 0x14fc36d830105ba 0x1a54005869108b2 0x17d410986870d1e) (w 0x80e3e9857b0ca2 0x154425e839106c1 0x13240e082170a26 0x23ac1c0831f0a5e))) (q (q (w 0x1164281830105ba 0x5bc34786950a7e 0x80c346800b0d22 0x264344868d0262) (w 0x4c602f87748133 0x772101c36b0659 0x19bc18942138382 0x56210bc9e70622)) (q (w 0x27213ec06f01c6 0x56e0a2815b12da 0x120c186c08702d9 0x1ab4366880a87db) (w 0x10b6532857a87ff 0x56a224c23113cd 0x9920adc06f030a 0x112418a4247848e))))) (q (q (q (q (w 0x74c51b44498622 0x154c0e9c2170892 0x11561228264842f 0x1f221ffc50307fd) (w 0x1a1429d450781a2 0x15f42c7452f8b92 0x1a3c07a89190b8e 0xb743bc453b8132)) (q (w 0x14fc245830b0db6 0x2c34884590b2f 0x10041e688448b9b 0xa140de847105ea) (w 0x1abc356898f0486 0x3d42bb85750e22 0x2642e686950b1e 0x266344868b0a76))) (q (q (w 0x6fa29dc4d70979 0x1a343d6818503ae 0xcbc1b041bf88b2 0x49402582168b9b) (w 0x1a52025c0b7017a 0x6fe0058691037e 0x118c1fb84b30d8d 0x2d424583f9083e)) (q (w 0x2c34881bf0132 0x11f42e683f6837f 0x71408b8046842f 0x1c03483450116) (w 0xfd403a80710b9a 0x13e428981590a0e 0x144e2ae82d11032 0x45c1fa8335000d)))) (q (q (q (w 0x20542f084fd04aa 0x85a289c1850a26 0x2d4289849d0906 0x6fc2a2868d08be) (w 0x85e00586910132 0x189a289c5e30659 0x1a441fc84010786 0x21f22aec6ad0016)) (q (w 0x4841da841f0fd6 0x26405a83f90246 0x1a54005869108c6 0x197420f87ea8243) (w 0x4842ae85ef00be 0x1a4453e869508c6 0x85c18581bf0a7e 0x26405a800b07f2))) (q (q (w 0x24607980908243 0x12c0e481bd101d 0x22642a485d504c2 0x246411a85c50d5e) (w 0x2dc05e80f50d1e 0x12e09080990d16 0x2502091c1a71279 0x263c36085c90d0a)) (q (w 0x28ea0dfc47101ea 0x60c34383190476 0x3d40df82e90c1a 0x118c2cb869505ba) (w 0x15742ba800b0d22 0x118c2cb869508e2 0x3d405a800b0d22 0x1a2c04c81210096)))))) (q (q (q (q (q (w 0x2664de81d08097 0x1c02090c45f0b2d 0xbc448c88e30b86 0x90c09141bf88e2) (w 0x177c2ce80988247 0x72644a812a8133 0x100210bc04b0d11 0x165e23a855d8796)) (q (w 0x31e2a3856d018d 0x13a427384c513bd 0x13162ff8a1f075e 0x28ea2b6c3cd1341) (w 0x29c06345c38302 0xbdc0dc8754814f 0xed411a87ce818f 0x18de040809c8c4f))) (q (q (w 0x294231ec5350ad9 0x174a321c0cd01ba 0x1b74134466385f6 0x12740b6466f83a2) (w 0x16462c8817a8d7b 0x1d3a02dc05b0d0d 0x10b409646c789de 0x1b463cd8352885b)) (q (w 0x1b7620c81a10725 0x5b22dac5b50b1d 0xbcc53040418082 0x1ba60e2892e85e7) (w 0xc54188823105d5 0x112e4bb844a8e17 0x233a386c061025d 0x14c3e2472180a6)))) (q (q (q (w 0x1d3e0d284b88e7f 0x209c274820f03a1 0x1f82107c23700ba 0x6c425c475d810e) (w 0x1d7e07b89ee8363 0x15523b0c4f30979 0x256a3b4c0bd016e 0x8dc4fe4773879a)) (q (w 0x6cc19a84b88eeb 0x177438487ee8ef3 0x8d42bd857d0a92 0x10be21784668e13) (w 0x1dfe2bf80990259 0x10423cac5cd07dd 0x1cb41f2479b8786 0x9244ce851e8e5b))) (q (q (w 0x1e860dc89d68f3b 0x19dc29c84dd1159 0xf642d985bd0d9a 0x1ea6284824304ca) (w 0x2f43d086650509 0x1c523e2c243016e 0x222238ac1a90656 0x88418447c9831e)) (q (w 0x1f3e26488ea8613 0x12a2109c2130979 0x105c0d0845f0902 0x13cc09e47d98a7e) (w 0x11cc269853c827b 0x4b400683e88a7b 0x1b8c31d857f017e 0x293414a400d8c62))))) (q (q (q (q (w 0xadc4b247dd849a 0x216c2d447e7857e 0x151429947e990b2 0x1bae18086ea8fd7) (w 0x52628a82cb0291 0x16ba165c2c1100d 0x13f420345af81ca 0xee410747fb89ee)) (q (w 0xe3432384c6841f 0x191e44385d4898f 0xc72403c2bd061d 0x5c436f480b9002) (w 0x203e1df89148dbf 0x12e223cc62b08f1 0x30c001462b8992 0x27da001c2430176))) (q (q (w 0xf241f248118176 0x205623488aa9027 0x21e240bca5b128d 0x1304351482785ea) (w 0x116c1fb46a3864e 0x16be22d85ae9057 0x154c1e5847500f9 0x2f406080b7088e)) (q (w 0x28b428f407d8c0e 0x1bea223c4bf1226 0x165416846078236 0x1482299c9810a66) (w 0xafc175482d887a 0x90c47b42eb8e16 0x20d6268891e8e17 0x154a351c4450d45)))) (q (q (q (w 0x266241bc0b9017e 0x214400484180be 0xc743878322908b 0xfbe20983ee90b3) (w 0x84a436c4410921 0x7d44014871843a 0x20920fac1fd0972 0x106441541ed83da)) (q (w 0x209612687e49007 0x20ae49a83d30559 0x7143eeca3d0fb9 0x21ee05b854a90f3) (w 0x21f638886b31469 0x149e27d852704dd 0x7222cfc59f03a1 0x90c2da41c980be))) (q (q (w 0x205e11a88168b6b 0x7a2403c235100d 0xae43d048858daa 0x12de0bf84b6910f) (w 0xa960a982a502b1 0xcb2444c5410639 0x940ac436586ca 0x225625c83370042)) (q (w 0x200a242c4850b99 0x6c31c480381b2 0x200c45e813707e2 0x1c7231cc19708b6) (w 0xcbc47f471d836e 0x15ac2c4817a9007 0x22762698a749133 0x1f1a455c855113d)))))))) (q (q (q (q (q (q (q (w 0x1ad424847c78786 0x1e8245cc4410d6b 0x4c43b648c58492 0xbd417b82c28263) (w 0x121624384848587 0x13a2314c6290d3d 0x3d431448d7845e 0xab44ac48e388e2)) (q (w 0x163c3d586ca855b 0x46c28284108f57 0x154026854c91cf 0x46c0c1816891d7) (w 0xb0e17882c291ef 0x174a0b5c18102d5 0xc9c3d745d39182 0x230619f83508f5f))) (q (q (w 0xcfa47fc0610c6d 0x241e1a68355005a 0x1242303c1810c0d 0x23a248ac473074a) (w 0x45414848e9868e 0x27aa12ac50504aa 0x11a439a40dd81ba 0x102e206840b0672)) (q (w 0xcb239ac4530ea1 0xd941a847518bca 0x20404f436586a6 0x156c4008784923f) (w 0xcd4431423b8476 0xd0e08c83428f0b 0xfc247cc2f111f1 0x88426c492992e6)))) (q (q (q (w 0x24e61788312926b 0xde60108379066d 0x281243dc0bd10f5 0x24f60c0855b05fa) (w 0x8d44918835039d 0xa541738164906b 0xa52173c2530286 0xf543b149238442)) (q (w 0xd84199862a8ec7 0x954003462b8366 0x93428187630c56 0x1d8e1a083470976) (w 0x155c27f81470a2d 0x140c08a83d7019e 0x28f44394147849a 0x6cc070827305be))) (q (q (w 0x9342818147000e 0x1d8c1ae83470976 0x6cc19984b8828f 0x9448e84b88667) (w 0x29cc0d987e50046 0x12ec126850304aa 0x155e3df871a84ab 0x51e3b1814704a9)) (q (w 0x95615587170a2d 0x13fc12a80ad134d 0xa441a4835f015e 0x12ec126892f008a) (w 0x26da022c1470a06 0x11f43fa40af8b3a 0x10c5254147828a 0x6cc0d78a3d052a))))) (q (q (q (q (w 0xc1c1464043849a 0x1e3c25d8503049a 0x93402188a884ab 0x95402285030976) (w 0x116384812c8087 0x9560d782e104e5 0x77410981c11245 0xa36021824d0a06)) (q (w 0x34c126882b0f2e 0x21c43c640d38a06 0x140c42b8797058e 0x34a155c043049a) (w 0x6bc49d40d38222 0xbec3c6878685c3 0x5bc4d2869486bf 0x1a142ef83131362))) (q (q (w 0x150c34b85090a72 0xe6c1ca8235093e 0x8841af868f126a 0x71425e84d105d2) (w 0x93437480430a06 0x42c45943958d12 0xe5612683950737 0xe5400380e71049)) (q (w 0x8741af40d381a6 0x71425e824d0dd2 0x21c2073c0430a06 0x8c163878d05a6) (w 0x39c4fd80ad000e 0x10c12685030556 0xb3416f828c8047 0x269a073c273015b)))) (q (q (q (w 0x13e418b421d819e 0x50413980b3035e 0x1a056c24d015a 0x140c0d981af10f2) (w 0x93405680e70557 0x1d340d98a4c815b 0xde425c40ad815a 0xf4271809d097e)) (q (w 0x874268819b006e 0xed40d284bd0d2a 0x26dc34381b70746 0x194410787ef106a) (w 0x4a42bd85490bea 0x2d402f823501d6 0x138c4b0830e807b 0xa5401484d105d2))) (q (q (w 0x6dc1d3821d097a 0x19442ee87ef106a 0x15ec2be86e30a92 0x8d412685030aee) (w 0x7b204ec0b500be 0x1c41ad809f066e 0x12f43ee84d9114e 0x38410e81c50102)) (q (w 0x19840b786870b2a 0x2d401e809d025a 0x2c4344805f015a 0x140c348868f0d2e) (w 0x8c0698043049a 0x132c1ad8894807b 0x1a543ee845f09b2 0x884171816f02ea)))))) (q (q (q (q (q (w 0x11204ec24d052a 0x27425e404580be 0x38410e82ab038a 0x140c05a80450e7a) (w 0x8c3478043049a 0x1a2401e800b0d26 0x8e06986910162 0x9cc27f83d70555)) (q (w 0x95414682cf0a2a 0x1a4c12685030046 0xf406986910016 0x1a4400586930236) (w 0x1a4a011c03d01a6 0x1fc201ec6910016 0x10e0c882d70a7e 0x1a022c1050e19))) (q (q (w 0x9d40d9826f04a2 0x2b62778a38813b 0x124c24a843b12e1 0x83445040b192de) (w 0x115c1b040d38d3e 0x19b43b240e7889a 0x88611d80a2841b 0xfb212ac1930f45)) (q (w 0x46c375428d831e 0x52617e81488557 0x84a167c3d10e69 0x42c45d42138a06) (w 0xb4e18088f68217 0x8ea16fc1810df5 0x30c38a423b8332 0x244c0fe82a485fb)))) (q (q (q (w 0x10f423a825c862f 0xa6c14c828286bf 0xe5603881568537 0xfb618186d51002) (w 0x2442228c45111c9 0xe14498449381a2 0x1ab446d898f0802 0x4a227fc0f50d5e)) (q (w 0x13822cac053017e 0x10a423c466d898e 0xb4616886988853 0x90c141882904c9) (w 0x5c411c89388dd3 0x1fbc2df82868473 0x11d423b89888dd7 0x10d60a284348df7))) (q (q (w 0x1b62384c4d112f5 0x1121e8c3d1089a 0xf244c44045830e 0x11361f483e5078e) (w 0x105c09a8481043d 0x49c390812c843f 0x1b662ad888a824f 0xadc17689690a19)) (q (w 0x1c3623889c28a1b 0x1abc35687bb0505 0x1fa41758a608e2b 0x2e402688eb0aa6) (w 0x15fc35988e10256 0x1db431d86310bbe 0x1a142ef88f8809b 0xa4e149877485d7))))) (q (q (q (q (w 0x26c2175c2eb1211 0x19942d4822b05de 0x177c3c8800d009a 0x18c4359885b0c76) (w 0x1b62006c1750eda 0x130c46b404d92da 0x1b6619c879a85df 0x29a202ac05506a9)) (q (w 0x78c271471781e2 0x1e3434547218a3e 0xb5e16b868a8e6b 0x207a3a6c36b0ef9) (w 0x1e3446147638886 0x13123bec3030daa 0xbd415047878a9a 0x2132150c5110492))) (q (q (w 0x13d43ab40ad815a 0x1d5e22987de8a23 0x14e41c58a430e09 0x8c345438b8d3e) (w 0x14e608688e88047 0x1a3c6c24b1189 0x2242068c0e301a2 0x196449b47918cca)) (q (w 0x11f421a46598596 0x1e6e15c88dc886b 0xa0c14d82091505 0xc84405429b850a) (w 0x5a41ce81648643 0xe401b828a873b 0x1aae355868a806f 0x16f430c86c704c5)))) (q (q (q (w 0x18664a486850cfe 0x1a305c60b07d1 0x1dd2363c27d0a0e 0x12ba31fc2370c7e) (w 0x2642fc47a3877e 0x1eee02e81771046 0xe323dfc11911d1 0xbfc41847dd857e)) (q (w 0xd04243841085ff 0x72440a86d08fbf 0x102e02f840b01d6 0xac4368c6f50d3d) (w 0x111421e84fe8563 0x16d43d58575034e 0x2c34b83c51082 0x54227fc0c101ea))) (q (q (w 0x11ac2ae442f885e 0x157615e88dc88d7 0x1eae07c833d0809 0x1ad621d850b0d69) (w 0x2532001c02f0005 0xaf43718a531346 0xf1448486cf0cfa 0xc48c402f8882)) (q (w 0x15c43b286770b92 0xa022b8c2bd05e2 0xe12182830006 0x17ec4998a230899) (w 0x1b3e37188fd0bfa 0x1e36141878d050d 0x221a3f2c51b1009 0x42442747e98582))))))) (q (q (q (q (q (q (w 0x202e0de844c8fe3 0x1a2a40ac18711fd 0x290c3ce426f84de 0x1abc36686b30506) (w 0x142418785d50bae 0x88c04f479d85e2 0x1e72111c72509b2 0x19943c6479d846a)) (q (w 0x1e8e0cd87a29047 0x1b82006c4410019 0xecc39d46e189a6 0x127e24f868a8767) (w 0xa0c3c684c31449 0x2096269899c8e77 0x1ecc42e8a41139d 0xa1435888409053))) (q (q (w 0x90c2d487a10cca 0x20ae26989308d63 0x1566507869b0ab1 0x2aa418c1831135) (w 0x48c31683cd027e 0x1f142c185b50352 0x6e435685a90b5a 0x90c07a86af050a)) (q (w 0x16a2055c2430596 0x90c16588dd0f8a 0xb2e178870a827f 0x160e12182f10ed5) (w 0x1a2a22ec45d0f45 0xa9c28b45b585aa 0x1c2e22d8392854f 0x1b9216ac2d50cf5)))) (q (q (q (w 0x38c3c2467b8786 0x16be2d7868a8ed7 0xfda072c0e50d15 0x1a2a1fbc461065e) (w 0xaf42a740d781ae 0x3160c380c48f47 0x5f2128c2510d15 0x81c27347c58b12)) (q (w 0x16441ac420789aa 0x1f2c0af83ec8b23 0xd5211ec6d5047a 0x1a2a1f6c74d075e) (w 0x9c4345426d84da 0x6b60d6868a84e3 0x1a2a34ec69d0d15 0x37c34542c7858e))) (q (q (w 0x9ce139868a81bf 0x3a213ac2750d15 0x38434540e984b2 0x33e067868a81c3) (w 0x1a2a065c0cb0d15 0x93434540db81b6 0x93e127868a849b 0x1a2a166c2cd0d15)) (q (w 0x6cc34541af835e 0x6d612c81b48367 0x1a2a135c26b0d15 0x1e3c34542e385c6) (w 0x1e3e3cb868a8e9b 0x1a2a3cbc82f0d15 0x206c345473d8e7a 0xe261c4868a9037))))) (q (q (q (q (w 0x1a2a417c86f0d15 0x243c345483591b2 0x213e465868a909b 0x1a2a37cc6f90d15) (w 0x262c34546838d06 0x20ce419868a90af 0x1a2a383c7070d15 0x964025485b94b2)) (q (w 0x1de63bc868a8097 0xa9210bc259042d 0x149c34542a584b2 0x10e021868a8a4f) (w 0x1a2a199c3330d15 0x18ac34542e185c2 0x87610e868a8c57 0x1a2a04ec09d0d15))) (q (q (w 0x96418b486f9192 0xc5e1e8868a84b3 0x1a2a1e8c9450d15 0x1df434545118a22) (w 0xb5616a868a8efb 0x198c16c81ed0631 0x73c40483528d17 0x21ce06a8a3090e3)) (q (w 0x214a43cc1a704d1 0xbd435c445388a6 0x106e05e841a910f 0xb3612782cd04e5) (w 0x66c108821b0141 0xf3c3ca419b8e9a 0x106431c42118826 0x18e615b87dc8437)))) (q (q (q (w 0xda63d083690aa5 0x6ae26189b30355 0x5f23cac00b0d2d 0x9c23eec54d0b16) (w 0x25d4097427189ee 0x1a1c3a9809a9117 0x1274208409b83b2 0x1b8c39641d9881a)) (q (w 0x223c058440d8e22 0x11042b887a28163 0x1e612880788ae3 0x1bba396c25104dd) (w 0x13a2377c6ad0d9a 0x2443b445738ae6 0x6341104091824e 0x63623088a2824f))) (q (q (w 0x118c16e819904f9 0x198606086608443 0x225603780e102b1 0x12f2436c3b510d9) (w 0x304001489b8432 0xc9c1d6834c8007 0x22ee014844c9153 0x14141eb81150821)) (q (w 0xf5e41a8a3c822b 0xdde1bc8377085d 0x10be0d786d51111 0xf2401680c3135d) (w 0x22a41f4865d120e 0x20d61da83270f5e 0x1e52408c8110899 0x145416a402f805e)))))) (q (q (q (q (q (w 0x11640c883928a2b 0x120c23743938a7e 0x1b74025869288df 0xe4c209853f08b2) (w 0x14fc22c86dd0d12 0x1a243ec803c8727 0x1b5447644598726 0x13e453382db107e)) (q (w 0x1b7623f853f0822 0x15d438886af0dd1 0x1b7407588410aee 0x1b6c22c80c10a7e) (w 0x1a4401e85010682 0xe4e1c9830b0916 0x1f3c1b0844f150d 0x10c1c9853f05ba))) (q (q (w 0xda61b485ac8087 0x1abc366820b0ea9 0x265c3ca420b85ee 0x113e285882c8727) (w 0x116634b84410d21 0x27a447e844f1325 0xf1415e85090d66 0xec4049834e8a17)) (q (w 0x162c2ff898902f6 0x1bcc3af847507fa 0xc4418789191472 0x17042f886170cfa) (w 0x30c05d850b0bae 0x265c28483c5057a 0x24e15e87a90e5e 0xcc442b84fd10dd)))) (q (q (q (w 0xcc616b826e8187 0x16d41d8c1b304e9 0x36c1d8450b81b6 0x14fe2da82748763) (w 0x142c00380cb0e59 0x68410f450b8b6a 0x1a4c285810d0d2a 0x142e06b853e843f)) (q (w 0xcc229fc1891351 0x23ba065c0cb04a2 0x5b4243884b1106 0x14fc40d8527006a) (w 0x4340c480d70efa 0x1a4c1d880cb000e 0xc74127870e806b 0x65428586ab0646))) (q (q (w 0x87c01a848b0a82 0x127c01e40358b6a 0x10ba01ac03507f2 0xd424582750312) (w 0x1af445e40358d2a 0x1c0ee81050112 0x9441d881af0efa 0x9d4137824f10b2)) (q (w 0x35c2da80350312 0x32e06c821a806b 0xc54176822d0719 0x41617989ab0622) (w 0x1b22053c00f014d 0x213c003410d8a5e 0x28f2088c1170222 0x86e12680370f1e))))) (q (q (q (q (w 0x64138879710b5 0x41c0b780db025e 0x86c07e80068033 0x5bc06b812f0a22) (w 0x18da00cc019020e 0x5941b0814d077e 0x10d41448039051a 0x36e04084f509e6)) (q (w 0x6434a81750d11 0x446126811081fb 0x6434481710d0d 0x6b438380068033) (w 0x20cc1838a3d0e9a 0x36c0cd86f8835b 0xf5c34e828b006e 0x6b4040814712da))) (q (q (w 0x5bc07e81110032 0x50406781548033 0x36e115866c819f 0x12a07ec193118d) (w 0x95c0a4404b823e 0x51e24389028223 0x11ba0a4c06310e5 0x9743ca419b831e)) (q (w 0x86e0c086c6835b 0x209210fc72f0f29 0xc14173422b89aa 0x95e2848a46849b) (w 0x111a091c1a90245 0x8cc3dd425d8a32 0x21f43a282688467 0x10dc27687d484e3)))) (q (q (q (w 0x12e425f85230a3e 0x9c63598271034a 0x2542144c87b0f89 0x49605a81251042) (w 0xb9e41b88130aa5 0x158a0b5c08502d5 0xc2c34a87eb076a 0xc1e1e783ee860b)) (q (w 0xc46343805b0fe5 0xfd2191c23b123d 0x3940ac433187a2 0x9c438e87ee8763) (w 0x3d438887410d1a 0x155c2eb85d901d6 0x12c34b82bd0e36 0xf4611a868900be))) (q (q (w 0x69415980e504e9 0x1a3407a859f0f82 0x17c11a83d10046 0x115c19783070d26) (w 0x199a1e8c4190d12 0x90412782830ab6 0x694442859e849f 0x15d4357824f04da)) (q (w 0x93e0d180f50256 0x12f4268882712c9 0xf0c20184010672 0xfd411781b709ea) (w 0x694135859f039a 0x15242ba86cd0d5a 0x9ae07a812b0af6 0x27c04180c300cd)))))))))) (q (q (q (q (q (w 0x9ac25c89130146 0xb1c39a855b0402 0x10c1708363049e 0xefc1e8868f0346) (w 0x1524328820f0d0e 0x3d4095857b0bea 0xc1c34980230d1a 0x1a2402f8457065e)) (q (w 0xbd436440838832 0x15d438886af0156 0x1a4c07a812b0aee 0x1fb2061c68900be) (w 0x2d40db849d1402 0xabc4a886a102d2 0x93e18082a70a2e 0xfac0a1892b0499))) (q (q (w 0x9ae281835b0eb2 0x9ac0ee84cd0361 0xcbc0e281c1000e 0x86a0d8c5030fae) (w 0x1a1c03983bf0646 0x1944138820f0566 0x15ec38885490bea 0xfd405a812d0aee)) (q (w 0x93c0d8829509fa 0x122c07586db0602 0x30c346850300be 0x12c34b83d10d1e) (w 0x1a4c20c86890106 0xd7422b832f060e 0x23441fd83648187 0x1c4402f841b14e2)))) (q (q (q (w 0x6c62ff85e50d5a 0x290c10282091125 0x16c40d882450b5a 0x1b342fa87e30b2e) (w 0x15d42bd86b30d5a 0xaec061812b0aee 0x17c1ed83630a12 0x1064344804b0d2e)) (q (w 0x115c19783070d26 0x38c52640838106 0xdf426682590e26 0x5c434383bf00e6) (w 0x12c041816f0d1e 0xc1c34984190d12 0x1a061c457065e 0x5bc0d8c7db0646))) (q (q (w 0xf2c23a8a6a849f 0x13a431280470c96 0xaec40f81c5011a 0x1f6c126800703ba) (w 0x1a411b83b9149a 0x12fc266824f0d0e 0xf6c1b1835b06fa 0x122c041805f02de)) (q (w 0x1064344804b0d2e 0x115c19783070d26 0x6d2023c0c30a06 0x11c1bd84b903ee) (w 0x7c25c4047865e 0x38c013408d86f6 0x88c109402780d2 0x13341ad827d0592))))) (q (q (q (w 0xcbc22b808d06fa 0x1a425a802680d3 0x141a4808d06fa 0x20c0b7835b008e) (w 0x115c19783070832 0x174417c40478186 0x25941c681d5070e 0x271c3f18311040e)) (q (w 0x1b342fb86570a12 0x16842ce87110d66 0x6940e8859b0b32 0xdcc34384b9046e) (w 0xc2c02383a312da 0xd741b182770186 0x1a24025869700be 0xcbc18386930832))) (q (q (w 0x271c055404788ae 0x7442cd85990e22 0x1a1c25c8237034a 0x17c1ae896d06e6) (w 0x23600f81b480d3 0x30e25c837d03ee 0x964400823b1149 0x115c01380e304fa)) (q (w 0x9e489816f0832 0x8dc1dc85091039 0x1c15983230d0e 0x9641fa815907a6) (w 0x38e48984bf0d2e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3320765255823183175685),(1,93694924242954495960981525),(5,16979255381),(6,4612122914324849549337),(12,100609676443681),(14,990895282853200005),(17,1499188),(19,2810216520087638757256943561622932730803560481),(21,224854490431537),(23,436896998315532343),(26,12953264180),(27,104465886683271),(30,16980295892),(32,8191250689517230932103),(33,139103321989175),(34,84122572824711),(35,8302012231400184799285),(37,139094059819033),(38,557138911256871090947867394181),(40,436886550471802888),(42,1477224662806241285),(45,9663881225),(52,4564059681722727076267464589746201),(53,27716673615),(60,959349193935314996),(62,8215222669483448878810430521417749),(63,436899745752399889),(65,1013429227465842720),(70,94569074106421),(71,64987511220506084351533190),(72,15090697708022389800985),(73,309511307094160947504285655064),(76,130868618288730361081012232),(77,7121222423157882814480),(78,103364026220596),(83,3099219650765100589062),(84,155037179535383),(85,1022631564349912296997626748953),(86,1540401502701936647),(87,238047488933913),(88,8215247437049094303025087721603104),(97,8707854109071898083381),(98,7969682573058819367045),(99,170427993727023),(101,15101239449),(103,990895282853142580),(104,14295408774),(105,210015110283311),(107,10268876852),(109,7464233776521969351084168989515820),(110,8117540287059971874949),(111,117108257234996),(112,10000310324),(113,41875489343058915702550526017554907189),(114,14295408692),(115,123709890928846),(116,7822104116319625445429),(125,15101255833),(126,84122707042437),(127,3173083187703512612868),(128,10268893316),(129,100615582834820),(130,1842148173817487392),(133,7969961814378463568007),(134,4501428926438655303702),(136,139101174456467),(138,999917328065290387),(142,8191327264458147291268),(144,16980385985),(145,767549120633582428291965689874),(146,812164533983916981450050838549),(147,8117504247267299786888),(152,436899743537504276),(158,1130522268155822230),(159,6288309585977363359158011129348121),(163,118761685901447),(164,882795697186939013),(173,8301732974134400450693),(181,999903582626201745),(197,436900843049132052),(198,7859236316688711581841),(205,1153045214430617745),(213,37782953514402599168942084),(214,423388948346871863),(215,11611185204),(216,4462657538131366952685373752443012),(217,11074052148),(218,94569074032693),(223,3579060199205053571094),(228,3579091732647238639638),(233,1819630175680634912),(236,77682560721752317327098006),(240,10921787571317099266052),(242,111225750692521606445121612),(244,869299194304921649),(245,1657385140105904173),(246,13154787501),(250,990899681772175508),(252,8191345245317726650516),(253,9445800424966601416864),(254,1067474069577007252),(255,8707709976289488437393),(257,1459217412196442116),(261,1860053720004730927),(262,176480005619772),(263,202332153643025),(264,8302025744948517314766),(265,1071965575449075884),(267,139098422173749),(269,990909028627521670),(270,10000318516),(271,391859902127546423),(272,1139527816666292357),(277,563010983632257082),(281,3578974630811999051793),(284,1441187618577653777),(285,990898032773046412),(286,8117504247270386958481),(291,1387141674135879699),(296,12013690932),(298,990895282383364229),(299,14094753692918695297071),(300,76171071383310058210361397),(302,114856697610960598809419898),(310,103366039732276),(311,103366039601204),(313,846774597487591476),(314,103365100077108),(318,8117526762517664243845),(324,237703832311410351193647611910),(325,104465886920854),(326,1013423728363749521),(329,194066218426385),(333,767560303418801815193890627606),(334,99135237973652118450618374),(336,1878034033922203674),(337,495447641426477104),(338,623988277804234894565006475317),(340,67102467358087024095707278),(341,118210453495986),(342,1135042360121901211),(344,37782510954681564624494617),(349,5839118344),(353,283760315320401964),(354,1153027619761283225),(357,4611978782643293782038),(358,102815344263220),(359,137453853434069),(360,1139548160517644462),(361,999917327729746074),(362,137451907014708),(363,139101174472756),(367,999899734134145169),(368,112713096601652),(369,16980090932),(371,122416283436329223074136068),(373,4612122915424361177105),(375,202318528774189),(377,175926222905376),(381,106115691372716),(382,382851051860410373),(383,106115154460847),(386,13577943172116022526017),(387,1013430876867567812),(388,1076465876877131958),(390,8191286718314249896081),(392,180329571205145),(395,1013430326977044532),(400,9445602264933259804822),(401,66498594793621966526972039),(408,8117526766915979214900),(409,129756130484276),(417,9076798001593970188423),(428,224306412503116),(431,562999987039543351),(436,732878034710687581045199618052),(438,123324010841229073163264048),(443,623989487800145829798079627412),(444,14228693133),(448,140754468700334),(449,202316515500080),(451,15054263590886797008958),(452,9445872482560639115316),(453,945823973447304406921837494316),(454,224854020571180),(455,17181450385),(457,53332153114679),(458,8117414164280642846865),(459,9076770979996205965462),(461,100617260572807),(462,932349587209011350),(463,8818476017921362755734),(468,8117495237321145188500),(469,12986944728737727643665),(472,8117526762517664202804),(473,7139648368056976592122814266392580),(480,123159329734855),(492,2398346975800010866708),(502,14021002745424701399048),(507,118761551667348),(511,15237834854881672486934),(516,999917878962077846),(517,609131789255712046174341169177),(518,15384998935372755279892),(519,3121521),(525,1387137825643896837),(532,841828244438998068338845384724),(533,5839118384),(534,2951794321361308123144),(537,689131017068421252),(538,137454054760658),(548,1819630175680692256),(549,4575211414528975290444),(550,12544200348022692020230),(551,1711436583985127484),(552,9445746397715938082969),(553,14832804046),(554,1387141674538803220),(556,138552692973661),(558,1153045214162165905),(565,1540284404982276118),(572,3542202753600629358668),(578,122609976647877),(585,120960776315027),(591,16980287540),(600,3309667),(603,122060555886739),(610,1783627768618663994),(611,4575283464424686731308),(626,8117414157133347389574),(632,1909593318791725106),(639,391859900516835353),(643,990909028627644563),(646,563009331411771440),(647,3023159),(649,1747442840008957956),(650,139101174456372),(658,67102467358088673363148942),(661,391858251249369095),(665,9445872506202152689814),(668,972895731106128007),(669,1107999321075605670),(670,210013231112254),(671,968380033025605768),(675,213856219611140),(676,3481897),(677,216055242866692),(678,218254266122244),(679,4612100396326377136148),(680,1153045214430625996),(681,222652312633348),(682,224851335888900),(684,436899743067701265),(685,106115355779217),(686,11363757335096324431892),(687,1860053722890649650),(688,194072191680574),(691,3481873),(692,3514641),(693,216057927548972),(694,1540282755446136851),(695,3394583760616028667909),(696,309514329445693545866456375320),(697,911161348935222199954134401068),(700,3449113),(702,3514649),(703,3547417),(704,3219739),(705,2398346975800010735636),(706,3350811),(711,1261055728110739476),(712,29017540436006922503782416),(713,3252517),(714,1261054626585821189),(715,188022595969046),(718,3547433),(721,238047488950280),(722,213861052039244),(723,216060075294796),(724,217707194990636),(725,220458121805900),(726,222105241501740),(727,123709488275508),(728,222657145061452),(730,12953559092),(731,8191178623127905370262),(734,3547445),(735,2548009),(737,1139531663681945745),(740,3547447),(741,124826092304153396034289690),(742,119861063303365),(745,58337681405931213307429009),(751,3547457),(752,999899734335553686),(754,3252549),(755,3187015),(757,3318087),(761,202865264607240),(762,3481929),(763,3514697),(765,3252323),(766,3342435),(767,217709342736460),(768,1878068121400131634),(769,1896082519909613618),(770,117661570228367),(771,999917327058567313),(773,1481734860644581396),(774,1261061223655587857),(776,4612100396326712680473),(778,3514721),(780,309518258860444672981253660708),(782,7268431542942029185032),(784,93089501958331363569598470),(785,1153027620096893081),(786,3542193746401240399948),(787,436900845264011296),(788,4612109404625277739030),(789,1139530566317678644),(790,14648255077280829849604),(796,1842040971433844782),(798,12618072893808955547667),(799,486432742637248529),(800,1720513059653730366),(801,117108257251477),(802,436899197338763296),(803,176479804309566),(804,1585320401322909721),(808,3481969),(809,7047444454062500708488),(812,4612235508163019161645),(813,3136320334185749331972),(814,180326417072136),(815,3579082725450399875080),(816,10330559522983360274449),(817,106115154411670),(818,1787959290313760772),(820,210013231210558),(823,2213848006016091979784),(828,3137905),(829,63774416076410936831377428),(833,140754468692020),(837,7231992976088113610902),(844,1139548160517644476),(845,2892057),(847,210015110283326),(849,1711554783766814797),(850,210013029818430),(851,108313439240333),(852,11363577188362450542617),(854,3383639),(855,3383607),(856,1724148433979634671910142815125508),(857,3416445),(858,4612122919274396909628),(859,37783433354953239219109968),(860,93693891090173430394404870),(861,131401304367238),(863,1589822349669490710),(864,1544786353395785750),(865,15101321420),(866,1540282755446104086),(869,1531274456680013844),(870,3383679),(871,8458074326607941725931503108923398),(872,176480005636158),(873,4612235518062315143248),(874,12953575596),(875,972883632652992648),(876,9076798001589942640711),(877,10805313600),(879,1441187618913198097),(880,3579091732650393059360),(881,3416405),(882,29319919527918515348176916),(883,1445708813008764960),(885,2287643989510319185942),(886,3449173),(887,1860047125552488470),(888,15237433991081509568534),(889,1720442134173589559),(890,3137857),(891,855768601864618126),(893,3505273233906270879750),(894,8117490733721517818010),(895,11363577185613537116185),(896,14094852755069543628822),(897,1153060608666992819),(898,3320765255823988736044),(900,1076413643564236848),(901,9445746394417000472736),(902,4612122915424361177113),(904,3416373),(905,12282331286),(906,15237402456538739040278),(907,1261038133911388167),(908,3514709),(909,175926223011872),(911,16980336855),(912,114861530230045052840542253),(913,1391681012522254396),(914,16040706225),(915,1396151622304153638),(916,2629929),(917,67707742001203571661652110),(920,3449161),(921,3579091739247529984008),(923,1724912745834758182),(924,4501428926438655279142),(925,940928126220009526366031757316),(926,14429610036),(927,1261037034869563397),(929,1837521980522930254),(931,37783433354953239219011661),(932,37783433305410893599178784),(933,1387141674270367780),(935,15839297573),(936,1787975236655292420),(937,106115355779088),(938,1396149973036736550),(939,986405429000274068),(941,1107991623487602838),(942,8191286718313780134033),(944,138004682817702),(945,4612172460518827204656),(946,208915598639164),(947,37783433354950489835978772),(948,1842001386330562566),(949,120960709206149),(950,193520556802080),(951,12544200349122673680409),(952,1711436586065338413),(953,1540282755445891091),(954,162730137034769),(955,12953575613),(956,129756667355188),(957,436900842579329041),(959,130868618288730361081045000),(960,180326417088520),(961,180326417088537),(962,990910129816895621),(963,111224496169791809772371972),(964,1396149973036507155),(965,15200680126069894455316),(966,11437260579116341706756),(967,97868145918004),(968,29319956349332572229263364),(969,4058720595962860273696),(970,8322211925),(972,11363577184513824161817),(973,11363757331797789548564),(974,37782252628206938518642710),(975,972878135564640392),(976,2140070034721686568964),(977,4612100396326712680468),(978,1139548159443697837),(979,292768062317445137),(981,1540282755446136839),(982,140754468741294),(983,1531277205324841037),(984,22012264465),(985,1261038134381191175),(986,2361467000100808409132),(987,13826097307),(988,2629913),(990,153933775577110),(991,118761685926023),(993,990898033511268492),(995,9076770979992178516051),(996,633893310382813301946463748241),(997,7674638263316085088398),(998,29319919505397767626555414),(1000,120960776315013),(1001,153933775577108),(1005,14295687315),(1006,29016581002621219397222404),(1007,1108003719927685270),(1008,999903581149773966),(1009,1711436586065240109),(1010,563001085275906065),(1011,37782437136186119910039598),(1012,37781182613461273455771652),(1013,9335115473969160388796),(1015,162730942447641),(1016,972895730905170073),(1018,8302034716959037333646),(1019,563010432869728304),(1020,187472101801992),(1021,999917878962077875),(1022,9076811514592278274246),(1023,4462662491399139192998252698083336),(1024,12953559214),(1025,1013428677710028948),(1026,7248314385),(1027,1441220604597878837),(1028,135255902707751),(1029,102762089251001895378804756),(1030,972865490711134341),(1031,1013431976446238865),(1032,119998431797099968281878534),(1034,936832844864520327),(1035,495449289687285792),(1036,9335043388884110278804),(1039,563009333223882800),(1041,119997324857331061931319300),(1043,210014103363639),(1044,123627313031444987096858649),(1045,4095582550115653967916),(1047,990910129817288756),(1048,986394433883897996),(1050,6896831383227184867523021740023861),(1051,1824004580007124998),(1052,8117414159882596286597),(1053,8781650092566125265041),(1054,1139534415213011092),(1055,139101174472878),(1056,1261054628464893974),(1057,210015110414398),(1058,106115556843663),(1059,202326179184688),(1060,8191210140627239051399),(1061,14967038156),(1062,8302025731200527794228),(1064,1711436584052031547),(1065,121510666346702),(1066,14429642884),(1070,1261054627055607813),(1071,2515249074903823188992562502352900),(1072,210013029621815),(1073,990910129817288852),(1074,180325276237849),(1075,1441220604597854240),(1076,990910129816248341),(1077,1771049574408074199048),(1078,1585335794821480533),(1080,99142838788907583966412808),(1082,972895723387936791),(1083,1720442134375030846),(1084,1387141674136084500),(1087,1531292598890307652),(1088,292766962805800977),(1089,16980353230),(1091,93694075557614167489921030),(1093,720660063086248070),(1094,292768062317428753),(1095,222657614962764),(1096,217709812637772),(1098,8117414157132810461236),(1099,29319919473846178935898120),(1100,29016359700253424830578704),(1101,1108016363505967279),(1102,37783027459023023712354348),(1103,999917878961684612),(1104,210015110414430),(1105,8117490733720645304465),(1107,16040730798),(1109,122060287959172),(1110,14020088513050138124341),(1111,193520556818524),(1112,1585320401456799761),(1113,100617260548231),(1114,7969961814378463568020),(1115,1540298698834763798),(1116,37783433305411993446514748),(1117,12544394006655429885972),(1119,9335178522162772713645),(1120,99143944872888104424374278),(1126,12544200348022960726041),(1127,1842020078028251140),(1129,869299194305134737),(1130,180324470562833),(1134,1387141674270367764),(1135,990910679573217413),(1137,4612122915424159850521),(1139,999917328870719671),(1140,972895731106103431),(1143,1139548159443837116),(1144,66498889919009148279898245),(1145,1855516035382657044),(1146,36875853429412795251048468),(1148,1441205211435032593),(1149,1720443783441031223),(1152,9076798002144061571207),(1154,1108007568553951367),(1155,12102532333116357984324),(1156,14093875475599671697463),(1157,139102651064473),(1158,869298093988085920),(1161,16913375373),(1162,193520556802127),(1163,1396151622304153622),(1165,202326179061777),(1168,12139065616864389758984),(1170,1108005919353659542),(1171,972894628239057046),(1172,8117526774611486359576),(1174,1013422626436186257),(1176,3320765255824324354092),(1179,14020088513049064284205),(1180,1441187618577842208),(1182,869292044929081486),(1183,15385147558008279416877),(1187,202317522280496),(1191,1585320401322909713),(1192,1130524467044843668),(1198,15385147574503101579341),(1202,3505273228957730586668),(1206,123709689569425),(1209,119311306506264),(1210,10268876934),(1213,495449291633442864),(1216,1153060608667254963),(1217,968389931113570457),(1220,3320796782121629925382),(1230,4612176960270029504558),(1231,1878219305859563570),(1234,9445746397715535364256),(1237,1842007985816510510),(1238,4612122914324849532953),(1242,1711436585126027349),(1243,162730942431257),(1244,7674566190327676338309),(1247,1585320401323090000),(1248,193520556802135),(1249,4612109404625479065625),(1252,180333262274585),(1253,10330559500991047294984),(1254,12987985061900783452168),(1256,29017540436006924584230928),(1257,202315508867120),(1258,180325276221465),(1260,4538304408985067175980),(1261,175926223028284),(1262,1711436585125765173),(1264,1441220604597878829),(1266,180326282944580),(1270,4575080794195117850668),(1272,1531274456545263621),(1273,1657368647431487533),(1274,972894630453649558),(1281,11474266673745844420628),(1284,1819484489450373164),(1287,1261061223655571473),(1288,162730942308357),(1289,7305658334849832984711),(1290,1387144422915153940),(1292,180326417088529),(1293,7305658333200229924999),(1294,210013029638203),(1295,26575585329),(1297,1783494178157273166),(1299,3320805793169309999122),(1300,202317387923521),(1301,19663372337),(1307,1819489987679658030),(1310,12819292332),(1313,210014908694575),(1314,122115602805093649393131573),(1316,1720577375983206447),(1318,12282159236),(1319,1477234005500821509),(1327,15101305038),(1336,126035018105748128268910642),(1338,37782363340203724858834988),(1341,436900845264027665),(1344,228706606628926),(1345,4575080794195117850661),(1346,4575080795294830805029),(1348,102266125279367),(1350,100616522317956)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2599016,get4 s2599016 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2599016 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15d4388879b0155 0x38c05a858f0aee 0x1a406184b5004e 0x12c34b80470d1a) (w 0xc1c041816f0d26 0x10643448457065e 0x39425a8330804f 0x11e22b832f004e)) (q (w 0xaec2d280010a25 0x165c04a88d50402 0x1ab42b485f703ba 0x1a3c2cc85a105aa) (w 0x5c411b83b90eea 0x39403989510d0e 0x20c02f83db06c6 0x8c34680f505c2))) (q (q (w 0x1a4c20c8689004e 0x1b425c81a5060e 0xcbc22b804706fa 0x1a3c2da83b08003) (w 0x25b41ba868702e2 0x20c0b780270002 0x106422b835d0d12 0xc64252831a8003)) (q (w 0x11e00b8066804f 0xde3cf8037000d 0x1a025c057039d 0x22d4406810b0192) (w 0x4a2033c10f032a 0x1d72016c02d0062 0x24c3ca4031890e 0x2a24003406985e2)))) (q (q (q (w 0x5a40b681410286 0x24e15c84548107 0x19ba04ac2b71131 0xd62029c0530352) (w 0x78c4f9402b8056 0x1360d1804c81c7 0x1fa2085c1931145 0x5c642087ef01da)) (q (w 0x21040b88665143d 0x72c0d282cc82e3 0x72e0db821903ba 0x386070883904e5) (w 0x7fa04ec21d0139 0x75617181af0996 0xbba0fbca1113e1 0x203401b41ff874e))) (q (q (w 0x8060438a5e806f 0x6640380190625 0x2142103c04f1311 0x1dac00342238572) (w 0x218a127c905049b 0x7a4273426b8b9a 0x181a0f4c2e90a6a 0x132c38f8361090e)) (q (w 0x8d443842718992 0x13442c3804f02f2 0x22440f285a51022 0x125c248883508da) (w 0x174a027c3b5122a 0x14b20f2c30105ba 0x22fa153c4f905ca 0x198c155831909f6))))) (q (q (q (q (w 0x4143a142af8602 0xd62163c473091a 0x11b41d6848f020a 0x7d404684b8820b) (w 0xd4a046c15906f2 0x522103c34d040e 0xcc00381cd034a 0xc944c4834b0052)) (q (w 0x104408a83c307c6 0x11b408282070672 0x416087850508d2 0x97c11389d914e1) (w 0x5e40e681cf034e 0x26241a585870066 0x1ebc1f183e50b4a 0x81c19c84110786))) (q (q (w 0x11a448a86e3092e 0x1f82019c3b708da 0x4240858361090e 0x43e38f85c3010a) (w 0x42408780311105 0x251a087c2dd0063 0x99a08ac4d50452 0x1b820a4c265150a)) (q (w 0x8c406d420788e6 0x134c340897b0ca2 0x14c206dc3b50a7a 0x15141c0422789f6) (w 0x16c1db87fe8463 0x14e4003405b8d0e 0xfc2066c3cf019a 0x97e344897301b2)))) (q (q (q (w 0x1e42183c3cf07f2 0x160c16582b1017a 0xac60ba82bd05e2 0x3fc0148785000d) (w 0x1ef409680b5016e 0x17c1fc85790e7e 0xbcc11680b0816f 0x18cc433831503a6)) (q (w 0x1a343ed80b70bb2 0x97c15e81750562 0x110c34883cf07f2 0x18ea058c4370882) (w 0x5d431340998132 0x63405a818a816f 0x2dc159805b0302 0x10dc23481751096))) (q (q (w 0x27543bf85f880b7 0x8d41da8863064a 0x241402f817501a2 0xf3c21b850100b6) (w 0x1c6c159830480b7 0x15ec2be86510bba 0x3040ba848b0fa6 0x2c434b805b0d22)) (q (w 0x242c348405b886e 0x16c34480b10d2e 0x11407e8006816f 0x1cc0a98141008b) (w 0x226a07ec1090326 0xd843f0834109ae 0x170c04280fd1096 0x3f6280871f0212)))))) (q (q (q (q (q (w 0x2d41f082330d0e 0x1a240588697086e 0xc1207fc0b700b6 0x125415986350ca2) (w 0x54e1da848b0c4e 0x1c443288a150ae5 0x11cc11a85d70bb6 0x64e21f8439058e)) (q (w 0x18450d81c30461 0x1a1c07e8975068e 0x4240c9815302ee 0xc2c21b83b501fe) (w 0x1a2405886970916 0xd8202dc0b700b6 0x1ee436f40b18992 0x237c45540b78cc2))) (q (q (w 0xf3c21b848101ff 0x16c34a86910826 0xa4425d81d88327 0x1e943d6822709f2) (w 0x1c4c2f082e50996 0x14040c284810236 0x86418484bc83b3 0x1fd40b682a90286)) (q (w 0x120408c8081068e 0x3a210cc501030a 0x2340ab80250282 0x9626480730186) (w 0x170c42a80471371 0x21c1d084d7073e 0x86401283610682 0x2234159868712da)))) (q (q (q (w 0x76434682f107b2 0xf6c24081850e3e 0x1a2411a830b0182 0x16c34a8193004b) (w 0x12ec1484047886e 0xf5421a88e709f6 0x12ac05b868712da 0xaf424081850236)) (q (w 0xf6434685050d2e 0xc2c21b8543046a 0x64c060805b0d2a 0x11c34b82bd0d12) (w 0x11e02d869501f6 0xc0408d81830641 0x24c160870480b7 0xb0443c40b791ba))) (q (q (w 0x64e1a180068187 0x112c2fa863b1399 0x11b4239857b0afe 0x4b602f818b025a) (w 0x1e9401d80390ec1 0x8f436a88a70136 0x20449e83190606 0x1a1c110821b10aa)) (q (w 0x10dc0c1812d02e6 0x1a3c16e83db0a32 0x1e9436a412d808e 0xd0c04584f302da) (w 0x121442a826b000e 0x1e140c1871f0a0e 0x10dc09680b510c6 0x11c34782dd079e))))) (q (q (q (q (w 0xc7a096c6890d2a 0x20a0c5c1830606 0xcb20ecc6d51096 0x199414d42198026) (w 0x1abc35486ff0836 0x20a42bb85750e22 0x123423988910e86 0x3a2116c243087e)) (q (w 0x44411d85c300de 0xb74469831903b6 0x5c04d41118306 0x55c0a0815f01d2) (w 0xc0c36a85c300e2 0x8b43bd86870222 0x30428c84370306 0x1a3c34882dd0d12))) (q (q (w 0xce42fa87828223 0x10843e984090af6 0x123408d86890d2a 0x1a4434480c108d2) (w 0x1a5409681110d1a 0x46c0f24157808e 0x3043bd86870332 0x55c34a86890d22)) (q (w 0x11c34781110d1a 0x5a2088c695025a 0x4b60a085070eee 0x1f8c450882b0d3d) (w 0x18c431786b30d9a 0x44c09641578a12 0x140412741138306 0x1a442348113079e)))) (q (q (q (w 0x1a5408886970882 0x44e21b80470d1e 0x22c4096c38f0d0d 0x5920afc68902ae) (w 0x62c044814f829e 0x12f443184d90e4a 0x7141a38487090a 0xf3c21b824d120a)) (q (w 0x1a443ed81830a0a 0x11c34783010882 0x44c0af868d0236 0x10ec22180470d1e) (w 0x1a5408885410d2e 0xb640cc83948113 0x44e28089048223 0x842020c04111cd))) (q (q (w 0x24020b2c47b08fe 0x3fa0c5c0d10a02 0x47207fc413079e 0x47620983cf11be) (w 0x5ac2dc85f50621 0xacc40087770d52 0xcac02a4199803a 0x22c07483a880ab)) (q (w 0x17cc1c1408b85b2 0x2102074c479070a 0x2dc33285bb0afa 0x30426a84d31446) (w 0x1fda05bc445087a 0x76e11b83b901d2 0x8f40138845013d 0x9e11d819d094e))))))) (q (q (q (q (q (q (w 0x1ff40a283390331 0x9c1c7896d0946 0x2dc0ed868700de 0x122c21b83f90012) (w 0x1a5c222843d033a 0x17c023868f0242 0x14c28d863e8333 0xee40ed80b70352)) (q (w 0x111421e80c1046e 0x1c404140b780be 0xe3c2518027047a 0x215445580b70d0e) (w 0x122c21b83f90332 0x67409086970d12 0x140404480470d1e 0x1c440498704804f))) (q (q (w 0x21044358577034e 0x21c205bc05f0182 0x22720ccc5490bea 0x8243f741e589aa) (w 0xa8c32b87b50b3a 0x1f8c04981e509ce 0x3a40cc86730b72 0x1a1c35d82370772)) (q (w 0x111421e80c10a12 0x5c09340e980be 0xa344b682d90752 0x14074860700de) (w 0x1a5c245843707f2 0xc040b685010242 0xb4c0a2819d0236 0x1634680470d1e)))) (q (q (q (w 0x14041808b000d 0x46c169816d0282 0x1a3c0ce84370602 0x9c3468089008e) (w 0x1a2a002c6910d12 0x91c2aa40178036 0x29d40dd81a90a36 0x24c3f781d109c6)) (q (w 0x1c442a486510186 0x17c06085770af6 0x6e222843d06b2 0x22421b80ff0009) (w 0x212a002c0890902 0x237c06640278992 0x1a441e789731252 0x47c21b83f90113))) (q (q (w 0x9c25c408b800a 0x7b40da8083004f 0x17449087b0819b 0x20541ad86870e4a) (w 0xc941bc833706e2 0xb7418c8225019a 0x424023868f032a 0x25d41a380d50a02)) (q (w 0x58c37e40cd800a 0x1e9427c81131096 0x10dc4ba80cd0daa 0x11c347819505ba) (w 0x132c0ec40cd800a 0x56404680150992 0x65416e84370a7e 0x1408480470d1e))))) (q (q (q (q (w 0x13e43df4015819a 0x22c1ed8014808f 0x110404440158d2e 0x10dc1fc8695002a) (w 0x1407d8005023e 0x1b340a486a4800b 0x18ec317820b0b7a 0x90c372849109d6)) (q (w 0x2260b9812c802b 0x16a2045c72311b9 0x197a046c2b90582 0xed402f813110d2) (w 0x4440b18112819b 0x20449e83190daa 0x1a1c110821b10aa 0x118c066816f02e6))) (q (q (w 0x1a54344800505ba 0x1d4450f40cd879e 0x1acc39889b707da 0x18cc15c82610b3a) (w 0x1d2405e863b0c62 0x17c098876d0cbe 0x15042848089076a 0xf6c00280cd0d2e)) (q (w 0x1242044c6890d2a 0x18c4420878310ea 0x2f61da85770be2 0x12e4058c3410161) (w 0x12442348501080e 0x1132066c3b5000a 0x454016814910ee 0x1b3439886510f06)))) (q (q (q (w 0x18bc31986350afe 0x1e640d280cd0c76 0x13bc27583c3064a 0x1c4437183e507d2) (w 0x146438f8421017a 0x1a5400286910182 0x2f6344868f0112 0x1406085590259)) (q (w 0x150434a86890d22 0x2263478089017a 0x4c402f80990c91 0x1a54044823502ea) (w 0x3fa044c0050d12 0x266044845b02ca 0x2f6195860b00a9 0x16b41f4832b05cd))) (q (q (w 0x16cc2dd820b0e32 0xf2435840cd8182 0x1b8c105841b07ca 0x3042bb85750e22) (w 0x16fc0b840e98486 0x33437f841b0d72 0x3a4420871701da 0x153c16082b90486)) (q (w 0x1e62066c5090182 0x13bc19284bf0e9e 0x1acc1f283e90a3a 0x3042bb87110dc6) (w 0x23a074c0050a12 0x7b2020c16d0082 0xee402083c30c3a 0x156c10a87530b6e)))))) (q (q (q (q (q (w 0xb4c0a1830102da 0xf1c11581da811f 0x211c0cc40ff8982 0x3fc1f2860f0ca2) (w 0x3fe11b83b9103e 0x25b400380170145 0x1a1c30380710102 0x5040a2808f01fe)) (q (w 0x120418082d302da 0x48434b848b07f2 0x21040758505033a 0x17c066868d01d2) (w 0x1a24060854f0572 0x1a5c04c8691000a 0x5e34780890242 0x104c41e81650315))) (q (q (w 0x22422f8691079e 0x2663088690811f 0x2d434685090115 0x140b283f1023a) (w 0x104c1e78017057a 0x22e04c808908b6 0x22422f8025011d 0x140454025802e)) (q (w 0x9434b80170d12 0x31c2878114802f 0x22616e88d2804b 0x1bc1c88a1b000d) (w 0x14940a086530142 0x21c3ae81670552 0x22e084817f090e 0x23e05a88bb12e9)))) (q (q (q (w 0x23a2050c073024d 0x2d44ba83e50786 0xc40587548147 0x18ec31885c90dc6) (w 0x31e1da8207092e 0x2d404784730029 0x179c1938906811f 0x5e42c485870b4e)) (q (w 0x19f410789150cd2 0x166c2f886310c9a 0x2c420840cd876a 0x69419283c30972) (w 0x99c1f483e508d2 0x1a442808005002a 0x14641218017082a 0x1854107804e8163))) (q (q (w 0x171c2a485f50ca2 0x2c4027c0030b8a 0x47c06687110dc6 0x31c28c83b50a02) (w 0x1400b84150d22 0x1cc401940b187f2 0x251c32b864f0b3a 0x8dc1da84910a6a)) (q (w 0x1cc4328820e8067 0x18ec31986350b3a 0xc4019c6870066 0x1b8c0a4808f0176) (w 0x140408f80050e22 0x5c20a8691076a 0xb7428c80250486 0x1c7c05882e90d1e))))) (q (q (q (q (w 0x19340f484908063 0xed400280310c62 0x1a3c16e8017032a 0x21b2018c71f0162) (w 0x1a8c382408f8ac2 0x33437186b30446 0x31c047847308da 0x142432c802507f2)) (q (w 0x55c43640b18486 0x180435183c7111e 0x142412186e30d66 0x241c193888e81d3) (w 0x17c4318891510da 0xe342f485fd01d2 0x2c417a856b0b5a 0xc434b85090cb2))) (q (q (w 0x141fc8243004a 0x105434883b5023e 0x11944254031802e 0xb6415780890082) (w 0x260c2a0825303ae 0x16c18082ab0e26 0x65434a80310d1a 0x5c08480170d1e)) (q (w 0xc1c1cb84528063 0xf3c280811f0212 0x16e00b80310083 0x13c00a87c707c9) (w 0x47c00283f90dc6 0x146408483b50a02 0x1a3c00b80670d1a 0x141fc80c7019a)))) (q (q (q (w 0x5c033868d023e 0x43c01940158d1e 0x1b8c0a480a30176 0x140408f80050e22) (w 0x9428c81090486 0x1a3c00b80670d1a 0x220a00ac01505d2 0x22ac20488f10682)) (q (w 0x54318849108d2 0x6541da800505ba 0x5600b81090d1e 0x16b41c685fd01d1) (w 0x1acc49f8223004a 0x19c3468243000a 0x28643434033802e 0x102406a80c50672))) (q (q (w 0x18c443684691156 0x5434b80330be2 0x1a4400b81090d1e 0x56018869500b6) (w 0xc9c382888f01b5 0xfa415a8a37078e 0x1c4450a840d07ca 0xe7c0cc40318dc6)) (q (w 0x4bc2e288830092 0xfe405a800301fa 0x5fc34a83b50a02 0xe13b80170212) (w 0x2454334836d120d 0x18c4326867d0bd6 0xc451b89ab0be2 0x1fc343800307b2)))))))) (q (q (q (q (q (q (q (w 0xed400282f1004a 0x1a4411a86950616 0xfe400b8519082a 0x104415382de8007) (w 0x14cc4418341090e 0x662018c50104e2 0x1e4c31a803389a2 0xed402e8177129e)) (q (w 0x1514018404f846a 0x1a1c18580030d1a 0x142808695009e 0x15c2001c0170212) (w 0xc600b811f07f2 0x167437687310209 0x19dc33884730bbe 0x1a3428487651172))) (q (q (w 0xaf43d180bb0062 0x1a441da80030d2e 0x5c0278687082a 0xe00285010d2a) (w 0x25d4234867b11d1 0x2034099889f016a 0x5fc08480410d22 0x1a541da8017000a)) (q (w 0x214a001c0150006 0x24941e78307072e 0x42408f84150a02 0x5c07d8002800b) (w 0x563fc83e88007 0x5e00182170d25 0x1d4c040814f063d 0x13f4129868707e2)))) (q (q (q (w 0xc043b482950ef6 0xa40e281170a06 0x57c0c180070d1a 0x15041ac84930fa2) (w 0x116421d8443083e 0xaec21b848b08e2 0xc34980170d2e 0x2aa018c68900be)) (q (w 0x17bc2de86b313ba 0xd9c4ea85f90be2 0x232020c36f06d6 0x16f4300813f0bf6) (w 0x185c17b82f50b92 0x109c2cb86290c3e 0x3d4020862508ea 0xaec284824309fe))) (q (q (w 0x2934424404180be 0x9f418086c30436 0x1acc28f82b3009f 0xd5440285f10d0e) (w 0xd8c1b7836b06ce 0x16e3468509086e 0x24c278807d0961 0x1f8c34f87b5048a)) (q (w 0x19cc30d86810b72 0x1fdc26884d50332 0x142402f82370772 0x13452640678082) (w 0x13c043828d0592 0x342026c30106c2 0x41fb80730646 0x19c343896d009a))))) (q (q (q (q (w 0x109c23a8423086e 0x140c36d805b0c4a 0xf6c34786950d1a 0x1a4c02f82bb0082) (w 0x135400d40418006 0x10f42228841016e 0x26243f28052809b 0x13407980ef119e)) (q (w 0x10f41ac80c1046e 0x136222805f0576 0x79453a82290035 0x15dc38880930186) (w 0x5f43e9401b8182 0x16ac2c6804d0036 0x1a440608445087a 0x1a5c15d80310082))) (q (q (w 0xc349868f002e 0x6c200bc68900be 0x67413e804f00e6 0x1a4c10b86968037) (w 0x1cc44ea40318006 0xdac1b388ad0ce2 0x11c4312804186de 0xc3498509084a)) (q (w 0x5d437381d2809b 0x13e2d88625076a 0xa92020c5090081 0xcd425c81f5003e) (w 0x14e068800704b2 0xa2c17486d1100d 0x1f6c02981c5022e 0x13c21d8695030a)))) (q (q (q (w 0x1344e1868d0082 0xc34984370d22 0xc418585190d12 0x11743614041802e) (w 0x220434a86870f92 0xf6c06089ad083a 0x14642a184370082 0x1a2400182bd0616)) (q (w 0x219200bc0170062 0xc349833b074e 0x11dc450867f0e62 0x1a24018801709a6) (w 0x83a00bc0030d26 0x19c439886770b3a 0x242020c6730ca2 0x1a4c020804d82fa))) (q (q (w 0xd6433b857f0006 0x19ac03585ab0b1a 0x270434480030d26 0x142429086750c2a) (w 0xc34980170062 0x1884144812a809f 0x2194177833d07fa 0x1424524805f041e)) (q (w 0xc34983af0982 0x2184109868c80a7 0x16b422d81f5052e 0xc9419480b50aa6) (w 0x275419c833d0c42 0x1a1c0d1886505de 0x14c26887730082 0x15fc3478a4909c2)))))) (q (q (q (q (q (w 0x1ab433b85bd0b3a 0x19c4398866b0d9a 0x270434a86730ca2 0x142429086750c2a) (w 0xebc26080030d26 0x5c0188689009e 0x1043b786908083 0x1a4c29086710dda)) (q (w 0x142400b86890006 0x6e437540418062 0x13e11480f505ee 0x1cc40e8821906a9) (w 0x139c32b864f0b3a 0xee400d868680a7 0x13c34680530746 0x179422d805f0452))) (q (q (w 0x25942ff869509aa 0x1a3c349847708e2 0x132029c3db0006 0x1fdc2bf83b9076a) (w 0x34c114858d0d0a 0x1c142d5835909aa 0x1a4c029805f0576 0xb0415c82b30006)) (q (w 0x13602080310d12 0x9f425e80a51519 0x1a1c26885030a9a 0x1a3419c833d0652) (w 0x21944ea820f0da6 0xae415980ab098a 0x167433583af06ae 0x19c439886770b7a)))) (q (q (q (w 0x116c0ce86730ca2 0x19d430a89c10d2a 0x1a4c28484c10a3a 0xc400b86890006) (w 0x136020868f009a 0x17ec2af825b136d 0x210c38285ff040a 0x8ac2ce86cd00d6)) (q (w 0x1d9c30986090982 0x1a4406083c50d96 0x10415c82c1009a 0x5c00186930d12) (w 0x4ea020c0310a12 0x3d417c85cf0b02 0x1dcc34f80d3053e 0x1ab436685cb0b2e))) (q (q (w 0xf2c23a85090cd6 0x232026c0030d26 0x165c17b8617133e 0x142412180f5021a) (w 0x1ed2029c3cb08ea 0x11d4366869f01a6 0x116c4b6801a80b7 0x6e211820f0d0e)) (q (w 0x1a5400d88cd0d21 0x1824317864b1382 0x1a3402d85990bde 0x148449b82b300a6) (w 0x5c344804d0446 0xf2c34780310a12 0x6e00186930082 0x24c015899d103d))))) (q (q (q (q (w 0xe8c4b682cf024a 0x16c4224845b134a 0x16f428c830b0a86 0x1b3412b86710e62) (w 0x63c335806b0132 0x19d430a86490d2a 0x19dc2ef86df0d0e 0xc34982bd0eca)) (q (w 0x13041d78a288057 0x1d9433986510056 0x4257402b857a 0x1b0c4b6804181ce) (w 0x150c015847d0906 0x63c04c85190616 0x19d430a86490d2a 0x19dc2ef86df0d0e))) (q (q (w 0x1b0a015c2bd0eca 0xba40b4839d0082 0x25b434f813901d6 0x11d41e585cb0b2e) (w 0x1a540c7802b0846 0x150c28480990c92 0x1b3435685190616 0x1a1c33a86150cd6)) (q (w 0x1d9433b85df0dbe 0x5c0018693057a 0x5e00d86890062 0x1f2a000c00107ed) (w 0x1a6c458401b83de 0x200418c402b8c1a 0x20fc18c40318306 0xa5c0e0819f0ea6)))) (q (q (q (w 0x83c2d483ff0d0e 0x3c0d3854d0d1a 0x98c1e682e9110e 0x100438084d504ca) (w 0x1bbc39886510d8a 0x16742de86ad0d9a 0x18bc31986350b92 0x1f3424a833d0c76)) (q (w 0x1a4c34b801708e2 0x3e34783b50006 0x10639583990c09 0x1bc42b688610f41) (w 0x6a447986ad0d9a 0x1362388243034e 0x1974117836b1261 0x1314316805703a2))) (q (q (w 0xa0c2cb88611382 0x15242fa86510c2a 0x16ec35786ad0d9a 0x13413485b30b72) (w 0x14e23882430676 0x187c2de804d04d1 0x1362388053080a 0x170c08081c31425)) (q (w 0x10dc16e82550436 0x192c10789c10d0e 0x2d42cc85ef0c5e 0x18b402b8a4e80a7) (w 0x16e42fa8651098a 0x15b443088870e96 0x1ab436682830b2e 0xcec19e80530d5e))))))) (q (q (q (q (q (q (w 0x90c01e80170672 0x1a4c34b804d08e2 0x884080405b8006 0xba410780410d0e) (w 0x16742fa865100a6 0x187c30d86ad0d82 0xf400b805b080a 0x122c026847102de)) (q (w 0x1a3c00186930d2e 0x7cc168404d801e 0xa3c16d84fb0632 0xa2c28186630382) (w 0x13434681070602 0x1a5c01e868f002e 0x3e007816f0006 0x62436b8643026d))) (q (q (w 0x1ab445b8520809b 0x22bc318862f0d66 0x1f8c20782ee80a7 0x10ac0e3861880b7) (w 0x24c4269833b0576 0x14c35a844300b6 0xed423885090c52 0x14e00186930d1a)) (q (w 0x19e31182c51001 0x146400b854100a6 0x3e347800f0916 0x2012029c1951115) (w 0x12e42f184bf0406 0x2400f83350a8e 0x1324265807a803f 0xdbc15084c680d7)))) (q (q (q (w 0x197440281df0be2 0x1a644a883250d4e 0x1a1c02e801f00d6 0x943ca80f901ee) (w 0x3640aa813902b2 0x5c349800f0312 0xf4231868f05ba 0x1cca03ec6970006)) (q (w 0xfc41f98437064a 0x2a4150867c80ff 0x24c438285850d3e 0x13043b1408986b2) (w 0x17411b82bb0112 0x2361da84710d6a 0x2242a580570575 0x26fc0bc84430b12))) (q (q (w 0xed407c80f7092a 0x110c290408988e2 0x22431881570d66 0x9435a805b011a) (w 0x2261da84710a12 0x2363a588610245 0x36403e85070089 0x1a5c01e80eb05ba)) (q (w 0x1a3c001800f0312 0x23203ec437002e 0x18bc2e485bd0d9a 0x9403e88af0c76) (w 0x1a4c00780f708e2 0x89c3ad407d8006 0x198c28182db0996 0xc01e846301d6))))) (q (q (q (q (w 0x1a3c34b807d0d1a 0x47c044407d801e 0xc349800f002e 0x1504033400f80fa) (w 0x1a3428c848b002e 0x3e347807d001e 0xbd403ec0e313d9 0x186c36080898ca2)) (q (w 0x18d404486be811b 0x7c343408988e2 0x7e21b869104aa 0x1a64028832512a1) (w 0x1a1c035805d046e 0x36400f815880a3 0x3c15980170d22 0x9fc1c3401f886e))) (q (q (w 0x1ccc0e687810652 0x16b4091855300ae 0x194443080e3071a 0x17242ce86cd0e62) (w 0x18ec31786330c6a 0x941da84711382 0x20a048c0f901ee 0xea41b080770202)) (q (w 0xba4498837f0912 0x441a7407782b2 0x6a4133833b074a 0x16f4398870500ae) (w 0x1a1433f81b90fd2 0x18a434f873901ee 0x10dc21d844300ee 0xae4284824308e2)))) (q (q (q (w 0x5c06c87570582 0x122c1c986910566 0x20a008c0030d26 0x201434340578daa) (w 0x112c022832506de 0xf0c19d810107ea 0x11ac2008405003e 0x11c4046856d0f56)) (q (w 0x141c06c8025076a 0x10dc00b868f0312 0xe4c348800f0566 0x12f203bc0030d26) (w 0x2a0c27982990e12 0x8dc03580510d32 0x1a1c032803b0072 0x3e4022812f003e))) (q (q (w 0x56403b80eb01ee 0xacc21b80d90a0e 0xe4c3488471001e 0x9400b868f0312) (w 0x7e34b80030d26 0x7c4e080910111 0xed40018693001e 0xba435f401f804a)) (q (w 0x15044e08091063a 0xacc00f85190022 0x122c0c48471001e 0x5c34780030d26) (w 0x1a3c0ca80168023 0x194113839a803f 0x4bc0fe807500e2 0x8fa012c1590cc6)))))) (q (q (q (q (q (w 0xfd418c84fd05fe 0x95403a802105f6 0x3640ac80250206 0x1a3c00b8437003e) (w 0x44346800f0566 0x7e0018697007a 0x194450e811500f9 0x270431786350d9a)) (q (w 0xed4238800f003e 0x188a00fc0030d26 0x5c00f85190a82 0x122c00782b30d1e) (w 0x48a007c0110d1a 0x8dc0e881cf0372 0x12cc4c0401180ba 0xf4c0a080b307ea))) (q (q (w 0x1a1c23180d9008a 0x5c0df8a7b01d6 0x1a5c01e82f108e2 0xc2c2a280030d26) (w 0x29a00fc48b001e 0x6fc2ae826301f2 0x2424342802f0b7a 0x47c121801f057a)) (q (w 0xc349800f002e 0x10c429d8488803f 0x70404282df0dee 0x28f440c86870082) (w 0x14cc0a981fd02ee 0xc2c2a2847108c6 0x1a4c0bf81070a06 0x62010c0d90916)))) (q (q (q (w 0x6628482350c8e 0xbb4382822b0e8d 0x1fdc35a84d50032 0xed415e850900b6) (w 0x8401e4019846a 0x8d421580190d2e 0x1a34238800f002e 0x3e0018693003e)) (q (w 0x77200cc0630865 0x5a41b080850296 0x7e0c3875d02da 0x2a02010c14503f1) (w 0xaec02d89310d9e 0xf14284805d0772 0x24f2012c1ad087a 0x28434340398102))) (q (q (w 0x126c24c8363004a 0x48434b84690d86 0x1a3412183c50a56 0xc349800f0d2a) (w 0xd4c1fe869e804b 0x17042f8867d0f1a 0x1741dc82bb0d9e 0xf1417e852b0a12)) (q (w 0x18f4008403b8486 0x185c32682f509ce 0x1b3c01d85c10b36 0x142411b83b900b6) (w 0xaec12183c50a56 0x1fd410084b68023 0x640a0892d0d86 0x5c02480110d0e))))) (q (q (q (q (w 0x1a4c346800f0d2a 0x174008403b8006 0x5c20c89f48023 0x26a020c00f0d2a) (w 0x9406a80570102 0x68409a812f00a6 0x1a440088687002e 0x1a3409086970082)) (q (w 0xc349800f0d2a 0x1844ba803a804b 0x1a440088687004a 0x1a4c09086970082) (w 0xc0078695002e 0x106449340258d1a 0x1a3c03481970d22 0x5c08f8693004a))) (q (q (w 0xc346800f0d2a 0x116c06e804c804b 0x3c34a80170832 0x1ddc0b588008077) (w 0x56c49681510d86 0x1a1c06a806300de 0x40401d86910022 0x68434680030d26)) (q (w 0x1a540908697002e 0x1a42008c025001e 0x47c34980690196 0x1a340078695002e) (w 0x46008868f0006 0x3c34a80cb002d 0x1b0c0108360804b 0x9601286908043)))) (q (q (q (w 0xc401f81f109c9 0x17840b688010b6e 0xc04033828b093a 0x23d2018c107032e) (w 0x22cc51182410bf6 0x5c05a89750f46 0x1a4c3ca82bd078a 0x113c2d8403b8006)) (q (w 0x183c3408a450d46 0xfe15e85db0ce6 0xee4281891b0331 0x106328823500ba) (w 0x12ac0b0801b0549 0xefc49680730216 0x1a1c0cd803b0042 0x8d4215803f0082))) (q (q (w 0x41c018868f0a86 0x65c284800b0022 0xc34980250f2a 0x6e00b800f0d2a) (w 0x1a1c4ed82e90519 0xfc33b80410bbe 0x19c34782bd0eca 0x10dc52f84a106fe)) (q (w 0x3c34a87950036 0x9408380030d26 0xda00dc011002e 0x41c09983010192) (w 0x11444b684ac8043 0x104343845d0d86 0x150c11a842b007e 0x65c00d80210d1e))))))))) (q (q (q (q (q (q (q (w 0x440078695002e 0x1a4c01287950016 0x1bd442140038006 0x78c0f5400b861e) (w 0x460898006801f 0x25a00bc4870619 0x1640b982370776 0x861a087f08037)) (q (w 0x963ab818d06c1 0xf3c19a84850021 0xc24f86968023 0xce01985da8063) (w 0xde1788939102e 0x1a3201dc5010fbd 0x72407a803f8046 0x10600183b508e2))) (q (q (w 0x1e2002c0050d25 0xc06f80450006 0xbac314868701d6 0x1a3c018847105e2) (w 0x10640cb870a808b 0xd8401885190a86 0x106406f8803062e 0x1400180450d2a)) (q (w 0x16d401240058d12 0xd434440258006 0xa1a002c003000a 0x2822022c7151012) (w 0x12614382830372 0x1c41d084d703b9 0xef40438143068a 0x213410d81590906)))) (q (q (q (w 0x3942da845b004a 0xda012c0030346 0x8d40ba83b500be 0x16bc34a80050a02) (w 0x5740fd40378006 0x1de448984cf02a2 0x114c230803b10aa 0x60c39e8011105e)) (q (w 0x3941e785190a82 0x1a3c2da85af0062 0x463498003006e 0x13e418f82d50ea5) (w 0x1fc174816f0b6a 0x1042a0868f0056 0x1464386847111c6 0x107c07280f500be))) (q (q (w 0xed408f83f90916 0xc00880050062 0x25b415987568057 0x11d42a886870f3a) (w 0x270c15d85430f4e 0x39407a851905e2 0x17c0c2830b08b6 0x165c49840378006)) (q (w 0x13042e486ad0506 0x275440285f90bde 0x1e3c0fa8241064a 0x1a1c03d83b903be) (w 0x3d402f82bb004a 0x16d40ac89130ef2 0xdc347819d08b6 0xac34a80e50002))))) (q (q (q (q (w 0x1400880310a32 0x24c402440018006 0x165c3c683290b62 0xc000803e800b) (w 0x121c0d981928003 0x220c13984f309f2 0x1cf43f587030a5a 0x4600180d705c6)) (q (w 0x452012ca29097e 0xadc31c838b0cf2 0xae26084c30a12 0xd64015820d13b5) (w 0x207c239846d0982 0xed411a8441011e 0x22c2ce81ca8057 0x212c1b08657003e))) (q (q (w 0x12fc26584c91452 0x1cf400886830032 0x8d447c868701ae 0x122c18585450d1a) (w 0x92008c0030212 0x1a5c00885db0ca2 0x122c17885450056 0x1a44344868d0616)) (q (w 0x4634983b50002 0x6634480350d1d 0x1a32008c0030022 0x440008691005e) (w 0xeaa008c0030032 0x283c332885f1122 0xd8200cc7b30c1a 0x108400b813d11de)))) (q (q (q (w 0xd1c49e81d50daa 0x204000871f0232 0x60c0678895000e 0x145200bc00305ae) (w 0x217400c401f8006 0x6621f843902e6 0x1e2429e885d0765 0x1abc36685790c2a)) (q (w 0x17542ec85dd0052 0xbc449c8645013a 0x43488175046a 0x96001868d0022) (w 0x159c2bc86350031 0x1f0c036801b0aca 0xe418f4019886e 0x6cc36a800710aa))) (q (q (w 0x60439e85b5035e 0xb8c012401b8006 0x96001868f0d2e 0x1fec20480e110a9) (w 0x225c21684690672 0x5c343402b8006 0x10dc0158173002f 0xb5c0c1805f023e)) (q (w 0xae00183b50916 0x215425c85291129 0x9e013800302da 0x1a1c3a981d51219) (w 0x60c00f802b0ab2 0x5a015c00305ae 0x2d416b84370032 0x1a443ca86930056)))))) (q (q (q (q (q (w 0x47c00084210d2e 0x1fea00bc0030916 0x27c23484650782 0xc941bc87330f86) (w 0x7741c48085004e 0x1a1c3a981d50daa 0x13dc27e840b02e6 0x47c000842104e6)) (q (w 0x7c16b805f0916 0x14c200cc0030306 0x220c1b084c9008e 0x640d98007028e) (w 0x1c7c01580b5002e 0xb5c08f84210e7a 0x1e54349848b0d2e 0xc1da80010d22))) (q (q (w 0x5e3468011004a 0x8bc29a88231121 0x207c36986b70d5e 0x6c25c84bf0f16) (w 0x146424585090a82 0x1a1c05e800d0d1e 0x5419383250ab2 0x1a441da805f0882)) (q (w 0xb8436a40158002 0xc7c418846706ee 0x1a1c3a9806f112a 0x102c3df8173000e) (w 0x1084166827309fa 0x16d4245811f0002 0xc280873d0306 0x11a414988b08033)))) (q (q (q (w 0x6cc00d88ab0d0e 0x10842a08019034a 0x14641da848b023e 0x4348800d0d1e) (w 0x3600a80b50006 0x1a4400683930d25 0x4434680170002 0x46001873c801b)) (q (w 0x9ba00ac00304d9 0xc13940178006 0x6e00182748033 0x6ca00fc00304a1) (w 0xc17140258006 0xae00185b4804f 0xb0a017c00303c1 0xc19940318006))) (q (q (w 0xe6001862a806f 0x872011c0030045 0xc0d5403b8006 0xd60018034807f) (w 0x1a52001c0030139 0x13f40894041801a 0x5600d80150076 0x245a00dc2410031)) (q (w 0xadc15085850152 0x11e38283590492 0x12653a899d0e41 0x8445589250071) (w 0x105c28081090902 0x27c0a680168073 0x46427e81670a4a 0xc4b681130102))))) (q (q (q (q (w 0x1c9a001c4810e3e 0xbc40dc8a4309da 0x1a2200bc6cd0d5e 0xe602086970072) (w 0x1a1c4db87290471 0x540c28003034a 0x8d4240830b004e 0xe01c86970082)) (q (w 0x272a00ac3a713a5 0x10c347402781da 0xe02080030d2e 0x10a405f86650e75) (w 0x1dc43518a750b52 0x230201cc6e30d66 0x18e400981bd0bda 0x27840e887ef06d2))) (q (q (w 0x175c2cd85f113b6 0x210c47d84d30072 0x1abc36680170f12 0x17c284823505e2) (w 0x1e8453a81f68027 0x9c3f780150372 0x1664304864b13c2 0xbc400985d50aea)) (q (w 0x12a2009c05f046a 0x120420b802114be 0x136c0194015830a 0xadc28689db0016) (w 0x54344805f0026 0x8d434885010a86 0x34000830b05e2 0xc28c804107f2)))) (q (q (q (w 0x97401b87b68027 0x297c01d8007003a 0xac00883470682 0x134425e80158322) (w 0x6a00ec501036e 0x2d430181a50056 0x10a432d89b70962 0xcac19384df0aa6)) (q (w 0x1bb4398835106a6 0x3433b86710b3a 0x6e01a868900be 0x134c25e8339002a) (w 0x1e24421869f09a2 0x104348850907f2 0x1a2428080030002 0x1abc009868f006a))) (q (q (w 0x860de81b70d9a 0x1a3c00185090029 0x134425e80410026 0x180a00ac501036e) (w 0xd4441b83df0962 0x19c42bf87310252 0x12f419c80150cee 0x1404001850909a2)) (q (w 0x1a2402f80010d22 0x6dc009868f006a 0x8413c827f037a 0xe9c1c28864802b) (w 0x1b8c2fa86a30852 0x17c09485770af6 0x157c1ee851c8067 0x20dc3d084b10986))))))) (q (q (q (q (q (q (w 0x6f401980bf0172 0x4ac10787dc806f 0x1cc432880270b2a 0x19c4339857f0b3a) (w 0x5429b80370cee 0x8417a827f04f2 0x14241fc800d037a 0x17c00086910006)) (q (w 0x4c34780350d12 0x137c02a40158d9a 0x183c2ce85f50fde 0x8619583e70c26) (w 0x16b451184c30a39 0x8201bc5530a9a 0xcfc00d4021817e 0x842a580370bd2))) (q (q (w 0x134c07884ef0492 0x1a7c52182870502 0x14241fc87891086 0x1a3c01a86890006) (w 0x1abc00080130d22 0x1a00dc0150d9a 0x7e48282ad003e 0x8442a83c302d2)) (q (w 0xda010c5010012 0x29d201cc0ed01e2 0x15241f287ef045e 0x4a42bb857b0dc6) (w 0x94003403b80be 0x2d401580110032 0x92c01b80290076 0xe4142824109de)))) (q (q (q (w 0xba003c0350d12 0x16743f780119456 0x134c01080070cee 0x1a4400185090a32) (w 0xd4344805f0002 0x4c00686db0d1e 0x5435780410902 0x6c17b82f505d2)) (q (w 0x184c50f85a28033 0x862af83e70bf6 0x9ec01083c3003d 0x2fc42a803302d2) (w 0x14641fc80090656 0x17c00086910a02 0x1b6c34780350d12 0x1042408013001a))) (q (q (w 0x6c17a82e9002a 0x142436680190a6e 0xfc27040098006 0x17dc2ce8655039a) (w 0xe9c1c283530bf2 0x43488009000e 0x1a3c01a868900be 0xbd400a86af0026)) (q (w 0x6429b801b05ee 0x1e00185090d9a 0x1544f283af0851 0x164c017832b017e) (w 0x1bb439887ef143e 0x1c33b86710b3a 0x6c17a80190a6e 0xfe400686cd002a))))) (q (q (q (q (w 0x434880030a12 0x1a3c01a868900be 0xe9c02440078026 0x2fc02a83e910fe) (w 0x7fc01b40098656 0x6e40de80090f42 0xd4436c83e6802b 0x272200cc32b017e)) (q (w 0xf0c32d8411074e 0x642a984b10c02 0x19f42e4828301d6 0x17c28488430d0a) (w 0x7400a824905ea 0x18242408501037a 0xfb42ba80270c96 0x1424003866b0bde))) (q (q (w 0xc00080410d22 0x1a3c01a868900be 0xf8401640158026 0x14744ea88651312) (w 0x134c26e84df136a 0x2400840198a12 0x263f7822900be 0x92417a8737104d)) (q (w 0x543f780190012 0x17bc304864b004e 0x1c33585750b32 0x1a3c01a868900be) (w 0xc28480130d22 0x280c3c440038002 0x297a003c0f50172 0x12b42548687077a)))) (q (q (q (w 0x150c3d3818508d2 0x107418582f11386 0xf434b80f5023e 0xc34940098d26) (w 0x29d437d83e28023 0xf1436680170de6 0x3dc07c821f0a12 0x152a009c2bf056e)) (q (w 0x2542c481b90096 0x192c189820f02f6 0x342ea85990bde 0xa7200ac2bf046a) (w 0x11d41fe86fb0bea 0x1b3400986f30c1e 0x87c1788509002a 0x1a3c001803d0d2e))) (q (q (w 0x43488689006a 0x4e00880f701f2 0x25743b8844f008d 0x175c26a86af0d66) (w 0x14244ed800b0baa 0x1642005c23505e2 0x192c18986a3041e 0x19ac2cc85ef0c12)) (q (w 0x5611a800d0baa 0x1453a856f0fcd 0x1abc35680170f1a 0x4c3148475002a) (w 0x87c00582b7057e 0xf1401a868f05e2 0xf434886890d2e 0x1600180010022)))))) (q (q (q (w 0x1a8c095820f13a1 0x16642f786090c96 0x17c006866b0aea 0xd844b6883a8017) (w 0x1a1c27a880f086a 0x8ac3208805008a 0x289c0db824909a2 0xa1c14188430672)) (q (w 0x2c35786cd0e2a 0x1c314846908ea 0xaec07a811f083a 0x1a4434b800900be) (w 0x1040028011007a 0x195a003c0030002 0x8bc00781e7015e 0x16543c3400d8062))) (q (q (w 0x19cc2bf8651004e 0x2674006851f0cee 0x2b420085970a6a 0x3d402786af0d5a) (w 0xf1402f82bb0a12 0xd7c005400d85ea 0x1a440048007001a 0x3d401e86970576)) (w 0x4002805f0022 0x8c34680030082 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h15 h28 h36 h44 h58 h59 h64 h78 h79 h92 h100 h114 h115 h116 h122 h127 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u51 := (R u115 Z2594 115)
  have u52 := (R u116 Z2647 116)
  have u120 := (R u116 (R u115 (R u114 Z2674 114) 115) 116)
  have u124 := (R u116 (R u115 (R u114 Z2675 114) 115) 116)
  have u84 := (R u116 (R u115 (R u114 Z2677 114) 115) 116)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4011 u60 60) u124 124)
  have u81 := (R (R Z4012 u60 60) u124 124)
  have u20 := (R (R (R Z4031 u60 60) u84 84) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u53 := (R (R Z4156 u60 60) u124 124)
  have u117 := (R (R Z4157 u60 60) u124 124)
  have u56 := (R (R (R Z4162 u60 60) u120 120) u124 124)
  have u63 := (R (R (R Z4166 u60 60) u124 124) u127 127)
  have u113 := (R u121 (R u115 (R u114 Z2516 114) 115) 121)
  have good : Claims4 f s2599016 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1129,(R (R Z2193 u44 44) u59 59),Z3666⟩,⟨(R u79 Z331 79),(R (R Z1363 u28 28) u59 59),(R u79 Z2415 79),Z3884⟩,⟨(R u79 Z539 79),(R u79 Z1585 79),(R u121 (R u115 Z3039 115) 121),(R u79 Z539 79)⟩,⟨(R u79 (R u78 Z805 78) 79),(R u37 Z1959 37),Z3443,(R u79 (R u78 Z805 78) 79)⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1170 85),(R (R Z2275 u100 100) u124 124),Z3733⟩,⟨Z404,Z1470,Z2473,Z404⟩,⟨Z566,(R Z1657 u92 92),(R (R Z3181 u58 58) u64 64),Z566⟩,⟨Z822,Z2009,Z3514,Z822⟩⟩,⟨⟨(R u65 Z127 65),Z1235,Z2341,Z3774⟩,⟨Z475,Z1518,(R u56 Z2767 56),Z475⟩,⟨(R u79 (R u78 Z645 78) 79),(R u115 Z1808 115),(R (R (R Z3311 u120 120) u124 124) u127 127),(R u79 (R u78 Z645 78) 79)⟩,⟨(R u115 Z980 115),(R (R Z2058 u100 100) u120 120),Z3574,(R u115 Z980 115)⟩⟩,⟨⟨Z172,Z1305,(R u78 Z2373 78),Z3840⟩,⟨(R u78 Z502 78),Z1544,(R (R u56 (R Z2880 u52 52) 56) u64 64),(R u78 Z502 78)⟩,⟨(R u79 Z765 79),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3384,(R u79 Z765 79)⟩,⟨(R u21 Z1077 21),Z2135,Z3620,(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1140 21),Z2218,Z3707⟩,⟨(R u79 Z343 79),Z1385,(R Z2429 u127 127),(R (R Z3937 u60 60) u124 124)⟩,⟨(R u79 Z545 79),(R Z1601 u127 127),(R u63 (R u57 Z3106 57) 63),(R u79 Z545 79)⟩,⟨(R u79 Z809 79),(R u37 Z1971 37),Z3470,(R u79 Z809 79)⟩⟩,⟨⟨Z88,(R u56 (R u20 Z1189 20) 56),(R u37 Z2287 37),Z3747⟩,⟨(R u1 Z417 1),(R u85 Z1487 85),Z2484,(R u1 Z417 1)⟩,⟨(R (R Z589 u28 28) u44 44),(R u36 Z1725 36),Z3198,(R (R Z589 u28 28) u44 44)⟩,⟨(R u20 Z897 20),(R u56 Z2019 56),Z3521,(R u20 Z897 20)⟩⟩,⟨⟨Z141,(R u57 Z1248 57),(R Z2353 u14 14),Z3823⟩,⟨(R u78 Z486 78),(R u78 Z1529 78),(R u114 Z2796 114),(R u78 Z486 78)⟩,⟨(R u79 Z656 79),(R (R Z1813 u97 97) u100 100),Z3318,(R u79 Z656 79)⟩,⟨(R (R u20 Z1010 20) u28 28),(R u57 Z2074 57),Z3579,(R (R u20 Z1010 20) u28 28)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),(R (R Z1314 u28 28) u58 58),Z2382,Z3868⟩,⟨Z509,Z1553,(R (R u56 (R Z2885 u52 52) 56) u64 64),Z509⟩,⟨(R u79 Z773 79),(R u37 Z1908 37),Z3397,(R u79 Z773 79)⟩,⟨(R u21 Z1083 21),(R (R Z2143 u44 44) u58 58),Z3644,(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1156 85),Z2222,Z3713⟩,⟨Z358,(R Z1391 u92 92),(R (R Z2456 u44 44) u64 64),(R (R Z4121 u60 60) u124 124)⟩,⟨(R u79 Z550 79),(R (R Z1629 u28 28) u64 64),(R u63 (R u57 Z3118 57) 63),(R u79 Z550 79)⟩,⟨(R u79 Z813 79),(R u101 Z1985 101),Z3475,(R u79 Z813 79)⟩⟩,⟨⟨(R u1 Z103 1),(R u56 Z1197 56),(R u101 Z2317 101),Z3759⟩,⟨(R u65 Z450 65),Z1496,(R (R (R (R (R Z2511 u17 17) u33 33) u50 50) u51 51) u53 53),(R u65 Z450 65)⟩,⟨Z613,Z1756,(R Z3209 u122 122),Z613⟩,⟨(R u114 Z928 114),(R u36 Z2024 36),Z3540,(R u114 Z928 114)⟩⟩,⟨⟨(R u36 Z154 36),(R u121 Z1271 121),(R u78 Z2359 78),Z3829⟩,⟨(R u78 Z492 78),(R u78 Z1536 78),Z2806,(R u78 Z492 78)⟩,⟨(R u78 Z718 78),(R (R (R u36 Z1842 36) u44 44) u52 52),Z3323,(R u78 Z718 78)⟩,⟨(R (R (R u20 Z1015 20) u28 28) u52 52),(R u121 Z2096 121),Z3610,(R (R (R u20 Z1015 20) u28 28) u52 52)⟩⟩,⟨⟨(R u78 Z287 78),(R (R Z1338 u92 92) u122 122),(R u63 Z2388 63),Z3876⟩,⟨Z520,(R u63 Z1560 63),(R (R (R u57 Z2929 57) u58 58) u59 59),Z520⟩,⟨Z794,(R u101 Z1932 101),Z3424,Z794⟩,⟨(R u85 Z1105 85),(R Z2166 u122 122),Z3653,(R u85 Z1105 85)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u85 Z1166 85),Z2262,Z3719⟩,⟨Z392,(R u21 Z1449 21),Z2462,Z392⟩,⟨(R u79 Z556 79),(R Z1653 u92 92),Z3158,(R u79 Z556 79)⟩,⟨(R u78 Z817 78),(R u101 Z1997 101),Z3508,(R u78 Z817 78)⟩⟩,⟨⟨(R u65 Z117 65),(R u56 Z1202 56),Z2330,Z3763⟩,⟨Z463,Z1507,(R (R u114 (R Z2592 u113 113) 114) u122 122),Z463⟩,⟨Z618,Z1765,(R (R u63 (R Z3233 u59 59) 63) u64 64),Z618⟩,⟨(R u20 Z941 20),(R u56 (R u36 Z2030 36) 56),Z3568,(R u20 Z941 20)⟩⟩,⟨⟨(R u20 Z158 20),Z1288,Z2367,Z3833⟩,⟨(R u78 Z498 78),(R u78 Z1540 78),(R (R (R Z2856 u117 117) u120 120) u127 127),(R u78 Z498 78)⟩,⟨(R u78 Z723 78),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3333,(R u78 Z723 78)⟩,⟨(R u85 Z1062 85),(R Z2112 u97 97),Z3616,(R u85 Z1062 85)⟩⟩,⟨⟨(R u78 Z293 78),Z1352,(R Z2404 u15 15),Z3880⟩,⟨Z532,(R Z1574 u15 15),(R u121 Z2940 121),Z532⟩,⟨(R (R Z798 u14 14) u15 15),(R u101 Z1938 101),Z3434,(R (R Z798 u14 14) u15 15)⟩,⟨(R u85 Z1110 85),Z2170,Z3660,(R u85 Z1110 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u21 Z1130 21),(R (R Z2194 u44 44) u59 59),Z3668⟩,⟨Z332,(R (R Z1364 u28 28) u59 59),(R u79 Z2417 79),Z3885⟩,⟨Z541,(R u79 Z1587 79),(R u121 (R u115 Z3040 115) 121),Z541⟩,⟨(R u79 (R u78 Z806 78) 79),(R u37 Z1960 37),Z3447,(R u79 (R u78 Z806 78) 79)⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1171 85),Z2276,Z3737⟩,⟨Z405,(R u85 Z1475 85),Z2478,Z405⟩,⟨Z567,(R Z1658 u92 92),(R (R Z3184 u58 58) u64 64),Z567⟩,⟨Z823,Z2011,Z3515,Z823⟩⟩,⟨⟨(R u65 Z129 65),(R u57 Z1239 57),Z2343,Z3810⟩,⟨Z479,(R Z1521 u14 14),(R u56 Z2768 56),Z479⟩,⟨(R u79 (R u78 Z647 78) 79),Z1809,(R (R (R Z3312 u120 120) u124 124) u127 127),(R u79 (R u78 Z647 78) 79)⟩,⟨(R u115 Z981 115),Z2064,Z3575,(R u115 Z981 115)⟩⟩,⟨⟨Z178,(R (R Z1310 u28 28) u58 58),(R u78 Z2374 78),Z3854⟩,⟨(R u78 Z503 78),(R u78 Z1545 78),(R (R u56 (R Z2881 u52 52) 56) u64 64),(R u78 Z503 78)⟩,⟨(R u79 Z766 79),Z1905,Z3385,(R u79 Z766 79)⟩,⟨(R u21 Z1078 21),(R (R Z2138 u44 44) u58 58),Z3632,(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1142 21),Z2219,Z3708⟩,⟨(R u79 Z344 79),(R Z1388 u92 92),Z2435,(R (R Z4047 u60 60) u124 124)⟩,⟨Z546,Z1606,(R u57 Z3111 57),Z546⟩,⟨(R u79 Z810 79),(R u37 Z1972 37),Z3471,(R u79 Z810 79)⟩⟩,⟨⟨(R u1 Z90 1),(R u56 Z1191 56),(R u37 Z2291 37),Z3752⟩,⟨Z429,(R u85 Z1488 85),Z2485,Z429⟩,⟨(R (R Z590 u28 28) u44 44),(R u36 Z1727 36),(R Z3205 u122 122),(R (R Z590 u28 28) u44 44)⟩,⟨(R (R Z908 u17 17) u50 50),Z2020,Z3522,(R (R Z908 u17 17) u50 50)⟩⟩,⟨⟨(R u20 Z149 20),(R u57 Z1251 57),(R Z2354 u14 14),Z3826⟩,⟨Z488,Z1530,(R u114 Z2797 114),Z488⟩,⟨(R u79 Z660 79),(R u36 Z1822 36),Z3319,(R u79 Z660 79)⟩,⟨(R (R (R u20 Z1011 20) u28 28) u52 52),(R u57 Z2076 57),Z3591,(R (R (R u20 Z1011 20) u28 28) u52 52)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z1331,Z2383,Z3873⟩,⟨Z512,Z1554,(R u57 Z2924 57),Z512⟩,⟨(R u79 Z774 79),(R u37 Z1910 37),Z3401,(R u79 Z774 79)⟩,⟨(R u21 Z1085 21),Z2147,Z3649,(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1157 85),Z2250,Z3715⟩,⟨Z370,(R Z1392 u92 92),(R (R Z2458 u44 44) u64 64),(R (R Z4130 u60 60) u124 124)⟩,⟨(R u79 Z551 79),(R (R Z1631 u28 28) u64 64),(R u121 Z3137 121),(R u79 Z551 79)⟩,⟨(R u78 Z814 78),(R u101 Z1986 101),Z3491,(R u78 Z814 78)⟩⟩,⟨⟨(R u1 Z104 1),(R u20 Z1199 20),(R u101 Z2320 101),Z3760⟩,⟨Z455,Z1500,(R u116 (R u114 Z2579 114) 116),Z455⟩,⟨(R Z614 u92 92),(R u114 Z1757 114),(R Z3210 u122 122),(R Z614 u92 92)⟩,⟨(R u114 Z929 114),(R u56 Z2025 56),Z3563,(R u114 Z929 114)⟩⟩,⟨⟨(R u20 Z155 20),(R u121 Z1274 121),(R u78 Z2362 78),Z3830⟩,⟨Z495,Z1537,(R u63 (R u56 Z2814 56) 63),Z495⟩,⟨(R u78 Z719 78),(R (R (R u36 Z1843 36) u44 44) u52 52),Z3325,(R u78 Z719 78)⟩,⟨(R u21 Z1044 21),(R u121 Z2100 121),Z3613,(R u21 Z1044 21)⟩⟩,⟨⟨(R u78 Z288 78),(R Z1339 u122 122),(R u63 Z2390 63),Z3877⟩,⟨Z521,(R u63 Z1562 63),(R u121 Z2935 121),Z521⟩,⟨Z795,(R u101 Z1934 101),Z3427,Z795⟩,⟨(R u85 Z1106 85),(R Z2167 u122 122),Z3654,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u85 Z1167 85),(R (R Z2270 u100 100) u124 124),Z3721⟩,⟨Z400,(R u21 Z1452 21),Z2466,Z400⟩,⟨(R u79 Z557 79),(R Z1654 u92 92),Z3178,(R u79 Z557 79)⟩,⟨(R u78 Z818 78),(R u101 Z1998 101),Z3509,(R u78 Z818 78)⟩⟩,⟨⟨(R u65 Z118 65),Z1216,Z2332,Z3764⟩,⟨Z469,Z1511,(R u116 (R u115 Z2630 115) 116),Z469⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u36 Z1770 36),(R (R u63 (R Z3234 u59 59) 63) u64 64),(R (R (R Z639 u5 5) u14 14) u15 15)⟩,⟨(R u20 Z942 20),(R u56 Z2031 56),Z3569,(R u20 Z942 20)⟩⟩,⟨⟨(R u36 Z159 36),Z1293,(R u78 Z2368 78),Z3835⟩,⟨Z499,Z1541,(R u56 Z2862 56),Z499⟩,⟨(R u79 Z761 79),(R u101 Z1889 101),Z3337,(R u79 Z761 79)⟩,⟨(R u85 Z1066 85),Z2117,Z3617,(R u85 Z1066 85)⟩⟩,⟨⟨(R Z296 u69 69),Z1353,Z2409,Z3881⟩,⟨(R Z533 u15 15),Z1580,(R u121 Z2941 121),(R Z533 u15 15)⟩,⟨(R (R Z799 u14 14) u15 15),(R u101 Z1941 101),Z3436,(R (R Z799 u14 14) u15 15)⟩,⟨(R u85 Z1111 85),Z2181,Z3661,(R u85 Z1111 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u21 Z1131 21),(R (R Z2195 u44 44) u59 59),Z3670⟩,⟨(R u79 Z334 79),(R (R Z1365 u28 28) u59 59),(R u79 Z2421 79),Z3886⟩,⟨(R u79 Z543 79),(R u79 Z1591 79),(R u121 Z3041 121),(R u79 Z543 79)⟩,⟨(R u79 (R u78 Z807 78) 79),(R u37 Z1969 37),Z3449,(R u79 (R u78 Z807 78) 79)⟩⟩,⟨⟨(R u65 Z70 65),Z1182,(R u37 Z2278 37),Z3742⟩,⟨Z406,(R u85 Z1481 85),Z2480,Z406⟩,⟨Z576,Z1712,Z3186,Z576⟩,⟨Z883,(R u36 Z2016 36),Z3517,Z883⟩⟩,⟨⟨(R u65 Z130 65),(R u57 Z1242 57),Z2346,Z3816⟩,⟨(R Z480 u14 14),(R Z1524 u14 14),(R u56 Z2769 56),(R Z480 u14 14)⟩,⟨(R u79 (R u78 Z648 78) 79),(R u115 Z1810 115),(R (R (R Z3315 u120 120) u124 124) u127 127),(R u79 (R u78 Z648 78) 79)⟩,⟨(R u115 Z982 115),(R u57 Z2067 57),Z3577,(R u115 Z982 115)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z1311 u28 28) u58 58),(R u78 Z2375 78),Z3861⟩,⟨(R u78 Z504 78),(R u78 Z1546 78),(R (R u56 Z2883 56) u64 64),(R u78 Z504 78)⟩,⟨(R u79 Z771 79),(R u37 Z1906 37),Z3394,(R u79 Z771 79)⟩,⟨(R u21 Z1080 21),(R (R Z2140 u44 44) u58 58),Z3635,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1144 21),Z2220,Z3710⟩,⟨(R u79 Z346 79),(R Z1389 u92 92),Z2439,(R (R Z4062 u60 60) u124 124)⟩,⟨Z547,Z1609,(R u57 Z3112 57),Z547⟩,⟨(R u79 Z811 79),(R u37 Z1974 37),Z3472,(R u79 Z811 79)⟩⟩,⟨⟨(R u1 Z92 1),(R u20 Z1193 20),Z2299,Z3756⟩,⟨(R u65 Z434 65),(R u85 Z1490 85),Z2486,(R u65 Z434 65)⟩,⟨(R (R Z591 u28 28) u44 44),(R (R Z1737 u33 33) u50 50),(R Z3206 u122 122),(R (R Z591 u28 28) u44 44)⟩,⟨Z926,(R u36 Z2022 36),Z3524,Z926⟩⟩,⟨⟨(R u36 Z150 36),(R u121 Z1265 121),Z2356,Z3827⟩,⟨Z489,(R u78 Z1532 78),(R u114 Z2798 114),Z489⟩,⟨(R u78 Z702 78),(R (R (R u36 Z1839 36) u44 44) u52 52),Z3321,(R u78 Z702 78)⟩,⟨(R (R (R u20 Z1013 20) u28 28) u52 52),(R u57 Z2080 57),Z3598,(R (R (R u20 Z1013 20) u28 28) u52 52)⟩⟩,⟨⟨Z247,(R (R Z1336 u92 92) u122 122),(R u63 Z2385 63),Z3874⟩,⟨Z515,(R u63 Z1557 63),(R u57 Z2925 57),Z515⟩,⟨(R u79 Z775 79),(R u37 Z1911 37),Z3412,(R u79 Z775 79)⟩,⟨(R u85 Z1103 85),Z2158,Z3651,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u85 Z1158 85),Z2253,Z3716⟩,⟨Z376,Z1393,(R (R Z2460 u44 44) u64 64),(R (R Z4138 u60 60) u124 124)⟩,⟨Z554,(R (R Z1632 u28 28) u64 64),(R u121 Z3138 121),Z554⟩,⟨(R u78 Z815 78),(R u101 Z1987 101),Z3505,(R u78 Z815 78)⟩⟩,⟨⟨(R u65 Z115 65),(R u56 (R u20 Z1200 20) 56),Z2325,Z3761⟩,⟨Z459,Z1501,(R u116 (R u114 Z2580 114) 116),Z459⟩,⟨(R Z616 u92 92),(R u114 Z1758 114),(R u63 Z3231 63),(R Z616 u92 92)⟩,⟨(R (R Z930 u81 81) u84 84),(R u56 (R u36 Z2028 36) 56),Z3564,(R (R Z930 u81 81) u84 84)⟩⟩,⟨⟨(R u36 Z156 36),(R u121 Z1277 121),(R u78 Z2365 78),Z3831⟩,⟨(R u78 Z496 78),(R u78 Z1538 78),(R u63 (R u56 Z2815 56) 63),(R u78 Z496 78)⟩,⟨(R u78 Z720 78),(R (R (R u36 Z1844 36) u44 44) u52 52),Z3327,(R u78 Z720 78)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u121 Z2102 121),Z3614,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u78 Z290 78),(R (R Z1340 u92 92) u122 122),(R u63 Z2394 63),Z3878⟩,⟨Z522,(R u63 Z1566 63),(R u121 Z2937 121),Z522⟩,⟨Z796,(R u101 Z1935 101),Z3432,Z796⟩,⟨(R u85 Z1107 85),(R Z2168 u122 122),Z3656,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u85 Z1168 85),(R (R Z2273 u100 100) u124 124),Z3722⟩,⟨Z401,(R u21 Z1456 21),Z2467,Z401⟩,⟨Z558,(R Z1655 u92 92),(R (R Z3179 u58 58) u64 64),Z558⟩,⟨(R u78 Z819 78),(R u101 Z1999 101),Z3510,(R u78 Z819 78)⟩⟩,⟨⟨(R u65 Z125 65),Z1222,Z2335,Z3769⟩,⟨Z473,Z1513,(R u115 (R Z2646 u113 113) 115),Z473⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u36 Z1774 36),(R (R u63 (R Z3236 u59 59) 63) u64 64),(R (R (R Z640 u5 5) u14 14) u15 15)⟩,⟨(R u20 Z944 20),Z2046,Z3570,(R u20 Z944 20)⟩⟩,⟨⟨(R u36 (R u20 Z160 20) 36),Z1294,(R u78 Z2370 78),Z3837⟩,⟨Z500,(R u78 Z1542 78),(R u56 Z2863 56),Z500⟩,⟨(R u79 Z762 79),(R u101 Z1891 101),Z3339,(R u79 Z762 79)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2124,Z3618,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R (R Z322 u5 5) u15 15),Z1355,(R u79 Z2412 79),Z3882⟩,⟨(R Z534 u15 15),(R u79 Z1582 79),(R u121 Z2944 121),(R Z534 u15 15)⟩,⟨(R (R Z801 u14 14) u15 15),Z1957,Z3437,(R (R Z801 u14 14) u15 15)⟩,⟨(R u85 Z1112 85),Z2188,Z3663,(R u85 Z1112 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u21 Z1133 21),Z2217,Z3680⟩,⟨(R u79 Z335 79),(R (R Z1366 u28 28) u59 59),(R u79 Z2426 79),(R (R Z3915 u60 60) u124 124)⟩,⟨(R u79 Z544 79),(R u79 Z1596 79),Z3105,(R u79 Z544 79)⟩,⟨(R u79 Z808 79),(R u37 Z1970 37),Z3469,(R u79 Z808 79)⟩⟩,⟨⟨Z87,(R u20 Z1188 20),(R u37 Z2281 37),Z3746⟩,⟨(R u1 Z408 1),(R u85 Z1482 85),Z2483,(R u1 Z408 1)⟩,⟨(R (R Z588 u28 28) u44 44),(R u36 Z1723 36),Z3188,(R (R Z588 u28 28) u44 44)⟩,⟨(R u20 Z894 20),(R u56 (R u36 Z2017 36) 56),Z3519,(R u20 Z894 20)⟩⟩,⟨⟨Z139,(R u57 Z1245 57),(R Z2351 u14 14),Z3817⟩,⟨(R Z481 u14 14),Z1527,(R (R Z2778 u50 50) u53 53),(R Z481 u14 14)⟩,⟨(R u78 Z650 78),(R u115 Z1811 115),Z3317,(R u78 Z650 78)⟩,⟨(R u20 Z1001 20),(R u57 Z2070 57),Z3578,(R u20 Z1001 20)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R (R Z1312 u28 28) u58 58),Z2376,Z3866⟩,⟨Z505,Z1548,(R (R u56 (R Z2884 u52 52) 56) u64 64),Z505⟩,⟨(R u79 Z772 79),(R u37 Z1907 37),Z3395,(R u79 Z772 79)⟩,⟨(R u21 Z1081 21),(R (R Z2141 u44 44) u58 58),Z3642,(R u21 Z1081 21)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1154,Z2221,Z3712⟩,⟨(R Z349 u69 69),(R Z1390 u92 92),Z2444,(R (R Z4076 u60 60) u124 124)⟩,⟨Z548,(R (R Z1628 u28 28) u64 64),(R u63 (R u57 Z3117 57) 63),Z548⟩,⟨(R u79 Z812 79),Z1983,Z3473,(R u79 Z812 79)⟩⟩,⟨⟨(R u1 Z102 1),(R u56 (R u20 Z1195 20) 56),(R u101 Z2311 101),Z3758⟩,⟨(R u65 Z447 65),(R u85 Z1493 85),Z2487,(R u65 Z447 65)⟩,⟨(R Z612 u92 92),(R u114 Z1755 114),(R Z3207 u122 122),(R Z612 u92 92)⟩,⟨(R u114 Z927 114),(R u56 (R u36 Z2023 36) 56),Z3525,(R u114 Z927 114)⟩⟩,⟨⟨(R u36 (R u20 Z151 20) 36),(R u121 Z1268 121),Z2358,Z3828⟩,⟨(R u78 Z491 78),Z1533,(R (R Z2803 u117 117) u120 120),(R u78 Z491 78)⟩,⟨(R u78 Z703 78),(R (R u36 Z1840 36) u44 44),Z3322,(R u78 Z703 78)⟩,⟨(R (R (R u20 Z1014 20) u28 28) u52 52),(R u121 Z2093 121),Z3608,(R (R (R u20 Z1014 20) u28 28) u52 52)⟩⟩,⟨⟨(R u78 Z284 78),(R (R Z1337 u92 92) u122 122),Z2387,Z3875⟩,⟨Z516,Z1558,(R u57 Z2928 57),Z516⟩,⟨Z777,(R u37 Z1913 37),Z3415,Z777⟩,⟨(R u85 Z1104 85),(R Z2164 u122 122),Z3652,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u85 Z1159 85),Z2256,Z3718⟩,⟨Z379,Z1447,(R (R Z2461 u44 44) u64 64),(R (R Z4165 u60 60) u124 124)⟩,⟨(R u79 Z555 79),Z1641,(R (R Z3155 u117 117) u127 127),(R u79 Z555 79)⟩,⟨(R u78 Z816 78),(R u101 Z1995 101),Z3506,(R u78 Z816 78)⟩⟩,⟨⟨(R u65 Z116 65),(R u56 (R u20 Z1201 20) 56),Z2329,Z3762⟩,⟨Z462,Z1504,(R u114 Z2586 114),Z462⟩,⟨(R Z617 u92 92),(R (R Z1760 u97 97) u100 100),(R (R u63 (R Z3232 u59 59) 63) u64 64),(R Z617 u92 92)⟩,⟨Z936,(R u36 Z2029 36),Z3566,Z936⟩⟩,⟨⟨(R u36 (R u20 Z157 20) 36),(R u121 Z1280 121),Z2366,Z3832⟩,⟨(R u78 Z497 78),Z1539,(R u115 Z2851 115),(R u78 Z497 78)⟩,⟨(R u78 Z721 78),(R u37 Z1873 37),Z3328,(R u78 Z721 78)⟩,⟨(R u85 Z1060 85),(R u121 Z2106 121),Z3615,(R u85 Z1060 85)⟩⟩,⟨⟨(R u78 Z291 78),Z1341,(R u63 Z2399 63),Z3879⟩,⟨Z528,(R u63 Z1571 63),(R u121 Z2938 121),Z528⟩,⟨Z797,(R u101 Z1936 101),Z3433,Z797⟩,⟨(R u85 Z1108 85),(R Z2169 u122 122),Z3658,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u85 Z1169 85),(R (R Z2274 u100 100) u124 124),Z3724⟩,⟨Z403,(R u21 Z1461 21),Z2469,Z403⟩,⟨Z565,Z1656,(R (R Z3180 u58 58) u64 64),Z565⟩,⟨Z820,(R u101 Z2000 101),Z3512,Z820⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1231 u84 84) u120 120),Z2340,Z3773⟩,⟨Z474,Z1515,Z2753,Z474⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R (R Z1791 u33 33) u51 51),Z3306,(R (R (R Z642 u5 5) u14 14) u15 15)⟩,⟨(R (R Z962 u17 17) u51 51),Z2052,Z3572,(R (R Z962 u17 17) u51 51)⟩⟩,⟨⟨(R u36 (R u20 Z161 20) 36),Z1296,(R u78 Z2371 78),Z3839⟩,⟨Z501,(R u78 Z1543 78),(R u56 Z2869 56),Z501⟩,⟨(R u79 Z764 79),(R u101 Z1895 101),Z3341,(R u79 Z764 79)⟩,⟨Z1076,Z2126,Z3619,Z1076⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z1358,Z2413,Z3883⟩,⟨(R Z538 u15 15),Z1584,(R (R u121 (R Z2945 u113 113) 121) u122 122),(R Z538 u15 15)⟩,⟨(R u79 (R u78 Z804 78) 79),Z1958,Z3439,(R u79 (R u78 Z804 78) 79)⟩,⟨Z1128,(R (R Z2191 u44 44) u59 59),Z3665,Z1128⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
