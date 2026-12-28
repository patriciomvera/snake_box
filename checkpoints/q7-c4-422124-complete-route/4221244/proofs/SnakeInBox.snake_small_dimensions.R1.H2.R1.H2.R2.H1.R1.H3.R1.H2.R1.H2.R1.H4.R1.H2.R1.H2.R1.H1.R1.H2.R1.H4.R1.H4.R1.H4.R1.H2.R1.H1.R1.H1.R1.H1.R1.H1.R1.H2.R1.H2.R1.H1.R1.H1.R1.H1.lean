import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2074183 : Store4 := (node (node (node (node (node (lf 57349) (lf 101716705222821) (lf 1695823) (lf 17248952545)) (node (lf 92918464454789) (lf 62126769446953) (lf 999917878962176150) (lf 3293515)) (node (lf 86321931657349) (lf 4228358203) (lf 486445941139456068) (lf 117659019165736)) (node (lf 51678791516174) (lf 11953940561512800755716) (lf 132507057823949) (lf 51678791516174))) (node (node (lf 4630814725) (lf 3288703013) (lf 1712209) (lf 3244301)) (node (lf 112711552835717) (lf 8855234388183685070992) (lf 14832853147) (lf 3178861)) (node (lf 10256777027746147745798) (lf 35738222026781) (lf 4353900032388126785574) (lf 125357211287616)) (node (lf 1351717) (lf 118211393167559) (lf 16040911023) (lf 1351717))) (node (node (lf 2617368583) (lf 15906218125) (lf 123709085573265) (lf 3211559)) (node (lf 7674638256168252850316) (lf 32988906012708) (lf 6510338135) (lf 83572547584016)) (node (lf 88520954929289) (lf 851282596235411612) (lf 7047274537) (lf 1835104)) (node (lf 125905424130181) (lf 468418346611163144) (lf 1007667) (lf 125905424130181))) (node (node (lf 40133852209159) (lf 16040452263) (lf 119861130453138) (lf 3277117)) (node (lf 15944596496403) (lf 104465954128038) (lf 6510329948) (lf 125354526933016)) (node (lf 1286173) (lf 4362584124) (lf 128108608430249) (lf 1286173)) (node (lf 11745419399) (lf 6241787981) (lf 16443547829) (lf 11745419399)))) (node (node (node (lf 1106053) (lf 8560118005452542083208) (lf 5436465167) (lf 141303352131776)) (node (lf 110512261111941) (lf 106114751783081) (lf 123709622509769) (lf 3244369)) (node (lf 702645114753925252) (lf 4228341811) (lf 9003074085041039229124) (lf 131952670539816)) (node (lf 106113677893785) (lf 125907840311429) (lf 131957301805228) (lf 106113677893785))) (node (node (lf 13221568645) (lf 3020201997) (lf 62128917192781) (lf 3326223)) (node (lf 113261375774854) (lf 1378133375302656018) (lf 6241869853) (lf 3309933)) (node (lf 118207768879239) (lf 35738221912093) (lf 131407143297191) (lf 117661166649416)) (node (lf 55528894308389) (lf 127007083520135) (lf 62129722499121) (lf 55528894308389))) (node (node (lf 4765048839) (lf 3288719375) (lf 132506252353741) (lf 3162411)) (node (lf 1543675923) (lf 103916265447589) (lf 123710025195735) (lf 105562780467216)) (node (lf 7969714099905612644488) (lf 1432179870104240174) (lf 7047258185) (lf 131956831289446)) (node (lf 125906229436549) (lf 8560262138234951729288) (lf 549504032302579762) (lf 125906229436549))) (node (node (lf 22541666230281) (lf 1450033) (lf 6174687300) (lf 3178821)) (node (lf 15944596496389) (lf 104465551376534) (lf 8302034753247350751392) (lf 92369446043676)) (node (lf 51129237020685) (lf 7121298999747529801888) (lf 132506789159081) (lf 51129237020685)) (node (lf 1384489) (lf 7315497029) (lf 8255135803) (lf 1384489)))) (node (node (node (lf 1089541) (lf 483373) (lf 7449862223) (lf 3227907)) (node (lf 7379454317793767399558) (lf 106114751766697) (lf 123159866572952) (lf 3195229)) (node (lf 1237015) (lf 4501284810151336230938) (lf 9003074083391570215076) (lf 123157382692916)) (node (lf 123708011454621) (lf 47834058006599) (lf 62129856897071) (lf 123708011454621))) (node (node (lf 13221666949) (lf 11879686309) (lf 62128917192721) (lf 3244315)) (node (lf 44533509398537) (lf 1532083) (lf 12839366271999406604316) (lf 3309935)) (node (lf 963853893275631750) (lf 106115557187765) (lf 1071984270166769830) (lf 131954818023496)) (node (lf 10773132750418941878276) (lf 1035941177416278150) (lf 508966138500743216) (lf 10773132750418941878276))) (node (node (lf 13355786375) (lf 7449468967) (lf 132506252353681) (lf 3309867)) (node (lf 12013707411) (lf 9002857885867424759956) (lf 15101321423) (lf 1179664)) (node (lf 7969822190145161560200) (lf 1581247) (lf 7584161833) (lf 7969822190145161560200)) (node (lf 56627600613383) (lf 745549) (lf 2007219) (lf 56627600613383))) (node (node (lf 79790579942186610048679940) (lf 35737416622097) (lf 1761367) (lf 3342661)) (node (lf 3556974613) (lf 12953526441) (lf 9445746396616225063072) (lf 117658213859356)) (node (lf 6936696433977169445004) (lf 9445602264933327044768) (lf 1080992019110232232) (lf 6936696433977169445004)) (node (lf 26940786647049) (lf 14027432133) (lf 16846119099) (lf 26940786647049)))) (node (node (node (lf 1409392645) (lf 1532077) (lf 14027448463) (lf 3350935)) (node (lf 95118293082253) (lf 132504104607917) (lf 6376087635) (lf 3318163)) (node (lf 5838675991) (lf 16845889723) (lf 56631493189671) (lf 1474612)) (node (lf 123708011454609) (lf 56630687948871) (lf 132507192058031) (lf 123708011454609))) (node (node (lf 1006706695) (lf 11611185293) (lf 101553901350691461298487312) (lf 3227941)) (node (lf 88520417992841) (lf 33538661834789) (lf 1826911) (lf 3219847)) (node (lf 13745371906056) (lf 106115557138589) (lf 57731273498697) (lf 1753174)) (node (lf 95119098552453) (lf 44535120453641) (lf 9445818464106941382832) (lf 95119098552453))) (node (node (lf 13356032135) (lf 12819243183) (lf 679955) (lf 3309875)) (node (lf 14161207443) (lf 12819308711) (lf 1843297) (lf 105563317338136)) (node (lf 6107389979) (lf 1581121) (lf 128108608659657) (lf 6107389979)) (node (lf 127005338443943) (lf 1794253) (lf 1859795) (lf 127005338443943))) (node (node (lf 92919001325703) (lf 62125695672361) (lf 531472590289027094) (lf 3162443)) (node (lf 83417800140907063963435012) (lf 106115288703129) (lf 1876069) (lf 1277980)) (node (lf 6375563287) (lf 6778593349) (lf 62129722662957) (lf 6375563287)) (node (lf 468400752277372936) (lf 15906480325) (lf 140754267521214) (lf 468400752277372936))))) (node (node (node (node (lf 155653) (lf 6789194545579406164104) (lf 5436465223) (lf 17248952513)) (node (lf 110510650499205) (lf 62125695639569) (lf 972895731106496662) (lf 3342667)) (node (lf 99516339658901) (lf 4094124083) (lf 486445941139456036) (lf 123156577386536)) (node (lf 51681207468046) (lf 125907840344261) (lf 132507057823917) (lf 51681207468046))) (node (node (lf 9463472261) (lf 4094042157) (lf 53331750412361) (lf 3326221)) (node (lf 918828892453732493) (lf 1466419) (lf 14698569883) (lf 3195245)) (node (lf 10268893331) (lf 33539064504349) (lf 4353927054535982366758) (lf 126456722931776)) (node (lf 29140078370853) (lf 127007486189767) (lf 131407143362735) (lf 29140078370853))) (node (node (lf 4764852231) (lf 8707709976289488437388) (lf 123709085556937) (lf 3227943)) (node (lf 7674638256168252850312) (lf 32988906012692) (lf 6510338127) (lf 85771570872336)) (node (lf 88520954912905) (lf 1564735) (lf 7584161893) (lf 126459138850916)) (node (lf 99517413499013) (lf 468418346611146760) (lf 811091) (lf 99517413499013))) (node (node (lf 40134925950983) (lf 16040583343) (lf 6241804357) (lf 3326269)) (node (lf 1677893651) (lf 104465954128022) (lf 6510329936) (lf 126454038577176)) (node (lf 33537051025429) (lf 4362584112) (lf 132506789388489) (lf 33537051025429)) (node (lf 15503581351) (lf 7315529805) (lf 974951) (lf 15503581351)))) (node (node (node (lf 1204357) (lf 8560118009301034123400) (lf 6375989319) (lf 3162371)) (node (lf 92919001391241) (lf 132503030849705) (lf 123709622509721) (lf 3293521)) (node (lf 810733705035423890) (lf 8254906427) (lf 9003074085041039229092) (lf 1376296)) (node (lf 123705863938201) (lf 112163609419908) (lf 130307430383788) (lf 123705863938201))) (node (node (lf 11074117765) (lf 7315234853) (lf 62128917192777) (lf 3178773)) (node (lf 9346855575561) (lf 1482931) (lf 6510321741) (lf 3342701)) (node (lf 14429659287) (lf 33538661785629) (lf 1071984270166999238) (lf 123158724870216)) (node (lf 55528088969221) (lf 127008023109831) (lf 508967238281003088) (lf 55528088969221))) (node (node (lf 9597689991) (lf 7449485359) (lf 123709085556881) (lf 3195179)) (node (lf 3422740499) (lf 103916265447573) (lf 15101321435) (lf 109960827043856)) (node (lf 7969822190145161576596) (lf 12953575611) (lf 7047258153) (lf 1884262)) (node (lf 1026915284316102788) (lf 8560262142083443769480) (lf 2056437) (lf 1026915284316102788))) (node (node (lf 40133852274697) (lf 35737416622121) (lf 6174687252) (lf 3227973)) (node (lf 29139004497941) (lf 12953526453) (lf 9445746397716005191840) (lf 98966515908636)) (node (lf 270231922305826828) (lf 9445602264933595545776) (lf 1080992019110461640) (lf 270231922305826828)) (node (lf 26940786663461) (lf 5167947789) (lf 207815952777274) (lf 26940786663461)))) (node (node (node (lf 1409359877) (lf 483375) (lf 6375989263) (lf 3252619)) (node (lf 7379454317793767399556) (lf 97318390276241) (lf 6376104027) (lf 3277149)) (node (lf 1677910035) (lf 12819341499) (lf 9003074085041038983332) (lf 125356405981236)) (node (lf 106113677861009) (lf 56630151028807) (lf 1648379043718479918) (lf 106113677861009))) (node (node (lf 13221798021) (lf 12685025453) (lf 101553901350691461298487368) (lf 3293467)) (node (lf 360297316978098184) (lf 1466515) (lf 123709890977949) (lf 3342703)) (node (lf 1253401) (lf 106115557187741) (lf 1071983720075411622) (lf 1638472)) (node (lf 10773348923201055662084) (lf 1646665) (lf 9445818464107210014928) (lf 10773348923201055662084))) (node (node (lf 11208351879) (lf 7449600047) (lf 1728595) (lf 3326251)) (node (lf 14161191059) (lf 9002839869819446395028) (lf 14967070935) (lf 85772107743256)) (node (lf 1946378259) (lf 12953575599) (lf 62129453998121) (lf 1946378259)) (node (lf 1324083581899038726) (lf 745551) (lf 2056419) (lf 1324083581899038726))) (node (node (lf 79791760533807327459983364) (lf 62126769446959) (lf 52232641372183) (lf 3211591)) (node (lf 1946329093) (lf 12953526425) (lf 6913040483) (lf 123155772080156)) (node (lf 8117288054694580748428) (lf 9445602263833815416992) (lf 1080992018976014504) (lf 8117288054694580748428)) (node (lf 216195324652584968) (lf 14832771277) (lf 16846282943) (lf 216195324652584968)))) (node (node (node (lf 4630618117) (lf 1532079) (lf 14966972615) (lf 3178761)) (node (lf 112710479126669) (lf 132504104607913) (lf 8255168603) (lf 3162467)) (node (lf 47830433718279) (lf 9224227824150620029082) (lf 61029808136231) (lf 109964048269376)) (node (lf 864779649611399312) (lf 56630687883271) (lf 16175194319) (lf 864779649611399312))) (node (node (lf 1543577607) (lf 15906218149) (lf 123709085573321) (lf 3309861)) (node (lf 97317584773257) (lf 33538661834773) (lf 53332690034775) (lf 3277179)) (node (lf 1677901832) (lf 106115557073053) (lf 7584161895) (lf 125359358771296)) (node (lf 125905692598437) (lf 57729259986953) (lf 9445818463007429755056) (lf 125905692598437))) (node (node (lf 1122313) (lf 16040468655) (lf 14698602707) (lf 3178813)) (node (lf 14161240211) (lf 12819308695) (lf 53332690051153) (lf 109961363914776)) (node (lf 10404369013426366930962) (lf 35738356260913) (lf 128108608659625) (lf 10404369013426366930962)) (node (lf 11342766215) (lf 1794255) (lf 1859763) (lf 11342766215))) (node (node (lf 110511187370119) (lf 35737416605713) (lf 118211661586583) (lf 3195211)) (node (lf 86321931657363) (lf 101716973658265) (lf 59930162520101) (lf 98967321215016)) (node (lf 4228046863) (lf 4899512325) (lf 1639371844329701452) (lf 4228046863)) (node (lf 468400752277356552) (lf 13758931085) (lf 140754267390142) (lf 468400752277356552))))) (node (node (node (node (lf 155655) (lf 8560118009301034123428) (lf 6376005711) (lf 17248821441)) (node (lf 92919001325701) (lf 62126769446929) (lf 999917878962077846) (lf 3178833)) (node (lf 99516071190661) (lf 4094124059) (lf 468429893160960036) (lf 125355600674856)) (node (lf 51681207435278) (lf 112713432342661) (lf 132507057627309) (lf 51681207435278))) (node (node (lf 10000343173) (lf 7315267629) (lf 62128917192783) (lf 3244303)) (node (lf 3154255887) (lf 3959857203) (lf 1810525) (lf 3244397)) (node (lf 118207768879251) (lf 35738221977645) (lf 131407277777095) (lf 131954281152576)) (node (lf 55528357437477) (lf 127008023060679) (lf 1080995317645164718) (lf 55528357437477))) (node (node (lf 2617434119) (lf 3288719399) (lf 132505178579145) (lf 3309863)) (node (lf 7674638256168252833928) (lf 29140413874196) (lf 6376087639) (lf 92368640737296)) (node (lf 101715631349909) (lf 4362592315) (lf 62129454227529) (lf 131956697071716)) (node (lf 125906229502117) (lf 8560262142083443769540) (lf 811059) (lf 125906229502117))) (node (node (lf 22541666164741) (lf 16040452239) (lf 5570600981) (lf 3244351)) (node (lf 1946329107) (lf 101167016493206) (lf 6510313552) (lf 131951596797976)) (node (lf 51129237069845) (lf 4362567728) (lf 132506789388457) (lf 51129237069845)) (node (lf 15503515783) (lf 5436448781) (lf 974935) (lf 15503515783)))) (node (node (node (lf 1204359) (lf 8560118009301034107016) (lf 7449731143) (lf 3187075)) (node (lf 110511187435657) (lf 106114751783057) (lf 119311441666201) (lf 3342673)) (node (lf 810733704834072708) (lf 3959840795) (lf 8707908163813707907236) (lf 105565196386356)) (node (lf 106113677893777) (lf 125358017388676) (lf 1957999) (lf 106113677893777))) (node (node (lf 13221601413) (lf 7315365933) (lf 53331750363153) (lf 3227925)) (node (lf 26939175854089) (lf 12550840499) (lf 6510321693) (lf 3244399)) (node (lf 14429642899) (lf 11658630518499585654812) (lf 1071984270166999206) (lf 125357748158536)) (node (lf 55528894341157) (lf 127008023044231) (lf 508967238281003056) (lf 55528894341157))) (node (node (lf 10134560903) (lf 4228243495) (lf 132506252353737) (lf 3244331)) (node (lf 3025491222364862709779) (lf 6936804533563976614036) (lf 123710025162959) (lf 123154966773776)) (node (lf 7969822186296669536392) (lf 12953575611) (lf 57731139051561) (lf 1966192)) (node (lf 1368103) (lf 8560262142083443753096) (lf 2007267) (lf 1368103))) (node (node (lf 40134926016521) (lf 26941189333009) (lf 5503483924) (lf 3260741)) (node (lf 1946361877) (lf 12416622761) (lf 9445746397716005126304) (lf 105563585773596)) (node (lf 414347110381682700) (lf 9445602264933595545760) (lf 1080992019110461608) (lf 414347110381682700)) (node (lf 22542605918217) (lf 7315628109) (lf 2056411) (lf 22542605918217)))) (node (node (node (lf 2483101701) (lf 163831125229612) (lf 14027448519) (lf 3293443)) (node (lf 9887797121271134789636) (lf 132503030833321) (lf 8255152219) (lf 3293533)) (node (lf 47830433718291) (lf 12685107355) (lf 1892455) (lf 126455917625396)) (node (lf 123705863905425) (lf 56630687899719) (lf 16175194343) (lf 123705863905425))) (node (node (lf 7231862348606289805445) (lf 15906250925) (lf 101553310987325458780586000) (lf 3178789)) (node (lf 360314359609671692) (lf 12550824083) (lf 123709890863261) (lf 3252619)) (node (lf 13745439023113) (lf 103916399665309) (lf 1908841) (lf 123159664394326)) (node (lf 10773348927599370608644) (lf 44535120453701) (lf 9445818464107210014896) (lf 10773348927599370608644))) (node (node (lf 11208417415) (lf 7449468943) (lf 712787) (lf 3211569)) (node (lf 10403111059) (lf 9002857884217955877012) (lf 14967038159) (lf 92369177608216)) (node (lf 3959660571) (lf 1564859) (lf 7047028777) (lf 3959660571)) (node (lf 1324114368627269638) (lf 181425459019852) (lf 2056403) (lf 1324114368627269638))) (node (node (lf 79791760605864921497911300) (lf 35737416605737) (lf 531476438915366982) (lf 3227975)) (node (lf 3557007381) (lf 12416524441) (lf 194620404039779) (lf 126454307012636)) (node (lf 8117414157133615890572) (lf 1613893) (lf 1941613) (lf 8117414157133615890572)) (node (lf 468400752277372964) (lf 15906513101) (lf 16040845503) (lf 468400752277372964)))) (node (node (node (lf 2483200005) (lf 12483674284) (lf 16040714439) (lf 3211529)) (node (lf 95118293049477) (lf 132503030800529) (lf 8255135771) (lf 3309923)) (node (lf 5838659603) (lf 1548349) (lf 4353927054535982596166) (lf 117660629778496)) (node (lf 1008894837687255184) (lf 12027664488512367419398) (lf 16175194287) (lf 1008894837687255184))) (node (node (lf 2617319431) (lf 12684992653) (lf 132505178595529) (lf 3326245)) (node (lf 6493974569610265067656) (lf 29140480991253) (lf 6510338139) (lf 3309947)) (node (lf 1677885448) (lf 103915996946589) (lf 62129454243913) (lf 126458870415456)) (node (lf 99517145063557) (lf 468418346611163204) (lf 974931) (lf 99517145063557))) (node (node (lf 13745036271623) (lf 12819226791) (lf 14430134419) (lf 3195197)) (node (lf 7748434236364146507923) (lf 12416508055) (lf 53332622934096) (lf 117657945423896)) (node (lf 119859250954395) (lf 35738289143856) (lf 132506789404873) (lf 119859250954395)) (node (lf 15503532199) (lf 14631420108) (lf 1728691) (lf 15503532199))) (node (node (lf 110512261111943) (lf 62126769446957) (lf 122609976533143) (lf 3244363)) (node (lf 99516071190675) (lf 106115288604825) (lf 55531981545509) (lf 105564391079976)) (node (lf 6375858199) (lf 6778626117) (lf 1639371844329504812) (lf 6375858199)) (node (lf 97318121824421) (lf 15906611405) (lf 140753462083774) (lf 97318121824421))))) (node (node (node (node (lf 141838207991812) (lf 8560081976655523119240) (lf 7449747535) (lf 141303419248833)) (node (lf 110511187370117) (lf 91882494649641645491191824) (lf 999917328870719638) (lf 3211601)) (node (lf 99516339626117) (lf 8254890043) (lf 486445941139210276) (lf 126455112319016)) (node (lf 88521223381137) (lf 125907571875973) (lf 130307497500845) (lf 88521223381137))) (node (node (lf 11074084997) (lf 4094009381) (lf 53331750395977) (lf 3293455)) (node (lf 9961593105863934074886) (lf 3557187603) (lf 6510321755) (lf 3260781)) (node (lf 10268893319) (lf 35738221977629) (lf 128108608413863) (lf 1572928)) (node (lf 29139809902597) (lf 118210990497927) (lf 1974385) (lf 29139809902597))) (node (node (lf 4764917767) (lf 4228259887) (lf 114912724066449) (lf 3326247)) (node (lf 1204243) (lf 32988905898004) (lf 6376054863) (lf 98965710602256)) (node (lf 6789122479188201341064) (lf 4362592303) (lf 62129454227497) (lf 1867876)) (node (lf 125905692565637) (lf 7969930299079227113608) (lf 679987) (lf 125905692565637))) (node (node (lf 40133852209157) (lf 8781505959783715618958) (lf 6241689621) (lf 3350935)) (node (lf 3556941843) (lf 104465954029718) (lf 9445746397716005191888) (lf 1245208)) (node (lf 51131384569883) (lf 106115691421873) (lf 128108474212521) (lf 51131384569883)) (node (lf 1035923583082487942) (lf 6241755205) (lf 7986798679) (lf 1035923583082487942)))) (node (node (node (lf 9798992004) (lf 385069) (lf 5302181903) (lf 3195139)) (node (lf 110512261243017) (lf 132504104607919) (lf 123709622395033) (lf 3178845)) (node (lf 810733705035423876) (lf 8254873627) (lf 9003056068993060733092) (lf 109963242962996)) (node (lf 123705863938193) (lf 1630279) (lf 62129856897103) (lf 123705863938193))) (node (node (lf 11074183301) (lf 3984766962290204639244) (lf 62127843385361) (lf 3227927)) (node (lf 44531361898505) (lf 12148170899) (lf 6241755165) (lf 3285391)) (node (lf 14429642887) (lf 11658617006051033448476) (lf 1044962122311188646) (lf 126457259802696)) (node (lf 55528894275589) (lf 963883583378350214) (lf 508967238012370992) (lf 55528894275589))) (node (node (lf 11208302727) (lf 3154436111) (lf 132505178546321) (lf 3260715)) (node (lf 10134659219) (lf 9002857885867424759972) (lf 15101321431) (lf 131951059927056)) (node (lf 7969822190145161576584) (lf 12953575599) (lf 7584161865) (lf 7969822190145161576584)) (node (lf 56628003282983) (lf 647245) (lf 2007251) (lf 56628003282983))) (node (node (lf 40134926082057) (lf 62125695688745) (lf 6174572564) (lf 3293509)) (node (lf 1677893637) (lf 12416622745) (lf 9445746397715736690848) (lf 109961632350236)) (node (lf 414364153013288972) (lf 9445602264933595480224) (lf 1049465172316979368) (lf 414364153013288972)) (node (lf 26940786663433) (lf 6241755149) (lf 2056379) (lf 26940786663433)))) (node (node (node (lf 4630585349) (lf 1433773) (lf 16040730831) (lf 3326211)) (node (lf 95117487743109) (lf 106114751766673) (lf 6241869851) (lf 3342685)) (node (lf 1677910023) (lf 16845873339) (lf 61029808365639) (lf 131953475846196)) (node (lf 123708011454617) (lf 47833655336967) (lf 132507192058063) (lf 123708011454617))) (node (node (lf 1105927) (lf 12684992677) (lf 101553901283135817486237712) (lf 3195173)) (node (lf 360314359609655304) (lf 1482805) (lf 121510666272924) (lf 3187075)) (node (lf 1677901844) (lf 106115557138605) (lf 7047274597) (lf 131955757547606)) (node (lf 99517413531813) (lf 40136939708425) (lf 9445818464107209818288) (lf 99517413531813))) (node (node (lf 13355901063) (lf 11879702695) (lf 745555) (lf 3244337)) (node (lf 12013723795) (lf 9002857885867424645268) (lf 1008928926708973774) (lf 98966247473176)) (node (lf 6107144219) (lf 1564847) (lf 132506789404901) (lf 6107144219)) (node (lf 11745435815) (lf 1695949) (lf 2056371) (lf 11745435815))) (node (node (lf 84122371432583) (lf 26941055115281) (lf 531476438915366934) (lf 3342663)) (node (lf 3556941829) (lf 106115288703145) (lf 15504023779) (lf 131951865233436)) (node (lf 1812127759) (lf 5167980613) (lf 62129722662989) (lf 1812127759)) (node (lf 468396903785332744) (lf 14832738501) (lf 140754267521246) (lf 468396903785332744)))) (node (node (node (lf 4630683653) (lf 1417261) (lf 16040714383) (lf 3326217)) (node (lf 112710479093893) (lf 132504104607889) (lf 4501428942933745877018) (lf 3342691)) (node (lf 5838659591) (lf 35738222026805) (lf 4353927054535982596134) (lf 123158187999296)) (node (lf 1008911880453062800) (lf 12027736546106405347334) (lf 16040911055) (lf 1008911880453062800))) (node (node (lf 4764803079) (lf 15906349229) (lf 132506252353743) (lf 3162407)) (node (lf 7674638247921714299016) (lf 33538661720085) (lf 53332690001999) (lf 3342715)) (node (lf 88520954929301) (lf 864795044787617948) (lf 7047274569) (lf 131956428636256)) (node (lf 125906229469349) (lf 468414498119122952) (lf 1007715) (lf 125906229469349))) (node (node (lf 22541666164743) (lf 11745419407) (lf 14698569875) (lf 3244349)) (node (lf 1220629) (lf 12819161239) (lf 53332622934096) (lf 123155503644696)) (node (lf 119859250946194) (lf 35738289143856) (lf 132506789404841) (lf 119859250946194)) (node (lf 127004935774343) (lf 5436448837) (lf 1126034062429536434) (lf 127004935774343))) (node (node (lf 84122371432581) (lf 35737416572945) (lf 999917878962176198) (lf 3260747)) (node (lf 99516339626131) (lf 864792845361676440) (lf 59930162274341) (lf 109962437656616)) (node (lf 34086605471758) (lf 6778560517) (lf 1639370194458083372) (lf 34086605471758)) (node (lf 101716705222823) (lf 15906480269) (lf 137454927200446) (lf 101716705222823))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11d23a7c39508e9 0xb5a3a8c399097e 0xcf4166c2cd0ba2 0xb8a0e1c1070386) (w 0x115423b42d78556 0xd341a9821c8ea7 0x1d5607882c2869b 0x1d5e19c82f905a1)) (q (w 0x4da3acc4d508fd 0x1734289475b81e2 0x176c296450d8a1a 0x1d762ea85f68a27) (w 0x5cc0ba831502bd 0xc5622a846a82e7 0x1d7e26683a10909 0x1d8617d82f90df9))) (q (q (w 0x1a9a3b1c4f30a39 0x181427546a78d5e 0x1d9629d85ae89d7 0x1bf23b3c5c30a09) (w 0x1b623b4c2f305ea 0x1dae3b486d505e2 0x120a3b6c1dd0a5d 0xbdc36c476f874a)) (q (w 0x1c7a3b8c7610daa 0x12123b9c71b091e 0x1dde2678775874e 0x13c23bcc2910439) (w 0x1a6434044f1889a 0x1dee10a83d50ca2 0xb323bec3a7001d 0x1864329477f836e)))) (q (q (q (w 0x17142824653842a 0x1e0e1a183628f03 0x1bea317c6b50c5d 0x1ba23c2c2ef05ea) (w 0xfc41e5478785ea 0x8c410e47898792 0x1e3622a846c8f17 0xb9a3c7c2b3001d)) (q (w 0xd5410e479183ae 0x1c440cb870c8f27 0x62c0c4871e8f2b 0x1dd626487748f2f) (w 0x11b23ccc5dd05c9 0x194410a479b8b8e 0x15840ef820a8ca3 0xea43c782e48f3b))) (q (q (w 0xa54106478f83ba 0x1e8604681488f3f 0xd923d1c08d029d 0x4040a847a5850a) (w 0x17c62f885de8f4f 0x1b023d4c5c70585 0x1ad430847ab80da 0x1ebe003864d0f5b)) (q (w 0x1424287823b0b11 0x8d411d820c8f63 0x1eb433e47b38b12 0x19f23d6c3d5000e) (w 0x186430b47b58d6a 0x18662f685de8c2f 0x1ede23485c30a01 0x7d23dcc2b10bbd))))) (q (q (q (q (w 0x151e2a387bb8352 0x11aa3dec2b10439 0xb123dfc4ad01ea 0x153428247c18342) (w 0xd2c1b647c38352 0x1f1e21584e48f8b 0x16d420a858507b9 0x8d42d947c98b72)) (q (w 0x16cc2c587cb8b72 0x1f3e2f7821c8f9b 0x138a3e8c1110275 0xde423447d38862) (w 0x1f5e07686ea8fab 0x18463098611000d 0x184e12e825706d5 0x1f6616285c708d5))) (q (q (w 0x4ea3edc54d077d 0x116c2f847dd80d2 0x1f6e03787da8fbf 0x1c4e38783790e25) (w 0x11ba3f0c111026d 0xaac16747e381be 0x1f9e0ec821c8fcb 0x1f923d7c7af0429)) (q (w 0x193410a47e9838a 0x19f633e83d48c9b 0x8723f5c3310439 0xef219ac33d066a) (w 0x151a2a2c3790a8a 0x1e6c16245478502 0x8de11b82d08fdb 0x1f5a3f7c0f10589)))) (q (q (q (w 0x1ac36247d781e2 0x182c00347f180de 0x12b4270460b8c1a 0x1fce033813c8c1b) (w 0x1fd611f8317067d 0x1fde04c82930189 0x5423fcc0df08d5 0xcdc3f547fb811e)) (q (w 0xb142e285028fd7 0x16e41fa85b48ffb 0x16d612f80a887eb 0x154e037855303f1) (w 0xd323ffc06f03f1 0x20061b68373052e 0x200e0aa81570ef5 0x14ba2b6c44d0ad9))) (q (q (w 0x8cc150480589ee 0x201e1b8836d04b6 0xdb411983330439 0x132423f480986e2) (w 0x117424144c988b6 0x8c4166480b825a 0x133c2fd480d86e6 0x1a4365480f86a2)) (q (w 0xcec10e481180de 0x16417243338666 0x13dc296481380ae 0x205e12e81e6902b) (w 0x20662ee879905c6 0xb941718813102d 0xcca40bc12b0906 0x206e1b88373069e)))))) (q (q (q (q (q (w 0xa3c10e83330f89 0x1e9a3e2c81b0532 0x44417247a7810e 0x940a5481d839a) (w 0x10bc1e1481f829e 0x208e12b83709043 0x872412c11105c5 0xdcc1a5834f0532)) (q (w 0xd44170482786da 0x20ae29485fe9053 0x1cba407c605101d 0x11e2416c5550a82) (w 0x9643c5482f872a 0x1e2e028852e84b3 0x15c2418c5e50ea5 0x96c2fc48338a66))) (q (q (w 0x1a41ac34d06e2 0x133c24246178c2e 0x20e603683c2906f 0x16c241dc28f0fd5) (w 0x208c170483d885e 0x152c3a24823869e 0x794172483f8aa2 0xdc41a787ea9083)) (q (w 0xd5c3c9484386e6 0x17840e482d28f27 0x211e13082e0908b 0xaac16b825d05c9) (w 0x2126279851e84bb 0x120211bc23705a5 0x9fc367484b899e 0xc5c2ef46cf8502)))) (q (q (q (w 0x213612b82e6862f 0x1482427c79305ad 0x179c1ca885189e6 0x21561a882d690a7) (w 0x1d3242bc7cf0bf1 0xd0242cc6d10506 0x17e21a0c2170436 0x13dc295485b8bae)) (q (w 0xd3c426837090bb 0x1b241418724909b 0x17ec2ce87ce90bf 0x1ed433548618bfa) (w 0x209a3dac38107aa 0x1442413c8431076 0xde43a3483b8ba6 0x8e40e548638e66))) (q (q (w 0x14c2da402b8056 0x72e244875e80a7 0x1d5a2dac2eb10a9 0x12243bb47578206) (w 0x1dde03e879c8ebf 0x1d3a3cec53910a5 0x179c3a8474f8bce 0x20be2f3882e8ea3)) (q (w 0x1a30ac615000d 0x192410a40078c1e 0x192632582148c1f 0xaa210ac64f0429) (w 0x19e41ea42a98cb2 0x193e33d83d48c97 0xf5232cc67f07a9 0x1a0c1ea46798d02))))) (q (q (q (q (w 0x19ee34f84f487ab 0x13d233fc69d09e9 0x1aec2f544f58d36 0x1a0e35f85ea8d03) (w 0x18fa2f5c6bd0bd5 0x1adc307463f8d6e 0x192e35b864a8c1f 0x18da27ac6b709e9)) (q (w 0x1ae432e46378d72 0x1a4635c86908cbb 0x1a34dc6b90d45 0x1ae432440078d72) (w 0x193e35c864e8c93 0x18e2316c6b50c59 0x1ad432146398d6a 0x19ae35a866a8c87))) (q (q (w 0x19b233ac6b50ce9 0x1abc10a466d8d5e 0x19663578658842b 0x18ca313c6990c4d) (w 0x1a6433746338d32 0x1a2e34c868a8cdf 0x185234ac6990d29 0x1a6433c46158d32)) (q (w 0x18a633386288cf3 0x191a31ec6670c79 0x199c30f46478cce 0x198e33386628c3f) (w 0x1ff2311c6670c45 0x48c00746678352 0x141a34ec1270d33 0x1e04160469f8352)))) (q (q (q (w 0xc9c37c46a38352 0x15542a5872c8d5f 0xa9c15287ae8d6b 0x11341c383cc8d6f) (w 0x13441ee46b98ac6 0xcfc16846bb8996 0xcfe2eb85ef046e 0x1af60df82af05a5)) (q (w 0xd9235fc79305c5 0x15a41e54781864e 0xfa43bd47fd889a 0x214e2818505044a) (w 0x215626384c50cf1 0x1cb2432c28506c5 0x1d32433c5430a9e 0xcfa434c7470a86))) (q (q (w 0x150c3a4433f8b96 0x76c007486b8a6e 0x134421f84e690db 0x1d1c2a4873290df) (w 0xb841aa825890e3 0x157c289820b0412 0x20f21aac1dd0b2a 0x1a40fd483d8a9e)) (q (w 0x6a416048738506 0x21de01782ce90eb 0xae166802b02e9 0x21e622c84570f59) (w 0x139243dc0ed0279 0x684282487d8852 0x11a406f85c3059a 0x17c43c487f88de))))))) (q (q (q (q (q (q (w 0x220e3cd82c29103 0x1ebe0e781d10f5d 0x221614b828d0439 0x10a6212842907a9) (w 0xd92443c4bd09c1 0x19444048898502 0x12b4076813d08d6 0x19e4354857e9103)) (q (w 0x223608b86169117 0x4f409d80ef01c6 0x22462538468911f 0x20760fa881d026d) (w 0x38c449c113026d 0x19402f8617112b 0x129c4434897911e 0x221c44b8428910f))) (q (q (w 0x226617587e4912f 0x85619782150cc1 0x207243ec4ab10f9 0x1f9416881a101be) (w 0xd9240ec2ab05d6 0x38430a43298652 0x220421284e481c3 0xf0a44dc87d095a)) (q (w 0xb8a44ec06f06f2 0x45c09d489f85d6 0x4442da48a180be 0x2296037813a9147) (w 0x1be2453c35106d1 0x4dc0768859031a 0xbac45388a30b4e 0x1f8412e485984d2)))) (q (q (q (w 0xce437c87eb01da 0x138a42cc85905d6 0x22a621488a78986 0x216614088590e4d) (w 0x163425c83510bfd 0x172c44b85af09c6 0x1044271481d903a 0x22ae21483d50b5e)) (q (w 0x226c37c83391039 0x225e44b84e4903b 0x20762a888591039 0x22b628184f303a9) (w 0x83c2bc81a503ea 0x198c447832f00be 0x225c25388ab0c8e 0xc0444d887d056e))) (q (q (w 0x1d1c393836506c6 0x15e62a88859103a 0x4ec0fb80450c15 0x1a407780e309fe) (w 0x115c21b846b08d2 0x1a84354864b0d16 0x13841f184050afa 0xecc112881d89ca)) (q (w 0x225e08b87ac90b3 0x17c09d804503ed 0x1a1c443864e9137 0x228e451813a9157) (w 0x1014455843700d2 0x9fc4558436915f 0x138420288af0e4e 0x21643db837d09ca))))) (q (q (q (q (w 0x195242cc5790766 0x1956143857d0d36 0x1a6e32586a10af9 0x1f52455c22507c6) (w 0x894455881d08ae 0x207627284e1080a 0x216440e88630f6d 0x1940fb481d8af2)) (q (w 0x22ae112869a90b3 0x1a12457c01f0a0d 0x15f2458c4370c96 0xbac16848b3844a) (w 0x7c09e48b58556 0xdac19b8860916f 0x22e630182eb06a2 0x4bc45dc12d001d))) (q (q (w 0x22fe27985c8917b 0x2122460c0470a41 0x4f2461c24b048a 0x140a462c06501de) (w 0xdf443c48c789e6 0xb32464c46b08de 0x104428e48cb8fd6 0x22da467c40b119b)) (q (w 0x32430b48b780ca 0x7c40d5813d0276 0x234e19c86f891a3 0x22ca460c0451181) (w 0x16542dc48d587c6 0x2366279850091af 0x2162457c1ab115d 0x1a84355860b11a2)))) (q (q (q (w 0x234645088d090b3 0x141a46dc5b50e4d 0x184246ec3e707da 0x87246fc67d01c6) (w 0x89432a48e18132 0x238e0b480948cab 0x1aaa472c3ed1155 0x2ca473c8b30ca6)) (q (w 0x1aac209862311c6 0xfb445988ab0caa 0x130c44b46238926 0x4ec09e80c90956) (w 0x238e24981f10356 0x124c47288af112d 0x6405948978192 0x141c11286230caa))) (q (q (w 0x4f444b841308ce 0x185a00cc8dd0276 0x124c1ea88df1126 0x188e03284c30827) (w 0x237444d84db0032 0x188c0fb401991c6 0x226c46e8019048a 0x180c393401991c6)) (q (w 0x234c16646238e9a 0x9240c2489385d6 0xfb42804185848e 0x7c43e888da91c7) (w 0x129c25588de91d3 0x4ec09b806500be 0x61432a850691d7 0x23ac03483cf08ce)))))) (q (q (q (q (q (w 0x236a0c2c13b026e 0x6447481850222 0x4f200cc579103a 0x14aa0c2c13b112e) (w 0x19562ca855d074a 0x225e2f184f31181 0x20742bc84c30309 0x129c327418583e2)) (q (w 0xf52343c4370d0e 0x60a468c8d1094e 0x19341a28361060a 0x102446dc8a10c22) (w 0x20740c284e311a2 0x3240d5827504d6 0x640f8813b027a 0x104a0c2c81d0956))) (q (q (w 0x38c42c441391ba 0x7bc23385071166 0x237444d813b026e 0x1a1e46e868683df) (w 0x1aac32088b31159 0x4f40648617000e 0x1a1c271485983ee 0xc840b544138826)) (q (w 0x21462f188508d0f 0x138c204811311b5 0x216403784130986 0x7bc46e889b04ea) (w 0x7520f7c27f04d6 0x13cc209c6a10c7e 0x7dc28385051166 0x23740f78065116e)))) (q (q (q (w 0x20742bc81851136 0x227a00cc01904d6 0x102427141858556 0xce019800e83df) (w 0xb5231fc06f0279 0x643a346a181be 0x6ac03281fa8033 0x20762f1884880cb)) (q (w 0x1a42cc34706c5 0x226c0ea86410226 0x141c4638467026e 0x8540d2822d03ea) (w 0xadc25680650602 0x641b28363068e 0x226e2ca853080cb 0x3141a7834b11c1))) (q (q (w 0x634227829f06d2 0x1d3437c87330da2 0x16c037806905d6 0x6840fd436991a6) (w 0xda409e80df1126 0x19400c85790e4e 0x18443444065895a 0x1a4464843701c6)) (q (w 0xf8c3db436980be 0xd94393489f87be 0x18443448436915b 0x69410a468980d2) (w 0x7ec0fc8301049a 0xda4440836506c6 0x138444f84050e4e 0x21e21b4c8c509ca))))) (q (q (q (q (w 0x4ec0fc8469008a 0x3bc1e1889f0846 0x22060378379027a 0x642bc82b706d2) (w 0x2254344436980ca 0x101446288a31142 0x220427284e1113e 0xda403280190af2)) (q (w 0x1960e682e88033 0x121a00cc0190e8d 0x16ea1b4c5ff05be 0x152c3a345798aea) (w 0x194200cc0190d13 0x14b2440c26b04ea 0x2182451c59903c6 0x180c1a888b90532))) (q (q (w 0x22e62e985fe916f 0x5b2468c45708d1 0xd34430416d87ca 0xd3442b43e58c06) (w 0x215e3018299051e 0x236e2ae83a50795 0x1842470c40509c1 0x22864508895118a)) (q (w 0x872448c4571121 0xb4a474c299051e 0x176429748eb8bae 0xe841ee48ed890e) (w 0x23c61c283cc91df 0x23ce3c4838d0791 0x23d61e580290789 0xb4247bc38d0789)))) (q (q (q (w 0x98c2d2487790ee 0x23ee2c6884891f3 0x23f61d3812f0909 0x1f3247fc45d001d) (w 0x16742fc49018b36 0x1bc607686f08b3b 0x1a82138c27110b1 0x230c1b146a1863a)) (q (w 0x7431c81b090b3 0x233e46784e28c73 0x1472470c8e109c9 0x233c203c4070806) (w 0x30c01180c0919f 0x30e0eb82e08047 0x6c2481c4d308fd 0x3bc23749058456))) (q (q (w 0x10741d8490786fe 0x11f41d749098a4a 0x118223ec0570836 0x10b4271490b81b2) (w 0x21c0828150885b 0xd3419b880c921b 0x12e423a480d8c0a 0xd444268808921f)) (q (w 0x165442b48098c0a 0x215e1bc83be909b 0x16ea3c5c04f0f15 0x13c0a649118b02) (w 0x4ac240491385ca 0x1c142a18708922b 0x245e21584e28a87 0x246609587990905)))))))) (q (q (q (q (q (q (q (w 0xcee19d88350665 0x20d61558237109d 0x246e2c783930a39 0x247637f853f0e0d) (w 0x247e30586690701 0xb8a490c0df0629 0x714285492386a2 0x40400749258b06)) (q (w 0x1304271492781f6 0x40403f81469253 0x211e13188469257 0x20a2496c5e70ea5) (w 0x216e0f185a110b6 0x11aa497c05503cd 0x8ac34d493181e2 0x17ec42387ce9267))) (q (q (w 0x208249ac7930bfa 0xd2c12c493780d6 0x24ee12b81e69273 0x16ea49cc9390fc9) (w 0xcf43f4493d889a 0x24fe08388448fd3 0x12244a0c44d09dd 0x124c24c846a9287)) (q (w 0x251607681368933 0x251e226848909cd 0x14aa4a4c45109d9 0x252e2cf83a38746) (w 0x5ca4a6c5950bed 0x13442fe409f813e 0xc9c161494f8b36 0x178435e495181ea)))) (q (q (q (w 0x254e2aa83be8d7b 0xb324aac08f0299 0x23da4abc1bf05ee 0x9fc1b148f791ea) (w 0x256e0c884ec92b3 0x257623f80570901 0x17ea4afc0550905 0x251247cc5f711f2)) (q (w 0x110c27449618222 0x110c1c183c692c7 0x259e034813c92cb 0x3f4157845d01b9) (w 0x1dd41ee4969824a 0x133c27341cb8396 0x1ae604386b88eeb 0x4a41d389650395))) (q (q (w 0x37c0a441cb80f6 0x25ae120858892cb 0x14c24b6c4f70a1d 0x8fc2c4496f874a) (w 0x257622d895c92e3 0x1dba4b9c2810b5d 0x10f42dc497588ba 0x15be0f4856e887b)) (q (w 0x8224bbc59b0b71 0x134c240497983be 0x11341e6497b88b6 0x25fe260847492fb) (w 0x53a4c0c1dd0411 0x49c489498380f6 0x261615f83649227 0xb924c3c35105cd))))) (q (q (q (q (w 0x1174425498983ba 0x13c02889189317 0xaac2f082d2809f 0x263613f835c80a3) (w 0x17840df80fd05a5 0x2646047814e931f 0xc2c1af4993891e 0x265e32181d4932b)) (q (w 0x19124ccc31d06c9 0xb42345c4390d16 0x6fc028499b85da 0xfe41c6499d85da) (w 0x24021c6c3c511ea 0x240630083d7087e 0x121424083ad11fd 0x6fc15682ce91ff))) (q (q (w 0x1de61448778933f 0xf524d0c45508f1 0x74a4d1c3ed0926 0x147628e852104a2) (w 0x246a4d2c4f70ed9 0x3dc30b453d8a7a 0x153c3a4491b81ce 0x1adc16149a78a7e)) (q (w 0x240e22d89028d6f 0x11da4d4c105046d 0x26ae22a85e50232 0x26b6095848b0909) (w 0x71c1c485870a21 0x172c2f687cf07ba 0x26962ad89a4935f 0x26c6132841f0b49)))) (q (q (q (w 0xcec4d9c5d71045 0xd44302836d0666 0x100c1cf433b85e6 0x26de1198202936b) (w 0x4c24dcc4cf1359 0xb8418d81db01aa 0x17fc25c84769377 0x78c40a49bd8bca)) (q (w 0x26fe27b8654902b 0x53a4e0c7cf0bbd 0x6dc102404f809e 0x271612d85129387) (w 0x267a4e3c3f90715 0x267e17b85e10662 0x2726296841d075d 0x272e0938079028d))) (q (q (w 0x83221ec59b0879 0xac417049cd8372 0x13c24e8c1dd139f 0x123c3fd44f1891e) (w 0x4ac179814a8ff7 0x25d6092897493a7 0x25aa3b7c48d0edd 0x16a446a496b87fe)) (q (w 0x235624689748b53 0x2142437c60110dd 0x14dc40e48518a6e 0x225e29b8896903b) (w 0x1ae23f4c5e10fd1 0xbec4c746b9891e 0x263e17a89ca92eb 0x72a463c537118d)))))) (q (q (q (q (q (w 0x153444e41cb891a 0x209e3018826913b 0xcea4d7c5d3135d 0x17944d0433b8312) (w 0x20260c888089343 0x24604880090125 0x24e085800b021d 0x227a085c2af12e9)) (q (w 0xd5c42d410f87c2 0xf2401888f290b7 0x15042a58742913f 0x129c25583d492eb) (w 0x13cc0d485049397 0x38607480e093ab 0x1b6a074c82d1239 0xb123d5c8110f56))) (q (q (w 0x18044a44811835e 0x11b448d89ca905b 0x11aa4a4c7d5123b 0x171416249d78b86) (w 0x5640bd831093b3 0x76c10441598bd2 0xe643d649db80f2 0x27764968475022a)) (q (w 0x3e24efc45b090d 0x6d2315c60b0c56 0x152439849e18442 0x121a433c8670e8a) (w 0x12d427649e3899e 0x9442d749e58892 0x77441449e7848a 0xaac4cd49e985e2)))) (q (q (q (w 0x15402c84849337 0x13261d284c893d7 0x27b608c84c508ed 0x1d524f7c677073d) (w 0x11041ee4755854a 0x46409d44418896 0x138c1f084e093e3 0x1e40ed820a93e7)) (q (w 0x27de17a86e693eb 0x15f24fcc0a70305 0x13cc4ea850307d2 0x182c30d49fb8352) (w 0x74a03ac0750c37 0x17224fec64d0c86 0x6341b749ff8d02 0x11740968480831b))) (q (q (w 0x12060d482c486df 0x2806120823f02e9 0xb8a501c2ef04b9 0x28162ee812b05e6) (w 0x1fc44280970179 0x243617c890c940f 0xe541cb891b0cf5 0x282e08c81369413)) (q (w 0x1f92506c1170c21 0x3243154a0f85da 0x12fc25d867c8c57 0x1afc0eb87bc9423) (w 0xbbc4224a1385ce 0x1e4c2ff4a15820a 0x28661bb87ac942f 0xe7a50dc5570a59))))) (q (q (q (q (w 0xb9250ec67d0cea 0x33c0a84a1f8256 0x3c409c4a21829e 0xb8449782e29447) (w 0x27be30b89ee925f 0x53a512c101028d 0x18042d94a278256 0x28ae07d800e9453)) (q (w 0x28b60c389270291 0x1512517c7830bf1 0x47430b4545871e 0xaac1704a3187aa) (w 0x89c11685029467 0xc7c1928652946b 0x123404683ca946f 0x28ee1bc89d49473))) (q (q (w 0x1e0a51ec1a703f5 0x186c039478384d2 0x28fe11383648c37 0x2592520c4b91355) (w 0x1154418846b0222 0x290e09582e692cb 0x7d2522c06f03f5 0x1644af4a478f5e)) (q (w 0x1414482850092bf 0x69413a81fa920b 0x6ac1bf85049493 0x7441cd88509497) (w 0x15dc08785b0949b 0x293e03783c28aef 0x294608a811b0c2d 0xc42529c2ed05ad)))) (q (q (q (w 0x12ac2724a55854a 0x29661f085b094af 0xf0252dc3790d45 0x94c28f4a5d80da) (w 0xa8c0324a5f849a 0x2552032c2c103ea 0x27643e14955891a 0x22d23e1c1a906f2)) (q (w 0x12344c84a618bc2 0x1d9e1bc87669323 0x298e4a885c70f7d 0x16ba532c0f70c21) (w 0x1240fc4a67881a 0x29ae1cf803f14d3 0x104620884050b5d 0x20c423a80470c55))) (q (q (w 0x7ea315c4550bca 0x7ea0d5c0130356 0x26d45334a6d8042 0x11c30b867714d6) (w 0x11542f2883108ea 0xc04113865094cf 0x7e40fd8615049a 0x4d408d836306ca)) (q (w 0x7d451f81b494df 0x185c1cd8478947f 0xec4d04a7194a2 0x7460e8839b03f2) (w 0xaa4184830306bd 0x11a44d185008737 0x102c24d867d06fa 0x1794537875308f2))))))) (q (q (q (q (q (q (w 0x172407180ef08aa 0x29c430a86110736 0x38c07784550bca 0x127a0e8c4f303a2) (w 0x238c234449b861a 0x10342c9449f86fa 0x231c0f5884910a2 0x230c35586b31166)) (q (w 0x238e2f28a710a03 0x19f44ee83991199 0x12c2466c4550c22 0x12c24eec6590d26) (w 0xa044714a7387a6 0x1154279849f03a2 0x38c07782b703a3 0x17c53448e39416))) (q (q (w 0x29a6528861708f2 0x29d6126832f06b9 0x29240fc81d50426 0x102c1cf4a77826a) (w 0x102c5354a7988f2 0x29bc22a875308f2 0x11542f28a690cee 0x1d4a537c0e301de)) (q (w 0x197c320849314ee 0xe44308800707aa 0x1f5408787db072e 0x29a4537889d06f2) (w 0x3b415b84550bca 0x29e253bc0e301de 0x185c33b89ab0232 0x38c07784550bca)))) (q (q (q (w 0x29e402f89f094f3 0x185c346843894f3 0x43c3ed83970722 0x3bc53c889d06f2) (w 0x29dc13f85a701c6 0x43c24988de8873 0x115444e87d5072e 0x1d323edc40b01de)) (q (w 0x1f6c5378a778502 0x11542f2811908f2 0x282c47184391356 0x38c07781d08873) (w 0x100c253867c83a3 0x138c23a89f309c2 0x1392471c4550bca 0x2844537c9cb021e))) (q (q (w 0x294430888e3097e 0x1bc4f74a798236 0x11e409d84bf00be 0x11542f28a790ea6) (w 0x3bc15b843903a2 0x7463858a0b01c6 0x3bc20587db13dd 0x126c154443981c6)) (q (w 0x16d4376449b8b82 0xc2618482a88fb7 0x7dc0fd824503a9 0x12cc25a83dc94f3) (w 0x29f602a882894f7 0x12644668115026d 0x292c52689ab0bca 0x45622a84f3093e))))) (q (q (q (q (w 0x45407189ed1199 0x13cc5268a4b093e 0x4e208ac4550bca 0x4e6528861700be) (w 0x19cc23c8005073d 0xf543278a510272 0xf9c24c85e5098e 0xdfc22a846b08da)) (q (w 0x4e622a846d06f2 0x11e424fc04903ed 0x29e208dc11b00be 0x1c23c8641026a) (w 0x3bc22a811b0872 0x744393413581c6 0x3b409a81a11126 0x26ac08a813901be))) (q (q (w 0xaa208ac70b0bca 0x75209ac1b50422 0x27840da81f9041e 0x191c53c413994f2) (w 0x11a41ef84e483a3 0x278408d44399396 0x46e31e8a690c2e 0xd141b0830502fd)) (q (w 0x18f61358881014e 0x4e2327c5eb0b91 0x1c30a86410c76 0x146434185c89127) (w 0xd8c51f839b0602 0x1a44f6863d06ca 0x18ec08d88a10c4a 0x11e402f89ef0c2a)))) (q (q (q (w 0x38c07784550bca 0x1c9c4f8806f056e 0x11e42058a0b022a 0x26ac22a85e50232) (w 0x234c530874680bf 0x7e2034c0ed01be 0x17a08dc1f713c2 0x17e08a8a0b00d2)) (q (w 0x1a600b83b7123d 0x1c2a08ac0170279 0x10e41ea405f80be 0x18f607887188873) (w 0xb1a02fca0b00be 0x282a0d6c325035a 0x83c19648cd81e2 0xe6c14085009357))) (q (q (w 0x172406586150c2e 0x83c53a439b89e6 0x9fc0fa81d50426 0x187c27e8a7900e6) (w 0x19dc2e4865d0c8e 0x27bc1cf80cb0ce6 0x11d41cdc0470736 0x12a439383e70bca)) (q (w 0x17c22a83d3092a 0xe7e1bc837f1062 0x212230fc05f0dcd 0x22ac2c988c703d6) (w 0xf9c518465d8502 0x11b41bf804708d6 0xbbc427467388aa 0x157422683c49157)))))) (q (q (q (q (q (w 0xd724f8c48f13db 0x5540b38a3f9102 0xd0c34784b10306 0x47416b86150c16) (w 0xf9c088872705de 0x11542f28475008e 0x103c1cf837f1062 0x11b41cf861f0ce6)) (q (w 0x179423a883108d6 0x25cc38b416788aa 0x10341cc871513da 0x123c518838f0806) (w 0x59c38887130e1a 0x11d402383e706ea 0xdfc27c88310bca 0x1154235846d073e))) (q (q (w 0x1ec00741678c3e 0x24340a5814f01fa 0xbe40cb8863091e 0x20c40888741073f) (w 0x17c373871909f2 0x25ce2da86d68ce7 0xbe408183390055 0x11b433981669463)) (q (w 0x190c09c416788aa 0x19ce325867d0c6a 0x4e2534c11d123d 0x13d433d86350c8e) (w 0x11c1f38a688c8f 0x172424a867294d3 0x191e44980cb0c8e 0x29a41c883b7072a)))) (q (q (q (w 0x19ce02383e708aa 0xa8c534c2ef05c9 0x60a53ac4950b92 0x12c40538803068a) (w 0xf543bd868f0c52 0x74433d46298c96 0x60a0e8c1f70a32 0x1924258834502aa)) (q (w 0xe6453c86410d22 0x74453a8629081e 0x914023811108aa 0x9d413f81f7039a) (w 0x84393871903f6 0xf9c4188673002e 0x18a622a85e508ea 0x40c324c2ef1069))) (q (q (w 0x1c3439087db0bc2 0xdec1c887ac8ce7 0x11ac314846c8cf7 0x17c0b386e708aa) (w 0x10d614184348c53 0x182a347c2f3130d 0x844f08635023a 0x1a4602381f903ee)) (q (w 0x734348811d00d1 0x11c1f381110d1e 0x20c422a85e508ea 0x11b402f86e70c52) (w 0x59e0b3845508d6 0x18a61cc81cf0ef5 0x19e450e86b10cb9 0x100c494465d84d6))))) (q (q (q (q (w 0x19762f2865d0d23 0xe6c2f583071329 0x1c9c32e86910cf2 0x17221cdc0470bca) (w 0xf9c1cd45eb860e 0x20c422a85e508ea 0xde41bf84ad094e 0xedc323439b80be)) (q (w 0x11543a7837b0722 0x19ca323c04707ce 0xa0421b465d8222 0x8449481fb04fe) (w 0x192c3da8685002e 0x1a4421bc4a707ce 0xe6c32386e70cba 0x11542f2847500be))) (q (q (w 0x28c21cdc4ad1062 0xbcc49146478312 0x19ce32386f88cbb 0xd643ed82ab0ead) (w 0x129408886730bc2 0x1b9c38c84ad1062 0x11b40b3805f0736 0x272a0b3c45508d6)) (q (w 0x19cc373439b8c2e 0x79429746738e4e 0x1a461a682e28d0b 0x3cc25484af0f59) (w 0x4c00e81fa8d63 0x1eb617786e68eaf 0x16da491c2ab14d1 0xba42fa87931402)))) (q (q (q (w 0x11440c7882d0c02 0x1b4c36086e50556 0xa040e689230dbe 0x1d5c0fb826904fe) (w 0x37c3158013003a 0x1b4e4188111094a 0x22040fc80b500e5 0x60c1a3834503aa)) (q (w 0x100c20783910732 0x185430e86410d62 0x3cc0b48165000e 0x11d402380c90da6) (w 0x1b4e41884550bca 0x1b9a4c3c55d1135 0x191a4cac1111246 0x191e46986f914c2))) (q (q (w 0x16c1db877312c9 0x11542f2847508d2 0x9b6136864c92cb 0x28060d18325058d) (w 0x28c60d18223058d 0x141c351822d0659 0x16a62d481fa94c3 0x224e00f83791125)) (q (w 0x123c22685630789 0xb1c116857c94eb 0x51a53fc1a90cce 0x29e2540c19705e6) (w 0x186a541c3b7072a 0x190c53c4a85816a 0x2a1e0fb864d0c52 0x1d3e3a8874f0f69))))))))) (q (q (q (q (q (q (q (q (w 0x191e38c86470dcd 0x21762ab859510b9 0x1934440834706bd 0x172415282b91513) (w 0xe5433d867f092a 0x6a43088615123e 0x11c1f38455034e 0x2a0c30d81fa9517)) (q (w 0x1934320888104e2 0x11c30880070c2a 0xf4c24b89f8951b 0x9fc1ad8a870c4e) (w 0x7dc0fd82451102 0xb1c1528a8d002e 0xf9c5008a8b058a 0x19743934627808e))) (q (q (w 0x12542e482a30dce 0x247c1ca867b0cfe 0x11540d381a90c2a 0x18a45334a8b87ce) (w 0xcb413784a903ea 0x199c51a857d0c9a 0x197c3208a83123e 0x185c30880070d56)) (q (w 0x11c235846d07ce 0x20c422a85e508ea 0xb1415285c5058e 0x196c254832c8c53) (w 0x28c4122860f150e 0x18a400b81f703f6 0x2a2c16282c7054a 0x11b41f381110c4e)))) (q (q (q (w 0x179423a804708d6 0x19fa314c83108aa 0x196e1c883950cf2 0x16b403984330169) (w 0x19e4327407383f2 0x18a2327c3910cb6 0x17c0b38831023a 0x18543088a888c53)) (q (w 0x299c1a2831094cf 0x3dc0738495092e 0x2a2615f82bd0346 0x172418f84950d05) (w 0x9bc3264a8b8582 0x1e4c174427984f2 0x9b613b826c951f 0xaec440822f14cd))) (q (q (w 0xbfa13bc615054a 0xba4172835112ca 0x1b643cb86ec85ff 0x194151835105fe) (w 0x44415b805f0582 0x7d40e681fb1062 0x91430d81f685ff 0x2596308864d04da)) (q (w 0x84c18388bf03a9 0xd141a3864c917f 0x93c30d81f894cf 0x58c3268183014a) (w 0x1844533835d0642 0x1ac4207818282c7 0xedc449435d82ca 0x1a3c3734893872a))))) (q (q (q (q (w 0x248c36c4a918e4e 0x1dcc4f64a938e1a 0x1b64392871b0e46 0x27c438a47738e3e) (w 0xdd438887170e26 0xdd43b989730b6a 0xf840f883c28e27 0x2a2453384b106be)) (q (w 0x1a5c07a81a3057e 0x75238ac4671236 0x22040fa835f068e 0x2a2c3b9c2a50576) (w 0xe5448d84550e2a 0x299c1b047159412 0x18440d182bf12e7 0x11c06480f713e3))) (q (q (w 0x29ce1e78a729513 0x14642e482bb06c9 0xc7c52a4a8b83ea 0x2a2c13a888114ce) (w 0x18543088495092e 0xc7c4408a4694ab 0xfb413b82c1064a 0x185452a84b107de)) (q (w 0x2a24523ca7313de 0x3d42f284550e2a 0x246c34b86150c22 0x11c07b80070c82) (w 0x279c2a347158192 0x291c2be864d0772 0x237453c8325063e 0x6a434f89d50d46)))) (q (q (q (w 0x179422a84670e2a 0x1aac34b861101ea 0x3dc00386411236 0x28fa1dcc0c9008e) (w 0x172433d8a670bd2 0x2a0c0d182bd057e 0x184422a8a0906ee 0x3dc00386410c2a)) (q (w 0x1c5606489f08a8f 0x27c6192831f1519 0xfac38a82770582 0x3dc2a3891f07d2) (w 0x2a2a13bc0470192 0x170415287731102 0x9dc0d489f10582 0x179422a83b908d2))) (q (q (w 0x3dc00386410c2a 0x27e213bc0c9008e 0xc2c1f083c300da 0x1a0c18784b10426) (w 0x60a1dcc697092a 0x60a127c24d049e 0x7d4124c249048e 0xd244fc4547849e)) (q (w 0x125c0ad45478a8e 0xaf453c806d0a8e 0x28241dc85c9054a 0x115423a8391072a) (w 0x18c431286651236 0x3dc00386410c22 0x1ca1dcc46701ea 0x18740fc861b014a)))))) (q (q (q (q (q (w 0x2543268249000e 0xa1a2e0c6110c42 0x16aa219c4330166 0x1cc0f88433086a) (w 0x145c2e0821302b2 0x125424b85c90a32 0x1884258857f012a 0x1c30e86110cae)) (q (w 0x1ce0238a7313de 0x7e430d80a50169 0x1ebc326815b0492 0x25602386110c62) (w 0x5dc052ca8503f1 0x11c2e483110a32 0x60c05b80a682b3 0x16fc187851f03da))) (q (q (w 0x27bc308862502b2 0x7e2053c213008e 0x2d42e4861b0a32 0x164c053817b0616) (w 0x84c02389ef0b62 0x164c14189f8814f 0x172428f830f0616 0x5dc18840b78426)) (q (w 0x16ac14380b302f6 0x7c405b85bf0a2e 0x25410980a703d6 0xfbc1f683e1012b) (w 0xaf415f807307a2 0x1acc355868d0346 0x27bc30886570c4a 0x324023869714e6)))) (q (q (q (w 0x1ebc4b281f480e7 0x16bc2bd822e814f 0x146c0c180ab015e 0x2ae0fd81f50c36) (w 0x2ac057c26d0a8d 0xaec053820f0692 0x18443128665054a 0xc040c140ab93de)) (q (w 0x186c0fa80ad04da 0xb042e481d10a32 0x12c424a84970156 0x2ae53989ef0c22) (w 0x56c05380af045d 0x189433282a50576 0x7d2057c6110c62 0x1a0c11185c90a32))) (q (q (w 0x2b40c140b7865a 0x146430d81f502b3 0xc0418285c903a2 0xb0405b817b860e) (w 0xf441f783ed015e 0x29cc4f780730156 0x184432f86ab0d2e 0x246c1dc80470192)) (q (w 0x9dc02380c901ee 0x20c422a85e508ea 0x93c0fc407381ea 0x12742f4864d0492) (w 0x19ec0d182bd0b92 0xedc50483771506 0x1c320861108aa 0x2ae064804701ee))))) (q (q (q (q (w 0x68c15e82bf0129 0x184432b86250d66 0x256064804713de 0x5ec308865f016d) (w 0x27bc04a80af0582 0xf441ef83e907d6 0x11a4055891f079e 0x11c07b891b00e6)) (q (w 0x179423a82770192 0x1ce07a883108aa 0x125c109830113f1 0x23742588a6100da) (w 0xde43ea8a5b14f2 0x189422a8391072a 0x27ba04ac1a90cbe 0x3d423389d514e6))) (q (q (w 0x2ae48d869701ee 0x7d417f89ab03a9 0x197c53c861b04da 0x9dc04a80ab0352) (w 0x246c34b80070c82 0x1cc07a80f70c22 0x20c40648475008e 0x11542f2805f0c52)) (q (w 0x8b411282fe815f 0x2ac0d488c7014e 0x1c3208277012a 0x3dc308891b0d2e) (w 0x11d4023807301ea 0x17c31488310192 0x2ae05784550bca 0x1eec0fb81590c35)))) (q (q (q (w 0xb0445f8301060a 0x6a404a80ab054a 0x1a5c320827700e6 0x3dc48d8611000e) (w 0x18a4064805f01ea 0x11542f28475008e 0xf8434540739062 0xf0c53c827f0502)) (q (w 0x18ac009801d0eae 0xe5444984690d62 0xd8204ac4550722 0x58c53388810642) (w 0xca2055c6150c22 0x18ac05580af84ea 0x179423a80470192 0x1e82055c83108aa))) (q (q (w 0x1c3c363848f032a 0x9fc36987110dae 0x2ac00f875708d2 0x44406f805f012a) (w 0x11d402386290192 0x1cc41884550bca 0x224c3588468812b 0xa1a055c4550722)) (q (w 0x7c427d80b30b56 0x186c141857c8167 0x19fc0598a790a0e 0xd24108830b0b92) (w 0x1a3c0e680a5048e 0x103420783990612 0x1ac41ae86e70806 0x119c3938169095e))))))) (q (q (q (q (q (q (w 0x185c35586150222 0x190430886570cca 0x11c31580ab000e 0x3242f2845508ea) (w 0x5dc0b740a59062 0x14640fc861b016a 0xaa44f786830b92 0x8a41e783d107be)) (q (w 0x6d448f8211044e 0x11c30a863b0c2e 0x94c12a81828167 0x55c4f787af1092) (w 0x2d6308864d07a6 0x100c1cc85b10e25 0x17a42e440b7871e 0xf5424d80b502af))) (q (q (w 0x13f41be84ff016e 0x44405984f9034a 0x115402386150c2e 0x1c4454086d68167) (w 0x16c0e68a930b6a 0x44405981fb03ea 0x126c0ab864c8167 0x185c4f783d51186)) (q (w 0x1c4a05ac6150c22 0x100c20683990b56 0x13f41be84ff016a 0x115411089e109f2) (w 0x2de30a863b071e 0x186c34181d10b91 0x184430b82a904da 0x146c2d541578c2a)))) (q (q (q (w 0x195c30d82870236 0x56630a863b0c22 0x60c2e480ad03a1 0x5bc1808303060e) (w 0x844109815502b2 0xfa41f589ef02ae 0x247c1e783d107be 0x9e42808712815b)) (q (w 0xdf427c86110c2e 0x29e4141861a82ab 0x1c320871302af 0xe6427980b482b3) (w 0xdf40aa821102b2 0x2cc05b80ad09f2 0x18ac05580a508d2 0xe3c064811101be))) (q (q (w 0x11542f28475008e 0x73454840a59062 0x294009801d03ee 0x20c4088862900be) (w 0x247a039c09500e6 0x256235846d07ce 0x115423a83b51251 0x29448e8468814b)) (q (w 0x11d41c88831008e 0xb0a052c4550bca 0x19ec153864f0bd6 0x11b4055c4550cb6) (w 0x129c25589cb1236 0x27fa056c39108aa 0x19a4336831f09ea 0xa9c3a883810586))))) (q (q (q (q (w 0x11d431384370006 0x129c41884550bca 0x2ce05284670956 0x2d648f80691479) (w 0xc1c2e4874f0cfd 0x19bc0d18663065a 0xe0416182c50ce2 0x2a1a05bc003054e)) (q (w 0xb140fb82a5048a 0x1a405a81a71462 0x119c05980b7123e 0x179423a80470f7e) (w 0x129c052883108aa 0x184447140698956 0x11d402380c901ee 0x11b441884550bca))) (q (q (w 0x1372034c45500d2 0x3dc059c91f07be 0x1a423584690192 0x11542f28475008e) (w 0x17c03980a51062 0x7344ca871880d3 0x18ac009801d03ee 0x1cc256805f1062)) (q (w 0x1c9a052c06902ce 0x224c05940b58c8e 0x11d4023801f0192 0x11542f2883108d2) (w 0x294034816700e6 0x1a63ed86ea803f 0x1eec4da89e714fd 0x19444b286770d56)))) (q (q (q (w 0xa9430b8615014e 0xdfc1bc822d054e 0x199c16282c70956 0x2960d4846b08da) (w 0x8b42be81570b5d 0x1a8c201840d0722 0x119c4e5869f13aa 0x190448d86ab0956)) (q (w 0x29407b80e7000e 0x179423a8831008e 0x29e2053c1a908aa 0x192059c1fb0a02) (w 0x27ec10f822d0f26 0x137c4da80b1118e 0x6a408880b30c36 0x1c32086ab0cee))) (q (q (w 0x3dc073891b008e 0x11d44188047014a 0x11a41be87d50bca 0x115402f8073014e) (w 0x16a44634065803e 0x137421889b50c36 0x6a405387d500ca 0x1aac33b80e701ee)) (q (w 0x1cc00f80a51236 0x179423a804700be 0x22ca032c83108aa 0x29612280470826) (w 0x13cc05282810169 0x6ac52588af03ee 0x12b43158013003a 0x1cc02f84a50956)))))) (q (q (q (q (q (w 0x1940b380df003e 0x11542f284751062 0x29e17c88ca814b 0x11a41bf860d0c55) (w 0x7c039805f014a 0x7e22a806502ce 0x1b44399842114b9 0x180441684f109da)) (q (w 0x1b440be898c80cb 0x1940c581950d5e 0x11cc3a086e70e9a 0x2aa039c4a50972) (w 0x2ae39980a5872e 0x1b9c3a3874d14ea 0x1cc23c838f0e82 0x11ac1f384990bca))) (q (q (w 0x130422a846d06ea 0xddc1cb867a80e7 0x11e408f891a8163 0x11541bb80b107aa) (w 0x123c4a040b381ce 0x131c26280b2816b 0x1b442108838816f 0x11a4252882d09da)) (q (w 0x62c05a8733016e 0x1be425c84550c02 0x13043a040c981ea 0x1b9c3a680c902ab) (w 0x1cc0acc5e502af 0x29ca039c05f003e 0xc9c35484bf0d2a 0xb1c46e857d0d36)))) (q (q (q (w 0x11ac33384991402 0x127a0b1c1a908aa 0x59e08f8479007e 0x131c26283d51236) (w 0x58a0b4c37d08aa 0x1cc02f801f02b2 0x2d4055806480e7 0x1c9c3738741032e)) (q (w 0xf9c3a684c10c46 0x11ac2368499094a 0x1d02032c4b908aa 0x1bda055c6e70192) (w 0x1b9439f87250676 0x19426080f50156 0x29fc30886a480cb 0xb1446e837f054e))) (q (q (w 0x55c0d4846b08da 0x1cc03281a902ce 0x115402f85e5003e 0x136c3c089dc80cb) (w 0x28041f3888b0b62 0x1044235846d0932 0xfa42d840738502 0x2dc3da83df0157)) (q (w 0x2d626280f70822 0x3264ee83ed14b1 0x115426280b508d2 0x32205ac0f50822) (w 0x2d2064c4110926 0x2ac1ea40b58502 0x26140b340ab8852 0x104405581579236))))) (q (q (q (q (w 0x179422a80730502 0x55c4e540ab8976 0xa0420880ab08d2 0x2d42f2845500e6) (w 0x7c22a85e500e6 0x47c23c407380ca 0x1ed430b80a50157 0xb1c16181a7054e)) (q (w 0x1722052c3d508aa 0x94433f81f50572 0x222c13785ad0b22 0xc8c19586530d02) (w 0x2941ea89dd0cb2 0xf9c22a84c710aa 0x1154235846d0932 0x1d0419d86f8814b))) (q (q (w 0x3d405ac7270dce 0x17c2f284c1014a 0x1960398065003e 0x185a039c0630781) (w 0xb141bf89a3054e 0x6a4235846d0cce 0x5a4052c455098e 0x179422a81a902ce)) (q (w 0x124c50884b082af 0x1a5c0ab846911ba 0x3dc073891b0c22 0x6a40b380a501ea) (w 0x7c22a85e500ca 0x13dc2ca8a1a80cb 0x55e1a885fa814b 0x5661cb8063077d)))) (q (q (q (w 0x11e441783b70271 0x4e61c086170196 0x1b64177869d05c9 0xbcc41441638e1a) (w 0x12c20b1c1630dce 0x130432c869302d6 0x6c154830d0606 0x191433481390006)) (q (w 0x19e432583d50c76 0x11b41f384990bca 0x4e6263845508d6 0x1ca09ac63b0269) (w 0x19e41c0840b080a 0x40b381350cde 0x12641f38139000a 0x11542f2846b08da))) (q (q (w 0x1ce093800e800b 0x160328005003d 0x3360a9811d0199 0x9d444088030d0d) (w 0x29e40fb81fb039e 0x185c01080170036 0xf544ee8645019a 0x1426383e70cf2)) (q (w 0x11ac236801f0932 0xe5c055401b88aa 0xe04337863a8157 0xec02283c10236) (w 0x4205840508f2 0x46c0228478826b 0x1ed431d839700c6 0x18e00081350cf2)))))))) (q (q (q (q (q (q (q (w 0x58c08dc2ab0e31 0x8400b81f7039a 0x277406686170022 0xf9c031801b07aa) (w 0x14236849908d6 0x115402f801f00ca 0x130400f84c70bca 0x1a744274005803e)) (q (w 0x17841558845046e 0x1c6437387470f5a 0x1ac2031c0df0037 0x17c03140cd81ca) (w 0x1422002c00500ca 0x20341b640638aae 0x18a09ac2f9032e 0x130400f406389ee))) (q (q (w 0x96c3f5413983d2 0xbe40cb813506e2 0x208c49741358c0a 0x1bca0a9c2ab06a2) (w 0x17f20b1c189032e 0x5a64068135826a 0x29e2002c1e90009 0x4c00e8a4b09e6)) (q (w 0x285a009c0f90002 0x190c009401d908e 0x130405a40138c5a 0x115423580e5016b) (w 0x3e60f4801f00be 0x1eb4053885b0e95 0x1d0437386050e32 0x59c52681a10e4e)))) (q (q (q (w 0x131c262867d0c22 0x3e4053c5e50982 0x19400f837f06fa 0x37c00281e900be) (w 0x1154234845508d6 0x3c247890c81f3 0xe7c093812310c6 0x29a0b3c6e7032e)) (q (w 0x11b406f80e501e6 0x1c9c3398167095e 0x129422a87410e32 0x1427c80f90982) (w 0x7a402f801f00ca 0x62c3d3800e814f 0x1eb400986f9018e 0x4e373848f0e32))) (q (q (w 0xe3c53589ed14ed 0x293408f874b08f2 0x4c072861701e7 0x19f41ea89130cea) (w 0x131c26282ab091e 0x1b9c3a087ad0e66 0x19400f85e50e32 0x37c3ea813900be)) (q (w 0xdf41bf837508d6 0x11540f480a708d2 0x1a640a54013800a 0x396247818b0f4e) (w 0x29ac0bf83451101 0x47c33a84790086 0x59442a867d149a 0x39437c84af019a))))) (q (q (q (q (w 0x1154399848f1226 0x124c05380050bca 0x7c26381390e82 0x1d32021c0df03d2) (w 0x7c4368882d0aee 0x43c0c583c31072 0x3344ee86f911ba 0x12e4233804302b2)) (q (w 0x1d0424984a5000a 0x7a400f84c70272 0xf2428a856c8087 0x21c1c78a1d078e) (w 0x31c08e800f08f2 0x31e247867d0c22 0x15b2066c5e501e5 0x23cc49183c703ca))) (q (q (w 0x24093807b1026 0x123c33a80cd018e 0xde41be88630cfa 0x10c236837506fe) (w 0x1d043d684c70556 0x1427c85e508aa 0x4c3738493014e 0x7a402f801f0272)) (q (w 0x160f480650e32 0x38c1be8a7107a9 0x1154483846b08d2 0xaac4f440138bca) (w 0xcdc2e58898803f 0xaac49a8157036e 0x1b7c30f86050087 0x17e00287710db2)))) (q (q (q (w 0x1cf2021c2f70085 0x10a009c01f0026 0x187c02f80130c0a 0x7742af889a8027) (w 0x12e40098726803f 0x4e26284c70982 0x10e38689310db1 0x20a437181cd1091)) (q (w 0x17f42eb858d13d2 0x18143b5835102ae 0x10c30f80050dbe 0xcca02fc4550bca) (w 0x18141b8836d0512 0x644178806586a2 0x29e07887d70e22 0x10c260805f08d6))) (q (q (w 0x12e422a861f0026 0x203430281348027 0x1c0c0cb87f90e06 0x5a2021c00508aa) (w 0xdb202fc605032e 0xa443f580c7869a 0x1c2a066c8430512 0x1f5439940e5800a)) (q (w 0x11ac3a080df0ff6 0x39422a8741032e 0x39417e80130982 0x234a009c7270026) (w 0x1d1c373895701da 0x11ac30f801301be 0xa441a6401388aa 0x1b9a079c36d06e6)))))) (q (q (q (q (q (w 0x4c30f84c1014e 0x10a009c45508d6 0x1425c87610982 0x130419d87028087) (w 0x10c37d80f50dd2 0x4c002845508d6 0x37c02f81548087 0x58a02fc4b905fa)) (q (w 0x11a2053c79501ea 0x1d043fd87330166 0x179422a84c7098a 0x1304053871905fa) (w 0x4c02180df00be 0x6ec2c1850c8027 0x4c18a40438aca 0x17e3c988608027))) (q (q (w 0x26ea009c0130e4d 0x29e509821d0562 0x11e2059c8c10a39 0x294409d8617007e) (w 0x3e62f2845501c6 0x47617782ed0c3d 0x194208fc55b12d9 0xf5209ac31f064a)) (q (w 0x3c4388413981f2 0x131409c414b8dbe 0x11a4483837d098e 0x169209cc45508d6) (w 0x180442383d703ba 0x24d450b80a305c2 0xd4166823d0f26 0x48c19f800f037a)))) (q (q (q (w 0x244c0a681950316 0x23c24782ab0ff6 0xd641ba88631242 0x28e08e80050e16) (w 0xe3c1ca801f0e95 0x123c04787fc82b3 0x1b9c051846882c7 0x12e422a84f90272)) (q (w 0x4e26087410026 0x4c3a387f91339 0x4e002870b08aa 0x62c3fd80b70e65) (w 0x3d437389f70df2 0x11ac23480df01e2 0x1c2c3a080130e32 0x142f284550982))) (q (q (w 0x28e27985048027 0x2de37280f10e2d 0x1b0a09cc2f50ff5 0x5960c5819510ca) (w 0x1fea07cc0ef01f1 0x1c2c3a0873305f6 0x1e4c00e80a682cf 0x266c16685cb036e)) (q (w 0x1e4c061401d8556 0xaac00e833d066a 0x1e4c19a877e803b 0x26dc16640a786ae) (w 0x5043c981b70187 0x5061558a6905c2 0x30a0b4c1db14d1 0x5a2061c1b7010a))))) (q (q (q (q (w 0x37c00e416b824e 0x282a00ec4711416 0x1b9c00e86f901da 0x207200ec0e5023a) (w 0x44416f89bd0b1a 0x123c0a6416f839a 0x1e743994177811e 0x7743a5816f02ee)) (q (w 0xcfc22a8141039a 0x6c0cb818b023a 0x5a400741418266 0x50407e8105027e) (w 0x55400e80e50556 0x30c007413f8972 0x29a417081230f26 0x1e743a540c38556))) (q (q (w 0x30c0a0c1cd03ba 0x1400d898f02ce 0x3a061c11d0266 0x30c07e810502d6) (w 0xaac072801d027e 0x7638c84b90982 0x30e14582950439 0x1dea064c2850191)) (q (w 0xd841528221068e 0x3d44a882c706ca 0x233400e411d864e 0xa443e7413f8dce) (w 0x3cc0ab83710682 0x2d2079c60506a2 0x1be205ac13f0266 0x3243a641678316)))) (q (q (q (w 0x1c30e807102b2 0x1ccc05583bd0786 0x39c38582f50ff6 0xf9c23680df01ee) (w 0x115426389dd07c2 0x136424980050bca 0x4fc05a81670266 0x1c6009801d02aa)) (q (w 0x554055c1970e4d 0x131c08e40b5827e 0x7424980b50193 0x2d60098071095e) (w 0x1da438580f30e4d 0x55415b84b9000a 0x1c400e8161027e 0x1c425780c9016a))) (q (q (w 0x4e00e80130926 0x762f081bf141d 0x3e4528811508d9 0x100c4e5407188aa) (w 0x11d4373807109c6 0x179422a84e11062 0xde405640718026 0x1e4c50940b58bca)) (q (w 0x138c21886c88193 0x2d44a440f3830e 0x179422a80ad0722 0x40c0538a52815b) (w 0x1e1438586f90e32 0x12b441880050222 0x2d6009807109c2 0x6ec34d88c70e8d))))))) (q (q (q (q (q (q (w 0x1d2c10687510342 0x1d341aa8569052a 0x61c3fb40f9843e 0x24a421084310da2) (w 0x4cc4fb80c901f2 0x1c2c37c8733011e 0x12b42538111000a 0x20c402380ad0956)) (q (w 0x2d422a85e508ea 0x1c6038801309c2 0x4c41881190dcd 0x2d61558168815b) (w 0x6c49181410e65 0x44407281770266 0x4c03887411062 0x6e00280ad0f0a))) (q (q (w 0x3f4082886d1245 0x39441881110036 0x6e38c8013015a 0x1b9a038c0710e81) (w 0x26943a540f981e2 0xacc4c4411590c6 0xd4414883708233 0x44406487270c0a)) (q (w 0x1da438580ab1062 0x2b40388013000a 0xd8413d8a668157 0x7c37b411d86ca) (w 0x299c1ca81650dea 0x3240bb821f0dde 0x7e1c7818b0f0e 0x1b4413881350239)))) (q (q (q (w 0x7c17a81470116 0x37c08880050e16 0x3dc308861501ea 0x179423a80e7008e) (w 0x2ac009883108aa 0x1600d8071015a 0x184404a81ad12e5 0xa9c16380b10042)) (q (w 0x59c4a883270952 0x1154236846b008e 0x27dc4c98732803f 0x45204ac1110266) (w 0xe3c04a83b3072a 0x7c072845508da 0x4c41885e508ea 0x11540028071015a))) (q (q (w 0x1db2002c01b0156 0x4e2b089890bb6 0x83200dc37b077d 0x6fc4cf85670ef2) (w 0x1c61bd8a18803f 0x25607180ef0c2d 0x2ae0ef855b0411 0x4a056c6070f89)) (q (w 0x272429740138f1e 0x3964b580348163 0xf1a08ac2330f25 0x14b208ec443070a) (w 0x15844bc413f8b32 0x15841d4889e8283 0x40c19a82cc82ab 0x142c01889c682b3))))) (q (q (q (q (w 0x1f40a041658a1e 0xab40db821c8283 0x3a0b3c2d1059a 0xcf416a41698d7a) (w 0x5be1c587b082d7 0x5de2c083830a19 0x159c0e083870a19 0x7041c380e502f7)) (q (w 0x86010888281cb 0x299a0bfc813001d 0x48c17241958c22 0x1960c880648347) (w 0xb0c16283250365 0x6ae2b08980834b 0x24ba0d9c015058d 0x143a0dac2e10c26))) (q (q (w 0x150a0e7c3870392 0x1de410541d1907e 0x7b62d0852c83d7 0x1d220f8c54b0dc1) (w 0x47a0fbc7070aa2 0x1d0a08fc3870382 0x7b2108c7450a76 0x5520f6c21d0fce)) (q (w 0x165c1d1415580fa 0x88e18e82c68427 0x2052114c2730269 0x265c533422f8b42) (w 0x128c2304249868e 0xac43dc831b01b6 0x93e24484c881b7 0x285212ac4d313bd)))) (q (q (q (w 0x158c0bb425b8556 0x9b617a89da82ef 0x73a137c2f513e9 0x157410941cf8bc2) (w 0x9de11288e68427 0x28ea13cc3671271 0xbdc00f427b8a9a 0x33617b80cc803f)) (q (w 0x392056c1910159 0xbac0a940e58112 0x29e17680a682a7 0x1e5a143c5e714e1) (w 0xbac13c40f381e6 0xa260c98a0684f3 0x11b2079c18901e5 0x109c34d42a986f2))) (q (q (w 0xaee2eb82e88573 0xaf6221843b07b9 0x194a0a4c07f0291 0x1bfa139c27d04e6) (w 0x7c436a42c18d6a 0x14ec2a0870883e3 0xb042a48704858b 0x176c17142c18d6a)) (q (w 0x30c3e481ec85ff 0xc2e17a80c88613 0x1cba186c08f0f3d 0x1d0a187c5490a6e) (w 0xc3e187872d0a7e 0x7b2108c86b0421 0x1e4c17085db0562 0xe3c4bf431183ba)))))) (q (q (q (w 0x1cc429d872e862b 0xb1c0d786b68637 0xc7c44041af835a 0xca60f1821c8647) (w 0x8a61b0822906c5 0xd9213bc2770a05 0xcae19282c70442 0x11e425f803f13dd)) (q (w 0xf6426b432d88ee 0x48c08c433b87ae 0x105c1ee411985ea 0x106c1d7433f87e2) (w 0xa6c17e836a8683 0xa6c17b836a8693 0xbdc0db82ce86ab 0xd76075813c859f))) (q (w 0xc6a1b3c4cb1299 0x10ec273431b934e 0xdee0f282e086ef 0x15c21c8c2a31049) (w 0x684288850d09ee 0x16c40fd83750aea 0xecc141806d1072 0x72b)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,852055),(3,216055242866692),(9,8523301086745326698628),(12,1026920227352682521),(13,468414498118631429),(14,125906699329705),(15,8449514115399096279176),(16,270245117183557637),(17,7674638256168252850309),(21,4624934140076169162931527503552660),(25,108312969494662),(33,1085493417432424617),(39,65289927187891973176606855),(40,1031425481885646996),(41,13825794191),(47,140753663410348),(49,9003096605238333579460),(50,1013416031379857565),(52,702644009537273884),(56,3320765254175459262470),(57,84122774159492),(58,21762140573662811898560516),(72,900812294652559497),(73,98966516727957),(74,224851805773830),(79,544759511306622050728527675525),(81,468430992873914404),(82,132506655170726),(83,860287045972762772),(85,69823915520285844989608071),(86,1085491218207932573),(87,35737148137501),(88,70126220951341722898841734),(89,727944410248868925175312482327),(90,815244451555491975),(91,1080962876816883733),(97,132503634845865),(99,9445602263833815384224),(100,101166613864598),(102,1153027619627016352),(109,75566866754953469962453179),(112,1823973793681547270),(114,8855468590207513821317),(116,126457260343401),(121,5940558740996196384832),(124,10200981525),(133,1031423831812808851),(135,57181383303245),(138,12819341489),(140,127004935659667),(141,1466420),(142,68010047270111171421732997),(143,9003051565391755419781),(154,1819489987679658030),(156,8301940149613870915732),(159,8892375605650314879142),(160,8523301086745326813319),(164,65287897906426778783719557),(165,1008905282778824725),(169,9445768899768605802656),(170,69823878770930478168055943),(171,140754267390145),(172,6789217066326187810969),(177,8892344063958369771673),(178,73753035317191153793925269),(179,73751411801025943365296276),(180,69217792390001096586739844),(181,73751153519582914949652628),(182,3394565743465518546964),(183,604187283280763150675660570756),(185,66498963579883003948712076),(187,1085493418036633764),(189,1062975419631083653),(191,896317492863058052),(194,106115624247446),(198,77378373754336014173970577),(202,2398360480549229871108),(209,828760199112368275),(210,722987208486467894123423760388),(213,8523301086745326813320),(214,454899300049461268),(215,30527775292244086690578438),(217,270245116042616837),(218,633894820470041541673427026088),(225,828761848849604741),(229,8449622213886123122823),(231,8560320698774204096645),(232,131956697530473),(245,70124818818631641123307656),(246,8560329705972452130985),(247,53332622827535),(248,1026913084218613784),(251,1080990365681262694),(264,131956832239721),(265,1085494518957596873),(266,2250764014361342476316),(273,103907405889556),(276,1819516376227233845),(279,127558852845743),(283,9002839869819446468756),(292,3763428559650096996358),(295,1040455223679312073),(298,120410953269398),(300,105015844151461),(301,125906229338245),(302,101167217893526),(310,1044928033289609351),(311,1044931881915850887),(312,4362461201),(313,1842034374364053553),(315,2271887397666151295992565701394468),(316,1098984424769757361),(317,463926291855745065),(323,123616465476733266517180420),(324,58337533764408135539343493),(340,55530840727572),(348,277331515607583399023986941996),(349,138001461330070),(350,123709689569481),(352,125357748715625),(354,131952670482535),(358,846777897163456660),(359,73751596286481079238762665),(363,104465954152598),(383,124807321944214),(388,42540184515161372906286351990369239209),(389,94569342640278),(390,596757224049510816075285299353),(391,126459139653737),(392,1044962119492403369),(394,896281203543040082),(395,9003029036947452944562),(397,131956832010345),(401,14905261979071758606377),(404,127006076666023),(405,35737685041172),(406,19608181983793746379245087631119294468),(409,106115557081245),(410,103915996954781),(413,123160269340877),(415,131406270963909),(416,1004420378071195782),(420,77380144655278989490069657),(422,12953575596),(426,77380144655278989490167977),(430,29139004497928),(435,9445858998152788189403),(436,75566645376010738036424871),(439,122060287959187),(443,77379554490089514531938505),(445,1040435979876712583),(454,71637415128356456089854150),(456,104465953087511),(458,40546322216772127571028422012965298193),(461,3579087227947159961604),(490,224306412503116),(498,132506050896044),(506,9445818464106941358256),(515,4353900032388126875727),(534,53332622778385),(540,1837521980321579086),(542,9445818460806728720560),(544,123709689569425),(574,122608969900183),(576,454892702778335252),(629,8302034753247350628512),(646,1062977070777794724),(649,1071984270166614182),(654,727944410248868925175312482310),(670,4353940564784773193801),(674,896278455032348745),(681,4169292949822187552793),(695,1049465172316979241),(700,9445818460806795624557),(718,1153058959735111855),(730,12953493654),(760,9003029041896664555698),(773,213856219611140),(774,6510329885),(775,213858904293420),(776,218254266122244),(778,222652312633348),(779,224851335888900),(780,1099002568590901426),(785,17247895616),(791,3252503),(793,3318043),(795,3219749),(796,14646949005897947717653),(798,12079800341),(799,40134926082068),(801,3252519),(804,1098977825149599892),(806,217707194990636),(808,222105241501740),(809,224854020571180),(810,1085494518957662409),(814,106114818711702),(821,3252549),(823,3318085),(826,3252551),(828,222657145061452),(830,217709342736460),(834,1044962122311188615),(836,15301681193),(839,106114013405334),(840,869295895099048086),(845,4132561614353581309996),(848,9002826357370356473877),(849,3837377668281373466665),(851,3285357),(855,85766269542453),(859,18135842856281024290144260),(860,8892362091551219982469),(861,15101321420),(863,101167016542358),(871,1080943079768596521),(888,963856087935819797),(937,64877494984726),(938,32989308690457),(940,972895731106570438),(941,3556974614),(942,140753462083795),(943,1013428127148458119),(945,4353927054535982620742),(946,508967237945262128),(947,468429892154368036),(948,101715093749800),(951,8523364151435908554902),(954,9445746396616225120464),(955,8523301086745796616327),(956,106115355779241),(957,3320765255823988736044),(958,968384434159108228),(960,35737685065757),(961,12819243073),(962,101715093651496),(964,8560262140434176327816),(965,1044962122310688903),(966,5839028244),(968,855785096015585430),(969,1564844),(972,116010826121366),(973,4563820564),(977,65289410679057909309161617),(978,62126769537041),(980,45633759518740),(981,900803498021822473),(982,12416622616),(983,31131979875570177766735876),(984,73753330478608783041462468),(985,72544293978515964895240328),(986,30226466255621554296102916),(987,486445941139406916),(989,3837377660034230853670),(990,12013912236),(991,53331817308189),(992,90713266470932),(993,454903698095939604),(995,62128917282889),(996,633898146676441616215547707565),(997,9445818464106941382829),(998,77380144857964065150599372),(999,16845750444),(1000,10133643272),(1001,62128917299217),(1004,50581091942420),(1006,22541666271249),(1007,9003029041897000100018),(1008,10133643284),(1009,9999974468),(1010,1098981675520925860),(1012,1031425481885720733),(1013,106115557138606),(1014,37386952409108),(1015,29140413874201),(1016,756683907134595081),(1017,40133852299269),(1018,1130533811484336284),(1021,68009493773195773224362132),(1023,3837251556495415623705),(1024,9445602263833815285905),(1026,1044962122512515238),(1027,5192891141994123632034088530215056),(1028,1013416031379759254),(1029,118761685827731),(1031,137454054727873),(1032,454892702778163205),(1033,109413756452999),(1034,1071984270167023791),(1035,569517707998579925212902785177),(1036,8486452634594114191494),(1037,9445602261634255159453),(1038,60480052568102),(1039,7969822190145161576581),(1040,4169432575156343152648),(1043,1085473625417883808),(1044,106115221569702),(1045,9224412490427845296295),(1046,8892344075504718184593),(1049,594283158540450264216363139238),(1050,1098979476296089748),(1051,1013428677844189334),(1053,9261364533069014925476),(1054,508966136420106257),(1055,131956697014313),(1056,1040432680938946695),(1059,131403989008559),(1061,1013428677844287638),(1062,132506654875825),(1064,56631627399206),(1065,2109620692289712716710386317246500),(1067,468429891483254792),(1068,35667149065325183559516207),(1070,132506655170758),(1071,8855301925678172479529),(1072,1153054010657718444),(1073,15302459461),(1074,62126769553425),(1075,131956697792617),(1076,16107995241),(1079,1085491220020134095),(1080,15302459497),(1081,4169432557562009690129),(1082,454896551270432809),(1083,9002857885867424759941),(1084,373841655125557252),(1085,1946361864),(1086,7584096333),(1087,56826302738915410263638084),(1089,37387422310420),(1090,106115355779217),(1091,794715),(1092,62126769537065),(1094,1841985993033531396),(1095,27447730184),(1096,6510305348),(1098,204819),(1099,56631627014151),(1100,1098984424568430756),(1102,454907547728814105),(1103,70126110225834137407889544),(1104,26642554905),(1105,1085495069049110703),(1106,40134926082070),(1107,6510215247),(1108,1837530776884428879),(1109,99517346291862),(1110,12885393456),(1112,33853243727977340482420752),(1114,1098984424568430740),(1115,132506050896053),(1116,130857119236286),(1117,118207634522244),(1118,14429642884),(1121,4353900032388327940143),(1122,2751668229),(1124,3726656676937343221764),(1127,4353900032388127006799),(1128,6174761028),(1129,106115557138460),(1130,1040449724912705683),(1131,9445818460808339390640),(1132,486445941273698372),(1133,72846304000439192561197192),(1135,27203708975691972105781252),(1136,6510313551),(1138,4132561616003654074417),(1140,132504104681649),(1141,9261364504478491115668),(1142,70126220933327874010955926),(1143,981902929958609095),(1144,70125667467949770584162437),(1146,8560262142083443769477),(1147,70126110225837986101665990),(1148,9445858997602965242062),(1149,8818075149170713075750),(1150,999917878962102407),(1151,8523395679932774531204),(1152,1085495068847775951),(1153,120411020517574),(1154,722988418740655753939327975428),(1155,55531511422981),(1156,1076488417469587590),(1157,119861130453143),(1158,65289410719601851297374341),(1159,1004367593928802374),(1160,77380144830940816776732848),(1162,999917878962176153),(1163,62128917299273),(1164,7969961822626411495577),(1169,99516943638678),(1170,73753367372096930460377261),(1171,86321931657350),(1173,55616491367525793297211525),(1174,56631157776406),(1175,8486358059002610696360),(1177,4132561614353581309989),(1178,1153043562747019436),(1179,4169432575156343218193),(1181,1035925232349929606),(1182,77380144848956865694474416),(1183,8449437547608159789189),(1185,77380144799411771564171424),(1186,1946361878),(1187,77380144799411771899830473),(1189,1044962122311262409),(1190,1153058959735447774),(1191,1153054010859184318),(1192,35737685082141),(1193,328801260268757000),(1194,64987179224159199817810068),(1196,35738288988177),(1197,77379554490089513994952861),(1198,999919528296767623),(1199,972895731106242695),(1200,10133676057),(1201,68010268698602297154412704),(1203,22541666254865),(1204,968373436022988947),(1205,16108069005),(1207,8781695141207319584934),(1208,131957301805245),(1210,126459138875433),(1211,9445818460806795878576),(1213,120411020517526),(1214,72846340934460285912645768),(1217,65289410679057909309161607),(1219,1085494517279801510),(1221,1013428677843796115),(1224,64987179224159200287596694),(1228,12684107824),(1231,1031430430090764457),(1232,5839044630),(1236,73751264213560905472090245),(1238,1013431976379072665),(1239,1130529414377226373),(1240,131957436235919),(1241,9445863475360981967008),(1244,123709488152729),(1247,1085494519158989001),(1248,9003029036946714640556),(1249,70124486754715918436475046),(1250,8560329680133324923046),(1253,224306882388046),(1254,70124486732196270763475077),(1255,104466155503782),(1256,1040435980078088361),(1257,7969961819876021706900),(1259,6644531220),(1260,54429382639636),(1265,1013428127752831126),(1266,77380144799411770892746909),(1269,999917878961823879),(1273,6510329933),(1275,12416524312),(1278,2140029502325107515398),(1280,292763115857453076),(1281,99517547618454),(1282,968389931314954393),(1285,5838675988),(1286,1787942797505085444),(1295,968375086901149849),(1296,7969822190145161552008),(1297,29138736037896),(1298,55616491367525793297137797),(1299,7969961814928219381896),(1300,8892402629997261234384),(1301,707149264137011332),(1302,65287787225962336325009542),(1303,1153058959532761136),(1305,104465954152614),(1306,468429893160902701),(1307,1842007985816510510),(1308,70125630574459423940616337),(1312,14965989401),(1313,968378385838686361),(1314,3837251556495415607321),(1316,3837377666631099293704),(1319,3837283095438514528281),(1320,1842020078028251140),(1323,6510215245),(1327,4353900032388126728239),(1329,53330676457501),(1330,1787958190533656582),(1331,217707664891948),(1334,3837233542096905895941),(1335,15053011594040088051789),(1341,123709890871453),(1342,869295895098876039),(1351,97868078956694)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2074183,get4 s2074183 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2074183 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fca0d9c1b30279 0x1904322800701c2 0xe5e51a821481c3 0xe660ee82ed1465) (w 0x1692188c2f50621 0x121c1308529083a 0x17ec2fe85d50576 0xe7e095876e8577)) (q (w 0xe8e267848908fd 0x228c29587c90439 0x17e42e985ed0bde 0xd443018595109a) (w 0x203c2ea83a2876b 0x23b42fa85308773 0xf3e1bc8504877f 0x3a1e8c5cf08fd))) (q (q (w 0x1ea423543d391ea 0x3d4193888287c3 0xf54089888c87d3 0xfb6178879087d7) (w 0x55a1f7c05905d1 0x13341bb41578996 0x10161bc88d886ef 0x102e1c7858d1065)) (q (w 0xe8447e836f07a5 0xf4e26684890876 0xca627b83290a65 0x103623f85d90a65) (w 0x14aa207c5d908fd 0x17f2208c59f0756 0xd06300885d0682 0x4dc09e803b1191)))) (q (q (q (w 0x1640524413920e 0x5c43c405990ba 0x4f4237846b0076 0xfc290441b826e) (w 0x107644b813b007a 0x1174159812d01b9 0x10a62ee847e81bb 0xe52218c0050e39)) (q (w 0xac44744395885e 0x9b4042800e8867 0x46417a81dd0412 0x133c3ae83a2886b) (w 0x10ee24584ee886f 0xef620383930779 0x2992203c4b512c5 0x1164235446781ce))) (q (q (w 0x11de1d8848688e7 0x10ee30284cf0875 0x121a23cc54f0009 0x185224ac5ff1212) (w 0x288a24bc0e301de 0x1544002449980de 0x14ac0ee85728937 0x65c275449d8a66)) (q (w 0x17bc184852a893f 0x16542af85d30bda 0x1442184c601129a 0x12be16484a38fea) (w 0xaac1758a7d0b69 0x3f4082800e8963 0x2d609380b4898b 0x131e2798a5f10b1))))) (q (q (q (q (w 0x1dea264c76708d1 0x27140b344d7898e 0x106405e416785a2 0xa3419944d9818a) (w 0x13763de8690851b 0xbc40ee89d103d5 0x33c06a817089bf 0x57e250815e81ab)) (q (w 0x13a250c5551489 0x110c3d9404f85e6 0x5ee1c3817b079a 0xbe01780d1001d) (w 0xd8a068c60111ad 0x12d404f444394ce 0x994054409f87b2 0x13ae40385f884cb))) (q (q (w 0x872276c06f10f5 0x11241ee44f184c6 0x13c227dc43f09eb 0xc4c2dd85b9047e) (w 0x10ce219836a89e3 0xa3640d828d1001 0x244227ec8a10cf9 0x16040314445888a)) (q (w 0x240c4ae83b080c7 0x99620f826489ff 0x107e03380610c21 0x1c2280c48d1229) (w 0x1d743ac40718726 0x6321c9c417082a 0x115c038418d853e 0x11ac237852108b2)))) (q (q (q (w 0x180c2dd407193ae 0x105e1d68482882b 0x11be159812d05c9 0x13a2282c5ed11f1) (w 0x108c4534517831e 0x2c080809e8847 0x714028409f8316 0x146617788ab01fa)) (q (w 0xb601683fb0715 0x16e42fb85ef0185 0x14c423e82e88a37 0x11f62af81dd0a26) (w 0x65608981170329 0x1a12089c1131419 0x117c2f845298752 0x151e3c980da8a87))) (q (q (w 0x78c40a826305d1 0xba4189854684c7 0x8642f082ab09ee 0x151e06c845d0baa) (w 0xaac18982d905a1 0x162410983dc85a3 0x143c28583f90716 0x13dc06d82d70592)) (q (w 0x175410c800b0bc2 0x36622f80d908ba 0x34c06c82d10a8d 0x13dc15589c10bc2) (w 0x36610c821b0bc2 0x252c06dc5ed07b9 0xb5406981650bbe 0x143c28583f9047e)))))) (q (q (q (q (q (w 0x13dc0f1821d038a 0x86e06c85e10556 0x34c17485f30bbd 0x14b42f082ab019e) (w 0xb52069c4f70436 0x17840e2850b047e 0x86c117821c8437 0xaac27b80d901a6)) (q (w 0x874230831681a7 0x5942c183db05aa 0x7240e7850b075e 0x162206cc5e10012) (w 0x142c0b283890436 0x7240e780d90a1e 0x14ac40a81e5001e 0x178415584f70a5a))) (q (q (w 0x14a41c540d981a6 0x1ec428581c90066 0x177c23083d90b12 0x178415584f70f9e) (w 0x8be06c859501a6 0xc40b28529001d 0x13dc0e2821b0a1e 0x86e06985e10556)) (q (w 0x73c1d7422f845e 0x98c2978057001e 0x13dc11781e30b46 0x36606c80d30556) (w 0x254a117c5e11249 0xeb4342426380de 0xf742cb858885a3 0x3c01983890a16)))) (q (q (q (w 0x3a019c5e109ee 0x1f7c019850f0392 0x14ac0f1821b043a 0x34c2f082ab0a5e) (w 0xce27b80d905a2 0x8740f1813f0b11 0x142c1c483dd0fbe 0x86c00781c90a1e)) (q (w 0xb4406985e10556 0x36401983ab09ee 0x177c1d580da8067 0xaac1d6800f08ba) (w 0x1e4a069c5e109ee 0xf6406940d98b0e 0x1f3c0e2851081a7 0x34c1ee80d906ae))) (q (q (w 0x177c372826306ea 0x4b422e82ef05d2 0xaac27b800f08de 0xeb4293838f0bc2) (w 0x1cc42ad87090756 0x34e01985590aae 0xf7206dc7d105d1 0x26bc2c385df08b6)) (q (w 0x144406d83570f26 0xaac27b826306ea 0xeac293838f0bc2 0x1564398806f0392) (w 0x155c384825b0dca 0x34e06980330ab6 0x36e4b386a10f49 0x36c38d83391131))))) (q (q (q (q (w 0x1b6c37f88730342 0x1eac1e040db8556 0x1fc41e041e3885e 0x36c21781e30daa) (w 0x11bc49f817e81b7 0x41c01a41e38556 0x4b406c82e88437 0x14444b5821b001e)) (q (w 0x98c1ba81fb0342 0x1b2436087ab0502 0x24406d86cb0d8a 0x14d42f082ab09ee) (w 0xeb41c7855b0ab2 0x155c29381e305d6 0x7140b540918066 0x4b407f82e90f26))) (q (q (w 0x99a06dc5e10556 0x1e4c0b980b90176 0x144419e833507fa 0xe24083821b05aa) (w 0x26c06d800f0392 0x178415584f70122 0xeb401985270a4a 0x4dc373409187b2)) (q (w 0xe2425782d501be 0x11ec00785df0392 0xba41758111025a 0x178415584f705c2) (w 0x2441d680330a4e 0x2e606c809b81a6 0x17840e483890a21 0x1bf4131871a8177)))) (q (q (q (w 0x90c13483630db2 0xd0c0ae80dd0596 0xdd4016846f0f26 0xc643c981c50a22) (w 0x2ec007845d0bbe 0x178415584f70172 0x149c1c7855b0ab2 0x2441ec83ad0066)) (q (w 0x90a016c09b01a6 0x1fac0e285870142 0xd3413c846f02fe 0x178415582eb069e) (w 0xcc293809b005a 0x2464b88510805b 0xb41ee845b0c31 0xeac2f082ab09ee))) (q (q (w 0x26e237800e805b 0xeb4016825b05de 0xb92016c0330a4e 0xaac17588130262) (w 0xbbc0d1817e8143 0x1e4a05cc2ab04b6 0x128a05dc2ab046e 0x72408388770062)) (q (w 0x2ec06780a1001e 0xebc1ed890b0bbe 0x13dc170881305ca 0x2e42ac85e10556) (w 0xc601680330a4e 0x1c0436e863f0e51 0x1bc436e40a1800a 0x4c205dc0050142))))))) (q (q (q (q (q (q (w 0xb2404840d380ae 0x291439440918bc2 0xa0400287010dba 0x14d400287010e3a) (w 0xb5206cc55b0ab2 0xe2c06c81a10122 0xf5c069800b019e 0xaac27b8057075e)) (q (w 0x149c05c85590bc2 0xbac01680330aae 0x37c050400b8062 0x156c29380b9005a) (w 0x24601985350ab2 0x24416a833d0f25 0x156429a85e10176 0xba401680b90ab6))) (q (q (w 0xaac01985270016 0x2c0d080d88017 0x149c05c803105d6 0x1cda005c02d0066) (w 0x14d4016800b000a 0xca2005c0330aae 0xcc43f5802d908e 0xaac17588b5046e)) (q (w 0x2262018c00b0bc2 0x17841a687eb038a 0x28609388408123 0xbac1bd88470121) (w 0x13dc0f285330556 0x97404840b98016 0xb2048c2eb05ae 0x21dc19887eb066e)))) (q (q (q (w 0x2e404880cf001e 0x178415582eb0062 0x155c3a6402d8016 0x278c24840318066) (w 0x1439c845d1016 0x2e645286dc8123 0x140488111025a 0x24409185188123)) (q (w 0x2c01985590a6a 0xbbc050800e8017 0x2e2048c2ab04b6 0x2222050c111025e) (w 0x3c0e482d5063a 0x178400282ab0142 0x24401980310a6a 0x154c37340a18016))) (q (q (w 0xd7c1a182e9039a 0x178415582d5063a 0x73454740b98502 0xaac0d081c503ea) (w 0x28405c80330a6a 0xc4140800b0122 0x2e01985590e66 0xcc018c55b0e15)) (q (w 0x18fc373400b8016 0x242050c73301be 0x284385409181fa 0x244019855b0ab2) (w 0xb4393400b8016 0x41c007400b8016 0x1b3c42f402d81fe 0x2463d581f90067))))) (q (q (q (q (w 0x962050c3790f6d 0x17bc0f640b98562 0x63c41640bb8ba6 0x125c22c82a881a7) (w 0x19c31a863b0c16 0x228422140d980c2 0x37616281f681b7 0xa2207fc34f07d9)) (q (w 0xcdc16741318432 0x5ce0cb843a82d7 0xdda0abc5ed02ad 0x158c22241a38912) (w 0x7b626a839283c7 0x13c20fbc54910ad 0x49c027421b822a 0x8de1bc84c8809f))) (q (q (w 0x5ea12cc0590681 0x14dc20e417b8112 0x98e0f4839484b7 0x99e399853f0e95) (w 0x1d1a08fc11f001d 0x270a13cc74b0a6e 0xe641a5834d0ef2 0x1134068428983ba)) (q (w 0x47e0a0811e858b 0x21a2086c0650219 0x28840a8810d02f6 0x1429a808f05fa) (w 0x1d32086c197091e 0x4340a0c70b0aa2 0x2c06e410d800a 0x3a06ec00503a2)))) (q (q (q (w 0x7c510821102aa 0x243406e808f0ff6 0x123c0cb810d05f2 0x19408440dd800a) (w 0x1734297410981ba 0x7ac198810902ce 0x8441d481df0eee 0x14d4007807d003e)) (q (w 0x21a203ec2f7000a 0x3417b800502d2 0x21a4002410980fa 0x54629d874a821b) (w 0x267c0b580ff0439 0x424067810d0bc2 0x43203ec07d055e 0x7e03e8089003e))) (q (q (w 0x7c06e80650125 0x18f4373401f85e2 0x24e0a8874c80fb 0x35c41440cf800a) (w 0x4c0ee8529001e 0x14d406782f109ee 0x4e0028869000a 0x6ac26f81b90699)) (q (w 0x4c04480e50422 0x7c002853505e2 0x12009c0050282 0x35e09c801f8282) (w 0xdd41e483a90125 0x3ec080878d001e 0x1429a80d701be 0x35e00f808f091e)))))) (q (q (q (q (q (w 0x42c0e780ab001d 0x14d438c82fb037e 0x13dc00f808f000a 0x68421a40ab819e) (w 0x1be435780f5058e 0x14d405580dd8e4e 0x35c00f8013000a 0x2ae0028869019e)) (q (w 0x17840df810b023d 0x24c06e871905f6 0x14d4055818b10d2 0x4e00f8013000a) (w 0x14434800b0125 0x7c03e8a0a803f 0x18a009c0130dce 0x1654514401f8706))) (q (q (w 0x14d410983dd0b02 0x13dc009844d000a 0x18042f6836680c7 0x18e009806300fb) (w 0xd8c39185410df9 0x160c49e8269052a 0x132c2fd83430f26 0x14d430081570bda)) (q (w 0x2ae0318013000a 0xf741c1804300bd 0x273a067c51b0b36 0x8040fe80d78f26) (w 0x5dc0f180430186 0x33c26883dd0706 0x4c29a844d0c02 0x1d2c2a0870b0156)))) (q (q (q (w 0x12031c00500c6 0xc22055c06304f2 0x58c1c784750972 0x1794055801308aa) (w 0x2ec51786d88187 0x3443e58269109a 0x30c22685950c02 0x2ac00980050a6a)) (q (w 0x1d1c2a5870a8177 0xe3c48784e68187 0x1f342d9838d07fa 0x7c424785950c02) (w 0x14d422a85e50176 0x18c009844d000a 0x95c29640638156 0x253205dc5d30f9e))) (q (q (w 0x180406880bb1482 0x113400285350b2a 0x18e05580630026 0x18c2ca86010f95) (w 0x14d4009844d0156 0x13ec3e54013800a 0x180429a859500fa 0x83416c85fa80c7)) (q (w 0xa42f684cb040e 0x10fc224838b07ba 0x160c02181bb0b76 0x18c074830f052a) (w 0xb02014c6010a6a 0x99c2ca847d04b2 0x1804238805f0f26 0xa600280130052))))) (q (q (q (q (w 0x10e399854f0e99 0x10a031c60512b5 0x4e00980050052 0xa639985550e15) (w 0x140a021c42714ad 0x4b423b40ab8442 0xd34170400d801a 0x4c38e40cf85d6)) (q (w 0x15641c3850e81bb 0x3a609586be81cb 0x3fe12682530a45 0x4261e283f711ed) (w 0x1ce2085c40711dd 0x2732086c0130256 0x129c46f411f8112 0x1d4c27080470806))) (q (q (w 0x115423a89f309c6 0x11e07780130e82 0x4ec4d083bb0659 0x1422a8a51050e) (w 0x12fc25d84390bca 0x282c07780e3008e 0x1794009874108aa 0x2d605a84c4808f)) (q (w 0x9b413782310191 0x27da039c00f00e6 0xc3404940c9808e 0x24e29a843504ce) (w 0x6ec039811904f1 0x1ce29a80930372 0xc44088892d0e95 0x1d0426080730616)))) (q (q (q (w 0x1b9c00285350026 0x832023c0c9008e 0xc5442e40738382 0x50406185410e96) (w 0x179400280470e16 0x11e009874108aa 0x8cc27589b30541 0x24e1a8837106da)) (q (w 0x1de03f8077001d 0x50402386550e71 0x15043a584f70052 0x1ce2014c0c30e16) (w 0x178c03840c3808e 0xa401b88410e96 0x37c07e80b5001e 0x73407488351352))) (q (q (w 0x11c39c812b05ca 0x3f40bf40298556 0x1392038c2ab020a 0x130c3e380a10572) (w 0x1d1c43884e1097a 0x3a410f80290bc2 0xecc15580470e72 0x61c4ac86d08053)) (q (w 0x29c3f4802b0e16 0x12b437c8103066a 0xd0c12e80e9094a 0x1ce4155812b05c6) (w 0x236c40c402b808e 0x2343a6891513d6 0x138436882810972 0x1394210895906c6)))))))) (q (q (q (q (q (q (q (w 0x286246812b0e16 0x1ce409580b512a9 0xa439980a1008e 0xb8c17283430056) (w 0x1ce4393812b0556 0x172c4754029808e 0x4a424689828057 0x29e15582e48143)) (q (w 0x1eb409585b50051 0xa602387390266 0x2d624581251315 0x173c3d680711069) (w 0x122c086884b106e 0x1ce409980290e82 0x14dc46c4029808e 0x9041ff858a8193))) (q (q (w 0x314025826481c7 0x64c3d1404b8182 0x3a64508a668183 0x23c2081c847125d) (w 0x234516410d8112 0x13344d64119874e 0x17d4243412d8756 0x16c09d4139893a)) (q (w 0x5461d283be8283 0x19c06c85c31209 0x55a0aac13d0552 0x20ac24341578c0a) (w 0x19f420f888e82c7 0x10c211889507aa 0x4040a44167910e 0x91412585228293)))) (q (q (q (w 0x3fe2f180ff06c6 0x1ca0b4ca050a01 0xa3404940738112 0x183a032c60500ca) (w 0x5c536409381fe 0x36606c81b081ff 0x42a0b5c3db0a09 0x1fac38c410b8912)) (q (w 0x13dc2ab822e82f7 0x6ae2e78648832f 0x5aa0d8c417001d 0x238420941c189a6) (w 0x7ae258871883bf 0x205a0f8c0470e6d 0x3c15988d508ba 0x12340508991103e))) (q (q (w 0xa2410840a18256 0x746175853503a2 0x262a0fec2eb0e31 0x1d7c00742018912) (w 0x162a100c8bd0402 0x24f4039810d023e 0x181c178829b0ad2 0x133c02f4073889a)) (q (w 0x43621981b480bf 0x47e2ae83a511e9 0x40a0d1c4b70345 0x133c40785fd0bae) (w 0x47c039860706a2 0x68a081c44d0912 0x1b4208fc3d707b6 0x444373870b0fba))))) (q (q (q (q (w 0x250c2ea81991096 0x40c17984cf101e 0x30c303848900e6 0x22dc38c40738e9a) (w 0x1cc10080c28207 0xd2408640738e66 0x68e01486e6821b 0xdac1aa884d1275)) (q (w 0xcec04188ba836b 0x158c071858b017e 0x67422785b90b6e 0x209c45b85b50052) (w 0xcdc19c82eb0c06 0x97c0f0833111d2 0xbac41487eb04c2 0x6d441440838556))) (q (q (w 0x20c1a886030962 0xbac39980730e9a 0x1d52041c7190556 0x150c1ee40e3863e) (w 0x1960c88064833b 0x1e620d8c8bd0361 0x6c60d8800f03ca 0x5c200cc0190e31)) (q (w 0xcfc1e5415f82be 0x3a0b8c3c90a62 0x23fa094c8ff0252 0x1c62092c129024a) (w 0xaf447a412990fe 0x13402a81708403 0x81e225851682e3 0x672109c4ad03bd)))) (q (q (q (w 0x62c25b419d856a 0xf6c1eb84e709de 0x8be19c87188443 0x4f2118c8770e31) (w 0x15744b7424181e2 0x92e2ae82c4848b 0x9361ed84d309fd 0xcaa129c5cb1075)) (q (w 0x18140f6425781d6 0xcf438c41ed82e6 0x6de0db871884b3 0x1c6212ec2d30e31) (w 0xb5c38c41c38386 0x99619b871884bf 0x1c62136c2d50e31 0x41c38c426f859a))) (q (q (w 0x3f607e8718820f 0x1c62082c1050e31 0xbdc38c42878bc2 0x6f60de87188513) (w 0x1c62146c2ed0e31 0xab438c42a185de 0x6fe0df87188557 0x1c620e2c1c50e31)) (q (w 0x1f9438c41c98392 0xabe19a8718855b 0x1c620c2c1850e31 0x1fa438c42b591a6) (w 0xb064b487188573 0x1c62162c93f0e31 0x280c38c405180a2 0xb2e45587188593)))))) (q (q (q (q (q (w 0x52a166c9230e31 0x54c38c414b856e 0x2de15b80b682a7 0x1c6200ec01d0e31) (w 0x56438c40cd819a 0x73e0e7871882b3 0x1c6215bc8350e31 0x2c38c402d805a)) (q (w 0x33e06787188017 0x1c62053c0a70e31 0xac38c40298052 0x1c603887188057) (w 0x1c620d1c1a30e31 0x6ac38c41d183a2 0x6d60da87188357 0x20420cbc1970e31))) (q (q (w 0x1fba167c37f0f36 0x54169c46d0b8e 0x122c1264015802e 0x154414181fa802f) (w 0x39627b80e483f7 0x8607b8021058d 0x17340e6840b0a19 0x6842ba85af0782)) (q (w 0x10bc13181f906ea 0x1b441081fb107a 0x153c1d985a70506 0x1bc120406d83d2) (w 0x1ae035835c83f7 0x16042dd83f10a19 0x17641b485308483 0x1354208859f0ba6)))) (q (q (q (w 0x211c2d2424d8756 0xaf4127816a84c7 0x5ae26784ef1286 0x167c20682df0bfd) (w 0xe9423f85d5090a 0x2ae11280aa8507 0x44445e81410239 0x93c141883707ba)) (q (w 0x245409581aa823b 0x57e0af81748283 0x133c0b983f3093d 0x180c147836a82e7) (w 0xd841a1825e82eb 0x436179810c8357 0x1672112c05707dd 0x1e4c2fc428f8c06))) (q (q (w 0x61645e8184858f 0x9b216ac601129d 0x122c48a42d7838a 0xdd40d082d285b3) (w 0xb4e07885090a16 0x148216fc0f507c1 0x17401e88b10a76 0x11a409d85c3007e)) (q (w 0x3bc04a87b50226 0x178c1ea867d0836 0x2560e4826c80bb 0x11ac1ef80ef0f69) (w 0x1f8c13641c988d2 0xb3e07b82ce85d7 0x1c2a0aac0ed02a9 0x1240fb42ed85fa))))) (q (q (q (q (w 0x743854049807a 0x7de29c8404803b 0xe8a177c4ad0df1 0x83438542f7874a) (w 0x6fe0df870a841b 0x1382164c12b0591 0x3340a942f985de 0x1e438540cd8c0a)) (q (w 0x31420c80a880f3 0x64c10b82970262 0x160c2db407f80fe 0x316104870a8153) (w 0x4c632a83a5081d 0x54e2fc878307e9 0xb2a104c2f31485 0x122c0f642178256))) (q (q (w 0x95c12386b683db 0x4dc1b2803b06c2 0x91e0758327027a 0x96404c80d502bd) (w 0xb7429940d58432 0x13342cb83ab090e 0x28dc454877a82bf 0x41c04a4257864a)) (q (w 0xa5e3008774812b 0x522165c5690e15 0x61c4954149830e 0x81e25a820685bb) (w 0x5aa141c4d50505 0x122c0b9416b8912 0x5d61a9817482e7 0x33a147c353051d)))) (q (q (q (w 0x117400640cf8236 0x1c61508070801b 0x1fa02fc60100bd 0x123408c40098012) (w 0x46626d816c80ff 0x520b6c8bd0361 0x13cc12d401581de 0x6c6148870a81df)) (q (w 0x1c2a12dc2930e15 0x6e43854291852a 0x6de0db870a8373 0x1c2a149c29b0e15) (w 0x159c38542958aca 0xa862af870a8537 0x1c2a17dc5610e15 0xa2438542f185e2))) (q (q (w 0xa7614e870a8513 0x1c2a145c28b0e15 0x22c38541ff83fe 0x23e047870a8117) (w 0x1c2a042c0850e15 0x6f438540818102 0xbd617a870a837b 0x1c2a146c28d0e15)) (q (w 0x76438541d783ae 0x7760ee870a83b3 0x1c2a0ddc1bb0e15 0x76c38540898112) (w 0x816102870a83b7 0x1c2a101c2030e15 0x7a40f3420b8416 0xbf60f4857283cf))))))) (q (q (q (q (q (q (w 0x84a0f4c1e90ae1 0x774297421381da 0xc2e0ed800e8613 0x50e0a181450419) (w 0x1d1a086c3510219 0xea44c34145903a 0x21404d430d83ba 0x544174409b85ea)) (q (w 0x14bc2ed88bd061f 0x312188c0c3074a 0x5443c982db0372 0x1d6c14641518112) (w 0x54417482e10222 0x17641cf86e70bb6 0xc4406183a50a5e 0x225c01e8a2282a3))) (q (q (w 0xb6e17a8a1e807b 0xf44fe831f035d 0x6b4428876304a2 0x233c26b403d8bc6) (w 0x13cc0ef84ab094e 0x38405941af8bc6 0x4f42e282a700c2 0x3e4393813712a2)) (q (w 0x1d02059c5e30266 0x38617881671012 0x69411380930c69 0x24e2e289d90586) (w 0x18dc00382a70349 0x1904049851c834b 0x1c9c071803d034a 0x444033806101c2)))) (q (q (q (w 0x4cc07c8137027a 0xf605986f90bc6 0xf200dc0150035 0xb4137403d86b2) (w 0xc9c0d9824680cf 0x175c0b1409381d6 0x2ce502868f0cba 0x386148828b0439)) (q (w 0xf2a075c1db1231 0x20a20b1c08f0596 0x28aa0d2c1dd05e2 0x6244e9881f009e) (w 0xb9a027c12b05e6 0x79a0d9c1db025e 0xacc23782e306ae 0x23c03d800f11aa))) (q (q (w 0x1ee095814d010e 0x2542043c8510e75 0xfec05f414d8546 0xa7410583cd00a6) (w 0x2fe22383d70596 0xd841a1814d05c5 0x2fe05f819e829b 0x1a3a0cfc29d0419)) (q (w 0x21a093c12703b6 0x13740d8820d0536 0x7340eb838f005e 0x49c34784830cba) (w 0xbe176812b00f6 0x3aa043c3510309 0x6f413740eb8efa 0x77404d4127820a))))) (q (q (q (q (w 0xb9405c820a8137 0x75c10e40b985ce 0x1afc3c982b105ce 0x1460df8050830b) (w 0x22123c54b0f75 0xacc32e4009812e 0x2e406240978246 0xb8408a8204818b)) (q (w 0x206040819e840b 0x46c0f581b505c1 0x79a0cfc35103fa 0xa6406b84dd00aa) (w 0xdac0ba829311d2 0x75c067405586a2 0x1f62067c26502f6 0x35e0d480f5095a))) (q (q (w 0x24ca0bac2f100a9 0x13cc0fb80a3077a 0x4ac1d882548147 0x5ee269845b0a02) (w 0x6320dac1a10405 0x3c44b386d106a2 0x6ca0c6c6e702ea 0x30c0f5c35105e2)) (q (w 0x94600c81a28407 0x43206bc74701ae 0x1b9c07a83e1063a 0x35c02c84ed0346) (w 0x1be417787330406 0x17e42ca81e680b3 0x4ac32e85d7051e 0xf92086c3510412)))) (q (q (q (w 0x16ec1ee858309a6 0xa7c22781e3087a 0x78e2b189670da2 0x63628a82230319) (w 0x6343a5855d0769 0x1d1c06b81a90df2 0xecc04180f103c6 0xad206bc1330186)) (q (w 0x1ccc0fd819f09da 0x76409f40d781ae 0x1c40a0413f8542 0x16dc2b780e080e3) (w 0x21bc27a40e18b66 0x5062458017052e 0xa542c182910b75 0x1be435782de831b))) (q (q (w 0x293c06c83c2833f 0x234411580a3021e 0x218c11b87b7120e 0x88206cc7330e8e) (w 0x72c007410f887e 0x5ec25b41cb8d72 0xe9c3be897d070a 0x12241658163011e)) (q (w 0x58e0c580b5089a 0xf74477859b086d 0x5ee4a384b50966 0x62c4f241d9899e) (w 0x122c08786f907ba 0x1f0c06180f901ea 0x3443e580ba821f 0x5cc1ee40bb8b2a)))))) (q (q (q (q (q (w 0x3e409b40d18382 0xe2412941e38dce 0x3420e3c587038e 0x5c1ee40d183da) (w 0x15ba0b9c17303da 0x10fc2cd85b90152 0x11242c285b68153 0x4bc11289e283db)) (q (w 0x10542b781c7001e 0x17542eb805f0b0a 0x1124267880f001a 0x55c1a882d507ba) (w 0x8f402580e0801b 0xd2c1a68295047e 0x114440083710436 0x1be403586d10332))) (q (q (w 0x12e14982f1015a 0x17f41d285d704c5 0xd441dc82f1101e 0x249c379406b899e) (w 0xa141a187810366 0x2b617a86cd10ca 0x1e603c8085001d 0x38611a823b0419)) (q (w 0x8e426c80530179 0x22c12d820d0416 0x2e40dc830a80a7 0x48c07e82b68117) (w 0xb34082830a8173 0x2e63c280b9056e 0x65405ec6150451 0x4163ad86d881fb)))) (q (q (q (w 0x48e38d81670db1 0xa340ed812f014d 0x108c33c8228814f 0x12e424982bb0686) (w 0x10c215891709ca 0x4ac097c7330e9a 0x55e3a086090e4e 0x30a0cac0470e69)) (q (w 0x8cc106415782ae 0xb040078085024e 0xa1c0ac856b02ba 0x29c05c8219036e) (w 0x1e1409582170592 0x2e60ab8028810b 0x4bc093c11103c5 0x299c05e41238246))) (q (q (w 0xcac20f8117002a 0x52c44a8137027a 0x1cac38f873f0dbe 0x30c05c86090246) (w 0x1ccc0b381a28173 0x48e13983d4817b 0x2e605c80bd0e81 0xa5444880a30e8d)) (q (w 0x6e401a820d06ea 0x1e40078101013a 0x169c17181b30566 0xbd409581850522) (w 0x61c14a8052806b 0x9c446186d10e8e 0xc7c44384230ef6 0xd41a1836106c6))))) (q (q (q (q (w 0x10c531874b0df2 0xbd40958185043e 0x1d2c2f187330186 0xd613380b90052) (w 0x14e39981670dcd 0xd63a08727006a 0x62c1a186af06c1 0x4ac2ee814f05c6)) (q (w 0x122c26782d905ea 0xd9204ec0b500f2 0x12a429e80a38246 0xf842e282a507ce) (w 0xc9c07a895107d2 0x27406140b98bc6 0x289a07ac727006a 0x114c4f1412385ea))) (q (q (w 0x4dc1db811108da 0xf407c838f027a 0xc6c07a803d8dce 0x24c37c40f5806a) (w 0x3d43a540938dce 0x3d639987270186 0x1f4200bc0170109 0x2254533825f083e)) (q (w 0xd841b2834304fa 0x2163a686e7051a 0x5540d080670df1 0x1d1c43184f3079e) (w 0x1b9c053828d003a 0xc6c00b8085063a 0x3d401a80c30e96 0x4ec08b8496802f)))) (q (q (q (w 0x194444a841f027a 0x142033c34714ce 0x146053828d005a 0x5e39980170e4d) (w 0xd404e803d0e95 0xf6061873304ce 0x2392033c34500cd 0x7dc15483bd08ae)) (q (w 0x1d1c43180df09e6 0xc7400e826f01b2 0x178c033836106c6 0x6dc0d1874b0e66) (w 0x169c02f828d043e 0xf400b803504ce 0xf7421f8976802f 0x180414a81bf0482))) (q (q (w 0x1c9c00b80c2806b 0xf60d880c6802f 0x1b4421684b90929 0x6c42eb820d0012) (w 0x1e40c282e30372 0x25c0958a05001e 0xbb43a0835103d6 0x2892004c733002e)) (q (w 0x25c095800f00f2 0x19e0c482ed03d6 0x2600480530e81 0x14e0c2808b0419) (w 0x19415d89610df1 0x1b9c267835105e2 0xdca032c60501a2 0x18140c8822f007a))))))))) (q (q (q (q (q (q (q (q (w 0x194004403d8512 0x12c3734065802e 0x240b980650c0a 0x40c00b404b802e) (w 0x2140258072810b 0x2426780650b4e 0x23f2004c0c3002e 0x404079800f0972)) (q (w 0x140200bc48d01f6 0x1efc30684530972 0x1c7c39280170dda 0x404075800e802f) (w 0x123417a807b01f6 0x12e0048a630df2 0x532032c1870159 0x1cfc03286f3064e))) (q (q (w 0x1ec09580170096 0x1234047812305ea 0x2fc47740178012 0x6ec045889f01f6) (w 0x5c16582910286 0x48c03d818512f6 0x123404782f50256 0x109445340178012)) (q (w 0xd1412b80a28097 0x12c33c8229068e 0x1942032c88710fa 0x5430a807504e2) (w 0x225409e832b022e 0x2dc042c0e30eb6 0x44a051c0650dca 0x21f409e867d002a)))) (q (q (q (w 0x3c408288870096 0x9c432640ad8db2 0x225408b811300ea 0x1b9c078808480eb) (w 0x2439380858766 0x24a00bc09d002e 0x21205bc60103b2 0x5e3938009002e)) (q (w 0x1134277822102c5 0x133c30089470912 0x2fe0328736810b 0x147200bc0170185) (w 0x31e27980ef073a 0x144177805d09c9 0x191433a80c70e8e 0x221c02586790cfa))) (q (q (w 0xecc3a081a310fa 0x1d2c00280170012 0x3462f1874a80a3 0x22f435f405180a2) (w 0x36608d82b9058a 0x214c5338639035d 0xd841b283450156 0x13cc46784c7110e)) (q (w 0x239423180c88157 0x77c23281288193 0xc1c1b185c90192 0xc741cb83030602) (w 0x13cc26388cf0156 0xa340b080d90e8e 0x172055c1a3110e 0x139426181790232))))) (q (q (q (q (w 0x3b4109860d128a 0x221c05586f905de 0x241d987410346 0x3443a58051002e) (w 0x26e2028c0c30e4e 0x22e202ec4cf00e2 0xa6c0e783d30b4a 0xa3417081d7099e)) (q (w 0x5c0d140718236 0x1c408a820c8157 0x224146829b003a 0x163c0a24071837a) (w 0x19dc32080c703a6 0x3bc2638617000e 0x225400880710e8e 0x178c053836f001e))) (q (q (w 0x133c00283b30e96 0xbaa003c5a70912 0x143428583750bb6 0x1c0554011850e) (w 0x1c9c00b80510012 0x1c602e86e4800f 0x5fc53d80810335 0x113416589010212)) (q (w 0xa341b781b7031a 0x251c0b5811b00be 0x1c4042844d0c02 0x2400b8489099e) (w 0x133c300817a80e3 0x6dc040800e810b 0x17c146836f0336 0x212a040c4cf014e)))) (q (q (q (w 0x4dc235811108a6 0x202044c6f901da 0xb2c300816b010a 0x1c03881330e9a) (w 0x14400b80090912 0x8140eb82ae800f 0x46c14d81bf003a 0x1c0614051851a)) (q (w 0x1c0288278800f 0x6aa028c009002e 0x744a2831d0222 0x14414682790df2) (w 0x1c9c00b80070156 0x12c44383ea800f 0x6c40a140178eb6 0x28403d81850116))) (q (q (w 0x23c04b848d0256 0x5400b405185e2 0x1b9c078887d027a 0xb4a038c74d002b) (w 0xb8c17f80e10ba2 0x4f4088805b030a 0x1c40a586df026e 0xa6c02882f106a2)) (q (w 0x1cf2028c009000e 0x5a425c82f9005e 0x23c033848d140a 0xbe00383510012) (w 0x77c16788cf0735 0x4dc44a811709e6 0x178c10880f10e8e 0xbc3a086e70e96)))))) (q (q (q (q (q (w 0xe84035402f80a2 0x2401786050772 0x17fa017c0c3000e 0x178c30684b911f6) (w 0x1d043a587470df2 0x74413785cb020e 0x740de8231039a 0x46c067808705c2)) (q (w 0x1c017828906a2 0xf408f806a803b 0xbc004801d0c0a 0x4da00ec0c3000e) (w 0x14a017c2c30722 0xbc404780970256 0x30c14982cb0dce 0xf6003801d0012))) (q (q (w 0xc7401e80f1005d 0x180c1a882f102ea 0x20a017c007003a 0x7401783b30b4e) (w 0x7c2003c009000e 0x153c218400980ca 0x31200ec71b0e4a 0x77409582f50136)) (q (w 0xbe01884f705a2 0xbc01ec0650dc9 0x9a40da850680a3 0x108c02183630d36) (w 0x1cc43a283791122 0x1e41a1821f00ca 0xbd423782e7030a 0x14401e88670256)))) (q (q (q (w 0x1463a0800703ba 0x176c39085450271 0xb6c01782e70f32 0x1b643b4842b0256) (w 0x14438d87250e3e 0x1d32028c00703ba 0x1c7a029c74100ca 0x144029871b02ce)) (q (w 0x31417a803c80a3 0x2014058878b00ae 0xf60ee84f70062 0xf44338005017d) (w 0x59c399403d832a 0x1cd423c873e80af 0x7401e80570e56 0x1b9a00ec00700a2))) (q (q (w 0x18407e402f805e 0x225409e81370656 0x153c00d803d81e2 0xc4402838f0e9a) (w 0x1c017873303ba 0xbe04e86e68037 0xbc3a382cf0079 0xc63a6801d0036)) (q (w 0x6b409e8075026d 0x38c018872d059e 0x7400d802f01e2 0xf7200dc0c30e4e) (w 0x123448182830f12 0x761d282fb011e 0xc3a017c0a30dbd 0x176c01780f10fc2))))) (q (q (q (q (w 0xbec1d981dd0612 0x1c7a017c01d074a 0x740178725015a 0x1d0200ec0070036) (w 0x26393801d0012 0x80422e8171001d 0x93c1d282f7106e 0xbec061801d8912)) (q (w 0x26004801b000e 0x16540ee851305b5 0x2437380070542 0x6c02b87408037) (w 0x16540ee82448037 0x30c00380090036 0x2ec20884f48037 0x1804267894d0ba6))) (q (q (w 0xa440f6402f80fa 0x174c2fb82c70d76 0xa842ca81dd0a5a 0x1c004801b0c02) (w 0x82409382e68013 0x1c1a882f103ba 0x72004c0c30012 0x24014401b85f6)) (q (w 0x1f1c0e182ee803b 0xb843a087330f26 0xa340ee846f02da 0x1c00e84910236) (w 0x54200ec0090e9a 0x1c00e82fb03ba 0x874155825c803b 0x6fc143813f02ca)))) (q (q (q (w 0xc615084f7032e 0x17340de82050559 0x11bc053852d001e 0xa8408d828d03ba) (w 0x24003801d0b2a 0x674007401d8186 0x39409f894b043a 0x65c0df8287003e)) (q (w 0x7e18682a109ee 0x2a01ec11b0349 0x1e4a028c0070012 0xb94170802d01aa) (w 0x46c14681dd014e 0x24dc37c86d1031e 0x218c0d1874702aa 0x144433874d0e66))) (q (q (w 0x1c004801d0036 0x7fc018401b8186 0x1f40528035003e 0x18040a980dc803f) (w 0x24041ee84490176 0x1f4300802f003e 0x1c00d85950542 0x2401e801d0012)) (q (w 0xc8c1b04007800e 0x280406d400986c6 0x5e46280168037 0x59200ec0530e4d) (w 0x64c0a380df0f82 0xbfc03b82a30ba2 0xbcc04b865d0da2 0x1b9c03683510256))))))) (q (q (q (q (q (q (w 0x1c13d81670e8e 0x7400381e90e66 0x741a88168803f 0x304361402d803e) (w 0x123409582f3009e 0xb425c87d30c1a 0x5a00ec01f003a 0x1c00e86e710fa)) (q (w 0x11ca00bc74b0186 0x5c3a6401d81ce 0x81c0b740178e82 0x1d1c03686d10292) (w 0x1ccc05c827b0df2 0x1e0437c401f83d2 0x7c3be88ef013e 0x203c39382810916))) (q (q (w 0x17542e785d908b6 0x133c4dc82d90256 0x7e00b8007016a 0x17fc174826103cd) (w 0x3e400d402d844a 0x1c9c00382810dce 0x26c40114031803e 0x6642208885117a)) (q (w 0x1b442f782bb0bfa 0x3c44b3880f06a2 0x70426780070dce 0x7c01880170c0a) (w 0x5e061874b0e9a 0x2ca00fc0f10035 0x194393802386a2 0x79400740318256)))) (q (q (q (w 0xbcc04b868f05ba 0x183439386d10df2 0xc425c80650fa6 0xc609580170e82) (w 0x1ada011c12b0045 0xc400a403588ce 0x6e140801a802b 0x563a680150e81)) (q (w 0xf7404f86af1111 0x4ac011897b0e4e 0x1c24584cf025a 0x133c00b848b024a) (w 0x12643994023802a 0x175415d82f70222 0x1814267880f06a2 0x1b9c07c801b0e4e))) (q (q (w 0x8c0038015002e 0xa400ac0c30e9a 0x1984353857e802f 0x8b410a832f098e) (w 0x16343b285ad07c6 0xd8c1a183010bfe 0x178c14085511112 0x8e05780da8037)) (q (w 0x21f4025888709f9 0x1c00b87410dce 0x5c245805c802f 0x89c3d74029802a) (w 0x231444a83630602 0x1ccc45685530942 0xa041ac81a30e96 0xf606687268063))))) (q (q (q (q (w 0x12e143825905ad 0x1c00a80310079 0x42c1d1404f802e 0x14626785d50bda) (w 0x1c393801b0e95 0x13c0b5860500a2 0x58400b84cf002a 0xd8c02482488037)) (q (w 0x1c9c14087ff1492 0x9342108a7b00c6 0x1bc3a382fd113a 0x15440d187330016) (w 0x6c0038515099e 0xf72024c015002e 0x1224203824f0506 0x5c267801b0092))) (q (q (w 0x1be414080228037 0x543738007007a 0x8e00d8029002e 0xf637c84ed0e65) (w 0x6c01480070dce 0x944cc826c8037 0xf1c026800f004e 0x1c9c274828107ee)) (q (w 0xf4422e82bd07ba 0xa0c3028429106e 0x5ac1d282f7049e 0x54011801b0912) (w 0x3e00b84cf000e 0x1c9a00dc4ed0df1 0x8e00380150062 0x7541b1820f0491)))) (q (q (q (w 0x191402285150e4e 0x4ec09e8045092e 0x63c04880330f56 0x3c3738023007a) (w 0x1c00b85510052 0x44407680688047 0x1eac0d1813b027a 0x8c1ac81910332)) (q (w 0xa40038017002a 0x17540164023801e 0x96267884b106e 0x299a013c0290dcd) (w 0xd8c4508873044e 0xcc39386d11112 0x92014c551031e 0x3b408d81370222))) (q (q (w 0xa041b183430df2 0x9c01484890e4e 0x5400b800f0046 0xe9408e400f800e) (w 0x8c24484cf001e 0x8c2007c017004e 0x21c49a85cb04ca 0x133c0fe811b101e)) (q (w 0x5c00780150c0a 0x126c39c400f8e9a 0x1d2200bc007001e 0x142a0883f0016) (w 0x5400780170e6e 0x108c33c400f800e 0xe0200ac8870086 0x1164065846d0902)))))) (q (q (q (q (q (w 0x27cc09084670006 0x19ac317817d008a 0x12042558380802f 0x116400e82a708da) (w 0x1d2a001c00301ce 0x60425c801d8262 0x8e30a87af0082 0x69c07b80ff0fd9)) (q (w 0x5400b8022804b 0x148c3a54017808e 0x12e426181310b26 0xec01f80390302) (w 0x1ccc246801703f2 0x194c359800f0b4e 0x18cc3c0888702b6 0x5400180250c2a))) (q (q (w 0x19ac1a283470ca2 0x1d04061800714ce 0x5c00081d48047 0x25d200bc6430ca2) (w 0xf7422981770ede 0x68415f840108da 0x27cc0f989cb0702 0x5f401d897b09c2)) (q (w 0x152c2aa800f0222 0x484000848d000e 0x138c4e584090302 0x5c00e84b909c2) (w 0x221c399815b091a 0x3c531800306ca 0x299c335862f0ca6 0xd141a386510c66)))) (q (q (q (w 0x1c2aa8541008e 0x601187410186 0xafc4f9838108d9 0x91c0fa84b9034e) (w 0x1ccc2468017003a 0x54001815b001e 0xc9c4438a670cd6 0x1944319800706ca)) (q (w 0x1cca00bc345068e 0x1a00ec0070aaa 0x26fc3a540238d12 0x9e00e8023004b) (w 0x178c3a080c3002e 0x1b9c00780010b7a 0xc941b240018346 0x30a000c0010346))) (q (q (w 0x150400e8023004a 0x7600f8006802f 0x46c17480951179 0x7e14380c30df2) (w 0x73400f80190e81 0x36c057822703ea 0x740038365063a 0x3c0038001002e)) (q (w 0xccc02c40018686 0x7944af8055091a 0x82450282f303c2 0x1c3738727021a) (w 0x3c2d387390c46 0x9a00bc741008e 0x6600780070a82 0x169c31180d70e4d))))) (q (q (q (q (w 0x5c3a08007001e 0x61a18001002f 0x761a3803514cd 0x175416c80e90dcd) (w 0x1c30084cf0bf6 0x30c0008343001e 0xa641d9800c8047 0x169c003872700e6)) (q (w 0x21842fe8595001e 0xd0c30084cf001b 0x8c009800f0e72 0x133c43040238002) (w 0x8c10f87390c02 0x3c1a180010026 0x8e00b800186c6 0x4012c3510e4d))) (q (q (w 0x9400b40238046 0x3c300800c802f 0x3639c8025099e 0x60118001000a) (w 0x1d1c011c9bf0e65 0x1c2a58555001e 0x6600c80c2804b 0x2d40e540018002)) (q (w 0xd1400a8650804f 0x4ac2468a2c8053 0xdc39986e7011a 0x299c00e80291142) (w 0xd6c01086f90da2 0x298c13a826b04fe 0x2600a8008803b 0x1fc51c4015800e)))) (q (q (q (w 0x228437340218256 0x19342b1844f0042 0xd8400a831f0e66 0x298c00e86f90da2) (w 0x9ac13a827f0e82 0x8600780070002 0xa60d1827501d1 0xb626181ef0305)) (q (w 0x147c27285c30391 0xb433e85930956 0xc84182801f039a 0x221c45086ad0c9a) (w 0xd8418e84f90b4e 0x68c2f181670052 0x413a826b0e96 0x1c00787410042))) (q (q (w 0x2641778010803f 0x1b4405e82430ac6 0xd842c181c5063a 0x1d0400f83430f26) (w 0x413f8269001e 0x4600b8021000e 0x1714152837d04ed 0x7e0d488750d46)) (q (w 0x56c0168a6f0cf1 0x540018633110e 0xc7c1ad8a630007 0x7c51b8671026a) (w 0x1c135800f0b4e 0x1d0412887470002 0x1ce400b8011000e 0x22002c019000a)))))))) (q (q (q (q (w 0x3c011800b003a 0x30c00380050002 0xc7c1ad80028013 0x7c09a866f146e) (w 0x169c0048a630e8e 0x4003826b001e 0x1d04004800704a2 0x940614003802e)) (q (w 0xe00180050013 0x1b440a080d30125 0x29ec0cf4005899e 0x9a40548005094a) (w 0x4003827f0c02 0x16001800f00be 0x3c0028027016d 0x12a002c7470006))) (q (q (w 0x1ccc00d863f01be 0x160c22885bb0ac6 0x46c3a386d10346 0x3c001860104d2) (w 0x14000800704fe 0x16001800f00be 0x1401785570e8d 0x160618003001e)) (q (w 0x1d2c042827b0e65 0x169c00f83270df2 0x15bc2bc400b84d6 0x4627c83b303ee) (w 0x12244a384a50111 0x11440088733010a 0x2c3a586d10346 0x9fc007860104d2)))) (q (q (w 0x133c0028001000e 0x37c015400b8006 0xf7431f823b02be 0x11440f686e70b6e) (w 0x1b443c982d9021e 0x17f43ae87330ba6 0x165403e824b129a 0x180413484cf0016)) (q (w 0x1c13f800f0006 0x606180050002 0xe00180130019 0x42a080090e95) (w 0x70006 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h15 h16 h28 h44 h60 h62 h64 h81 h91 h106 h126 h127 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u127 (R u121 (R u91 Z3038 91) 121) 127)
  have u124 := (R u60 Z3052 60)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4013 u62 62) u126 126)
  have u33 := (R (R Z4099 u62 62) u126 126)
  have u97 := (R (R Z4100 u62 62) u126 126)
  have u42 := (R (R (R Z4122 u62 62) u106 106) u126 126)
  have u53 := (R (R Z4158 u62 62) u126 126)
  have u117 := (R (R Z4159 u62 62) u126 126)
  have u58 := (R u60 (R u57 (R u42 Z2949 42) 57) 60)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2074183 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1026,Z1958,(R u127 Z3298 127)⟩,⟨Z179,Z1200,(R Z2219 u123 123),Z3668⟩,⟨Z496,(R u21 Z1449 21),(R (R Z2562 u58 58) u178 178),Z4024⟩,⟨(R (R (R u15 Z746 15) u16 16) u143 143),(R Z1735 u33 33),Z2791,(R (R (R u15 Z746 15) u16 16) u143 143)⟩⟩,⟨⟨(R u1 Z45 1),(R u21 Z1077 21),Z2011,Z3375⟩,⟨Z292,Z1231,(R u101 Z2311 101),Z3810⟩,⟨(R Z536 u27 27),Z1503,(R Z2618 u179 179),Z4071⟩,⟨Z883,Z1796,(R u127 Z2850 127),Z883⟩⟩,⟨⟨(R u1 Z100 1),(R u85 Z1112 85),Z2046,Z3500⟩,⟨Z403,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u15 Z2389 15),Z3895⟩,⟨Z596,(R Z1551 u126 126),(R u60 Z2656 60),(R (R Z4139 u62 62) u126 126)⟩,⟨Z925,(R (R Z1843 u44 44) u164 164),(R u57 Z2925 57),Z925⟩⟩,⟨⟨Z150,(R u85 Z1168 85),(R (R Z2112 u97 97) u106 106),Z3602⟩,⟨Z460,(R (R u91 Z1389 91) u123 123),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3932⟩,⟨Z671,(R (R (R (R Z1629 u16 16) u28 28) u64 64) u160 160),Z2683,Z671⟩,⟨(R u91 Z979 91),(R u37 Z1907 37),(R u121 Z2981 121),(R u91 Z979 91)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1039,(R u37 Z1962 37),(R (R Z3316 u124 124) u126 126)⟩,⟨Z183,Z1213,Z2254,Z3691⟩,⟨(R Z507 u106 106),(R u21 Z1458 21),Z2588,Z4030⟩,⟨Z815,Z1757,(R (R Z2803 u117 117) u126 126),Z815⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1082 21),Z2025,Z3390⟩,⟨(R (R Z352 u69 69) u79 79),(R (R Z1256 u17 17) u27 27),(R u42 Z2336 42),Z3816⟩,⟨Z547,Z1514,Z2639,Z4104⟩,⟨Z898,Z1801,Z2875,Z898⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1132 21),Z2051,Z3517⟩,⟨(R u1 Z408 1),Z1325,Z2409,Z3903⟩,⟨Z613,(R (R Z1575 u27 27) u63 63),(R u60 Z2661 60),Z4150⟩,⟨Z929,Z1868,(R (R (R u57 Z2929 57) u58 58) u185 185),Z929⟩⟩,⟨⟨Z158,Z1182,(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z3632⟩,⟨Z470,(R (R u91 Z1393 91) u123 123),Z2483,Z3943⟩,⟨Z689,Z1653,Z2692,Z689⟩,⟨Z989,(R u37 Z1911 37),(R u57 Z3124 57),Z989⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1046 21),(R u37 Z1972 37),Z3321⟩,⟨Z192,Z1219,(R (R Z2275 u106 106) u124 124),Z3743⟩,⟨Z512,(R Z1470 u157 157),Z2592,Z4041⟩,⟨Z819,Z1770,Z2813,Z819⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1103 85),Z2031,Z3445⟩,⟨Z372,(R u121 (R u91 Z1274 91) 121),(R Z2353 u62 62),Z3824⟩,⟨(R Z560 u79 79),Z1527,(R Z2645 u123 123),Z4110⟩,⟨(R Z904 u17 17),(R Z1814 u97 97),(R (R Z2885 u64 64) u184 184),(R Z904 u17 17)⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1142 21),Z2057,Z3524⟩,⟨(R u65 Z440 65),Z1337,(R u127 Z2416 127),(R (R Z3916 u62 62) u126 126)⟩,⟨Z617,(R u127 (R u91 Z1586 91) 127),(R u60 Z2665 60),Z617⟩,⟨Z946,(R u37 Z1875 37),(R u121 Z2934 121),Z946⟩⟩,⟨⟨Z162,Z1190,Z2170,Z3641⟩,⟨(R u42 Z475 42),(R u91 Z1425 91),Z2487,Z3951⟩,⟨Z718,Z1657,(R Z2698 u124 124),Z718⟩,⟨Z1001,(R u101 Z1932 101),(R u121 Z3150 121),Z1001⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u85 Z1062 85),(R u101 Z1988 101),Z3328⟩,⟨Z287,Z1223,(R u37 Z2287 37),Z3756⟩,⟨(R u15 Z519 15),(R u85 Z1488 85),Z2610,(R (R Z4048 u62 62) u126 126)⟩,⟨Z823,Z1782,Z2839,Z823⟩⟩,⟨⟨(R u1 Z89 1),(R u85 Z1108 85),Z2035,Z3491⟩,⟨Z384,Z1293,Z2382,Z3868⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1538,Z2650,(R (R Z4131 u62 62) u126 126)⟩,⟨Z921,Z1825,Z2910,Z921⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1157 85),(R u57 (R u42 Z2074 42) 57),Z3560⟩,⟨(R u65 Z447 65),(R u91 Z1372 91),Z2435,Z3925⟩,⟨(R u15 Z634 15),Z1606,Z2676,(R u15 Z634 15)⟩,⟨Z969,(R u101 Z1891 101),(R u121 Z2942 121),Z969⟩⟩,⟨⟨Z175,Z1195,(R (R Z2194 u44 44) u171 171),Z3661⟩,⟨Z480,Z1432,Z2541,(R (R Z3959 u62 62) u126 126)⟩,⟨(R u15 Z737 15),(R u42 Z1726 42),Z2766,(R u15 Z737 15)⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1937 101),(R u127 (R Z3259 u123 123) 127),(R (R Z1014 u28 28) u148 148)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1036,(R u37 Z1959 37),(R u127 Z3299 127)⟩,⟨Z180,Z1201,(R Z2220 u123 123),Z3670⟩,⟨Z497,(R u21 Z1452 21),(R (R Z2563 u58 58) u178 178),Z4025⟩,⟨(R (R (R u15 Z748 15) u16 16) u143 143),Z1750,Z2792,(R (R (R u15 Z748 15) u16 16) u143 143)⟩⟩,⟨⟨(R u65 Z62 65),(R u21 Z1078 21),Z2016,Z3380⟩,⟨(R Z297 u69 69),Z1235,(R u101 Z2320 101),Z3811⟩,⟨(R u91 Z541 91),Z1506,(R Z2619 u179 179),Z4072⟩,⟨Z894,Z1797,Z2851,Z894⟩⟩,⟨⟨(R u1 Z101 1),Z1128,Z2048,Z3501⟩,⟨Z404,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u15 Z2391 15),Z3896⟩,⟨Z602,Z1553,(R u60 Z2658 60),Z4141⟩,⟨Z926,(R (R Z1844 u44 44) u164 164),(R u57 Z2926 57),Z926⟩⟩,⟨⟨Z151,(R u85 Z1170 85),(R u42 Z2122 42),Z3604⟩,⟨(R u42 Z463 42),(R (R u91 Z1390 91) u123 123),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3933⟩,⟨Z677,(R (R (R (R Z1631 u16 16) u28 28) u64 64) u160 160),Z2685,Z677⟩,⟨(R u91 Z980 91),(R u37 Z1908 37),(R u60 (R u57 Z3001 57) 60),(R u91 Z980 91)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1040,(R u37 Z1969 37),Z3317⟩,⟨Z184,Z1215,Z2256,Z3694⟩,⟨(R Z508 u106 106),(R u21 Z1462 21),Z2589,(R (R Z4032 u62 62) u126 126)⟩,⟨Z816,(R (R Z1760 u97 97) u106 106),(R (R Z2804 u117 117) u126 126),Z816⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1083 21),Z2028,Z3412⟩,⟨Z354,(R u121 (R u91 Z1265 91) 121),(R u42 Z2340 42),Z3817⟩,⟨(R u91 Z548 91),Z1517,(R Z2641 u123 123),Z4105⟩,⟨Z899,Z1808,(R (R Z2880 u64 64) u184 184),Z899⟩⟩,⟨⟨(R u65 Z115 65),(R u21 Z1133 21),Z2052,Z3519⟩,⟨(R u1 Z420 1),Z1326,(R u127 Z2411 127),Z3906⟩,⟨Z614,(R u91 Z1580 91),(R u60 Z2662 60),(R (R Z4152 u62 62) u126 126)⟩,⟨(R Z932 u81 81),Z1869,(R u121 Z2931 121),(R Z932 u81 81)⟩⟩,⟨⟨Z159,Z1187,(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),Z3635⟩,⟨Z471,(R u91 Z1421 91),Z2484,Z3944⟩,⟨(R (R Z692 u16 16) u142 142),Z1654,(R Z2694 u124 124),(R (R Z692 u16 16) u142 142)⟩,⟨Z990,(R u37 Z1912 37),(R (R (R Z3129 u53 53) u62 62) u63 63),Z990⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1050 21),(R u37 Z1973 37),Z3322⟩,⟨Z193,Z1220,(R u37 Z2278 37),Z3746⟩,⟨(R u15 Z513 15),(R u85 Z1475 85),Z2593,Z4042⟩,⟨Z820,Z1771,(R (R Z2830 u53 53) u63 63),Z820⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1104 85),Z2032,Z3447⟩,⟨(R (R Z375 u16 16) u136 136),(R u121 (R u91 Z1277 91) 121),Z2359,Z3825⟩,⟨Z565,Z1529,(R Z2646 u123 123),(R (R Z4112 u62 62) u126 126)⟩,⟨(R Z906 u17 17),Z1818,Z2906,(R Z906 u17 17)⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1144 21),Z2064,Z3525⟩,⟨(R u65 Z441 65),Z1338,(R u127 Z2420 127),Z3918⟩,⟨(R u15 Z619 15),(R u127 Z1588 127),Z2666,(R u15 Z619 15)⟩,⟨(R (R Z957 u17 17) u27 27),(R u37 Z1879 37),(R u121 Z2939 121),(R (R Z957 u17 17) u27 27)⟩⟩,⟨⟨Z163,Z1191,Z2188,Z3644⟩,⟨(R u42 Z477 42),(R u91 Z1426 91),(R u57 Z2490 57),Z3952⟩,⟨Z719,Z1658,(R Z2699 u124 124),Z719⟩,⟨(R (R Z1010 u28 28) u148 148),(R u101 Z1933 101),(R u127 Z3252 127),(R (R Z1010 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u85 Z1066 85),(R u101 Z1995 101),Z3351⟩,⟨Z288,Z1226,(R u37 Z2290 37),Z3765⟩,⟨Z521,Z1496,Z2613,Z4067⟩,⟨(R Z824 u79 79),Z1785,(R u127 Z2840 127),(R Z824 u79 79)⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1109 85),Z2042,Z3495⟩,⟨Z396,Z1294,Z2383,Z3870⟩,⟨(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140),Z1540,(R u60 Z2652 60),Z4133⟩,⟨Z922,Z1828,Z2911,Z922⟩⟩,⟨⟨Z141,(R u85 Z1159 85),(R u121 Z2102 121),Z3598⟩,⟨(R u65 Z450 65),(R u91 Z1373 91),Z2437,Z3928⟩,⟨(R Z643 u5 5),Z1608,Z2677,(R Z643 u5 5)⟩,⟨(R u91 Z970 91),(R u101 Z1895 101),(R u121 Z2943 121),(R u91 Z970 91)⟩⟩,⟨⟨Z176,Z1196,Z2211,Z3663⟩,⟨Z486,Z1434,Z2548,Z4017⟩,⟨(R u15 Z741 15),(R u42 Z1727 42),(R (R Z2774 u53 53) u62 62),(R u15 Z741 15)⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1938 101),(R u127 (R Z3260 u123 123) 127),(R (R Z1015 u28 28) u148 148)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1037,(R u37 Z1960 37),(R u127 Z3300 127)⟩,⟨Z181,Z1202,(R Z2221 u123 123),Z3689⟩,⟨Z499,(R u21 Z1455 21),(R (R Z2565 u58 58) u178 178),Z4026⟩,⟨(R (R (R u15 Z749 15) u16 16) u143 143),Z1751,Z2795,(R (R (R u15 Z749 15) u16 16) u143 143)⟩⟩,⟨⟨(R u65 Z63 65),(R u21 Z1080 21),Z2019,Z3385⟩,⟨(R u15 Z308 15),(R u57 Z1242 57),Z2329,Z3813⟩,⟨Z542,Z1511,Z2626,Z4075⟩,⟨Z896,Z1799,(R Z2855 u117 117),Z896⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1130 21),Z2049,Z3505⟩,⟨Z405,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u15 Z2395 15),Z3900⟩,⟨Z603,(R u15 Z1556 15),Z2659,Z4144⟩,⟨Z927,Z1865,(R u57 Z2927 57),Z927⟩⟩,⟨⟨Z155,(R u85 Z1171 85),(R u42 Z2126 42),Z3609⟩,⟨(R u42 Z466 42),(R (R u91 Z1391 91) u123 123),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3936⟩,⟨Z678,(R (R (R (R Z1632 u16 16) u28 28) u64 64) u160 160),Z2686,Z678⟩,⟨(R u91 Z982 91),(R u37 Z1909 37),(R u60 (R u57 Z3002 57) 60),(R u91 Z982 91)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1041,(R u37 Z1970 37),Z3318⟩,⟨Z185,Z1216,Z2258,Z3696⟩,⟨(R Z510 u106 106),(R u21 Z1464 21),Z2590,Z4035⟩,⟨Z817,(R (R Z1763 u97 97) u106 106),Z2806,Z817⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1085 21),Z2029,Z3415⟩,⟨Z359,(R u121 Z1268 121),(R u42 Z2342 42),Z3821⟩,⟨(R u91 Z554 91),(R Z1524 u62 62),(R Z2642 u123 123),Z4106⟩,⟨Z901,Z1811,(R (R Z2881 u64 64) u184 184),Z901⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1140 21),Z2054,Z3521⟩,⟨(R Z429 u137 137),Z1335,Z2413,Z3909⟩,⟨Z615,(R u127 Z1583 127),Z2663,(R (R Z4163 u62 62) u126 126)⟩,⟨Z936,Z1870,(R u121 Z2932 121),Z936⟩⟩,⟨⟨Z160,Z1188,(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z3637⟩,⟨(R u42 Z472 42),(R u91 Z1422 91),Z2485,Z3946⟩,⟨(R (R Z693 u16 16) u142 142),Z1655,(R Z2695 u124 124),(R (R Z693 u16 16) u142 142)⟩,⟨Z992,(R u37 Z1913 37),(R u127 (R u121 Z3143 121) 127),Z992⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1985 101),Z3325⟩,⟨(R Z272 u5 5),Z1221,(R u37 Z2284 37),Z3747⟩,⟨Z516,(R u85 Z1481 85),Z2594,Z4043⟩,⟨Z821,Z1773,(R u127 Z2837 127),Z821⟩⟩,⟨⟨Z87,(R u85 Z1106 85),Z2033,Z3488⟩,⟨(R (R Z377 u16 16) u136 136),(R u121 Z1280 121),Z2370,Z3854⟩,⟨Z567,Z1532,Z2647,Z4124⟩,⟨(R Z908 u17 17),Z1819,Z2907,(R Z908 u17 17)⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1145 21),(R u57 (R u42 Z2067 42) 57),Z3546⟩,⟨(R u65 Z443 65),Z1339,(R u127 Z2425 127),Z3922⟩,⟨(R u15 Z621 15),(R u127 (R u91 Z1592 91) 127),(R u60 Z2667 60),(R u15 Z621 15)⟩,⟨(R (R Z962 u17 17) u27 27),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z2940 121),(R (R Z962 u17 17) u27 27)⟩⟩,⟨⟨Z164,Z1193,(R (R Z2191 u44 44) u171 171),Z3645⟩,⟨(R u42 Z478 42),(R u91 Z1428 91),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3954⟩,⟨Z723,Z1712,Z2753,Z723⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1934 101),(R u127 Z3257 127),(R (R Z1011 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1996 101),Z3352⟩,⟨Z290,Z1227,(R u37 Z2296 37),Z3773⟩,⟨(R u15 Z525 15),Z1500,(R Z2615 u179 179),Z4069⟩,⟨(R Z825 u79 79),(R Z1787 u33 33),(R u127 Z2841 127),(R Z825 u79 79)⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1110 85),Z2043,Z3496⟩,⟨Z400,Z1296,(R u15 Z2386 15),Z3871⟩,⟨(R (R (R (R Z591 u16 16) u28 28) u44 44) u140 140),Z1543,Z2653,Z4134⟩,⟨Z923,(R (R Z1839 u44 44) u164 164),(R u57 Z2921 57),Z923⟩⟩,⟨⟨Z146,(R u85 Z1166 85),(R u121 Z2106 121),Z3599⟩,⟨Z455,(R u91 Z1375 91),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3930⟩,⟨(R (R Z668 u69 69) u79 79),(R (R (R Z1627 u16 16) u28 28) u160 160),Z2679,(R (R Z668 u69 69) u79 79)⟩,⟨(R u91 Z971 91),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z2944 121),(R u91 Z971 91)⟩⟩,⟨⟨Z177,Z1197,Z2214,Z3665⟩,⟨Z488,Z1437,Z2551,Z4019⟩,⟨(R u15 Z743 15),(R u42 Z1729 42),(R (R Z2777 u53 53) u62 62),(R u15 Z743 15)⟩,⟨Z1016,(R u101 Z1939 101),(R u127 (R Z3262 u123 123) 127),Z1016⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1038,(R u37 Z1961 37),Z3310⟩,⟨Z182,Z1206,(R Z2222 u123 123),Z3690⟩,⟨Z502,(R u21 Z1456 21),(R (R Z2567 u58 58) u178 178),Z4027⟩,⟨Z814,Z1754,Z2798,Z814⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1081 21),Z2022,Z3388⟩,⟨(R Z323 u5 5),(R u57 Z1245 57),(R u42 Z2330 42),Z3814⟩,⟨(R u91 Z546 91),Z1512,Z2630,(R (R Z4077 u62 62) u126 126)⟩,⟨Z897,Z1800,Z2859,Z897⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1131 21),Z2050,Z3506⟩,⟨Z406,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u15 Z2400 15),Z3901⟩,⟨Z612,(R u15 Z1561 15),Z2660,(R (R Z4146 u62 62) u126 126)⟩,⟨Z928,Z1866,(R u57 Z2928 57),Z928⟩⟩,⟨⟨Z156,Z1180,(R u42 Z2135 42),Z3613⟩,⟨(R u42 Z469 42),(R (R u91 Z1392 91) u123 123),Z2482,(R (R Z3938 u62 62) u126 126)⟩,⟨Z681,Z1634,Z2689,Z681⟩,⟨(R Z985 u81 81),(R u37 Z1910 37),(R u57 Z3013 57),(R Z985 u81 81)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u21 Z1044 21),(R u37 Z1971 37),Z3319⟩,⟨Z187,Z1217,Z2267,Z3742⟩,⟨(R Z511 u106 106),(R u21 Z1467 21),Z2591,Z4038⟩,⟨Z818,Z1765,Z2812,Z818⟩⟩,⟨⟨(R u65 Z69 65),(R Z1102 u150 150),Z2030,Z3425⟩,⟨Z360,(R u121 Z1271 121),(R u42 Z2347 42),Z3823⟩,⟨(R u91 Z558 91),(R Z1525 u62 62),(R Z2644 u123 123),Z4107⟩,⟨Z903,(R Z1813 u97 97),(R (R Z2884 u64 64) u184 184),Z903⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1141 21),Z2056,Z3522⟩,⟨(R u65 Z434 65),Z1336,(R u127 Z2414 127),Z3914⟩,⟨Z616,(R u91 Z1584 91),(R u60 Z2664 60),Z616⟩,⟨Z943,(R u37 Z1873 37),(R u121 Z2933 121),Z943⟩⟩,⟨⟨Z161,Z1189,(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z3639⟩,⟨(R u42 Z474 42),(R u91 Z1423 91),Z2486,Z3949⟩,⟨(R (R Z695 u16 16) u142 142),Z1656,(R Z2697 u124 124),(R (R Z695 u16 16) u142 142)⟩,⟨Z995,(R u37 Z1914 37),(R u127 (R u121 Z3144 121) 127),Z995⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1060 85),(R u101 Z1987 101),Z3327⟩,⟨Z285,Z1222,(R u37 Z2285 37),Z3749⟩,⟨(R u15 Z517 15),(R u85 Z1482 85),Z2606,Z4046⟩,⟨Z822,Z1774,Z2838,Z822⟩⟩,⟨⟨Z88,(R u85 Z1107 85),Z2034,Z3489⟩,⟨(R (R Z379 u16 16) u136 136),Z1288,(R (R Z2380 u106 106) u126 126),Z3866⟩,⟨(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140),Z1537,(R u60 Z2649 60),Z4129⟩,⟨Z920,Z1822,Z2909,Z920⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1156 85),(R u57 (R u42 Z2070 42) 57),Z3547⟩,⟨(R u65 Z446 65),Z1340,(R Z2430 u79 79),Z3923⟩,⟨(R u15 Z622 15),(R u127 (R u91 Z1597 91) 127),Z2674,(R u15 Z622 15)⟩,⟨(R u91 Z967 91),(R u101 Z1889 101),(R u121 Z2941 121),(R u91 Z967 91)⟩⟩,⟨⟨Z172,Z1194,(R (R Z2193 u44 44) u171 171),Z3651⟩,⟨(R u42 Z479 42),Z1431,(R u121 Z2516 121),Z3957⟩,⟨(R u15 Z735 15),(R u42 Z1723 42),Z2765,(R u15 Z735 15)⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1936 101),(R u127 (R Z3258 u123 123) 127),(R (R Z1013 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1076,(R u101 Z2000 101),Z3359⟩,⟨Z291,Z1228,(R Z2299 u173 173),Z3774⟩,⟨(R u15 Z530 15),Z1501,(R Z2616 u179 179),Z4070⟩,⟨(R Z827 u79 79),(R Z1788 u33 33),(R u127 Z2849 127),(R Z827 u79 79)⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1111 85),Z2045,Z3498⟩,⟨Z402,Z1305,Z2387,Z3872⟩,⟨Z592,(R Z1550 u126 126),(R u60 Z2655 60),Z4137⟩,⟨Z924,(R (R Z1842 u44 44) u164 164),(R u57 Z2923 57),Z924⟩⟩,⟨⟨Z149,(R u85 Z1167 85),(R u121 Z2109 121),Z3601⟩,⟨Z459,(R u91 Z1384 91),(R (R (R Z2457 u16 16) u44 44) u176 176),Z3931⟩,⟨(R (R Z670 u69 69) u79 79),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2680,(R (R Z670 u69 69) u79 79)⟩,⟨Z972,(R u37 Z1906 37),(R (R u121 Z2945 121) u123 123),Z972⟩⟩,⟨⟨Z178,Z1199,(R Z2217 u123 123),Z3666⟩,⟨Z491,(R Z1446 u124 124),Z2560,Z4022⟩,⟨(R (R (R u15 Z745 15) u16 16) u143 143),(R u42 Z1732 42),(R (R Z2778 u53 53) u62 62),(R (R (R u15 Z745 15) u16 16) u143 143)⟩,⟨Z1020,(R u101 Z1941 101),(R u127 (R Z3263 u123 123) 127),Z1020⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
