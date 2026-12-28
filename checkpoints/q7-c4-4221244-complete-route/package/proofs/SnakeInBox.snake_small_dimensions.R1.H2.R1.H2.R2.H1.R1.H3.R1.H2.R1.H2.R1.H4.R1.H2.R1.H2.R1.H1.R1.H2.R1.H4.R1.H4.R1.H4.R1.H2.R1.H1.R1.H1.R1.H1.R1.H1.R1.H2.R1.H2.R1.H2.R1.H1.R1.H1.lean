import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2080943 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11274616856) (lf 57349) (lf 57349)) (lf 1925293) (lf 1679555) (lf 876643)) (node (node (lf 110512261111941) (lf 126455917625396) (lf 110512261111941) (lf 110512261111941)) (lf 106114751733905) (lf 132506252353737) (lf 1007733)) (node (node (lf 5838675991) (lf 131956831289446) (lf 5838675991) (lf 5838675991)) (lf 35738221977629) (lf 68725718605853) (lf 4612235521360850026556)) (node (lf 55528894275589) (lf 46734143692805) (lf 4280131071041755430948) (lf 3326269))) (node (node (node (lf 2483200005) (lf 92369446043676) (lf 2483200005) (lf 2483200005)) (lf 11611185293) (lf 14027432133) (lf 110016824881924623630434348)) (node (node (lf 113261375774854) (lf 13422362691) (lf 113261375774854) (lf 113261375774854)) (lf 1482805) (lf 51132995624981) (lf 2007251)) (node (lf 119859250946194) (lf 106115557138605) (lf 123709890863261) (lf 15973728446)) (node (lf 1026919682631049348) (lf 56630687899719) (lf 4353900032388126785574) (lf 3342667))) (node (node (node (lf 4764803079) (lf 12885426211) (lf 4764803079) (lf 4764803079)) (lf 16040468655) (lf 14027448519) (lf 62129856897103)) (node (node (lf 3025491222364862709779) (lf 125357748158536) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 9002857885867424645268) (lf 119311441649815) (lf 8389566517)) (node (lf 778255) (lf 1432179870104240174) (lf 123710025162959) (lf 3227925)) (node (lf 1384489) (lf 7896134315035445444742) (lf 7584161895) (lf 3244397))) (node (node (node (lf 40133852209159) (lf 11274977320) (lf 40133852209159) (lf 40133852209159)) (lf 62126769446953) (lf 62127843385361) (lf 1974385)) (node (node (lf 46732801155093) (lf 14362173526) (lf 46732801155093) (lf 46732801155093)) (lf 4228358203) (lf 6376087635) (lf 16980599003)) (node (lf 4362280977) (lf 106115624304824) (lf 123709958095056) (lf 3162411)) (node (lf 101716705222821) (lf 119310502125705) (lf 128108608659657) (lf 9663963152)))) (node (node (node (node (lf 9518817198302440767492) (lf 1597464) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3288703013) (lf 1925327) (lf 1925347)) (node (node (lf 900812294115631238) (lf 12885450816) (lf 900812294115631238) (lf 900812294115631238)) (lf 8855301943827497320616) (lf 8855446076609906966728) (lf 1007735)) (node (node (lf 14429642899) (lf 16912449643) (lf 14429642899) (lf 14429642899)) (lf 33538661785629) (lf 68725987057741) (lf 1139548161054703836)) (node (lf 99517413531813) (lf 97926681079912863791333380) (lf 9003074085041039229124) (lf 3227973))) (node (node (node (lf 10000343173) (lf 13087506460) (lf 10000343173) (lf 10000343173)) (lf 15906218125) (lf 15906480325) (lf 132507057823917)) (node (node (lf 5436219409) (lf 14362001475) (lf 5436219409) (lf 5436219409)) (lf 33538661720085) (lf 522468140014780436) (lf 2056371)) (node (lf 6241361941) (lf 139101174472877) (lf 1008927827197264028) (lf 3195139)) (node (lf 56627600613383) (lf 56630151012359) (lf 128108608413863) (lf 3342673))) (node (node (node (lf 9597689991) (lf 14362001443) (lf 9597689991) (lf 9597689991)) (lf 16040583343) (lf 16040714439) (lf 13503521126143666798638)) (node (node (lf 12013723795) (lf 138551887888456) (lf 12013723795) (lf 12013723795)) (lf 12819161239) (lf 999917878962176198) (lf 16980549861)) (node (lf 532509) (lf 1581247) (lf 14967038159) (lf 3244321)) (node (lf 57727649128485) (lf 44535120453701) (lf 57731273269289) (lf 3244399))) (node (node (node (lf 40134925950981) (lf 126455112319016) (lf 40134925950981) (lf 40134925950981)) (lf 106114751783081) (lf 123709085573321) (lf 508967238281003056)) (node (node (lf 83417800140907063963435012) (lf 125359358771296) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12819341499) (lf 16846135515) (lf 16846119099)) (node (lf 10625756967207180632080) (lf 565315) (lf 6913040483) (lf 3309867)) (node (lf 8560118005452542083208) (lf 7969930299079227113608) (lf 128108608430249) (lf 13087408144)))) (node (node (node (node (lf 1204359) (lf 15033171992) (lf 1204359) (lf 1204359)) (lf 7315234853) (lf 5436448837) (lf 62129722662989)) (node (node (lf 86321394720901) (lf 117660629778496) (lf 86321394720901) (lf 86321394720901)) (lf 3557187603) (lf 5704933395) (lf 1007699)) (node (lf 13745439023113) (lf 95507501207548606221221916) (lf 68725718556701) (lf 9335178535360133824700)) (node (lf 125906229469349) (lf 125907571875973) (lf 9003074083391570215076) (lf 3211591))) (node (node (node (lf 13221601413) (lf 123155772080156) (lf 13221601413) (lf 13221601413)) (lf 7449485359) (lf 8707854109071898083468) (lf 139104127590605)) (node (node (lf 936845489248256140) (lf 15302418532) (lf 936845489248256140) (lf 936845489248256140)) (lf 522446697188851732) (lf 1761367) (lf 1126034062429536434)) (node (lf 990895282651873420) (lf 139100905971869) (lf 6510338139) (lf 3293443)) (node (lf 127005338443943) (lf 98531217821735768159698950) (lf 1044962122311188646) (lf 3342685))) (node (node (node (lf 10134610055) (lf 1925155) (lf 10134610055) (lf 10134610055)) (lf 26941189333009) (lf 1712209) (lf 132507192058031)) (node (node (lf 15944596496403) (lf 15435874388) (lf 15944596496403) (lf 15944596496403)) (lf 104465954029718) (lf 999917328870719638) (lf 974935)) (node (lf 794649) (lf 1581121) (lf 6510338141) (lf 3260709)) (node (lf 468400752277372936) (lf 468418346611163204) (lf 7047258185) (lf 3252619))) (node (node (node (lf 40134926082057) (lf 105565196386356) (lf 40134926082057) (lf 40134926082057)) (lf 132504104607919) (lf 123709085573265) (lf 132507192107217)) (node (node (lf 85771907383428) (lf 131956428636256) (lf 85771907383428) (lf 85771907383428)) (lf 9224227824150620029082) (lf 14698569883) (lf 68727731888189)) (node (lf 811043) (lf 1614019) (lf 1876069) (lf 3162419)) (node (lf 483373) (lf 8560262142083443753096) (lf 132506789159081) (lf 123154966773776)))) (node (node (node (node (lf 1089541) (lf 1925144) (lf 1089541) (lf 1089541)) (lf 12685025453) (lf 7315497029) (lf 68726792429645)) (node (node (lf 112711552966797) (lf 12885778496) (lf 112711552966797) (lf 112711552966797)) (lf 12550840499) (lf 14430134419) (lf 679987)) (node (lf 102814874558611) (lf 139101174472891) (lf 139103322218715) (lf 16040845503)) (node (lf 125905692565637) (lf 1630279) (lf 56631493189671) (lf 3195211))) (node (node (node (lf 7231862348606289805445) (lf 131951865233436) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 4058562945784431820814) (lf 7449747535) (lf 8855504637150434525356)) (node (node (lf 1543675923) (lf 16913031292) (lf 1543675923) (lf 1543675923)) (lf 9002857885867424759972) (lf 531476438915366934) (lf 958549)) (node (lf 778267) (lf 9298023808194401632412) (lf 6376087639) (lf 3227913)) (node (lf 11745419399) (lf 118210990497927) (lf 62129454243941) (lf 3228003))) (node (node (node (lf 13356032135) (lf 105564391079976) (lf 13356032135) (lf 13356032135)) (lf 26941055115281) (lf 62127843434513) (lf 16040911023)) (node (node (lf 29139004497941) (lf 16912449620) (lf 29139004497941) (lf 29139004497941)) (lf 12953526441) (lf 1794139) (lf 8389615675)) (node (lf 1946361873) (lf 106115691421873) (lf 123709890961617) (lf 3211559)) (node (lf 101716705222823) (lf 114912455614661) (lf 7584161833) (lf 3309947))) (node (node (node (lf 110510650499207) (lf 12080283700) (lf 110510650499207) (lf 110510650499207)) (lf 132503030833321) (lf 114912724066449) (lf 8892402629997261095088)) (node (node (lf 1237015) (lf 15772450916) (lf 1237015) (lf 1237015)) (lf 33539064504349) (lf 53332555817045) (lf 563017031416119388)) (node (lf 29139809902597) (lf 1613893) (lf 59930430971973) (lf 3195197)) (node (lf 876603) (lf 745551) (lf 1080992019110232232) (lf 131951059927056))))) (node (node (node (node (node (lf 155653) (lf 12080021528) (lf 155653) (lf 155653)) (lf 1532079) (lf 1794253) (lf 1007723)) (node (node (lf 110512261177481) (lf 12080472116) (lf 110512261177481) (lf 110512261177481)) (lf 132504104607913) (lf 123709085524113) (lf 958563)) (node (node (lf 47830433718279) (lf 138553901154406) (lf 47830433718279) (lf 47830433718279)) (lf 68723839311925) (lf 53332555767885) (lf 563013732344234044)) (node (lf 88253503491431971867082756) (lf 55531042086981) (lf 4280113054993776934948) (lf 3277119))) (node (node (node (lf 4630683653) (lf 98966515908636) (lf 4630683653) (lf 4630683653)) (lf 15906218149) (lf 14832771277) (lf 110016824868412175078228012)) (node (node (lf 1140957193) (lf 13423370312) (lf 1140957193) (lf 1140957193)) (lf 33538661834789) (lf 46734814781461) (lf 2007219)) (node (lf 1286173) (lf 106115557138589) (lf 139103322218653) (lf 137454927200446)) (node (lf 1368103) (lf 47833655336967) (lf 4353927054535982366758) (lf 3178833))) (node (node (node (lf 2617434119) (lf 1597475) (lf 2617434119) (lf 2617434119)) (lf 12819226791) (lf 14966989007) (lf 62129856897071)) (node (node (lf 10134659219) (lf 126457259802696) (lf 10134659219) (lf 10134659219)) (lf 12819308711) (lf 122609976631447) (lf 7852564565)) (node (lf 778303) (lf 12953575611) (lf 15101321431) (lf 3277077)) (node (lf 26940786663461) (lf 8486430125394151096454) (lf 62129454243913) (lf 3309933))) (node (node (node (lf 40134925950983) (lf 117659019165736) (lf 40134925950983) (lf 40134925950983)) (lf 62125695639569) (lf 62128917192721) (lf 62129856946225)) (node (node (lf 46731190509573) (lf 15772336214) (lf 46731190509573) (lf 46731190509573)) (lf 4094124083) (lf 8255168603) (lf 16980598971)) (node (lf 6509764625) (lf 106115624304816) (lf 123709958062288) (lf 3195179)) (node (lf 6789194545579406164104) (lf 128106595147913) (lf 128108608659625) (lf 92368640737296)))) (node (node (node (node (lf 1106053) (lf 13422362648) (lf 1106053) (lf 1106053)) (lf 4094042157) (lf 1794243) (lf 2056427)) (node (node (lf 900812294115631236) (lf 13087801408) (lf 900812294115631236) (lf 900812294115631236)) (lf 8855234388183685070992) (lf 1728595) (lf 974931)) (node (node (lf 14429642887) (lf 138554572243056) (lf 14429642887) (lf 14429642887)) (lf 68723570810925) (lf 68725987057693) (lf 1139548161054703804)) (node (lf 95119098552453) (lf 97926681115943859833552900) (lf 9003074085041039229092) (lf 3260741))) (node (node (node (lf 11074084997) (lf 109961632350236) (lf 11074084997) (lf 11074084997)) (lf 8707709976289488437388) (lf 13758931085) (lf 139104396091597)) (node (node (lf 2951695233922430500872) (lf 14362894422) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 270245118056103956) (lf 522464291522641940) (lf 1859795)) (node (lf 846763051944411276) (lf 139101174472861) (lf 1135028616763637916) (lf 3227907)) (node (lf 10846892702916925472774) (lf 56630687883271) (lf 131407143297191) (lf 3178845))) (node (node (node (lf 10134560903) (lf 15033172003) (lf 10134560903) (lf 10134560903)) (lf 16040452239) (lf 16040845519) (lf 13503516619794991923246)) (node (node (lf 14161207443) (lf 14362001492) (lf 14161207443) (lf 14161207443)) (lf 104465954128038) (lf 999917878962176150) (lf 16980549813)) (node (lf 794653) (lf 12953575599) (lf 1008928926708973774) (lf 3326241)) (node (lf 57727112224777) (lf 40136939708425) (lf 7584161893) (lf 3285391))) (node (node (node (lf 22541666230281) (lf 11275165736) (lf 22541666230281) (lf 22541666230281)) (lf 97318524493969) (lf 132505178595529) (lf 4169459615997977296944)) (node (node (lf 83418980732527781374738436) (lf 126458870415456) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12685107355) (lf 14832853147) (lf 2072701)) (node (lf 303139) (lf 581699) (lf 106993846205060452603936802) (lf 3326251)) (node (lf 8560118009301034123400) (lf 8560226109437932765320) (lf 132506789388489) (lf 109960827043856)))) (node (node (node (node (lf 1597575) (lf 15301640216) (lf 1597575) (lf 1597575)) (lf 7315365933) (lf 6241787981) (lf 62129722662957)) (node (node (lf 95118293082253) (lf 123158187999296) (lf 95118293082253) (lf 95118293082253)) (lf 3959840787) (lf 6107619411) (lf 1007667)) (node (lf 1677910025) (lf 95509714830349899919622172) (lf 105180088500219139439820828) (lf 1139544861982818492)) (node (lf 125905424130181) (lf 125907840311429) (lf 9003074085041038983332) (lf 3227975))) (node (node (node (lf 11074183301) (lf 125354795368476) (lf 11074183301) (lf 11074183301)) (lf 4228243495) (lf 1695823) (lf 139104127590573)) (node (node (lf 936845489248256136) (lf 15436636262) (lf 936845489248256136) (lf 936845489248256136)) (lf 522450545680875540) (lf 52232641372183) (lf 2007157)) (node (lf 8117414155484147122316) (lf 139100905906333) (lf 53332690001999) (lf 3326211)) (node (lf 11342766215) (lf 118211393167559) (lf 1071984270166769830) (lf 3318163))) (node (node (node (lf 11208351879) (lf 16107044899) (lf 11208351879) (lf 11208351879)) (lf 62125695688745) (lf 53331750412361) (lf 16175194319)) (node (node (lf 46730922074131) (lf 876628) (lf 46730922074131) (lf 46730922074131)) (lf 104465551376534) (lf 123709622509769) (lf 7986798679)) (node (lf 532497) (lf 4362592317) (lf 6510338129) (lf 3309861)) (node (lf 468400752277356552) (lf 468414498119122952) (lf 7047258153) (lf 3187075))) (node (node (node (lf 79791760533807327459983364) (lf 12080144436) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 132503030849681) (lf 132505178595473) (lf 132507192107185)) (node (node (lf 98966516703378) (lf 138553498501216) (lf 98966516703378) (lf 98966516703378)) (lf 1548349) (lf 16846119067) (lf 68727329366109)) (node (lf 1351717) (lf 1630403) (lf 59930162520133) (lf 3277107)) (node (lf 876589) (lf 647245) (lf 1080992019110461640) (lf 125353990062096)))) (node (node (node (node (lf 1409359877) (lf 16107044888) (lf 1409359877) (lf 1409359877)) (lf 11879686285) (lf 5167947789) (lf 68726792429613)) (node (node (lf 918828891648401540) (lf 15772155968) (lf 918828891648401540) (lf 918828891648401540)) (lf 1532083) (lf 14698569875) (lf 4501537042519412064306)) (node (lf 120407060603027) (lf 103916399665309) (lf 123709890977949) (lf 16779165918)) (node (lf 125906229436549) (lf 47834058006599) (lf 61029808136231) (lf 3244363))) (node (node (node (lf 1105927) (lf 138548935098396) (lf 1105927) (lf 1105927)) (lf 11879702695) (lf 6375989319) (lf 9298240007368015970476)) (node (node (lf 1812111379) (lf 13422461000) (lf 1812111379) (lf 1812111379)) (lf 9002857885867424759956) (lf 531472590289027094) (lf 958517)) (node (lf 188431) (lf 1564735) (lf 6376054863) (lf 3326217)) (node (lf 15503581351) (lf 127007083520135) (lf 7047274597) (lf 3309923))) (node (node (node (lf 1122313) (lf 11274838056) (lf 1122313) (lf 1122313)) (lf 62125695672361) (lf 62127843418185) (lf 131407143362735)) (node (node (lf 46731190542357) (lf 123159664394326) (lf 46731190542357) (lf 46731190542357)) (lf 106115288703145) (lf 6376104027) (lf 8255135803)) (node (lf 4362313753) (lf 106115557171377) (lf 1013431976714764496) (lf 3227943)) (node (lf 97318121824393) (lf 119310502125765) (lf 62129453998121) (lf 3342715))) (node (node (node (lf 110512261111943) (lf 117659824472116) (lf 110512261111943) (lf 110512261111943)) (lf 106114751766673) (lf 132506252353741) (lf 1085498367919390896)) (node (node (lf 1677910035) (lf 131956697071716) (lf 1677910035) (lf 1677910035)) (lf 68723570860085) (lf 68725987057755) (lf 563017031416119356)) (node (lf 55528894308389) (lf 46734412161093) (lf 57731139018789) (lf 3244349)) (node (lf 10994736881380318609442) (lf 876635) (lf 1080992018976014504) (lf 138548129792016))))) (node (node (node (node (node (lf 155655) (lf 12885426200) (lf 155655) (lf 155655)) (lf 128655344124076) (lf 1695939) (lf 1941739)) (node (node (lf 900799099506311300) (lf 131953475846196) (lf 900799099506311300) (lf 900799099506311300)) (lf 132503030800529) (lf 132505178546321) (lf 958547)) (node (node (lf 5838659603) (lf 16107044971) (lf 5838659603) (lf 5838659603)) (lf 68723839311917) (lf 68725987057749) (lf 139105067180221)) (node (lf 88255274378863047984037892) (lf 55531042021381) (lf 4280131071041755185188) (lf 3350935))) (node (node (node (lf 4630814725) (lf 105563585773596) (lf 4630814725) (lf 4630814725)) (lf 12684992653) (lf 15906513101) (lf 139104396091621)) (node (node (lf 3288473609) (lf 688195) (lf 3288473609) (lf 3288473609)) (lf 33538661834773) (lf 51132995510293) (lf 2056419)) (node (lf 33537051025429) (lf 139101174472885) (lf 139103053652125) (lf 3162371)) (node (lf 25841275035655) (lf 56629748359175) (lf 131407277777095) (lf 3211601))) (node (node (node (lf 4764917767) (lf 13422362659) (lf 4764917767) (lf 4764917767)) (lf 11745419407) (lf 16040730831) (lf 62129856700463)) (node (node (lf 14161191059) (lf 13422649416) (lf 14161191059) (lf 14161191059)) (lf 12819308695) (lf 118211661586583) (lf 7852564533)) (node (lf 237593) (lf 12953575611) (lf 15101321423) (lf 3293461)) (node (lf 22542605918217) (lf 8486466157489704943750) (lf 7047274569) (lf 3342701))) (node (node (node (lf 22541666164741) (lf 123156577386536) (lf 22541666164741) (lf 22541666164741)) (lf 62126769446929) (lf 101553310987325458780586000) (lf 62129722499121)) (node (node (lf 46732801187861) (lf 131955757547606) (lf 46732801187861) (lf 46732801187861)) (lf 8254890043) (lf 4501428942933745877018) (lf 2056411)) (node (lf 6510092313) (lf 106115624272048) (lf 123709823844560) (lf 3244331)) (node (lf 8560118009301034123428) (lf 114912455598217) (lf 132506789404873) (lf 98965710602256)))) (node (node (node (node (lf 1204357) (lf 688152) (lf 1204357) (lf 1204357)) (lf 7315267629) (lf 1053962173398220994) (lf 1941613)) (node (node (lf 9887797112474236461060) (lf 109964048269376) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1466419) (lf 5839167571) (lf 974899)) (node (lf 117657878806662) (lf 68723570810909) (lf 68725718556749) (lf 1139548161054572732)) (node (lf 125905692598437) (lf 125907840344261) (lf 8707908163813707907236) (lf 3293509))) (node (node (node (lf 13221568645) (lf 10469670940) (lf 13221568645) (lf 13221568645)) (lf 1433647) (lf 15906611405) (lf 139104396091565)) (node (node (lf 792713258540826760) (lf 15033172035) (lf 792713258540826760) (lf 792713258540826760)) (lf 522450545680990244) (lf 4280059003001081724948) (lf 1859763)) (node (lf 990878240020267148) (lf 103915996946589) (lf 1826911) (lf 3252619)) (node (lf 10847144907794593103878) (lf 98530627489893313900199942) (lf 1071984270166999238) (lf 3244381))) (node (node (node (lf 11208302727) (lf 15301640227) (lf 11208302727) (lf 11208302727)) (lf 1450033) (lf 16040714383) (lf 16175194343)) (node (node (lf 14161240211) (lf 15033172052) (lf 14161240211) (lf 14161240211)) (lf 104465954128022) (lf 972895731106496662) (lf 16443547829)) (node (lf 204817) (lf 1564859) (lf 1843297) (lf 3178789)) (node (lf 468400752277372964) (lf 44535120453641) (lf 62129454227529) (lf 3309935))) (node (node (node (lf 40133852274697) (lf 131952670539816) (lf 40133852274697) (lf 40133852274697)) (lf 132503030849705) (lf 114912858284177) (lf 508967238012370992)) (node (node (lf 99516339626131) (lf 15033262176) (lf 99516339626131) (lf 99516339626131)) (lf 16845873339) (lf 14967070931) (lf 68727732019293)) (node (lf 319523) (lf 680003) (lf 15504023779) (lf 3178801)) (node (lf 8560118009301034107016) (lf 8560262138234951729288) (lf 132506789388457) (lf 9664364560)))) (node (node (node (node (lf 1597587) (lf 15435874328) (lf 1597587) (lf 1597587)) (lf 3984766962290204639244) (lf 7315529805) (lf 68727060930637)) (node (node (lf 112710479126669) (lf 125357211287616) (lf 112710479126669) (lf 112710479126669)) (lf 11289668610479358230546) (lf 5839151123) (lf 811091)) (node (lf 1677893641) (lf 106115557187765) (lf 105181121531399715726917660) (lf 16846282943)) (node (lf 99517413499013) (lf 918844288368394372) (lf 1892455) (lf 3342663))) (node (node (node (lf 13221666949) (lf 126454307012636) (lf 13221666949) (lf 13221666949)) (lf 7449468967) (lf 5436465223) (lf 130307497500845)) (node (node (lf 936845489248239752) (lf 1597547) (lf 936845489248239752) (lf 936845489248239752)) (lf 103916265447589) (lf 531476438915366982) (lf 1024117)) (node (lf 990895282651824268) (lf 7084401006900703232156) (lf 6510338135) (lf 3350935)) (node (lf 15503532199) (lf 127007486189767) (lf 1071983720075411622) (lf 3162467))) (node (node (node (lf 11208417415) (lf 16912449571) (lf 11208417415) (lf 11208417415)) (lf 62126769446959) (lf 62127843434569) (lf 16175194287)) (node (node (lf 46731190509587) (lf 1925204) (lf 46731190509587) (lf 46731190509587)) (lf 12953526453) (lf 14564376776) (lf 2056315)) (node (lf 794641) (lf 4362575921) (lf 53332622934096) (lf 3326245)) (node (lf 97318121824421) (lf 468418346611163144) (lf 57731139051561) (lf 3219847))) (node (node (node (lf 79791760605864921497911300) (lf 13087703092) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 106114751766697) (lf 123709085556937) (lf 1085498367919587536)) (node (node (lf 98966046916740) (lf 126459138850916) (lf 98966046916740) (lf 98966046916740)) (lf 35738222026805) (lf 9224371956933029675162) (lf 68727329366077)) (node (lf 29140078370853) (lf 1728707) (lf 59930162520101) (lf 3309875)) (node (lf 385059) (lf 745549) (lf 1080992019110461608) (lf 126453501706256)))) (node (node (node (node (lf 2483101701) (lf 16912449560) (lf 2483101701) (lf 2483101701)) (lf 15906250925) (lf 7315628109) (lf 110016824881924623630630988)) (node (node (lf 3154255887) (lf 131954281152576) (lf 3154255887) (lf 3154255887)) (lf 1466515) (lf 981902380672499858) (lf 2056437)) (node (lf 120409073885339) (lf 139100906021045) (lf 139103053766813) (lf 16779165886)) (node (lf 810742502202318980) (lf 56630151028807) (lf 4353927054535982596166) (lf 3260747))) (node (node (node (lf 1543577607) (lf 11274616867) (lf 1543577607) (lf 1543577607)) (lf 12819243183) (lf 7449731143) (lf 9298226494919463764140)) (node (node (lf 3422724115) (lf 117661166649416) (lf 3422724115) (lf 3422724115)) (lf 9002839869819446395028) (lf 531476438915268630) (lf 8389566565)) (node (lf 516119) (lf 4362592315) (lf 123710025195735) (lf 3244301)) (node (lf 15503515783) (lf 127008023109831) (lf 57731273498697) (lf 3342691))) (node (node (node (lf 22541129293831) (lf 13087604776) (lf 22541129293831) (lf 22541129293831)) (lf 62126769446957) (lf 62128917192781) (lf 16040714415)) (node (node (lf 29138736029701) (lf 125358687682646) (lf 29138736029701) (lf 29138736029701)) (lf 105565532881064) (lf 8255152219) (lf 13946297033705294348346)) (node (lf 6509797401) (lf 869299194305118384) (lf 1013431976714764496) (lf 3309863)) (node (lf 128104984289447) (lf 110514274869385) (lf 7047028777) (lf 9663873040))) (node (node (node (lf 92918464454789) (lf 123157382692916) (lf 92918464454789) (lf 92918464454789)) (lf 132504104607917) (lf 123709085556881) (lf 1085498367650955440)) (node (node (lf 47830433718291) (lf 138553766936676) (lf 47830433718291) (lf 47830433718291)) (lf 68723570860061) (lf 68725718605909) (lf 563017031415988284)) (node (lf 55528088969221) (lf 55530505183301) (lf 59930162274341) (lf 3277117)) (node (lf 1433773) (lf 12175328519692063703106) (lf 893035) (lf 10469212184))))) (node (node (node (node (node (lf 286727) (lf 548888) (lf 286727) (lf 286727)) (lf 1417261) (lf 1794255) (lf 1958123)) (node (node (lf 900812293645844612) (lf 138550545711156) (lf 900812293645844612) (lf 900812293645844612)) (lf 132504104607889) (lf 132506252353681) (lf 958515)) (node (node (lf 5838659591) (lf 16108052592) (lf 5838659591) (lf 5838659591)) (lf 68723839311901) (lf 53332555767837) (lf 139104127525053)) (node (lf 88255274414894044026257412) (lf 97926090784102505085681668) (lf 130307497681061) (lf 3178821))) (node (node (node (lf 9463472261) (lf 10469531676) (lf 9463472261) (lf 9463472261)) (lf 15906349229) (lf 14832738501) (lf 132507057823949)) (node (node (lf 5435957257) (lf 1597524) (lf 5435957257) (lf 5435957257)) (lf 29140480991253) (lf 522468140014780484) (lf 2056403)) (node (lf 4093878293) (lf 106115557073053) (lf 1135030266232520908) (lf 3187075)) (node (lf 56628003282983) (lf 56630687948871) (lf 131407277777063) (lf 3244369))) (node (node (node (lf 4765048839) (lf 688163) (lf 4765048839) (lf 4765048839)) (lf 16040452263) (lf 14966972615) (lf 13503521126143666995278)) (node (node (lf 10403111059) (lf 131954818023496) (lf 10403111059) (lf 10403111059)) (lf 12416508055) (lf 122609976533143) (lf 7852433461)) (node (lf 237585) (lf 12953575599) (lf 14967070935) (lf 3326229)) (node (lf 26940786647049) (lf 1646665) (lf 7047274537) (lf 3211631))) (node (node (node (lf 40133852209157) (lf 125355600674856) (lf 40133852209157) (lf 40133852209157)) (lf 91882494649641645491191824) (lf 101553901350691461298487312) (lf 508967238281003088)) (node (node (lf 46732801122309) (lf 138552827412566) (lf 46732801122309) (lf 46732801122309)) (lf 4501284810151336230938) (lf 14967087323) (lf 2056379)) (node (lf 6510092305) (lf 106115490054320) (lf 1859683) (lf 3260715)) (node (lf 8560081976655523119240) (lf 8560262142083443769540) (lf 132506789404841) (lf 105562780467216)))) (node (node (node (node (lf 1597573) (lf 14362001432) (lf 1597573) (lf 1597573)) (lf 4094009381) (lf 1679437) (lf 68727060930661)) (node (node (lf 9887797121271134789636) (lf 12885590080) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 3959857203) (lf 6107603027) (lf 1007715)) (node (lf 1677910037) (lf 68723570745373) (lf 51132995575837) (lf 1139548160517701820)) (node (lf 99517145063557) (lf 112713432342661) (lf 9003056068993060733092) (lf 3342661))) (node (node (node (lf 11074117765) (lf 117658213859356) (lf 11074117765) (lf 11074117765)) (lf 3288719399) (lf 15906480269) (lf 132507057627309)) (node (node (lf 936828446616682632) (lf 15033983072) (lf 936828446616682632) (lf 936828446616682632)) (lf 522450545680990228) (lf 522468140014665748) (lf 1728691)) (node (lf 990895282651873428) (lf 139100905971885) (lf 53332690034775) (lf 3260675)) (node (lf 11745435815) (lf 98531217785703672605851654) (lf 1071984270166999206) (lf 3277149))) (node (node (node (lf 13355786375) (lf 15435874339) (lf 13355786375) (lf 13355786375)) (lf 35737416622121) (lf 8781650092566125265038) (lf 132507192058063)) (node (node (lf 1220629) (lf 15301640276) (lf 1220629) (lf 1220629)) (lf 101167016493206) (lf 999917878962077846) (lf 974951)) (node (lf 532505) (lf 1564847) (lf 53332690051153) (lf 3227941)) (node (lf 468396903785332744) (lf 44535120437257) (lf 62129454227497) (lf 3342703))) (node (node (node (lf 40134926016521) (lf 138549740404776) (lf 40134926016521) (lf 40134926016521)) (lf 106114751783057) (lf 132506252353743) (lf 508966138500743216)) (node (node (lf 99516339626117) (lf 15772418144) (lf 99516339626117) (lf 99516339626117)) (lf 12819325083) (lf 14967070875) (lf 68727732019261)) (node (lf 417827) (lf 811075) (lf 1053968771944571074) (lf 3244337)) (node (lf 385069) (lf 8560262142083443769480) (lf 128108474212521) (lf 117657408552976)))) (node (node (node (node (lf 106662426886276) (lf 876568) (lf 106662426886276) (lf 106662426886276)) (lf 11879686309) (lf 6241755205) (lf 68727060930605)) (node (node (lf 112710479093893) (lf 126456722931776) (lf 112710479093893) (lf 112710479093893)) (lf 1482931) (lf 14698602707) (lf 811059)) (node (lf 13745371906056) (lf 106115557187741) (lf 105181121517887267174711324) (lf 16846151871)) (node (lf 125906229502117) (lf 1026930679425286276) (lf 61029808365639) (lf 3162443))) (node (node (node (lf 13221798021) (lf 10469859356) (lf 13221798021) (lf 13221798021)) (lf 7449600047) (lf 6376005711) (lf 139104127393965)) (node (node (lf 1204243) (lf 16107724912) (lf 1204243) (lf 1204243)) (lf 6936804533563976614036) (lf 423386199232135190) (lf 958565)) (node (lf 221207) (lf 9298023808194401697964) (lf 6510338127) (lf 3178761)) (node (lf 127004935774343) (lf 127008023060679) (lf 1908841) (lf 3195235))) (node (node (node (lf 13355901063) (lf 98967321215016) (lf 13355901063) (lf 13355901063)) (lf 35737416605737) (lf 62128917192783) (lf 16040911055)) (node (node (lf 46732801122323) (lf 16107044948) (lf 46732801122323) (lf 46732801122323)) (lf 12416622761) (lf 15034163400) (lf 8389615707)) (node (lf 794689) (lf 35738289143856) (lf 123710025212121) (lf 3162407)) (node (lf 128104447402149) (lf 468418346611146760) (lf 7584161865) (lf 3277179))) (node (node (node (lf 92918464454791) (lf 109963242962996) (lf 92918464454791) (lf 92918464454791)) (lf 97318390276241) (lf 132505178579145) (lf 1085498367919587504)) (node (node (lf 98966516703364) (lf 15301697636) (lf 98966516703364) (lf 98966516703364)) (lf 68723839311931) (lf 1810525) (lf 68726792364093)) (node (lf 55528357437477) (lf 1859779) (lf 55531981545509) (lf 3178813)) (node (lf 483375) (lf 876621) (lf 1049465172316979368) (lf 9664552976)))) (node (node (node (node (lf 4630585349) (lf 10469269532) (lf 4630585349) (lf 4630585349)) (lf 12684992677) (lf 6241755149) (lf 110016382146554406048989228)) (node (node (lf 113811198713999) (lf 138551351017536) (lf 113811198713999) (lf 113811198713999)) (lf 12550824083) (lf 51132995625029) (lf 2007267)) (node (lf 119857237680274) (lf 139100906021021) (lf 139103322218701) (lf 16779034814)) (node (lf 1026915284316102788) (lf 43435608825863) (lf 4353927054535982596134) (lf 3293515))) (node (node (node (lf 2617319431) (lf 12080021539) (lf 2617319431) (lf 2617319431)) (lf 11879702671) (lf 7449862223) (lf 1957999)) (node (node (lf 3422740499) (lf 123158724870216) (lf 3422740499) (lf 3422740499)) (lf 9002857884217955877012) (lf 122610110881943) (lf 8389566549)) (node (lf 778263) (lf 4362592303) (lf 15101321435) (lf 3178773)) (node (lf 1035923583082487942) (lf 127008023044231) (lf 57731273498665) (lf 3178861))) (node (node (node (lf 22541666164743) (lf 109962437656616) (lf 22541666164743) (lf 22541666164743)) (lf 35737416572945) (lf 62128917192777) (lf 8855513644349823500462)) (node (node (lf 46730922074117) (lf 126458199326806) (lf 46730922074117) (lf 46730922074117)) (lf 1531963) (lf 6241869851) (lf 2072827)) (node (lf 6510092317) (lf 869299194305118384) (lf 123709958095064) (lf 3326247)) (node (lf 101716168335497) (lf 119311039013063) (lf 132506789404901) (lf 85771570872336))) (node (node (node (lf 110510650499205) (lf 125356405981236) (lf 110510650499205) (lf 110510650499205)) (lf 132503030833297) (lf 132505178579089) (lf 1085497268139327664)) (node (node (lf 1677910023) (lf 15435915366) (lf 1677910023) (lf 1677910023)) (lf 35738221977645) (lf 51133398294557) (lf 563017030879117372)) (node (lf 55528894341157) (lf 55531042054213) (lf 4280131071041755430980) (lf 3309885)) (node (lf 1532077) (lf 1695949) (lf 909419) (lf 286744))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12d236ec6030db9 0x14cc25a490d8742 0x130c2a5490f874e 0x130e35784ed05a6) (w 0xade15b86a30581 0xb060778195065a 0xada276c2970599 0x12e22a5c0ef031e)) (q (w 0x1a442534911891a 0xd2c10249138df2 0x17a41f54345868a 0x12f434584b6922b) (w 0x1c4c34e870e896f 0x1c3e29a84b6897b 0x1322389c0e1055d 0x109c09949178a92))) (q (q (w 0x91c16941338856 0xccc102834f0e3a 0x164a215c4bd063e 0x16ba2c6c58d0d3e) (w 0x1a9c38d45938d5a 0x4d417581209233 0x1a6425c491b825a 0x1b7c384491d8d1a)) (q (w 0x248624684a8923f 0x248e2a083b3099d 0x1c3a492c0d9055d 0x189443f470f8202) (w 0x233a493c885110e 0x24a646b88d90c4a 0x1b2c495c6df0e19 0x1c32497c325125b)))) (q (q (q (w 0x1c72498c6df065e 0x1a542c149338c9a 0x200416c8804926b 0x24e60da85b0926f) (w 0xedc2d8493b876e 0x202c49d8800927b 0x20042f48815101e 0x12ba49fc8151016)) (q (w 0xb6c40244af8d72 0x1b7c38549419002 0x150c1dc84ce9287 0x251e37182f0928b) (w 0x8124a4c6b90959 0xa0c1b3494b84ea 0xacc34382aa929b 0xace31284bc8557))) (q (q (w 0xff43b487b30f3d 0x1954102468783f6 0x25460c482b6929f 0x1c324a9c6550ced) (w 0x1daa4aac6cb064a 0xd823b5c1fb0e6a 0x1a5c2c149578692 0xcc4365870c92b3)) (q (w 0x257610b820492b7 0x14944afc62b0979 0x258e24684aa92c3 0x259640d85cb1025) (w 0xaea4b3c29d002d 0x6bc16849698662 0x25b61a6820492d7 0x258a4b7c60d0979))))) (q (q (q (q (w 0x1abc16749638d72 0x25ce37084f492e3 0x7ea4bac6990955 0x6dc0f547698ed2) (w 0x148c4ad49778bd2 0xeec4b382ce92b7 0x109c2064967836a 0x158c2b2844709ce)) (q (w 0x25ee351870892f3 0x46c27a442b8856 0xa0c1b2411b8936 0x18b413c867e92fb) (w 0xa5c365896892ff 0x26060bd82aa92d3 0xd724c1c0910159 0x1ac24c2c2430476))) (q (q (w 0x1a6415749878dd2 0x262e0b981cc9313 0x1f724c6c6df0e35 0x1f44395498f80de) (w 0x264e00487651323 0x16242c782230c75 0xc741978204932b 0x244c8879a932f)) (q (w 0x1f443cd499187fa 0x266e31885889333 0x2ba4cec6310b15 0xccc102499f812a) (w 0x1cd439949a1863e 0x1cd637286b08e67 0x129c4d1c6950afd 0x269e14d86b0934b)))) (q (q (q (w 0x26a625383790b11 0x173c4d5c17b0399 0x26be14d8204935b 0x1ac24d8c6950955) (w 0x39425449b38dc2 0x26de3638507136b 0x26e60bd85d50b05 0x22324ddc34306c1)) (q (w 0xd8a4dec89506fe 0x18bc20649bf85e6 0xdcc33e86770882 0x19f410e86749383) (w 0x271633a863d1387 0x1bea4e3c6e70409 0xdfc25349c98c2e 0x273606d88229397))) (q (q (w 0x224e7c60d0df1 0x1bf2395c72d0e56 0x1a64254472d8d7e 0x109431e49d18562) (w 0xf4a4e9c6770cfa 0xbcc37e49d58baa 0x276624b898693af 0x21fa4eac07113a9)) (q (w 0x1cb24edc87706fe 0x106437c49dd8606 0x278606784ae93bf 0x8124f1c2970571) (w 0x176c1ea49e58362 0x264c0fd49e788be 0x27a60cb89e29327 0x27741818693055d)))))) (q (q (q (q (q (w 0x27ae07089dd8d7e 0x7ea4f6c6bf055d 0x1a4437c47658eca 0x1a3c2bf49ef8952) (w 0x1e6e3cd83fc93e3 0x8124f9c3150409 0x20944fac32d0636 0x1a4437e49f79136)) (q (w 0xf424fdc4a713f3 0x162a4fec37f0b9a 0x9844d649ff8c6a 0x1b1c4ba82b0935b) (w 0x280e06d882a9403 0xac2502c21f0575 0x2732503c6c701c2 0x1b43f149cd81c2))) (q (q (w 0x18cc2c54a0980e2 0x28361bc84aa9417 0x283e0b2815d1049 0x1c9639387250011) (w 0x12da393c3490e39 0x182c4e34a1181f2 0x5ac0b78a06938f 0x28561bc84a69427)) (q (w 0x5cc0bd858f1129 0x286614d82f0942f 0xce250dc6df0e39 0x2c219cc22705da) (w 0x1a4c37e4a1d8126 0x2162510c2af143f 0x12344db4a23836a 0xc3407282ae944b)))) (q (q (q (w 0x183c37c4a278d82 0x185c18586fa9453 0xbae17583369457 0xcde373834d0e45) (w 0x27ca516c30d1049 0x13dc2b049f38642 0xac434b8580945f 0x19f421286769463)) (q (w 0x28d612280a09467 0x176e03885db03a1 0x167251bc07103a1 0x27ca51cc4bb0d2a) (w 0x28ee1b2836104de 0xd841b3827b0689 0x28fe28884a8947b 0x432520c56d0b61))) (q (q (w 0x812521c00d0016 0x8641454a458cb2 0x291e1b283610482 0x1322524c5410991) (w 0x1332525c4970a7a 0x1c7a526c1090932 0x1faa527c3490a86 0x812528c07100d6)) (q (w 0x164218bc317064e 0x1b0c2554a5386f2 0x295e44a89bd14ab 0x296602b8059059d) (w 0x16ba52dc173056d 0xd1c18b4a5d8ada 0x26ea52fc36506ce 0x9f41388205062e))))) (q (q (q (q (w 0x15042b149bb94be 0x183c37d4a6188de 0x1c742d382ca94c7 0x11841eb4a658692) (w 0x29a611d836494cf 0xd144f9827b06cd 0x812535ca3b0696 0xd9c1a1834704fa)) (q (w 0x6ec1654a6d86c2 0x29c61a482ca94df 0x29ce014802b056d 0x296a53ac5430991) (w 0x171c4614a77819e 0x1ae446c4a798bba 0x14444904a7b8d6a 0x18943854a7d8d72))) (q (q (w 0x2a061d084ba94ff 0x24424aec23d12b9 0x16d42fc4a838da2 0x2a1e016858e950b) (w 0x2a262f584810cf9 0x133a399c7330011 0x177c2d84a8b8a86 0x1bc1eb4a8d8ada)) (q (w 0x2a4613889f2951f 0xb2a549c4610cdd 0x1c9a534c34714d2 0x174c47d47278d3a) (w 0x6f41674a958bb2 0xd941a389f2952f 0xd3c4b64a9986ce 0x1b340cd82bc92db)))) (q (q (q (w 0x2a7612382ca9537 0x2a7e36f834f0e3a 0xa5c2768243059d 0x2a8e2b4859e9543) (w 0x132a502ca050579 0xbcc52d4aa58a86 0x2a9e17686b094b7 0x1682554c96d09d9)) (q (w 0x1b4c1d08aab8ad2 0x2abe1a484ec955b 0x2ac614b8a9f132d 0x235a559c9c70e39) (w 0x2b255ac7ed04c6 0x81255bc04d00a6 0x28fa55cc3290632 0x286a55dc6c701ca))) (q (q (w 0x1c7255ecab90482 0x15b42d64abf8d52 0x2b0e10e858a9583 0x1c8438f8655138d) (w 0x2324183882a958b 0xff44cc8788958f 0x183c30a89998712 0x17742ec88c69593)) (q (w 0x2a645488a6c9597 0x2a46352859094db 0x28fc4854a998e12 0xdfc47e4acd9072) (w 0x8840cf4acf9192 0x14c51a4ad1805e 0xf161b983c4946b 0xf0a32fc6070cbd))))))) (q (q (q (q (q (q (w 0xddc2b743c386e6 0xf061b983c08adf 0xe5224ec3750939 0xdc41cb439586e2) (w 0x248e2698922872f 0x18ea31cc6050c71 0x181431e463b8c0a 0xce638283388c0b)) (q (w 0x187231ec2d5155d 0x17f4311461d8bfa 0x18862fe86208c47 0x6aa30fc5fd0c3d) (w 0x5b40d641ab82da 0xa560b78294835b 0xe221c5c3690715 0xdac1d6438986d2))) (q (q (w 0xec61b583b0875b 0x60a1d7c36b075d 0x17fc324418382d6 0xe1e1b483868c93) (w 0x191a325c5ff0c95 0x18042b546478bfe 0x6160b581848ad7 0x24c20c3c16b030d)) (q (w 0x134c4a249318d96 0x25de03d8976928b 0x282a4cec6c91339 0x16f45564a0b8d92) (w 0x2436369890c955b 0x26e2487c6d3121d 0x1b2454c49b98d8a 0x2abe35f8a3e9533)))) (q (q (q (w 0x27024bcc37112f1 0xdcc4b342018402 0x27062fe8ac892cf 0x2a02215c6df0855) (w 0x1cc40044a818da6 0x1ca639480088e63 0x7ea004c72f0011 0x1d8c0fd472f8ec2)) (q (w 0x7ee3b381fa8ec3 0xa523b1c7730529 0x1dc414a47678eea 0x1dc63cb83fc852b) (w 0xff23b9c79907f9 0x1e7c1fe47758f3a 0xff63d083fc8f2f 0x15aa3ccc7b90ad5))) (q (q (w 0x1edc2b5479d8f7a 0x1e863dd856a8f3f 0x1b722b5c7b50ad5 0x1f6c36e47b58fae) (w 0x1b763ec86dc8f6f 0x1cba3abc7d30ead 0x1f4c14a472f8fa6 0x1dc63e98770852b)) (q (w 0x1de22b5c7d30ad5 0x1f5439447798faa 0x1d863ea87608e53 0x1e7a3b9c7d50ee5) (w 0x1f4439c479f8faa 0x1d063e887408e73 0x1d6a3a7c7d10e9d 0x1f443c4475b8fa2))))) (q (q (q (q (w 0x1e4e3e887928f13 0x1d423ccc7d10f31 0x1f2c3c547518f96 0x263e580088f17) (w 0x1dd20fdc7cb03f5 0x1ecc3a247758f96 0x1e363d9878c8e8b 0x1e5a398c7b30e61)) (q (w 0x1e143aa47978f66 0x1d7e3c2875e8eab 0x1d1a39dc7850e75 0x1e143c047478f0a) (w 0x1d2e3c2874a8f03 0x5a202c405002d 0xdc400b437586ea 0x1e16421801686e3))) (q (q (w 0x5a3d9c8b5002d 0xddc00b437386e6 0x1006200801686ef 0x5a205c40b002d) (w 0x22c400b47b990ba 0x1ef645180168f77 0x5a3e5c8a7002d 0x22e400b47d19116)) (q (w 0x1f5645b80168fa7 0x5a3ebc8ab002d 0x202400b47d99166 0x202645780168fb7) (w 0x5a421c875002d 0x20a400b47e98fd2 0x5600a840c802f 0x1032007c00f0819)))) (q (q (q (w 0x5c43ce40138026 0x1e760b887a0881b 0x1e7a2b5c1710ad5 0x5c43cc479f82e2) (w 0xd661ac8abc8f33 0x28c23d0c3691381 0x5ec2c2482982f6 0x5ec4ac82ac90bb)) (q (w 0xc04181883a90eb 0x17742e988c09117 0xa4414789929147 0x21d63628874914f) (w 0x17ac240839107e1 0x22be35e8a629157 0x19fc37182790669 0x1b2431284bd0e12))) (q (q (w 0x11ec33a48b18bda 0x151400948b38c4e 0x89c38648b58a7e 0x85c0d048b78c72) (w 0x6dc2f4897703d2 0x22e64b682cc8343 0x256643b83a11101 0x1caa4bbc64d0ced)) (q (w 0x12e425b84950746 0x14ec29c8796892b 0x172c2eb88c09383 0x23f42e5890a9463) (w 0x16ec2e5890094c7 0x22de45b8708957b 0x2b2635b86bb10fd 0x2b4e43b85d110fd)))))) (q (q (q (q (q (w 0x7a4165834d12b9 0x19342f3859303d6 0x175c5494ad5836a 0x19340da85ae9527) (w 0x2b662f6856d15af 0x2b6e131806b03a5 0x2b760bd86c50559 0xd6456fc34b06c9)) (q (w 0x9bc56f43599572 0xd8256fca3d1572 0xcc15c435986b2 0x2b8e3c3838695c3) (w 0x2b9615b8ad10269 0x1af42c0868f0df1 0x1244247899095cf 0x2bae06d84ae95d3))) (q (q (w 0x1a5415b81730b05 0x1b0c25784a7019e 0x2bbe4ba82ae95db 0x1cb6396869313d9) (w 0x264e0d381a91325 0xd244f6c6df0e3d 0xcc111819e95e3 0x1c3435482b90576)) (q (w 0x68c0e64033897a 0x9bc1024af382e6 0x11741fe4af584f6 0x14b438d445788ae) (w 0x17fc334445d8c7e 0x5ac0e64af78bfa 0x23410a4af982da 0x1e5c3e18622811b)))) (q (q (q (w 0x2bf60d681cc95f7 0x278a57fc4f712dd 0x10b431c4b0185aa 0x2c16371870c9607) (w 0x1f42583c42d0e19 0x2c260078013002a 0x2c2e038837f07ad 0x2c36048807f0169)) (q (w 0x199a587c4f70951 0xb541664b118c1a 0x2c5607c863c9627 0x199a58bc49f0d35) (w 0x213258cc5fd0bfe 0x2c6e0b581710b02 0x242258ec60f0afd 0x2c7e2fe86030df6))) (q (q (w 0x1cbc590c7770621 0xd241ae4b2385ca 0x183c2828ae6964b 0x1be43018b22964f) (w 0x180c37c4b238e06 0x2cae36c86fc9653 0xda425342fd85fa 0xa5c15f4b2d86da)) (q (w 0x1dc43df8620965f 0x1cbc3b64b318bfa 0x8c2c2476d84ce 0x2cd63b887a29667) (w 0xaea59bc20d0c41 0x160259cc29705aa 0x91c4cb4b3b8c02 0xc845624b3d8c0e))))) (q (q (q (q (w 0x2cfe16a834906be 0x2d0608581090fa5 0x1a6a594c5fd1651 0x82c3814b438ad2) (w 0x18641c189a4968b 0x2d2617b8b2a968f 0x186420889f10df1 0x2d3602285a09697)) (q (w 0x2d3e118822f1545 0x1adc5a8c5690b01 0x2d5621f859c96a7 0x2d5e19283231075) (w 0x2d6636583251671 0xe1a5a6c0431699 0x105459b43878822 0x2d76326867c96b7))) (q (q (w 0x73a5afc5690afd 0x5f45994b6180e2 0x1b2c19289e29667 0x10745984b6385aa) (w 0x105c20e85849663 0x34c068851696cb 0x1e6c3ba872b0f5e 0x2cdc3b587c481a3)) (q (w 0x10742bf45178bfa 0x2da6326872096cf 0x17945b5c3b70b59 0x12141f54b6d8c9a) (w 0x2aae3678aaa96df 0x1d5e3df87570359 0x2cea5b8c07107a9 0x15d434d4b3b8bfa)))) (q (q (q (w 0x27c437d45758dda 0x2c4e14b8b1296e7 0x1eea5bac03706e1 0x2dde00780150026) (w 0x74a5a2c20d1689 0x2a8a5bcc17d00ca 0x19342d94b7b8d9e 0x2c2644d8b0896fb)) (q (w 0x2dfe20884151349 0x2e062fe86010afd 0x250a5c1c6531319 0x2e16365832f0c5a) (w 0xdca5c3c1a305a5 0x10544894b89802a 0x1f0c30f44158822 0xb242684b8b8f2e))) (q (q (w 0x183433f4b8d8e46 0x2e4636b86fc971f 0x2e4e2f2864d0b5d 0x2e5612782570ed1) (w 0x2e5e32881bb0b5d 0x2b125ccc96d13d9 0x2cfe1a48b3f04fa 0x5400780130fad)) (q (w 0x1aac2d648e391c6 0x17941db864d09a2 0x2e7635287229737 0x2df45cd85ad0592) (w 0x1c7a5cdc3b70c9a 0x2e7e36f8b8512da 0x129a092c12509c9 0xd145624ba1891e)))))))) (q (q (q (q (q (q (q (w 0x9c41a28ab29747 0x17945cd4ab384fa 0x2e9604880b09737 0x6fa5d3c6e30e15) (w 0x4c5ba4ba98216 0x2eb61cc89d49757 0x2ebe13e82710409 0x13425d8c6a90579)) (q (w 0x1aac2d84bb38732 0xbcc4fd4bb589a2 0x183c4d24aed95da 0xd9a5dbc6c30a0a) (w 0xee45c44bb9850e 0x9cc0584b898766 0x5400987d49777 0x1b5c37c4bbd920e))) (q (q (w 0x15be304856e977f 0x18261f7802d07cd 0x197a570cae10575 0x27b44c68bc18492) (w 0xe3c23c83e89787 0x42c26743e980fe 0x12641ba43b98772 0x271632989c4978b)) (q (w 0xec25e3c6550e39 0x1b544eb4bc98f2a 0x2f2e06d8aae93af 0x1af41be86190afd) (w 0xe243c687c2979b 0x84c0118bcf8c3e 0xe0c4894bd18952 0x167230cc6bd0c32)))) (q (q (q (w 0x1f425e9c439086a 0xb2a5eac07700fa 0x1af45764bd7869e 0x2cc01380b095db) (w 0x2f663268678804f 0x20b25edc1af0595 0x2df2285c5050a16 0x17c41db8bdd836a)) (q (w 0x2f862a384c897bf 0x12ba56bc5e715ad 0x167a5f1c38501be 0x1b5434787230c7e) (w 0x1bea5f2c6cf0dfa 0x131c1e04be78606 0x4825f4c057088e 0x32c24e4beb818e))) (q (q (w 0x2fbe22383c497db 0x1c225f8c2231285 0xd241ac4bf38c4a 0x2bb61bf8aec86b3) (w 0x2aca5fac60f16e5 0xdfc1e94ab38c9a 0x2fe6313867e97ef 0x2fee00a800f0f71)) (q (w 0x2fd6362830317e9 0x21b25fec60d0afd 0x250a5ffc8670b96 0x195455c835f0ce6) (w 0xe742ce46739436 0x21a2601c6411803 0xfaa602c85f0b8a 0x1e1c1c44c0788a2))))) (q (q (q (q (w 0x3e45414c098e4a 0x303604980b49817 0xd72607c5350aa9 0x65c2c54c11864e) (w 0x175c4364c138c52 0x305e36189ca982b 0x2bb260cc56d0b15 0x92454e4aed8ba2)) (q (w 0x306e07687b8953b 0x197a60ec6d31221 0x27b454f85a70896 0x29c41a48a1b0ce6) (w 0x2bae1bf8aea8ce7 0x6ec32c8abf14e1 0x308602a81be983f 0xb2c06180550f71))) (q (q (w 0x3842544c23859a 0x3f40818732984b 0x12563cd83fd092a 0x15a4613c6bd1639) (w 0x30ae3a7879a9853 0x1c8438f8a9d138d 0x1b45334c2d92da 0x30c611d81be985f)) (q (w 0x27a2619c4810cfd 0x144457549e9865a 0x30de0778a9a986b 0x12ba61cc9a30955) (w 0x16e42c04c3b86fe 0x3bc60d4c3d8ad2 0x134c24085629837 0x136c27084a8987f)))) (q (q (q (w 0x1ae407084aa89c3 0x2532620c36906da 0xbbc4ae494d85b6 0x2cb24aec36706c2) (w 0x1c82621c5050d7e 0x134c2ad4c458caa 0x1582624c481188f 0xed42d64c4b890e)) (q (w 0x1c6a626c657076b 0x25c48d4c4f8c9a 0xdb41b584ba98a3 0x31562a2872098a7) (w 0xc041574c578ca6 0x17741e94c5981ca 0x31761b4836b18b7 0xada62fc32b0979))) (q (q (w 0xb6c15b495d92ba 0x1c462e4c618322 0x1b7c194870a98bb 0x24aa631c6330d92) (w 0x24aa632c3310a46 0x18fc2ce4c678662 0x132402b84ca98d3 0x31b6312858a98d7)) (q (w 0x2f0638d8bc10e3d 0x2fca637c2850cf9 0x6dc2d84bf38d92 0x3182638c3bb0ada) (w 0x189448f4c738646 0x33c4b1491f8d92 0x2e9e3128ba698eb 0x18ea63bc23d0cf5)))))) (q (q (q (q (q (w 0x15b42c74c798452 0x25ce29e897298f7 0x13d253fc6c914fd 0x1c8227ac53f0dca) (w 0x16ca63ec443088a 0xc144e44c7f876e 0x3206113863a9393 0x19b2641c49718d5)) (q (w 0xc0c1564c8584c2 0x11fc04a80b4990f 0x1b7c1988a7e9913 0x32360b9858c9917) (w 0x19f2647c1c10bed 0x14142534c918ca6 0x125c2a384ca9927 0x325e24b84ca992b))) (q (q (w 0x12d264cc6df149d 0x12d264dc4bb027e 0x4fc25d4c9d8a6a 0x32860da81e8993f) (w 0x1582629c6d118a5 0xd241684ca388a2 0x329e0da82ce994b 0xaba552c4991549)) (q (w 0x1b3415e4ca9851a 0x15145c14cab852e 0x32b6110819c9707 0x32be16b81911955) (w 0x209a62ecc5d100d 0x2040f448278646 0x11bc4e24cb18bd2 0x543e549c587fe)))) (q (q (q (w 0x235646a8013001e 0x133c26583bf1789 0x148404a812c978b 0x252e134894a9967) (w 0x2684328826d0ced 0x123425d4cb5897a 0x107426d83fc996f 0x32ee01b819c9973)) (q (w 0x24e265ec3311049 0x170c6014cbf8ada 0x35c07387328b87 0x330628289fa9807) (w 0x3c00980150fb5 0x125c4b94cc39032 0x11d400949738a32 0x175c4804cc588d2))) (q (q (w 0x25b450d4cc78b8a 0x89c17482049993 0x2ef2665c70d0e12 0xaba483c907001e) (w 0x125c5f048a7914e 0x1b4408084b8977b 0xedc5204be1891a 0x2b2c54a85c71202)) (q (w 0x18d42c84ccd8b6e 0x32fe2f18cbe999f 0x3346125844d0cbd 0xeba669c6a914d1) (w 0x32bc4264cd5886a 0x335e2e385bb107a 0x1e1266cc4210cf1 0x2f6a66dc2bb0186))))) (q (q (q (q (w 0x5b45b04cdd868e 0x18fc33d4b6182d6 0x213c30686cf0b3e 0x17ac2f284851636) (w 0x98412f88530fc2 0x2d844228af9049a 0xb5441e88410ffe 0x16dc0b8816d05ae)) (q (w 0x98457c4cdf8d6a 0x338e0d9878499c3 0xae2672c14f0ffd 0x21440d781d713e6) (w 0x337c672884114e2 0x29ac3f041d7852e 0x17ac4298af904c6 0x75c41e8b61108a))) (q (q (w 0x16dc42886cd0ffe 0x75e672884119be 0x17d266dcae119b5 0x21444f981bb14da) (w 0x210414b8cdf14e2 0x6fa0ebc1d719ca 0x1a74538898514ca 0x29c402a81d719b6)) (q (w 0x210431e829719be 0x27cc1af41d799ca 0x29c40eb81af03ba 0x337c67288410692) (w 0x19ca0ebc29710a2 0x1b2c14b885105aa 0x33220eec1d710aa 0x1b3c2cf8b850c7e)))) (q (q (q (w 0x211442985e5109e 0x1ffc57c8b6104c2 0x16dc0b8885102da 0x77442081d710aa) (w 0x64455882b883bb 0x2154365829710a2 0x250a339c2d703ae 0x215436588511562)) (q (w 0x1adc2c0860d03ae 0x5c40b58673109a 0x77441e82d70b6e 0x56c31e884083af) (w 0x1ffc07681dd903e 0x1e1407781dc8ce7 0xa5c16781b30ce6 0x7a20eec7ff05ae))) (q (q (w 0x25b2339c18f0052 0x1e1402581e90312 0x75c42882c90ce6 0x2b9a339c0c305ae) (w 0x1b342e0884d0c1e 0x215457088530a22 0x21045b189f30506 0x211c40f81ed02b6)) (q (w 0x213c0c780ef0052 0x1540d781b50f0a 0x77406186730596 0x75c14b816b10a2) (w 0x7920eec7ff05ae 0x36c53e4673847a 0x6cc063810c903f 0x338a532c2cb05e2))))))) (q (q (q (q (q (q (w 0xbc427682cb018e 0x63c0c482050686 0x27cc15d82b70d3a 0x77416b829710a2) (w 0x210466e8ce51082 0x77614b82d719ca 0x1b44391852d0971 0x338e5b0884499bf)) (q (w 0x2972672c5dd16c1 0x1ae44234a5d8376 0x214c24280b299cf 0x3394422884104c2) (w 0x1f8402d8af9049a 0x5ac0b681cf00d6 0x33960ee883d0ffe 0x1f84672885114d5))) (q (q (w 0x20f40b581cf00d6 0x9140b687ff03ba 0x2132535c29717ae 0x171c2e9884f14ba) (w 0x75c14b8a9d14d6 0x214a535c1dd107a 0xe643f083eb090a 0x97c02d884506f2)) (q (w 0x2d8425585a104c2 0x1ae42468af9039e 0x5ac0b685c7108e 0x77441e81d702e2) (w 0x1b4406782d51082 0x16025ebca6b0ffe 0x19e4426860d0d6e 0x1f84328848514ba)))) (q (q (q (w 0x98412f884510a6 0x5ac57c8b61049a 0x194452e4ce582e2 0x17642e98853109a) (w 0x2f5c672c84f19ca 0x21040ee883d03ae 0x2f5e53587ff05aa 0x211442683b71519)) (q (w 0x17642ee85d3199a 0x16cc1db8ce2951b 0x6ec54687ff03ae 0x19640ee883d1092) (w 0xb546708840951b 0x33360ee883d0b8e 0x19241d687930f91 0x2d842d0859f087a))) (q (q (w 0x7d40b8800702da 0x20f42e386cf0ffe 0x213c003cccd03ba 0x29ac5eb81f5951a) (w 0x7d60fa8a6a875b 0x214c3f084850cf9 0x934130825f0c7e 0x5c40b68af90b3e)) (q (w 0x2d8442287c98da2 0x77441e81d719ae 0x21043ff81f5075a 0x1ffc6728a6b05aa) (w 0x75c53582d51082 0x21220fac1dd107a 0x2db21d6c6d116da 0x174c4268a6b8ada))))) (q (q (q (q (w 0x177442285c7109e 0x211a546c5d910a6 0x5bc36a869b091a 0x214c1d68ce702e2) (w 0x174c426856d0bb2 0x171c42785dd108a 0x24620b7c1dd107a 0x1ac424584b50a5a)) (q (w 0x19342d6839902de 0x171c427856d075a 0x176442985dd108a 0x21343668a8d1092) (w 0x75c0ee883d0ba6 0x1894426416f852e 0x2a361268b24875b 0x77441e816f15f2))) (q (q (w 0x7d442889f305aa 0x213c2428bd897af 0x210413087c910a6 0x2be412681d717ae) (w 0x1ac3f08b61108a 0x5ac0b681cf0ffe 0x2f660ee883d02de 0x1ad435b83ad10a9)) (q (w 0x33364e386b0875b 0x14b419b4cd78916 0x16b41cc8cd7096a 0x18a42b682050c9a) (w 0x213c1d68b1b0d9a 0x210413087c910a6 0x1b445ec860d17ae 0x7d40eb829710a2)))) (q (q (q (w 0x1ffc5b0884515f2 0xcde0ee883d02de 0x1c2768ba90595 0x18a44b68a6b109e) (w 0x21140fa829710a2 0x77441e87ff16c2 0x1a0458d83371092 0x1e12003c16f0c1a)) (q (w 0xd0c24c8b130216 0x88c2c382050d62 0xb544f98b0115c2 0x1c42982611082) (w 0x1b543408b1b0d9a 0x2be40fa829710a2 0x21240ee883d02de 0x336a003c60d066e))) (q (q (w 0x8141a18b130216 0xa5c58082230b0f 0x7d442889f305aa 0x1acc3668b1a8447) (w 0x157429e8b888f0b 0x212c26988ab07de 0x1be427b88470a0a 0x2c6c312862710aa)) (q (w 0x9844298485075a 0x1c3c282231082 0x2be40eb88510c1a 0x1f845b0884500b6) (w 0x5b40e787ff00d6 0x77441e816f02d6 0x167a003c3371092 0x18fc535884f0d9e)))))) (q (q (q (q (q (w 0x98442984850cf2 0x9340b8816d1082 0x2c040cb85868447 0x1b3411182d513e6) (w 0x20f40eb829710a2 0x7d60b781f503ba 0xde424184d307e1 0x54435b85831096)) (q (w 0x212400381f5109a 0x1ac42287e1066e 0x73c02d87ff16c2 0x5c40b5816d15f2) (w 0x5bc0ee883d03ae 0x5ae0cb8a0a800f 0x24820b6c64d1435 0x15b45b5416f8d72))) (q (q (w 0x75e0c481e482e3 0x301a0eec4290729 0x141449041f580b6 0xcde30f86fa8447) (w 0x25f21d6c3c90aa9 0x11241e045878692 0x18fc33347858b5e 0x1f863c289388f93)) (q (w 0x6d441ec29b0595 0x21161cc8cbe9083 0x25ba3ffca130ffd 0x8a431c484985e6) (w 0x1e441d74639885e 0x213632a8ab89097 0x286a427c4430ac9 0x141439648518692)))) (q (q (q (w 0x21561798afe90a7 0xe52455c56d1275 0x19346644921806e 0x11ec33f493b8c5a) (w 0xcac4b0497d8c56 0x1c3ff883e9427 0xdbc3ce4007908e 0x1e661b787988f3b)) (q (w 0x15aa206c36f0819 0xdbc3cf456b86de 0x1ffe2178c788f3f 0x201a41fc66516b5) (w 0x16ec55548479882 0x2be62dd8b7a9557 0x2e9a4f4c6cd13d1 0x17f465c4aff8d92))) (q (q (w 0x22ae2f188aa9637 0x2d4a42ec6c510b9 0x143430c4b538b76 0x102620489c48c33) (w 0x6824e2c2d514d9 0x1b1c57741a18016 0x2bbe2ea8b0a94db 0x2bea4fdc6bf13f5)) (q (w 0x1b0c4d24afb8bfa 0x2c2e35f8b46934b 0x27e25a3c6c316fd 0x1b2c0194b5b8d0a) (w 0x28e63698a388067 0x32da5b0c5cb184d 0x1b144144b7b8da2 0x2dce35e8b729053))))) (q (q (q (q (w 0x10525a5c6bd1695 0x1bcc2ba44158d7e 0x1bce2f38cb48aeb 0x22a5bfc6b517c9) (w 0x3da044c0890016 0x682045c0f3001a 0x143458540f380f6 0x6862098b4681ef)) (q (w 0x2d2a585c34f183d 0x143420a4b478826 0x171c2e988f4882b 0x1fcc2dd87f49697) (w 0x13e428183fc8fe7 0x5ec3628582974f 0x545d54ba98ad2 0x2f5e53c8c049757))) (q (q (w 0x263e528898f1015 0x4d2528c5bb1751 0xaba31cc4bd0c72 0x6041584bd98d76) (w 0x2f960038c088303 0x2092587cb0f0e11 0x10a425e4c058a46 0x30262138920980f)) (q (w 0x157c2b0848109a9 0x23e647c8b76983f 0x12f25bbc6df0d61 0x12a2613c62d065e) (w 0xac2620c6950d06 0x264263cc6830d2e 0x307425a80fd074e 0x18442bf4991800e)))) (q (q (q (w 0x1a54342837d0c23 0x1a1624b84d086fb 0x30761fe84fd094d 0x32d6003873317ca) (w 0x32de28689df094d 0x3a265cc2350c95 0x335e00387250e7e 0x231a66dc209030d)) (q (w 0x28c651888fb0ba2 0x1f7a670c6590b65 0x2912671c14b02aa 0x157a522c5b50c0e) (w 0xe04574484f909e 0x1bdc30a84a9095e 0x150c2684ce5800e 0x33a6290856099cf))) (q (q (w 0x8d43364ceb88f6 0x15142b04ced845e 0x6d45384cef88d2 0x3844144cf185b2) (w 0x15402c84ce99e7 0x292e1db8a4a99eb 0x33de08085390971 0x1c4a67cc795075d)) (q (w 0x11c40074713851e 0x18cc3844cfb88fa 0x1c4c948b7916e 0x1c9600387249327) (w 0x1ca2004c0070011 0x1c5744729800e 0x1cce003873295d3 0x1cc2395c0070e55))))))))) (q (q (q (q (q (q (q (q (w 0x1c3b44731800e 0x1dae003876a8ed3 0x1cba3b2c0070ec9 0x1c3b0472f800e) (w 0x7ee00381fa8ec3 0x1a1a591c0071645 0x1c5ca4687800e 0x1db6003876c972b)) (q (w 0x145a068c00701a1 0x1c24a4517800e 0x229e00388a6892b 0x5c2003c0071805) (w 0xe942d041718bc2 0x6d42f185ae9807 0x1c9439b4cfd8ada 0x61439887528e6f))) (q (q (w 0x1d943ad81aa99ff 0x340622f866c8357 0x2022681c7b50d35 0x23bc00a800f0026) (w 0x18ac23b867491df 0x341e39983fc9a0b 0x112c6614d09886a 0x10b450d89ed09ce)) (q (w 0xc943658943125e 0x34362a28cc29a17 0x132a685c3491a15 0x19fa687c4990212) (w 0x109c6034d118c4a 0x21364268a1a980f 0x183430785911025 0x25ea689c6ad0d46)))) (q (q (q (w 0x364416497b8d52 0x8a411381349a2b 0x1dc43d585129a2f 0xabc0108cfe8a27) (w 0x8741b14cff855a 0x6642c64d19844e 0xe8c003840c9a37 0x3fc3954d1d8742)) (q (w 0x348616b89e29a3f 0x6de0db83bf0b61 0x1e6a691c0b919ad 0x26ba692c5330a5e) (w 0x26be16888b9035e 0x349e28880e51441 0x22e42d486351a35 0x1c8a694c393059e))) (q (q (w 0x1b1c62c4d2b92da 0x34b61bd8d0698b3 0x1612697c5050951 0x177c2d74d318c1e) (w 0x1e6c3c983ae9a67 0x34de07081169a6b 0x181e303860b0e39 0x181a305cb3508c9)) (q (w 0x185c34346078692 0xb2c61082cc9a73 0x34ee03581d09843 0x284267cc73319f1) (w 0x28462da82d30732 0x34f62c58cbb0b11 0x129a40cc14f1031 0x13dc25e4d3f89ee))))) (q (q (q (q (w 0x350e29184bc9a83 0x35161fe81050e65 0x16026a3c2970595 0x2dca6a4c20f0426) (w 0x1a8c1654d4b8c1e 0xa3c14889929a9b 0x35461bf8ba89a9f 0x1ca6a9c17903a5)) (q (w 0x1d3c3b247378e6e 0x13f437c4d558306 0x14b45f04d578dae 0x356e03881d29ab3) (w 0x6fa6aec9930399 0x1f3a0edc04d03b6 0x206444d4d5f8ed6 0x190c34346078c0e))) (q (q (w 0x226e28289ea9033 0x1b04307817b1879 0x5cc3078c3c9ac3 0x35960b982aa9ac7) (w 0x12a26b3c0e114d9 0x14145764d698916 0x35ae14782ac95db 0x35b6070837f14d9)) (q (w 0x35be1bf84fd1741 0x2e526b8c72f0f7d 0x95c0e94d738e62 0x2cd42334d7582ee) (w 0x3f40698116966b 0x5f41c285829aef 0x6a41d58aaa9af3 0x35f603883d69af7)))) (q (q (q (w 0xd5a6bfc4830ab9 0x136c37c4d8184c2 0x43c0b74d838dae 0x40c3994d859506) (w 0xbec37d4d8781fa 0x15f41564d898db2 0x363616b84ec9b17 0x363e2b4837f16c1)) (q (w 0x258a6c8c25d06ad 0xa3c1734d9386f2 0x157c24184d49b2b 0x53403a4d978ac2) (w 0x19ba39dc3fd0e76 0x123465b4d998826 0x317a6cec6b51b37 0xf742c64d9f8a46))) (q (q (w 0x1a3c2cf43dd87c6 0x8cc11b859e87c7 0x368e0d48c029b43 0x26e26d2c4c70b69) (w 0x26e60bd837f18f2 0x24d263cc6cd1671 0x39c395493586fe 0x36a621e866c9b4f)) (q (w 0x36ae3cb81770ed1 0x36b602f8103022d 0x1046d7c04703a1 0x10d46d44db1875e) (w 0x10fc21b866c9b67 0x1f742418c0c9b6b 0x348a606c81102a6 0x2a0c25a8db7808a)))))) (q (q (q (q (q (w 0x36e6403848d0da2 0x3a46d880b916f5 0xff43cd87470f26 0x5f40e94747900e) (w 0x1ca26dec01b1b77 0x1146d88791020a 0xda454184b51b66 0x1b4424684ab070a)) (q (w 0x54c2324db38d72 0x1eac28a860f0cde 0x13846da87710f46 0xda41308af71b66) (w 0x123425584a9082e 0x940e94db38d72 0x36c466a8da89b7f 0x12d402287330f2a))) (q (q (w 0x36a624686d11506 0x24aa6e0c12706ad 0x4540e84dc385e6 0x1ccc1d584ba822b) (w 0x18543374dc59b0e 0x2d9c2534dc7882a 0x1d8c34d4b678706 0x19223b1c60303f2)) (q (w 0x70c5518aab087a 0x1f143e78b3716a6 0xe2460e4dc9969e 0xe9c5aa4c1d8f1e) (w 0x1cac3b1879b1322 0x14524c8c48d0012 0x14525aac7750f5e 0x12d46c384e10f62)))) (q (q (q (w 0x12ac20b83690976 0x14526e5c48d0952 0x335425a4dcd87f2 0x37462968b9e9b9f) (w 0x1ccc25d805f1b5d 0x18043b14daf9b0e 0x1ae427e8b909ba7 0x2e0426d80d09723)) (q (w 0xdfc60b83a30342 0x10ec06f848d15de 0xff46b783ae81a3 0x1b2c6324d6f8f2a) (w 0x2e043998d6e98cb 0x2bbc1bf80d10342 0x34c06f843b19f2 0x6861928cbc81a3))) (q (q (w 0x6b2577c63d1049 0x32f60e781d3045e 0x375628d85211611 0x224c6ebc4830ac1) (w 0x12a427b8a570fce 0x29c26ecc6b9091a 0x18f40868ddb80aa 0x4e4060828d05aa)) (q (w 0x376405b848d0962 0x3f46bb806b0aa2 0x1b4425484e11322 0x14b40a785710542) (w 0x2d9c6bc8d7b17c2 0x376635c848d0ad2 0x26426eec2d514e1 0x2d9c6ec80d319ee))))) (q (q (q (q (w 0x1ae42b48d7b1af2 0x2d9e150848d0da2 0x372c3d5843b0ee1 0x12ac20b84e10a2a) (w 0x12a26e5c48d0952 0x376624686b90aa2 0x361c399805f022d 0x12ec00283ae9bbf)) (q (w 0x1dcc6c38ddf0f22 0x22646f0c53b07fa 0x12ac20b84e10da2 0x378e24686b90952) (w 0x378459d817316c5 0x105c27086d11bc6 0x12ac1c2837f0952 0x29c26f2c6b9091a))) (q (q (w 0x3bc07687b3037a 0x29f441b8323056e 0x23fc0b9829705aa 0x378435c8b3b1212) (w 0xdfc1c28de51bc6 0x12a425584e1082e 0x378624686d10d72 0x12ec6f1c047039d)) (q (w 0x32f26f2c10300be 0x1ca425d87590222 0x37c2468de501a2 0x68459740d181a6) (w 0xa5459041a18d96 0x15dc380869b05c6 0x136c27184a70afa 0x22741298b22852b)))) (q (q (q (w 0xb0c66f4b2f9896 0xafc34e869f0b6a 0x27c4fa8297056e 0x146c5848657089e) (w 0x1f9c2418b2f0a42 0x1ae4252857d029a 0x5cc067852d0542 0x224c06d882502ee)) (q (w 0x123436884bb0732 0x192c333444f8c0e 0x312c44e82530c1e 0x13dc0a687e708ca) (w 0xe8c446844f094e 0x1ccc3d187c70976 0x1dc43b98d871b5e 0x226406f852d07fa))) (q (q (w 0x5dc14a80f7112e 0x378406d80d301a2 0x1ae4368848d0542 0x227c29a853b1126) (w 0x5cc06d80cf0342 0x2d9c0a78de101a2 0x68635c86d117c2 0xb5415b83211859)) (q (w 0x14b414ac607052e 0x378406880cf02e6 0x2d9c0d086b90da2 0xada068c14f17c2) (w 0x33c06d8173104e 0x222416a84ab0b06 0x1ae4068836906de 0x1cea068c14f091a))))))) (q (q (q (q (q (q (w 0x3f46bb84bb0876 0x2b9460d803b1322 0x15c415086d10646 0x13840a7885905aa) (w 0xdfc254841709ee 0x1ae424684ab070a 0x34442d8be110d6 0xc9401941a18ad2)) (q (w 0xec42584ba8067 0x14ec60d81010ee6 0x208419181a115ca 0xdfc019886f14fa) (w 0x12ac27084f7082e 0x123436886b90952 0xb54435885b0ae2 0x2f840a780d110b2))) (q (q (w 0x2b444ae812a8067 0x181c2b88323056e 0xcc06780db1042 0x3440a7885905aa) (w 0x148c60f86388067 0x6863d5851481a3 0x1a1c3df86d9066d 0x1bea19bc4fd0ee2)) (q (w 0x7bc0d6436f8db2 0x32f466d818703a2 0x1cee3af8cbc889f 0x374c5b8843707f9) (w 0xda46c3800917ca 0x682413c4b301fa 0x24120d0c771066e 0x11942f5884b8cce)))) (q (q (q (w 0x1e2424187a707d6 0x23dc46288ed0fee 0x26641c485fd0bfe 0x1c4032806b0aa2) (w 0x45c1cc843b00b6 0xda420b81010976 0x12a425584e106f2 0xcc24686d10d72)) (q (w 0x148c44f47a797c2 0x1ccc66d8de492bb 0x37924c8c7551b5e 0x374c3a88009030e) (w 0xb8c34d4ad183e6 0x227c3668c6685c7 0x1a6a572c895104a 0x53c57246dd8dba))) (q (q (w 0x36c56883fd0a1a 0x34c35c8c531322 0x1b4424682a101be 0x12ec21d84db09ee) (w 0xcc3d3810117c2 0x74a597c6d1091a 0x1b64188820f0416 0x36c25b3ccb70e06)) (q (w 0x1d441d58de519b6 0x1e543bb877d0e4a 0x2574572477d9322 0x2d9a4aec893104a) (w 0x1ae424684a70832 0x2274105866e95cb 0x1c0c2f586d90622 0x1f9c24183eb196e))))) (q (q (q (q (w 0x2574572805b00d6 0x104420c888d0efa 0x226444983fd06f6 0x264425d8399112a) (w 0x129c1bc82a118a6 0x12343688cf70d72 0x25763038b9e8efb 0x2cbc29a814f0ef9)) (q (w 0x34c06f80db0066 0x40425d843b0f4e 0x1df65f0848d0da2 0x20cc47480d111f9) (w 0x2b461508ad095cb 0x2b965ab8c7915c9 0x12c456883fd0a1a 0xa8435c8c531322))) (q (q (w 0x2b4624686d119ee 0x2b422aec55d11d9 0x34c06f80db019e 0xc8c16a895695a3) (w 0x336c0e84b2f9066 0x2d145914b67839e 0x20e25cfc66f04a6 0xc8c59c4c67967e)) (q (w 0x1b345cf8c6719bf 0xa842588ae5165e 0x104420c86b906a2 0x314c4c8878f0712) (w 0x123425386d10542 0x148c4844ae58d72 0x1dfc18887010abe 0x7e40f988ed106e)))) (q (q (q (w 0xff439885fd0c06 0xf1c1bd83a309aa 0x33dc56884a715ca 0x36c067852d0962) (w 0x314c4c884bb0876 0xa8406f80d30d72 0x14d41a886d1091a 0x2f843d381010efa)) (q (w 0xf2c5f241f38066 0xf2c4cc41f9803e 0x12ec08b843b003e 0x105c48884e10efb) (w 0x1dfe24684a90956 0x1b4435c87a78202 0x7cc019886b10b6 0x2b460a788589223))) (q (q (w 0x337c4104ae583e6 0x1b3448880cf01b6 0x7cc572803310ce 0x7ce37b82aa8067) (w 0xaaa488ccf302f6 0x2cbe0bd8ae58602 0x14525cfc0151085 0x53c43843fb87f6)) (q (w 0x220c413877c98cf 0x1a6a3bec3691b5a 0x7e430186010522 0x209e25d81170efe) (w 0x114421b855d07f9 0x2f941e38b7109aa 0x12c407e84b31b0e 0x209c1b48dad0a5a)))))) (q (q (q (q (q (w 0x13dc2708dad0efa 0x12a4255841706d2 0x375c3f244b3891a 0x276c080811700d6) (w 0x13dc296855d90fa 0x15c424684a90956 0x1df635c86d10966 0xff431082531b69)) (q (w 0x377c39887690f8a 0xaac148828f1a92 0x5ec2fe8573140e 0x13846d6877d19e6) (w 0x12a4255841706d2 0x1ae436884b3091a 0x1df4488855c8efb 0x12ac27b84b30ae2))) (q (q (w 0x123436886b90952 0x12ce5f0852d0066 0x3422aec7310ecd 0x1b4467b40d18656) (w 0x196418b4767891a 0x9341a4872106c6 0xff46e28daf1102 0x40425d843b0ece)) (q (w 0x21c4068888701ee 0x1b442588571029e 0x2734067852d091a 0x21f4441887301a6) (w 0x319a3b3c60701c2 0x1df6259803301c2 0x11a4241800f0135 0x8a431886e109aa)))) (q (q (q (w 0x1c342b081350abe 0x148c6cf832b0d92 0x4c5cf409b8c0e 0x32dc1fe4827801e) (w 0x1c7c36a853b19ee 0x26c44386b90692 0x14b406789cd10fe 0x34c3b389910962)) (q (w 0x21cc44186d1091a 0x38443e877d17c2 0x32f2259c0330966 0x1d8421f87590b3a) (w 0x73c0e9822f0d0e 0x19409f81168ec3 0x12ce5f084b301be 0x1d9e364832b1255))) (q (q (w 0x12ce259853517c1 0x5fe17f817f0555 0x2fea3bec4b315a1 0x33bc2b08475198a) (w 0x217c1a4871f0dca 0x12a427b84ab06fe 0x123435c885701c2 0x14b425988650066)) (q (w 0x1e9c303877d17c2 0x384435885b0da2 0xcc35c84b310ae 0x216e0f783128efb) (w 0x3843be8dd917c1 0xce259803310ae 0x20443fe8c651039 0x13fc27e877d9006))))) (q (q (q (q (w 0x196466449118066 0x1ccc1fe83a7102a 0x24c44958997020a 0x12d402288070d96) (w 0x2646303848d0da2 0x2e7e02288071a89 0x270c352896d0e39 0x12042f2864d0b5a)) (q (w 0xdfc4058db31036 0x204435c848d0956 0x2e7c1d38607102a 0x20144c8881d14fa) (w 0x13dc54180331006 0x1b4425a8399082e 0x12a42558911070a 0x2072488c48d0d72))) (q (q (w 0x200a5cfc8031a16 0xcc4888bfb8c7a 0x1d8a488ca8301f2 0x180434d80bf0012) (w 0x201c1c289110c06 0x11435c84ab0066 0x2a0c24686d1096a 0x1d343ad844e8ec7)) (q (w 0x19fa488c7710f36 0x74a632c6250bd6 0x264440d802504c2 0x1b7c27f81f917e6) (w 0x201c40e877d020a 0x12d4022841709ee 0x200c541848d0da2 0x4145f249919026)))) (q (q (q (w 0x2442662c045100e 0x33141cd83cb0742 0x330a488c045100e 0x33bc62586270a7e) (w 0x206c24185eb0cfe 0x93412f82610fba 0x7c012880b03a6 0x264427e89110702)) (q (w 0x13dc36884b51506 0x1ae425484ab082e 0x24464098811091a 0x200c488863d1009) (w 0x2212488ca8301f2 0x2646443887f123e 0x73c2cc873b0819 0x1a1c17b81a0881b))) (q (q (w 0xbdc1b741a189fa 0xe041cd8d068e77 0x337e1318464998b 0x290263cc32318f1) (w 0xcc4884cef8bc2 0x98457b47638ec6 0xcc40b87629223 0x1ff4198892c8ec7)) (q (w 0x33ce401892d903a 0x141c28284f70066 0xe9c0d386869a17 0x36be172869a9aef) (w 0x24026d9c15710e1 0x33be47d88c719de 0x1ae42548d0b0ec5 0x2c545414763891a)))))))) (q (q (q (q (q (q (q (w 0x2e7e5cf8804962b 0xb32685c1bd0b61 0x341a6e2c607068a 0x374e07184ff0a1e) (w 0x375e00d802103a5 0x1c644b68d170cf5 0xa5c2438c4b05a6 0x20443fe87dd1036)) (q (w 0x2cd41eb4dd98c0e 0x68c6ec4b358736 0x73c126825f04c2 0x36e400d80211bae) (w 0x2a0c07c84f7019e 0x180434d41298252 0x17945be4dd98c06 0x10d421e86669bbf))) (q (q (w 0x379612887649bc3 0x379e0ba82ff0555 0x37a60ba820b0555 0x188241fc83f03a5) (w 0x5ec41482ab0426 0x217442a88749bd7 0xe8465e4855894e 0x1d6c65e4ded8796)) (q (w 0x37be0e787651aee 0x37c6487890d1331 0x23d447d893b0855 0x24aa49dc6071066) (w 0x2a6431288391342 0x181c1bc893b0d92 0x74411a866a9277 0x1934560466b84a6)))) (q (q (q (w 0xcfc1ab4df38bbe 0xa3c1518765172a 0x33143ce84dd0d36 0x1cac3988be50742) (w 0x201c246817902f6 0x74a6fac045082e 0x2e540a98ded0e6e 0x201c39487310eb2)) (q (w 0xd540e94df7808a 0xaac1478df7003e 0x37d66f38df50562 0x8b4335893b1039) (w 0x1a6c311828f0eca 0x1e7426e84ff09fa 0x1f141d08cc50792 0x1cac39881f917ca))) (q (q (w 0x5e40bd81750e66 0x13dc403848d02e6 0x35dc6d4466b882e 0xc4c12984ff039a) (w 0x352437b86210eca 0x1d646f68be51052 0x1cac39487c50ef6 0x12a425584170e66)) (q (w 0x123436884b5008a 0xa3c34b82ab1506 0xc4a49dc6b90562 0x37bc3bb84ff09fa) (w 0x74c6f4822f0e5e 0xa3c49d801f039e 0x37d433582b10556 0x12ac20b80f9100e))))) (q (q (q (q (w 0x12d402286b90952 0x13fe541848d0da2 0x1dc43c5839b0711 0x105c28a87ab0f5e) (w 0xe843cb879c8cd7 0xe9c2b547778736 0x1ddc1c489990f0e 0x105c33586f10d36)) (q (w 0x1e2e364892a8cd7 0xe6c3bb87970db9 0x2a0c08284fe8dbb 0x13fe0198763102e) (w 0x7443d5c1530e6d 0x24ee4038731172a 0x166449d833d05cd 0x137c34d8d1d0f3a))) (q (q (w 0x35c398848d09ba 0xa9c0bd80e7100e 0x264c49d4df58552 0x13743db493b900e) (w 0x37e6156869b05ea 0x33221fdc3f707f5 0x181c4b64cc98c0e 0x96c129876492db)) (q (w 0x188e20e86229bf7 0x37f628684fd0f35 0x37926ffc96d05a5 0x148c419425984b2) (w 0x148c4154de591d2 0x17ac2c64e01917e 0x148c41c4e038c4a 0x85449d4e0591e2)))) (q (q (q (w 0x1cc414782a5172a 0x30144494e07900e 0xb3c1a482dc980b 0x1ae4156828d05a6) (w 0x68c54180f90542 0x1cdc0e74e09839a 0x1cac3b28259045e 0xbec6b54e0b900e)) (q (w 0xb945a181ac9ad7 0x1cdc65e4b4383ee 0xcf419f87649c1b 0x2fee5fd88049c1f) (w 0xd5c20981c707ad 0xaa46fa8e0f0a2a 0x1c3d880e502ea 0x6b2708c4a5100e))) (q (q (w 0x2e540e68357067e 0x37e4709c28f054a 0x201c003848d1c22 0x1ec41fd8d1d0742) (w 0x37e60728807000e 0x384632483e305cd 0x93c5ca813719f2 0x14541ab83f30386)) (q (w 0xa9c1548df51c1e 0x39c398872b02ea 0x1ec41fd87cf0172 0x3940228807000e) (w 0x37361f98dcc9beb 0x1eae40387ab03a5 0x2e5470782f51b29 0x137426f87ab04ae)))))) (q (q (q (q (q (w 0x385640387310e56 0xbfc17a8b951ab9 0x107c20e8e07055a 0xfec3988e150a2a) (w 0x35764038dcd19f2 0xaa46fa8e0f1b01 0xfec6fc8d5d02ea 0x1cac07286d10d72)) (q (w 0x1d6400387b10e62 0x2e402280e70e52 0xdbc5ca43fb900e 0x2c7c707861f06ae) (w 0x384c1564df58dd6 0xe9c6428df502ea 0x2c7c1fe8435087a 0x1bac1818b910a1a))) (q (q (w 0x1cc439586b907f6 0x1ca43ac80070f8a 0x201c05c804501ce 0xf3467689ac87f7) (w 0xbd46ae86210eca 0x2d9465e830305fe 0x2e0442e8ba910ea 0x1ae425283fb02f6)) (q (w 0x1f143d8872b01ca 0x39c3948759000e 0xfee40380b9008a 0x383c36d8b9506ad) (w 0xaa46ec869b198a 0xdec6f68175054e 0x1cc4395848d1a3a 0x357607387290eb2)))) (q (q (q (w 0x70c13081371c21 0x383c49d835703ee 0x1cac0ba82a70552 0x37da49dc8070172) (w 0x381c1568df585ea 0x106420d8cf91276 0x35745f283f307ee 0x1c3e780b901ce)) (q (w 0x1eaa1fbc045100e 0x37d4156828f172a 0xfdc0bd8c171676 0x1ae424683fb094e) (w 0x11407387310da2 0x5a21fbc8070172 0x104c1eb83fb80de 0x1eae3d884dd0a2a))) (q (q (w 0xa9c49dc3fb1979 0x34746fe87ab0d36 0x123425a839b0742 0x1d643958749000e) (w 0x205c40380e70e52 0x8e23d5c4a501ca 0x74439b809d027a 0x9640b4409d900e)) (q (w 0x1d946fac09d1abb 0x37de403872b0e92 0x165c6fb813d05cd 0x137426f869b0b32) (w 0x1146e68cf90a2a 0x165c6fa4df7900e 0x1edc4c987650d36 0x201c022872b0e92))))) (q (q (q (q (w 0x37e609b82e69beb 0x2ae0b4813b0155 0x1a3c2cf813b838a 0x33e439587491bf2) (w 0x192409e8807008a 0x5a2703c1f70cde 0x7dc2cf864904c6 0x1a3c09e8df88c93)) (q (w 0x37d470381c30c92 0x107c20e84130c93 0xa9c1548df707ea 0x1cac3a487cf02ea) (w 0x1143d88dcd19f2 0x7326fac0b9100e 0x37de40389931c16 0x28c336861d0429))) (q (q (w 0x73439b859b014e 0x37dc6ae880703a6 0x1cac3a4828f054a 0x28e4038cf9102e) (w 0x166439b80a50399 0x28c053c69b081a 0x373467c851509ba 0x357410a40a3900e)) (q (w 0x1d2414782a51bee 0x85640b88070e56 0x82c34d85990399 0x29a206c3130f6e) (w 0xab420680a785ca 0xfd420f841d042a 0x373467c8df50146 0x1cac3bd87c50f62)))) (q (q (q (w 0x205c40380450172 0x1d2409d809c8147 0x1d946ae88070e56 0xa9c047869b0db2) (w 0x1cac3a4873d02ea 0x205204ec8070172 0x33bc40585eb16fa 0x9640e68da90346)) (q (w 0x204c40b872b0732 0x1ca43ac8cbd0e6e 0x123436884b5008a 0x2746b588071506) (w 0x10d421e83a70f3a 0x1eac051850d1bfa 0x39c398872b000e 0x205c02288070172))) (q (q (w 0x1b4435c84b507ee 0x2760728a83091a 0x1a6c36d8d5d0155 0x33140ba82a7011e) (w 0xf2468e837b1bda 0x1cf4072848d0796 0x1ca43ac872b0e92 0x201c05c804501ce)) (q (w 0xaa43818648811f 0x1d243e78175054e 0x201c0228cf90e56 0xc2c20640a38172) (w 0x201c395877b1bee 0x28c10a82ad014e 0x104420c841b19f2 0x23c5f283f307ea))))))) (q (q (q (q (q (q (w 0x39c003809d094e 0x205c40380b9008a 0x1b4435c84b507ee 0x23e0728a83091a) (w 0x5ec3a483a11275 0x33e437b8dcc813b 0x129442e8ba910ea 0x1c3d880e701ca)) (q (w 0x382442d81ac8147 0x32f439b8259039a 0x205c04e817b0ef6 0x1cac394875907ee) (w 0x11404780e501ce 0x13fc54180b9096a 0x12343688033100e 0x84c1068e08814f))) (q (q (w 0x2740bd8b531bee 0x1ca43ac83f7102e 0x23c07280e70e56 0x2a0c05c84b5008a) (w 0x1b44019880709fe 0x1bbc34d40ab891a 0x9642b98e09054a 0x32f4053873715ce)) (q (w 0x28c253817b0156 0x1d641fb8817013a 0x394073872b0e52 0x2e425a8045011e) (w 0xcc40384ff1506 0x28e35c848d0da2 0x26ac0e780a50e6d 0x28c14782ad1686)))) (q (q (q (w 0xfdc047817b013a 0x39c39587290eb2 0x2e4019880701ca 0x1ae425a804509fe) (w 0x23e541848d0da2 0x200a04ec1491b71 0x27401184a70252 0x123435c84ff0066)) (q (w 0x199c133409d811e 0x29607c8bfa8147 0x29e65e82630e6d 0x6b2052c0a51505) (w 0xe6c1d083fd0ebe 0x29601980a48157 0x2f92047c09d011e 0x27625484ab082e))) (q (q (w 0x4a626e82e50f6d 0x49209dc4190e05 0x14442468b910dae 0x23dc3b38908824b) (w 0x129a10ac8371132 0x36bc1574267875a 0x1ddc66282910dba 0x1c25583ad891a)) (q (w 0x123427c8503174e 0x1ae440b82670736 0x1b4425a8045100e 0x99a1fbc48d1506) (w 0x12d435c83f70a0a 0x354a133c48d0da2 0x1e721fbcbe503f2 0xb946ec869b1be2))))) (q (q (q (q (w 0x1e340ba87810626 0xe2415782b10f1e 0xb4a172c0030522 0x8bc6f788990692) (w 0x73c146828f0346 0xfdc0bc8de90562 0x55c1728be503f2 0x3e440386b9094a)) (q (w 0x1b4425a8045136e 0x13e41338a83091a 0x7dc68142e58a06 0x7440e981ad054e) (w 0x1d6400481550e6e 0x1e7440380b90e52 0x11405c8731121e 0x2640386d1096a))) (q (q (w 0xa3c15382591c19 0x201c39487590e56 0x188c0aa80a284b3 0x1a6c3db81f103ee) (w 0x1cac3b787c504b2 0x201c05c87310f3a 0x243c21a843d0012 0x1c0ab8215174e)) (q (w 0x13e417284ab01ce 0x26dc40386b909ee 0x123436884b5008a 0x1552004c2671506) (w 0x2e40738be50822 0x1ae400484a9094e 0x1b4425a8045100e 0x23c1338a83091a)))) (q (q (q (w 0x104460e40098066 0x15540738007086a 0x141425484a71652 0x12d402282670012) (w 0x123436886b91506 0x260478033100e 0x74c130892d1321 0xcc6dc801b0042)) (q (w 0x23c283850509ee 0x292051c0090ec6 0x36e2051c0a30012 0x129c01180a58296) (w 0xcc0f8c48d0d72 0x28c0048763011e 0x28e57788228013 0x129c25a80231b6d))) (q (q (w 0x123436886b91506 0x33b46f54215900e 0x1e543e289ab19aa 0x1cc46fb87691c16) (w 0x84c148828f0e66 0x140c282838506fe 0x12ac41482b10556 0x5ec59d88070952)) (q (w 0x29c33642598d72 0x10f41cd82130c42 0x21745d48875086a 0x1f1428184a5174e) (w 0x201c3948759000e 0x11412c80e701ae 0x123436884b51506 0x29e0bd86b91676)))))) (q (q (q (q (q (w 0x99e0e98dc91979 0x5ec13381550e6d 0x201c02287290eb2 0x39c06b8807000e) (w 0x12d4541804504b2 0x129c1c18c170da2 0x1234019808f014e 0x2d4a133c0090d72)) (q (w 0x118c66a8737107e 0x29c60b82670aaa 0x1e5406b80e702f6 0x2412c80070f8a) (w 0x1140198807011e 0x2a0c24686d1096a 0xff417d8b90814f 0x186c21a8cd51bee))) (q (q (w 0x18645738c170aaa 0x35c3ca80a70a0a 0x11412c80e7000e 0x5ec5418b3b096a) (w 0x201c24686d10d72 0x29e004808f0066 0x8bc0228757166d 0x201462f881c84b3)) (q (w 0x183412c82610146 0x35e459981cf0ad2 0x36e400d80211b7a 0x1ae427b85030a0e) (w 0x1d8c004808f0066 0x12d454180f9014e 0x292051c48d0da2 0x1ae405184a7070a)))) (q (q (q (w 0x1d8c004808f0066 0x3422051c48d014e 0x8542aa8385024a 0x141430c8b29094e) (w 0x2e425a80450146 0x123436886b91506 0x240478033100e 0x2e62004c0a70ec6)) (q (w 0x1b2436f87090c66 0xe8c1d6408f8c0e 0xbcc6b28a988147 0x204a052c6250566) (w 0x29e29684f7011e 0x195433889a10979 0x20cc6f2898d0ac2 0x49630388e911f6))) (q (q (w 0x9664768523106d 0x99e1bd83a31989 0x2b144c682e9129d 0x1b7c53f8e03043e) (w 0x99c25d42e58c0e 0x35c2468539027e 0x380407282590627 0xde4296880705ca)) (q (w 0x4940478e0501ca 0x129c29a80e50a5a 0x29e40e848d014e 0x41c25d80411bc5) (w 0x14e41fe800704b3 0xe0c1d6c48d0a76 0x201c246885507ef 0x1b4435c817b1676))))) (q (q (q (w 0x294409440d903a 0x23ea20dc379103a 0x13dc20d890b011e 0x14b424684a90956) (w 0x49604781248837 0x1f02053c0a70835 0xe141488deb0e56 0x12a425582b116ca)) (q (w 0x5ec12c840d02f6 0x201c3688009014e 0x29e35c848d0066 0xc04206c14306ad) (w 0x2bec337854f16aa 0x12ac2708de7082e 0x36d448886b90952 0x1064337441b84c2))) (q (q (w 0x266427cc411083f 0x14e40738db50626 0x2d5420e8d9889ff 0x14e427f84a70a07) (w 0x153e0728db5091a 0x140a017c02f1959 0x153a281cdb509b6 0xff22a7c261100e)) (q (w 0x2bea20fc457083e 0x5d42a9866f0832 0x244420f800704b2 0x123420d82611b6a) (w 0x20fc52f0da2 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,15089819494550180372486),(4,6198574434810541547561),(7,1053962173398220933),(9,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(19,936845489248256133),(23,98967322140813),(25,756661917842055193),(68,109962438246537),(69,12080873621),(70,44531328547216897752445456897255014404),(71,139103590662364),(77,626466879183610106566480732308),(78,19275834390316237638592738916032364548),(81,760206096949470803848916947400697157869281831595100512276),(82,76473450452714097404715028),(83,415985334032834920577168220201),(85,17614096576439003086086871210206224390),(104,626466576952155202909187055764),(121,69823878703367138647023751),(123,563007134804648013),(138,3837138962656239230997),(141,9224371956933029240979),(146,76472749435847519725420572),(148,1837536825943236669),(153,7564052382712138514580),(157,4612208486566865707068),(181,9335097462319832539309),(182,139104396042430),(183,50583374045204),(184,1071983720276877513),(191,454899300049461268),(192,4280099517803394138117),(193,10773132750418941878276),(194,10773348923201055662084),(195,10773348927599370608644),(208,766334582169882323106033408076405398339142056031988056092),(213,32038674249289998237229062),(214,1324114368627269638),(219,8560329705974398263431),(235,70124486754715918436475046),(237,1035925232752582793),(238,130305551278212),(248,240188780772717486578908463125),(249,4612176961917619044372),(250,8560194582591138570249),(252,247610980067397176060280905734),(253,1806001728584532012),(256,72846562326915467196104877),(266,232760535889618931535023636501),(273,4612208489316315996180),(300,35667148993257142550298631),(307,2150158273491421285300415744196626),(330,999905232296378516),(341,32988905898004),(345,1139543212245614780),(347,846777897163456660),(352,828761848849604741),(369,36876591452319023630884923),(370,9335137994716210602180),(373,9298023808193998979227),(382,563013731270221853),(393,19608263108480400939470256204157460501),(395,1053948428361777309),(411,11419275137333308504604321499189398591094802202668),(412,1130533811484336284),(418,128655814025388),(428,139103925969080),(439,563013732343971899),(440,108311694327940),(441,109411205955716),(442,116008275722372),(443,124804368744580),(446,4169432590550513066057),(451,11953868506667541897220),(452,11953940561512800755716),(453,11953940565911115702276),(458,112163609419908),(459,125357748953220),(470,1315888263718772232802628418884915792569466901),(471,12027736546106405347334),(472,12027736550504854511622),(474,8781695141208057831625),(476,999917878962102407),(480,963883583378350214),(481,1035941177416278150),(482,1035945575865442438),(494,8707894637619850805385),(497,4538430527368699109414),(500,7969916788280344584325),(507,10779756656385179214380202003974246091452351545365),(509,713082479541562677121702363145),(510,15053020595190753755202),(512,112709740839044),(514,113809252466820),(516,9298244508218461790415),(517,120406322233476),(518,52231164887088),(522,68725181653069),(525,1382800027220739320359271656471008583629479956),(527,11327897822992296552972732929757819585119562145833),(533,9335115479466718240918),(551,48855051566222284086320996748709904388),(555,123314603042287727034376258),(558,16778125407),(586,160630891364396463137371789459258297491460),(590,119861130453138),(599,50583239688212),(601,6198574430962116272153),(603,51682885550102),(606,139104060407996),(609,8265145763751085457574),(624,522469789684899860),(630,104465954152598),(634,1013430877135978650),(636,508963937665458224),(639,10779834711716131568858980094087673487573821816853),(641,20605326109426132610780269359451734044),(645,85770296369245),(649,2150173130585465956269840052797468),(651,307042983687456031321362907180),(677,6936804533563372576901),(679,6227608346210704299017953471491313910022285481473485129842709),(686,19949416080169151068422148),(693,213861857525859),(695,15436906723),(698,309520677154868823049275588645),(707,132504104665257),(710,1062977070777794724),(713,1071984270166614182),(737,4353940564784773193801),(749,4169292949822187552793),(770,1135037413527748780),(771,235),(772,8560262142083443769477),(773,2150173129678439523142843855552528),(776,35063018201414797586178116),(780,68726255427661),(783,13429734148748914294828),(796,76473413554722349822222484),(797,1135039063399170220),(798,12953493654),(803,1648379043718676558),(805,1648378493358686254),(815,1080995317645164718),(821,5926295195463740730509714334062016273215951430443208492154884),(825,70124745022643199228035236),(834,999919528229519510),(835,262470492037476332793191841836),(889,626470506366951372618804306077),(903,53332152991769),(905,4280027464058251157529),(914,1751936540138848260),(915,16443621569),(917,1787965337157812228),(918,4612100396326377136148),(919,1751958533056086060),(920,1823994134176776196),(921,1842008532686258180),(922,1099002568590901426),(924,3252489),(925,563013732344012859),(928,3252501),(930,3318037),(931,5323619866086588922375011934777354126706420135790491281301508),(933,3350817),(935,3252517),(936,3285285),(938,3350821),(941,3252519),(943,3350823),(944,723417223406414272396168302601731627726755276753735843846),(946,1783483730447679532),(948,1819512527466643500),(949,1842030525603495980),(950,277330607695589446404865884176),(952,14352044320389790793794),(953,14499618272979467206722),(954,14794766178158820032578),(956,3219773),(958,558499133841965080),(959,19608465959815047403207627107616342036),(960,3350845),(962,574474002033391393989526339718),(964,3252549),(965,139103590645948),(966,3318085),(969,3252551),(971,14942340130748496445506),(972,218259904036963),(973,14610298737421724516418),(974,222108194734179),(975,216060880781411),(976,309519165997544756919897989124),(979,2393611567360235278711868543410196),(985,80273342496875),(986,1801508028924248122),(988,756685010740740136),(989,1026900988382969956),(990,900800198816596040),(996,1076422440597127248),(997,80273342496852),(1000,864771401797632064),(1001,1134987379439861884),(1002,1080944183911415920),(1003,963850593599782998),(1004,1035908187637710950),(1005,80273342496792),(1008,574474002033391393987513073798),(1012,657604719426961424),(1017,1035953268285317136),(1023,138554573168781),(1028,1008886589873487968),(1036,18777597050402363529304283675741339692),(1039,562997787881611289),(1043,8634058124478226268212),(1044,3984965149811403989012),(1054,104466155503782),(1056,1040435980078088361),(1057,810728206269186100),(1058,127008962322503),(1059,5704802357),(1060,139102985756733),(1061,8854932610720404930640),(1062,9335137997463043424445),(1063,123709823844559),(1064,16980492481),(1065,4612122914324513988628),(1082,3837377668281373466665),(1093,1134992872366907445),(1101,4612122914324849532953),(1105,125357748199465),(1107,19275956037725488262696618093675855876),(1109,1040457422434017449),(1111,563017031214735420),(1112,5132046386041928847735396098187420),(1113,8892402627798036652237),(1114,1053966022829768839),(1115,76473782561672415315329197),(1116,1053943479821238422),(1130,119860593524820),(1137,981902380337037398),(1143,1008926177124515936),(1148,1026940575633997924),(1155,1080983771162443888),(1158,463922444504809545),(1159,463924093772251215),(1160,508965588744806441),(1161,4612208495363965493316),(1162,69823140833611887920095368),(1163,972895731106570438),(1164,15973728467),(1165,8117549263472565567628),(1166,51682885394454),(1167,139104396026076),(1168,112163609419941),(1169,1013428127551529110),(1170,4279914870218672021529),(1171,8744567407048492089396),(1172,1067421288924741716),(1173,139104597278908),(1175,139102986444981),(1176,139102986346669),(1177,137455128600766),(1178,35062686146501874832449572),(1179,101709120864280),(1180,1044962122311188649),(1182,8560329705974398525606),(1183,8338387735762541281304),(1184,833265441161150488),(1185,139104597409980),(1186,1013428127148458119),(1187,9334908288592877338778),(1188,414377900465750036),(1189,1053948428160475305),(1190,1085473625686319273),(1192,6936804533563641110676),(1193,1085497268139065519),(1194,1139548159443738805),(1195,12953551032),(1196,8486403092793753395252),(1197,1139548159779184797),(1198,139104395968693),(1199,1139543211641512124),(1200,1139543210634739869),(1201,47834460618772),(1202,131956697014296),(1203,69822882570179958338142340),(1204,1139511872942481556),(1205,855785096015585430),(1206,1564844),(1207,139102986403949),(1208,116010826121366),(1209,1139534415481462938),(1210,522464290582978580),(1211,1085497268139516080),(1212,8634089655173444591813),(1213,139104060407987),(1214,9335137996365679403184),(1215,9335137996364538290345),(1216,454896551270359060),(1217,6493961058811382923397),(1218,869298094524981415),(1219,9003029041896664555698),(1220,522463190534496276),(1221,743151116342337574),(1222,16980492510),(1223,109960826789897),(1224,8117378108542367334452),(1225,2150190453584585897409895756611588),(1226,5111771407403575510474127448834244),(1227,1139539361270243502),(1228,2150183033198643116711202311913476),(1229,76473561146694288360972484),(1230,9335097462319832735908),(1231,7674768858908179153032),(1232,1139539361270186141),(1233,4280131071041755308100),(1234,3984965149814021595204),(1235,1126034062429536443),(1236,4949492321115697447244426442874962),(1237,3837377660034230853670),(1238,4169419059958408093734),(1239,8633932011591884415126),(1240,522471988305362964),(1241,9335151503865624019122),(1242,4280059003001081602077),(1244,3726625148993387438100),(1245,1085496166010257565),(1246,8412616123095850721344),(1247,106115624206397),(1248,14942340133497879494722),(1249,1085498367650955437),(1250,132506856202421),(1251,16845750444),(1252,4612235521361185349677),(1253,4280099539246220197961),(1254,810733700538114069),(1255,1067421839351775324),(1256,4280059002999135305748),(1257,623994626362167588914137006252),(1258,3726571104149598183449),(1259,1130507418708377692),(1260,9003029041897000100018),(1261,8412616116498780954676),(1262,4612100396326712680468),(1263,4612235521359776161861),(1264,81919790981188),(1265,1098981675520925860),(1266,8634116660276118233255),(1267,4169401049959085973512),(1268,1031425481885720733),(1269,4612100396326712680473),(1270,16980361406),(1271,4612208495363965493268),(1272,4538421519069932724292),(1273,1053948428361834670),(1274,1053946228801650845),(1275,7084401004151520624668),(1276,563013731270418492),(1277,563000536661000252),(1278,4169419070955336572998),(1279,73753035317191154129543332),(1280,382843355278901268),(1281,7379400237759766667285),(1282,9002839869819446468756),(1283,382835108740366361),(1284,756683907134595081),(1285,9335097462319832473764),(1286,887272903971323924),(1287,105563586043929),(1288,589329282504707858800415850583),(1289,1139543210634780829),(1290,887272904441110610),(1291,4949482415780776796520441406890021),(1292,1126004373065261210),(1293,16980492478),(1294,7674638263315883761806),(1295,563013731270230067),(1296,4612208486565724725268),(1297,1040437078246555688),(1298,436896998315434013),(1299,562996686222671901),(1300,4612235521361185644636),(1301,4612235521361185251373),(1302,7084252354570109820981),(1303,123709957996637),(1304,131956697792617),(1305,1085498367650930864),(1306,13825794191),(1307,3837251556495415623705),(1308,4058752127208035762198),(1309,8633945525690106814609),(1310,1053948428294750353),(1311,4612208482718910226452),(1312,1044962122512515238),(1313,14362534021),(1314,8523413684433733386406),(1315,72544367589844177684594832),(1316,8302007728900404797638),(1317,8523409192380991725769),(1318,118761685827731),(1319,137454054727873),(1320,463926291520200745),(1321,9003074083391569952837),(1322,454910297112084500),(1323,68916151280401209981665300),(1324,109413756452999),(1325,828761847171096613),(1326,1071984270167023791),(1327,1053948428026249373),(1328,1085491219751690447),(1329,1135039062794535017),(1330,5071132296680644998485367571423383),(1331,4169432575156343152648),(1332,106115221569711),(1333,1085494519158989001),(1334,382843355748802580),(1335,1040435979876712623),(1336,106115221569702),(1337,846777897163235461),(1338,1013428677844287686),(1339,846777897162416149),(1340,126457259827241),(1341,2064501),(1342,562997787881611284),(1343,1139548160853319868),(1344,463918595878494230),(1345,51682885672982),(1346,594283158540450264216363139238),(1347,73753035317191151377784965),(1348,8892402626148500578480),(1349,1013428677844189334),(1350,106115490054193),(1351,3837283095438514528273),(1352,9261364533069014925476),(1353,508966136420106257),(1354,131956697014313),(1355,1040432680938946695),(1357,8449437547608159715461),(1358,131403989008559),(1359,139100570402991),(1360,101167217893526),(1361,4353927054535982620710),(1362,1013428677843796115),(1363,9003029036947452944562),(1364,1053943480022565014),(1365,56631627399206),(1366,463926292795432998),(1367,562996688168656916),(1368,1139539361270268085),(1369,1085496168560468145),(1370,1080943081043664937),(1371,792725353370058887),(1372,1139539361538744494),(1373,562996688168853533),(1374,131956831232101),(1375,15973466291),(1376,1071984270167023814),(1377,73753035317191152250495140),(1378,132506050871468),(1379,9298059818841827450941),(1380,15302295669),(1381,131954817966121),(1382,623994321104915166432152141844),(1383,9298185943824139460677),(1384,105564390883353),(1385,1026930678283706420),(1386,8892384612846750998664),(1387,132506655146153),(1388,132506655170729),(1389,4169432557562009690129),(1390,454896551270432809),(1391,1139539361538703505),(1392,9002857885867424759941),(1393,14315051745353585434628),(1394,292763115253374996),(1395,4612172464368527310884),(1396,262468981064678267941168398340),(1397,3726656680789190877209),(1398,55617265986633110162939977),(1400,16980361409),(1401,752191854459879465),(1402,1053948428160475281),(1403,62129588469808),(1404,60480052568102),(1405,307042076661112988414421516332),(1406,727940178934465571109608914950),(1407,1139543212245352635),(1408,1098984424568430756),(1409,1080994217999442092),(1410,1139544860908814523),(1411,9335178535360200810684),(1412,981897982156210240),(1413,127006546526383),(1414,7674750854955835465861),(1415,626473226745202354682075955220),(1416,1067415241476603984),(1417,106115624247446),(1418,869294240193765461),(1419,302093037177397447633133936690),(1420,62129588469840),(1421,15053034108739421585474),(1422,37783212016546201601851460),(1423,138546250604604),(1424,117268165960611931365933084),(1425,2535588435189964629980699823538204),(1426,106115490054320),(1427,37783101295547713162223652),(1428,68727262240860),(1429,563013731270230075),(1430,63777849122883),(1431,3726535066004918345748),(1432,307042983687532610109160570924),(1433,35062833733974056664997893),(1434,10231693542385259751144403881091225305852630138888),(1436,1098984424568430740),(1437,522476387627212836),(1438,1139542110049312935),(1439,132506050896053),(1440,1135025313731870844),(1441,48851522456661506743019208508797411334),(1442,563013731270139949),(1443,563007134804615245),(1444,563013731270271035),(1445,126459138875433),(1446,4353900032388126400519),(1447,4353900032388327940143),(1448,4280131071041889673252),(1449,59380540940324),(1450,2515281263158786803703400460992540),(1451,869298644079050780),(1452,139101174407316),(1453,68725651431484),(1454,1085495069048963248),(1455,4280131071041889673284),(1456,563012082607079492),(1457,139101174407332),(1458,4280113054993441464356),(1459,722988418703555085364703068164),(1460,132506655113406),(1461,8781695141208057897161),(1462,1085494518957662409),(1463,72846340826363998915141768),(1464,3837283095438648746009),(1465,4612172464368527114300),(1466,108312969494662),(1467,1139544861311647922),(1468,3837377657284981891077),(1469,47834460635158),(1470,1085495069048881318),(1471,549702806031294986360667471910),(1472,522476387627212868),(1473,139104395993295),(1474,139104395632813),(1475,104465551245351),(1476,70730204196258027646017668),(1477,2271899778577775274351287710793772),(1478,75566645376010738036424871),(1479,1085495067505197165),(1480,68725584339004),(1481,1085494518957547686),(1482,14905446628855839596585),(1483,1085495069049110703),(1485,1085494518689226953),(1486,130857119236286),(1487,68174016315416),(1488,522468140417458244),(1489,1085496167956488364),(1490,7674638254518985408645),(1493,8634058124478226407589),(1494,7342259045035504115737),(1495,1085496166010273969),(1496,9261364504478491115668),(1497,999917328870326343),(1498,70126220933327874010955926),(1499,37783101295547713162223684),(1500,1085473625686343825),(1501,8892267488467496321164),(1502,120411020517574),(1503,563013732344234075),(1504,1126031863674814670),(1505,1139542662556926158),(1506,8523395679932774531204),(1507,137455128264879),(1508,15053002578593220976646),(1509,562996688168656921),(1510,4612154448320548937801),(1511,277331515718200808123054522372),(1512,157909629654286698483545790378371950616637),(1513,4353900032388126875727),(1514,7084310912915574169664),(1515,126457260343401),(1516,32988906012692),(1517,855785096216961193),(1518,1085495069048881321),(1519,1085494518219350185),(1520,51682885672985),(1521,454914145603756037),(1522,247610980104290664207699984388),(1523,4612235521360849805365),(1524,122608969900183),(1525,119859250946199),(1526,119861130453143),(1527,1035950524204638342),(1528,1139544858761207973),(1529,1139548160853319900),(1530,37783101295547711215902773),(1531,3837377677628094857224),(1532,8892375604549595537584),(1534,8744279165676485886020),(1535,1080989266169634856),(1536,35667370430758769427865673),(1537,35667149065323534828748807),(1538,9335047902374241239068),(1539,139101979844796),(1540,121509458256037),(1541,83019436843093),(1542,497705094912066503611370709016),(1543,53332488675408),(1544,7121298997547969650845),(1545,73753367372096930460377261),(1546,1080956276592681000),(1547,454914145604223049),(1548,9003074085041173471396),(1549,6678478045741919027240),(1551,1085491220154384598),(1552,8486358059002610696360),(1553,57430765635247113562521640),(1554,4280059003001081602073),(1555,1139543211641315501),(1556,4612194982366798454852),(1557,10810269458237556883522),(1558,1053964370944868524),(1559,4169432575156343218193),(1560,1035925232349929606),(1561,8892393620598513279152),(1562,4612140928723895689241),(1563,8449437547608159789189),(1564,35062833733974059618172948),(1565,454914145604149268),(1566,4280153591239049781284),(1567,1085491220154343625),(1568,54432000286740),(1569,68725986992195),(1570,132506050871471),(1571,8302034753247283642569),(1572,8892344075504718635209),(1573,1085491220154384529),(1574,1044962122311262409),(1575,137455128600798),(1576,66498963782544987180384389),(1577,5839020054),(1578,130856984895678),(1579,132506252337342),(1580,382841706011574301),(1581,328801260268757000),(1582,4899495977),(1584,8449478083853298245780),(1585,139103590424749),(1586,9335137994715271078064),(1587,105565196288025),(1588,8818075149170713051206),(1589,999917878962176135),(1590,76473561187228334476247204),(1591,8892402627796626907281),(1592,8560329707622726180999),(1593,8449478080004202143892),(1594,81919455436868),(1595,8892402629995650343087),(1596,1031430429687914644),(1597,9003056070092773687460),(1598,14027448510),(1599,8781695141207319584934),(1600,1135039063399170237),(1601,999919528296767623),(1602,4169459613797343305769),(1603,4612208471721847963684),(1604,8892253978219175354504),(1605,1139543212245295261),(1606,1062977070777794597),(1607,1049465172316979241),(1608,1085495067505451184),(1609,4612208489316181753924),(1610,120411020517526),(1611,999919528296767638),(1612,139103322169537),(1613,64877025181766),(1614,531478088182808646),(1615,531476988671180870),(1616,8560329682881567031432),(1617,123709958094929),(1618,106115221471382),(1619,1040432680939102358),(1620,806208109000695828),(1621,1031425481885646996),(1623,125906229469332),(1624,69822882502617717389164677),(1625,8301958157414907936913),(1626,11419275129165534473241578837830406115883382521860),(1627,4612235521359306440781),(1628,1648378493358686247),(1629,887308094182588581),(1630,88859885123832280323784710),(1631,127008962560169),(1632,4612208489316181639228),(1633,119860593524760),(1635,131956831232073),(1636,16980492460),(1637,76473782561669116780339374),(1638,9003029036946714640556),(1639,73752924623204367514050724),(1640,131957436235919),(1641,138001662804143),(1643,163423802254450952530827460612),(1644,72846562344937562689806512),(1645,10773348927599706152964),(1646,869295895099072681),(1647,6815169430293048153002001983479849),(1648,1044962120431952038),(1649,10470162529),(1650,1393954484703971747370745014889159619466395654),(1651,1013428127752831126),(1652,1013431975909367965),(1653,1085491220154261661),(1656,127006546477225),(1657,990860091232321560),(1658,999917878961823879),(1659,531474789647925273),(1660,252563344724350999821138575364),(1661,8634089656273022886021),(1662,130857387729065),(1663,19275834343267866352692088810019897350),(1664,4169459613798484222000),(1666,9335137999664684048585),(1667,262470492037476332790507159556),(1669,1044962122311188615),(1670,1013432526336262168),(1671,122060287959187),(1672,9335137996365947863216),(1673,59243969834154283529773080),(1674,702607724915138581),(1675,1067474069576982676),(1676,130305081458861),(1677,8707908163811694452869),(1679,14647012045846229434372),(1680,1098981675319500964),(1681,163423802254450953630540414980),(1682,119687567288493311217205314),(1683,4612208482717434028061),(1684,4746655844771207959215894227501189),(1685,1126030764431622316),(1686,17614096571487847391846150224063021060),(1687,4612208489316181753876),(1688,37783212016546201601605668),(1689,8892402627248280846502),(1690,2150187984958800258232302042628102),(1691,382835107062530056),(1692,20771479616327491572077834781940203566),(1693,3837138962656239230993),(1694,604186074354943536044875022504),(1695,995359295028215876),(1696,139104060145757),(1697,1139540463197847709),(1698,2150158273491163044391430826016772),(1699,104465954152614),(1700,4280113054993776877613),(1701,4612194982366663966780),(1702,134702926594214),(1703,2150190453584401461496005454520324),(1704,31435871794169839217975337),(1706,262460819671553603842240454660),(1707,563013732344225877),(1708,122601385664537),(1709,3837251556495415607321),(1711,1652879341253935148),(1712,4612194981816908029993),(1713,6087988558056831901797),(1715,382843355748802585),(1716,950323299224297492),(1717,563013729055580196),(1718,3726625148993857298457),(1719,4549522180959663716974581976554782967875518470),(1720,1643872141999194156),(1721,2150098845719447346883892655210500),(1722,3837377666631099293704),(1723,144296839210555928168030771995941166981159),(1724,35062686146509021791985669),(1725,463926292795170823),(1726,3837283095438514528281),(1727,8302034753247350694033),(1728,508942496182009897),(1729,563013732344258651),(1730,423388948346871833),(1731,15089828501747556081668),(1732,563013732343963701),(1733,35062870613933814291275826),(1734,104465752727702),(1735,4612194981816908292169),(1736,508942496182009901),(1737,108307734503444),(1738,4501284810151336255514),(1739,1013431976714748049),(1741,4612235521359440683085),(1742,563017029469773901),(1743,1139540463197888669),(1744,4353900032388126728239),(1745,35667149065323534828773383),(1746,71939609680768615469858967),(1747,119989023840511190087385094),(1749,17614319690372888063741565640026431525),(1750,391835709247488007),(1752,807168341448865030987638505513),(1753,105565196656692),(1757,3837377657284981751813),(1759,3837233542096905895941),(1760,292768063861006357),(1761,139104597278781),(1762,869295895099048086),(1763,4612194982365590298672),(1765,11327953591189843392450062098548476262403872555012),(1767,6612357715470792687868834457649158),(1768,1139543212580839519),(1769,2150165700526935801809428260470790),(1770,8302030241949530955840),(1771,468400752277233669),(1772,531488534885449778),(1773,869295895098876039),(1774,106115020243110),(1775,1085494517279801510),(1776,508966138500735047),(1779,292763115857453076),(1783,79328117625517378872391409611159713054468502150250502),(1785,132506655170758),(1787,1182081070102033059738792870109124513931247620),(1789,14610330271413866733609),(1790,119688268305299409180672066),(1791,97868078956694),(1797,1182081064950990600054872032084091945642672132),(1799,1783483730917580844)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2080943,get4 s2080943 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2080943 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ae420f8551094d 0x244420d854f091a 0x201c24686d10d72 0x106e05380090066) (w 0x12ea20fcaf11129 0x1ccc051854f820e 0xabc0bc82911332 0x28e1fe848d0556)) (q (w 0x1a6a2a8c9930b3d 0x8d43ce81cd0546 0x2bec12986690c86 0xbe4184876b0f6a) (w 0x28c1fe8b550eea 0x105c246853b1382 0x123425484ab09c2 0x22da051c817100e))) (q (q (w 0x27b41a4896d180a 0x266417cc40f0dbe 0x1b2429d85390626 0x39c072852d100e) (w 0x129c17c8b548aa7 0x1b242a9853b0a72 0x28c072881d1026 0x14b4403848d102e)) (q (w 0x16c0e840a38cc2 0x1ae429a80a285f3 0x29c00480330da2 0xa4439940a38836) (w 0x20a415883851636 0x14ec0bd84a90956 0xfda053c807091a 0x201c35c80a71676)))) (q (q (q (w 0x1b44246817b04b2 0x136c692851487ef 0x1ec41fb84a716ca 0x39c06b80070e56) (w 0x2cec12c80a701ca 0x1b4435c80a302f6 0x240198807091a 0xfde29d83fc8147)) (q (w 0x201c1488733102e 0x71c0e282388837 0x12ec29d8d448473 0x106c6ec82af0cd6) (w 0x14342828abb0da2 0x201c25584e10952 0x119a20dc6b9091a 0xf540e8825304a2))) (q (q (w 0xe8c03187a5034a 0x119e4cc87730d0e 0x201c14788170a76 0x154e368825902ea) (w 0x168c1c4878d0f39 0x10fc01e804307aa 0x119c34d84bb086e 0xabc17d86f10cd6)) (q (w 0x9640ba85531bb2 0x141455d86d10836 0x12ac27084a90a1a 0x106e35c848d100e) (w 0x8bc40b8def0ec1 0x74c34b828f0616 0x7c15882ab039e 0x143420d800102f2))))) (q (q (q (q (w 0x1ae425484ab09c2 0x106e24688070da2 0x1c042fe84190759 0xa9c1528693094a) (w 0x201c1d64467900e 0x129c58f85538a1a 0x1ae415382a508ce 0x106c24686eb0da2)) (q (w 0x3764403831288cf 0x1934699459b891a 0xd2438f461d8ada 0x188e15487028c43) (w 0xc2c6fb83af193d 0x1b4431182ad05f6 0x166c1c483f30832 0x201c003878f0f2a))) (q (q (w 0x119c6ec80d701ce 0x129435c86d1091a 0xc4c4cc43f38836 0x187c381431381ce) (w 0x1f0c34d86d91bf6 0x1e1c3c687890ad6 0xf540e885a30712 0x10fc25d803d0086)) (q (w 0x201c189843b086e 0x5d42528dd901ce 0x4ec24682590552 0xfcc12c82a91722) (w 0x1b442468467094a 0x24051841b0d72 0x1c1fb413b8066 0x18c1e943f3900e)))) (q (q (q (w 0x98419b43f78746 0x1ae4206850d049e 0x3764403853b066f 0x15ae35c86d1091a) (w 0x1b64343825102d1 0xeac0e887990d36 0x41c25d8041008e 0x376440383fd0e96)) (q (w 0x12346ec88071bfa 0x136c28286b90da2 0xfcc2b5853b0a1a 0x14342a981750552) (w 0x376409d84a709b6 0x1b4435c841b08ce 0x28c55d80090066 0xeb4053413b891a))) (q (q (w 0x5ec07b8b3b04b2 0x123436886b90276 0x28c0048033100e 0x29e29d8dfc8147) (w 0x12ec54083cb089d 0xe2439980bf0277 0x204460f881a817f 0x14540a48b9e84a3)) (q (w 0x14d440387750f5e 0x12a4255841709c2 0xeb629d848d0d72 0x23cc449892f10f9) (w 0x2401983ac8797 0x181c6e843ad8146 0xeb401988168837 0x26641d1854e875b)))))) (q (q (q (q (q (w 0x1e343a944678002 0xf545b383890a9f 0x10dc25d803d0086 0x12ea2a9c0010876) (w 0xe8c0318b670086 0x154c3cb89990ea6 0x2bc443843a38002 0x15ae19d8dc08aa7)) (q (w 0x264413089ed0a06 0x166e27b852d1106 0x336c25d83ab1b61 0x374c12c83f7020e) (w 0x1d4c3c880d501c6 0x12343cb877316aa 0x106c48243f7894a 0x201c092850f07ee))) (q (q (w 0x14ec26d84f70a5a 0xfdc2878502824b 0x14ec092891104c2 0x1b44403859b09b6) (w 0x147c5c18826824b 0x21f44c888850a32 0x84c57d43f78c0e 0x32141ab86690822)) (q (w 0xcec31f83f704c2 0xfde36f871f0e36 0x14e429d83a31a0d 0x1d4c3ae813a8837) (w 0x27041d189990172 0x14e429d80230836 0x14b44ae881a8277 0x13e409d4503903a)))) (q (q (q (w 0xfdc281891104c2 0x201c368853b0a72 0x207409284a70a5a 0x2012092c6b9091a) (w 0x2074092855316b2 0x1622092c0cf0a5a 0xcc09243f78d4a 0x14d41d680a30012)) (q (w 0x187448241258012 0x13e632c898c875b 0x177c2c44503932e 0x24ac28188968a1f) (w 0x140e30386cb125e 0xeb647b83ad11fd 0x166e011826719f1 0x19ba311c6330339))) (q (q (w 0x15b4287464984c2 0xd1630383448a1f 0x10aa102c6070409 0x181c4bc442b8c0e) (w 0x1b7630389d28db7 0x27d2380c6071341 0x181c4ca47298c0e 0x1d2630389f28e6f)) (q (w 0x297a18bc607062d 0x181c4e247578c0e 0x1d863038ab88eb3 0x2ac23b1c607132d) (w 0x181c55447678c0e 0x1dd63038a3a8edf 0x2b523bbc6071171 0x181c007477b8c0e))))) (q (q (q (q (w 0x1eae3038a3c801f 0x4a3d7c60715e9 0x181c00a40138c0e 0x1ed630388b4802b) (w 0x2eba3dbc6071745 0x181c55947c38c0e 0xd6630383588f9f 0x2e22413c6071375)) (q (w 0x181c616483f8c0e 0x216e3038ade90ab 0x252a42ec6071995 0x181c37948b58c0e) (w 0x22e63038cfa8de7 0x34aa496c6071755 0x181c4f2493b8c0e 0x2136303884c9297))) (q (q (w 0x34a24a7c607135d 0x2ca448446078c0e 0x2d141078afc92f3 0x1de43af831103de) (w 0x12ec1d787910f2a 0x324a0f7c8071a46 0x14d400447798d72 0xf45b349918382)) (q (w 0x1c0a4cac4bb0086 0x1d140748997824e 0x1040238b670ea6 0x268600281070976) (w 0x1a6c36c81ef0e05 0x35405e87910f3e 0x4fc25d859b075e 0x4ec1bd84191342)))) (q (q (q (w 0x8c40b853b0a72 0x1b4435c848d094a 0x28c0928009100e 0x26520f7c1c10966) (w 0x1d0c3b887510876 0x407488170e7e 0x206a1d7c807000a 0x94c337459b967e)) (q (w 0x20123a1c6670c96 0x312c3f2459b8b36 0x1d0c40d859b10fa 0x34d4376806f079a) (w 0x113c05e84bb0d36 0x1f3427b8cd71a46 0x113e40388170f2e 0x113c00d80211979))) (q (q (w 0x37f43a7875b0f32 0x14341d7853b102e 0x7bc253851109b6 0x1b4435c848d024a) (w 0x14b425988070146 0x7be4c881c10012 0x3082227cb3f11e1 0xb5414b834914d2)) (q (w 0x28c40188050b37 0x7bc2ca81c10966 0x704259880483df 0x1e46282816e8ea3) (w 0x1ff414b89e910a9 0x29f4401881305aa 0x2429680a30966 0x7be0f787510382))))))) (q (q (q (q (q (q (w 0x4923a8c00f1085 0x4ea0f7c1c103de 0x205c25387030832 0x1ae42468511060e) (w 0x201c05180090da2 0x1e660f781c10966 0x1e7e40381071a45 0xafc38f819712d9)) (q (w 0x14b440982970d9a 0x1b541798803019e 0x4ec20c8d9b0e06 0x201c05180090da2) (w 0x12340e084a70966 0x95c206413b8d72 0x16643ce4337866e 0x2e540c3869b039a))) (q (q (w 0xcdc17b83050de2 0x10ec6fe87970e9e 0x335c69180bd0976 0x28c36886b9091a) (w 0x136c0f784b3100e 0x61e28681c10012 0x95c130853b0341 0x61c6eb81a1849e)) (q (w 0x4ec26d850d075e 0x2436886b9091a 0x70425988070146 0x205c3cc899103de) (w 0x12ea09dc1c10966 0x4143c480bf0cd6 0x1e6c1fe87530eba 0xe8c29d89c10836)))) (q (q (q (w 0xcda05fc6d1100e 0x201c05180bf0a76 0x2427084ab0966 0x12a42868a7d0f22) (w 0x7bc24686b90276 0x6840e940bf8382 0x29f43c88025003e 0x4ec254850d0956)) (q (w 0x201c00481ef0d72 0x2fc24681c10966 0x4940e084b3102e 0xf425d40bf8382) (w 0x296c381403d83a2 0x1a6a092c60f15ce 0x15f42b982590aba 0x265a09dc4e31b06))) (q (q (w 0x1e6c39582590afa 0x28c09d853b0da2 0x70400484b3100e 0x2fc07b80e301aa) (w 0x1b4417e848d094e 0x113c449413b8d72 0x3524188418790fa 0x7be5a781cc8343)) (q (w 0x7ba19bcd770d0e 0xcdc69a41ef9aee 0x96469184bb0876 0x1c0c36c857d0c36) (w 0x28c0048b910dfa 0x3dc0e084b3100e 0x1b442538385182e 0xcde05f86b9091a))))) (q (q (q (q (w 0x15a434d86d90341 0x3a400280bd1a6a 0x1e7c3a087810976 0xe8e403879b07fa) (w 0x96434d80bd19ad 0x138c6c1857d0ae6 0x14ec1d143af900e 0x28c2598337075e)) (q (w 0x3dc09d81c10012 0x1b442538385182e 0x12a405f86b9091a 0x34d209dc6b9091a) (w 0x15d42b48cbd07f6 0x3a400280bd0d36 0x1d043ad874b0976 0x201c3cd83fd0f3e))) (q (q (w 0xe8e29d86ed09b6 0x15a465e89c10eb9 0x400d80211af2 0x1ae42468b730746) (w 0x143400488070da2 0x28c05f85050a22 0x4ec25281c10966 0x1bc05481d08747)) (q (w 0xc445a18169151e 0x34d43af87810e96 0x2e425d843b1ade 0x201c368848d000a) (w 0x1a5c286800909b6 0x16140bb857f0ad2 0x141428884a50dee 0x70425980a30276)))) (q (q (q (w 0x1dc2054c0bf0d72 0x2a4074873f0a76 0x1ae41d186f71666 0x143400484db100e) (w 0x12cc05180bf0a22 0x19ba054c13b0382 0x32f20b4c1d1079a 0x6c0108d790ad2)) (q (w 0x1da2000c0e90002 0x186c34d829303de 0x6e2b485810dda 0x1bec34981390181) (w 0x862b481f70342 0x1a1c36c82e306dd 0x6c0bb857d0042 0x1e0425d8d350ad2))) (q (q (w 0x201c1fe8797020a 0x2c82010c00509b6 0x14ec01040c18e5e 0xdfc28680090da2) (w 0x144424680a90956 0x70425980a30276 0x200a010c0bf0d72 0x206c0d0c805167e)) (q (w 0x7bc66f874283df 0x41c2be84bb1b62 0x1f343d18d7b04b2 0x1e5c3b887930e56) (w 0x201c368848d0f36 0x12cc05180090a5a 0x2fc1bf83850382 0x2426d80210a76)))))) (q (q (q (q (q (w 0x123405484ab0a1a 0x1ae40e0813b0a0a 0x860e084b3102e 0x69c0e8816700e5) (w 0x3a43a3876b000a 0x1ce43a08b95060a 0x305c5a48385066e 0x1e4469283fd0f2e)) (q (w 0x14cc29785050ef2 0x28c00486b9091a 0x2fc07b84b3100e 0x1cc0e840a98382) (w 0x1e5c39c8b9502a6 0x1ce69a8d770f36 0x1405c84bb0876 0x69401e413b900e))) (q (q (w 0x1dc43978b950876 0x3a466b873f0e8a 0xc141d7813b100e 0x129c5a48337070a) (w 0x1ae4246816f182e 0x28c00484b30da2 0xf60e080bf01ee 0x15f439d880700e5)) (q (w 0x12ec69a801b02ee 0x136c4038797020a 0x1ae4246853b000a 0x3dc00484b30da2) (w 0xe14010803d0382 0x2e52039c0bf06fe 0x12ec2be8db10e76 0x1cac0838d7b04b2)))) (q (q (q (w 0x1b443cd87970f26 0xe141bf80730a76 0x12cc40386b9091a 0xf426d80bf01ee) (w 0x1ce0e080090042 0x15a400d85750afd 0xd5c11980aa8037 0x50c17340ab839a)) (q (w 0x1bb437b80ab172a 0x10ec69a87970b0a 0x5a432340ab89b6 0x19a2074c1c50472) (w 0x3a40e88b351972 0x2e5419f81530282 0x15d45b982f70d0e 0x6c69a80ab02ee))) (q (q (w 0x12ec21d87970f9a 0x1405c80bd0176 0x200dc4db0da2 0x6c05387410eb6) (w 0x1ae424680730956 0x3dc25988070146 0x8401e80a9017e 0x1d92000c1c10012)) (q (w 0x1cac6e081cd0466 0x15f430d82591c16 0x129c38180d501c6 0xc1c17e8a7d182e) (w 0x1ae424680010a22 0x2fc25988070da2 0x12cc40b81c10042 0x144438140018382))))) (q (q (q (q (w 0x154c443401b8d72 0x12cc0518b9e8043 0x207201ec0010382 0x1ce0e080010966) (w 0x206c4f682610ad5 0x1d8a053c77d12ba 0x281415d893b153a 0x28c05340a98dbe)) (q (w 0x4004852d0966 0x70401e84a91322 0x200c03986b9091a 0xf60e084b30146) (w 0x24c4039c96d0e3d 0x29e401881d0dbe 0x2ae14b893110a9 0x14b425980a3014d))) (q (q (w 0x2401e84f70002 0x543e940018382 0x5400987d88013 0xcc400403d801e) (w 0xa5c67840338002 0x2ee2f483e68147 0x624190869d1601 0x2f614b88550c42)) (q (w 0x44a088050066 0x2f616d80bc817f 0xca06ac3231299 0x27dc15b40e3817a) (w 0x62425480cf01b6 0x1ae4246885503fa 0x2fc071829705ae 0x330a05fc0330a5a)))) (q (q (q (w 0x94467586530a36 0x2012071c8111036 0x3a635c8871184a 0x29c440a81a31545) (w 0x1c84354863f19e2 0x449b83490c42 0x123436880e90066 0xd8413483168277)) (q (w 0xb640a0c34906ca 0x12a40d2c9cd02d3 0xcc05f80e90276 0x2fe29686b9091a) (w 0xd9c09dc3210689 0xd141b041c586ca 0x9a413a874903df 0xc8c41c41c5838a))) (q (q (w 0x23ec40d8c6101b6 0x344c3814239819e 0x64436682f3057a 0x2d5a12cc81318c2) (w 0x23f440e8c6101b6 0x23a463988308527 0x96616d825885c7 0x8c4060c6d90181)) (q (w 0x366c3818667168a 0x26643d084111b8e 0x36c06984bb04ce 0xde401182590202) (w 0x1ae424684a7165a 0x33c15080330da2 0x318419087b684b3 0x20ca19bc8130623)))))))) (q (q (q (q (q (q (q (w 0x35419b80db0622 0x14ec29c82590472 0xa4c01980cf0a5a 0x12a401980bf019e) (w 0x34e206ac6b9091a 0x1c0c11686d90832 0x8e617983170dfa 0x1c8433b86290689)) (q (w 0x206c07182830bda 0x9341a4836281c7 0x14ec29c84ff0472 0x3943fe80e3094e) (w 0x201c40e88131006 0xcc29686b90962 0x35424686d10a6a 0x4c3a840e3817e))) (q (q (w 0xd1212cc0150473 0xa4e1b0836704ea 0x35401981a501c5 0x634314858a81ab) (w 0x35425440e38bda 0x163206ac6b9091a 0x6962f6818d0c52 0x2164188c0cf195d)) (q (w 0x225424680e90002 0x123425480bf01aa 0x25b456240bf8d72 0x2fc2968af081ab) (w 0x3c00a87b8866f 0xd1445a83648747 0xebe14983290632 0x33c06d89691049)))) (q (q (q (w 0xb5c24680e9100a 0x3a4000885902de 0x2fe05f8337091a 0x1b244c686710c71) (w 0x158436f870d097a 0x81414d8a64866f 0xc0c38143fb929e 0x103634982ac87fb)) (q (w 0xca20dc3030df9 0x106c401444f85ae 0x178c63d441b903a 0x3c00980088967) (w 0xadc1138c328013 0x17c442a818904f2 0x305c092880b1036 0xa5c35c88111026))) (q (q (w 0x53c05f44e3995e 0x14b401984e309ff 0x12340b780cf0a6a 0x38443e44e3889e) (w 0xc0c6c545539022 0x106c401869307fa 0x1ae4253814f0abb 0x15ae24684e3017e)) (q (w 0x16742c685e31029 0xab421d843f02e6 0xff418183130c1a 0x200c40986930d1e) (w 0xde4596816f0836 0x123436880bf094e 0x15ac01984e30d72 0x200a189c0bf029e))))) (q (q (q (q (w 0x10641fe843f829e 0x1ae424684a70626 0x2fe29c84e3017e 0x2072189c40d0df9) (w 0x207205fc0bf09fe 0x147c661440d81c2 0x27b432c865710ba 0x1632271c6df131a)) (q (w 0x160a27fc5ed0c4a 0x33c05445398ad2 0xa5c365852d02de 0x2212054c0bf089e) (w 0x200a2b5c81b01c2 0x15ce4e687fd01ca 0x21fc2c1c0e11025 0xcde38083368b33))) (q (q (w 0x27b41a7861b8a46 0x5bc06785730aa6 0x12f428e88ee8c8f 0x194c380862d12c2) (w 0xd3c478883112da 0x14b429a86468cd7 0x712054c0a9017e 0xe1425540bf85b6)) (q (w 0x1b340c884b2838b 0xa546b182e28ce3 0x23ac0d9810d0186 0x61c31e80a314e2) (w 0x14440a782971126 0x2a429686b90962 0x20440008865089e 0x53c1e540a38a6a)))) (q (q (q (w 0x2a427b88110146 0x25b45ed40a38a6a 0x61e14b832d13ee 0xa563fe814f1049) (w 0x31c16581b30fa1 0xadc110876f12da 0x152c14b8135025e 0x34d42cb85808443)) (q (w 0xe141bf86690306 0x78c44a824d0c1e 0x25b4103818913d2 0x6cc16782cb0096) (w 0x3b425587d10076 0x1d4c25d8221019e 0x61c44e89c10a96 0x123440288890202))) (q (q (w 0x113c00086d10d72 0x2f414a8c1f052e 0x1444286853b0066 0x2a427b80a309b6) (w 0x2542051c4b10a5a 0x60e1a7896d0e52 0x43439480c7025d 0x363416581b3035e)) (q (w 0x1f720c3c2970306 0x6240f1827702a6 0xb3c165804b12da 0x3bc0a787db0366) (w 0xa54051818701da 0x113c14b84b1017a 0x2a427b85110066 0x53c44f40a38a5a)))))) (q (q (q (q (q (w 0x29c05580bd030f 0x14b40518033089e 0x319a051c0a909ee 0x442b880302d2) (w 0x28c05485111046 0x29c21f8020814f 0x1d2051c52d0146 0x5341bf83850082)) (q (w 0x4043bf84bb022e 0x12342558dfd0e72 0x20442a9853b00eb 0x28c15086d10d72) (w 0x2a42828001115a 0x9b413c8204814f 0x2f62f881e70157 0x105c26d853b16a9))) (q (q (w 0x22b435c848d0956 0x14d44088553028a 0x29c05182a10152 0x8443a68184814f) (w 0x9437d87250afa 0x359c5ec82ab0d26 0x1ae4070810301fa 0x5a440240fd8002)) (q (w 0x7146e542218ffa 0x404629877f00ea 0x1b4435c848d01c2 0x153405180a90002) (w 0x205203ac53b014e 0x12ec1cc83ab197e 0xfcc5fa81071026 0x136c368848d094a)))) (q (q (q (w 0x1caa083c50d0066 0xa4401288af08ce 0x12ac15782ab0d26 0x37f41818251020e) (w 0x1ae424684b10a1a 0x136c27b852d0da2 0x201c29d854d0152 0x29c01980750442)) (q (w 0x33c19b40a38146 0x105c4f684ab069e 0x1ff40518b55103a 0x123429d8075100e) (w 0x136c27b852d0d72 0x1d6053854d0152 0x52440e8af11009 0x14b403a8511028a))) (q (q (w 0x32fc44b40758152 0x1b340c88d208147 0xb641958292814f 0x1e446c281f08153) (w 0x7165f08b9e820f 0x712083c157020e 0x33ca0e2c1070a0a 0x141428381c502ca)) (q (w 0x41e03a810709ee 0xd244a782751821 0x3842b980f9126e 0xcc00087911506) (w 0x9d41fd41c58542 0x7c61a4835f04d2 0x7c41948c0b129d 0x12c440e83490dbe))))) (q (q (q (q (w 0xa4e35c8c2484a3 0x714149893704a1 0xcc000848d01d2 0xcac0f840e98542) (w 0x201440e87fd0dbe 0x141401984b117c2 0x1d408380e90a0e 0x3a45f0893681d3)) (q (w 0x3a60ab80750002 0x2c22083c96d129d 0x18b421541c58a3a 0x15dc094869a84a3) (w 0x9043b141298e66 0x11dc682870b0cfe 0x4a2149c6cb0c56 0x12ac15882af0302))) (q (q (w 0x5400980168253 0x4041104295801e 0x18f408088048443 0x40440142e381f2) (w 0x1d454182e3066f 0xeae080881085c7 0x5bc54181010429 0x5be03a82e30292)) (q (w 0x207210ac3ab1505 0x3bc3ed42e38202 0x60c1d5c7fd01da 0xb3c0d981010ffa) (w 0xcc288829709da 0xb8a1e5ca8301f2 0x3e41e581071262 0x5bc27b80331506)))) (q (q (q (w 0x2f84401416f80ea 0x13920b7c07502de 0x113c19b42e38dae 0x5be03a816f1506) (w 0xf2e24085f10cf9 0x3f21f9c3990969 0x9404e40fd8606 0x3a403a821487f7)) (q (w 0x119e2468aba842b 0x99c37d857d0139 0x12ac3498291004a 0x1ae424682af0556) (w 0x2aec110409d9722 0xcc24680751506 0xca40f8422182de 0x404402881d0dbe))) (q (q (w 0x136e07c84b1020e 0x88426d8101126d 0xcc03a8a830002 0x106c3498cfe8443) (w 0xa8435c84a70aba 0x106e18186eb108e 0xe6c40580831819 0x9343ee841b1bfa)) (q (w 0x81c707835702a6 0x2aec3fe80330002 0x274073872b091a 0xe2220dc8470606) (w 0x15741fe82670832 0xa8435c848d094e 0xc0c5c886eb108e 0x24e435682d284cf))))))) (q (q (q (q (q (q (w 0x202c40a81b50bd2 0x99c6fe839b074e 0x1cac3c7841b12da 0x27405c80e7000e) (w 0x3e4019830301fa 0x2760228399108e 0x3784333826508c9 0x166431f8669182e)) (q (w 0x18ac3188cc91036 0x14fc661840f0c6e 0x183424686470a8a 0x148c68b842a81fb) (w 0x383c173876884cf 0x97412a82a9054e 0x137426f86690b0a 0x18c428a881b0b32))) (q (q (w 0x14fc661840f0c56 0x33244f6863f0a8a 0x3f4252826712da 0x1ec4291842b0c1a) (w 0x2074398872b0f52 0x39407380070ae6 0x1ae406780e10172 0x211c07c82150542)) (q (w 0x1b4425a809d008a 0x88403a8a83091a 0x205207ec0e902de 0x18fc0d181b50b3e) (w 0xa344b68cc905a6 0x9541ab42158d2e 0x1cac15187691c1e 0x204c1c285810e62)))) (q (q (q (w 0x81c12886331036 0x1ae434b828f042a 0x204a10ac42b0c1a 0xabc09482f30f16) (w 0x207425484f7108e 0x9460a487fc8253 0x20740828129042a 0x11442380f90066)) (q (w 0x2a0c36884b5013a 0x12a427b80e900ea 0x88424680fd0956 0x1d45f086b902de) (w 0xd2413a83648067 0x193413c867680eb 0x11f4004409d8bce 0x4c1d140e988e2))) (q (q (w 0x41614b8ca681fb 0x17a465386ad1271 0x1f642f489388253 0x8560da82ca82df) (w 0x21fc49385ed0ced 0x1d8c4f14221910a 0x99e1c08d2c84bb 0xb9e06980df0e65)) (q (w 0x5be1bb816f0f79 0x15821cdc19118f5 0x1b241fb43a388de 0xe9e5f985ed0c4a) (w 0x342094c9670251 0x167c47f409b8136 0x18042ff81a3036a 0xfde0a7881681a3))))) (q (q (q (q (w 0x344538841b9132 0xa5c000886b0da2 0x10ae0198883089e 0x5cc0c88b3b11ed) (w 0xc0c5388898889f 0x136e30185fd0df6 0x2a426ec145106d 0x242440b83f71132)) (q (w 0x443580d109b6 0x1804301869b051a 0x123435c86d10856 0x53c44c40a98066) (w 0x2a416c841a81a3 0x6000803310d6 0xe2019c7850b61 0xfde2c680a98ffe))) (q (q (w 0xfaa215c21912d9 0x63450544db878a 0x139632885ae89bf 0x162a08cc1190409) (w 0x81229dc6250bda 0x27c4514455d8c66 0x162c01a81dc8b2f 0x8b410241dd8b1e)) (q (w 0x191e35f8d2e8b33 0x52376c6151a71 0x182a398c51b0a42 0x182e33786690872) (w 0x1cce33784390cd1 0x1c0239cc32d057d 0x195c4c647418492 0x19541368a888e8b)))) (q (q (q (w 0x189c1c6858c8e8f 0xc9c32a86dc8e97 0x1cc411c4751862e 0x195411042398a36) (w 0x1bac18f87010156 0x147c12c42218cc2 0xe442c6431f8a32 0x79a3a9c5ef0326)) (q (w 0x1d4a3aec18d1586 0x2a60c983910152 0xdca3a9c02514d9 0x178c650475f94b2) (w 0x143427e86868edf 0x15de2bb84aa8ef3 0x187a3bfc2d91949 0x373c2aa47819ae2))) (q (q (w 0x1e2623d85648f0b 0x19fa3c5c4770cfd 0x17bc63847938c52 0xac417f81848f33) (w 0x9ac102479d855e 0x17a4650426b84ee 0x2fcc352853a8f3f 0x11ec49647a98d92)) (q (w 0x22c41d386e108de 0xaaa1d3cbf30f52 0xfee3638a6d07f6 0x7c616c86df03e1) (w 0x21723d4c45b16a9 0x27b427184f90a32 0x14940e244e38dbe 0x1ec634b859c838b)))))) (q (q (q (q (q (w 0x27b2493cc630689 0x24c636f871d0896 0x37ea49cc7af06c5 0x250665e81d30eb6) (w 0x20a2133c36904cd 0x281a4a6c2ab1092 0x18b41a2494f8522 0x259e316896c92a3)) (q (w 0x87c0ce496982da 0xe541948c06833b 0x16242c580371976 0x15b436486250bbe) (w 0x264611d85b2806f 0x1b242c486230b1d 0x5b44a886768c47 0x163a4a8c7cf0c9a))) (q (q (w 0xe524cac3910336 0x1e524cbc19b180e 0x12342548785000e 0x19fa003c6b90da2) (w 0x1f0c1c6892d08d6 0x1e162c585890dc2 0x268642f80371145 0x26be43285d311d1)) (q (w 0x2ffa4dbc6c918d9 0x2b2c42f49bb952a 0x20842ec88389383 0x274e45a81ea938b) (w 0x29fc57f86a50f09 0x25423c2c6250d92 0xdc431149e58b6e 0x139c0098015001e)))) (q (q (q (w 0x10b449389ed1262 0x1b242b6892b1286 0x188e2db89e51376 0x1d844f8c6591435) (w 0x188c4f289bb124e 0x27ce32c85ae8c47 0xc643b087c312a5 0x1764480862514fe)) (q (w 0xc6636f85b71696 0x215a4a9c5d31025 0x206a4fac87f0ba6 0x215a51dc8010bb2) (w 0x240251ec8850bb2 0x16dc5a585d90f0a 0xc6618c886894b7 0x162c2c48325132d))) (q (q (w 0x1b242b68625006e 0x16dc5eb886d10ce 0x21a42ec8900806f 0xe440c984b2932f) (w 0x2996120865e94bf 0x217c436878510cd 0x13dc35289a894d3 0x1b2431282b314fe)) (q (w 0xca41a289f09353 0x17ac3c249f18ec2 0x2a062408c648f0b 0x70446189a11595) (w 0x188c52d49a18b8e 0x171c0e082a11342 0x1e144fa49a18002 0x17640e08877110a))))) (q (q (q (q (w 0x1e1600089a1162a 0x23ec4d0c92713d9 0x1e14296831913ca 0x171c2ec85d30382) (w 0x188c18c47858002 0x171c3c283250c47 0x1ef23c2c0010382 0x27d600a800f0026)) (q (w 0x26540b583451845 0x15b416a8b59052e 0x16dc42f8867132e 0x16ec18c4a5b8d96) (w 0xc662db8a6913ca 0x418c84b103e1 0xc640f8886c8633 0x7c431143198962))) (q (q (w 0x418c85c10962 0x27940f88a5a93cb 0x172c2e086610962 0xc663c280010632) (w 0x21b21d7c2d9075d 0x188c2e08cc90caa 0x1e140008761075e 0xc6618c83250652)) (q (w 0x188e47d85c111e9 0xda3b0caff0f85 0x175c2ee85d1075e 0xde0008319078e) (w 0x19dc370864f1611 0x87c10b8c0714fe 0x15b42c58d3d0b12 0x227444b86c90c4a)))) (q (q (q (w 0x174c2ec85c7112a 0x2c2218cc5b70382 0x22c23c2c5190a3e 0xe5421084270de6) (w 0x15b429d85890326 0x225444b86250d92 0x175c2e885c5113a 0xc6442c85b7078e)) (q (w 0x1bce01b88048a77 0x1934664862d0139 0x21642dd8897013b 0x22c601b80010632) (w 0x22543648625161d 0x123437980e11162 0xdc36f88710d72 0x8144a589f28de7))) (q (q (w 0x23ee1c6899a9163 0xa7c358849b1612 0x1f4426f8c4d1162 0x1b243cc856d14be) (w 0x172c2e08895112e 0x223436f86f3113a 0x16dc18c88590a76 0x332218cc0370002)) (q (w 0x225c29dcb850c9a 0xc6401b80010b76 0x194423586748de7 0x2bfc37082051612) (w 0x2642235c62514fe 0x194433a867707b2 0x16241c6846b0ec6 0x223444b856d02d6))))))))) (q (q (q (q (q (q (q (q (w 0x1b2c2db85dd0b8e 0xf9405e446b8c4a 0x223433b867f167a 0x1d8c18e85c504da) (w 0x1a942b68a7f112e 0x21640c884ff0b16 0x1bcc44a862508d6 0x1b2c01b80010b6e)) (q (w 0x196c2d740bd8632 0x1b8c58482051296 0x34fc38643e58dc2 0x1b2c1cd83790d72) (w 0x6444ce8a0b07ca 0xc74458439b8ada 0x6442b68a0b0736 0x170442c8895112e))) (q (q (w 0x2f444e85d90b96 0x42db848d0632 0x193c1da4037806e 0xc6611d8676817b) (w 0xccc1cdc6551991 0x16fc5a843b58e02 0xc66123831887cb 0x11ae69e82170b15)) (q (w 0x16fe370851d0e21 0x3062379c3b50ae5 0x196438047118bbe 0x286a199c3331992) (w 0x8fc14447998cbe 0x15724a5c0b5015e 0x1494384455d8dc6 0x157425e49918c62)))) (q (q (q (w 0x1e622aec7010e1a 0xba419a47999262 0xcd636f892b116e 0x1c0410286370979) (w 0x22de45c80268c6f 0x279a10fc21f0b21 0x148c2ae499b80c6 0x279632c8a5c933b)) (q (w 0xab240cc6411031 0x13bc09049f382ea 0x334278849c94b7 0x33614d89a705e2) (w 0x76a278c06303a1 0x134c52541db8476 0x1a162a386849497 0x1d2a082c2d70209))) (q (q (w 0x17341be474b8bd6 0x24462ec891086fb 0x2f24cac6cd1329 0x1b244c840bd8bca) (w 0xdb61b68ae89323 0x33da106c20d0a2d 0x201c66b45178926 0x606362818094bf)) (q (w 0x1c4a362c36917c9 0x17546a847138d8e 0x2a261b58cf894d3 0x28aa0fcc36b03f1) (w 0x1adc5144a2b8d82 0x2a6635e8d309453 0x2f9a03ac2d900e9 0x1b041fe4aa98d82))))) (q (q (q (q (w 0x2a604080a887fb 0x26722aec6c90ab9 0x1afc660499d8d92 0x2ace35f8cb69563) (w 0x349a4e8c6c713a1 0xda44cc4ab98d82 0x60e16b81829333 0x2062376c5fd0dd9)) (q (w 0x1ad437e48198bfe 0x49635b81249587 0x339256ac6c7161d 0xdb465a46f58dea) (w 0x10602081f895bf 0x2ae20fcc2d90b0d 0xcc41104587861a 0x1d4619587508443))) (q (q (w 0x1bd2092c5cb0249 0x1afc56f46f58bfa 0x29561bf8a549573 0x3a56fc6a905a5) (w 0x1d8a574c47508d2 0x11ec60386750ca2 0x1c442c4819b072a 0x189436585df0ada)) (q (w 0x2bd6583894295df 0xac2325cd5f0c95 0x2fa449d4afb82f2 0x19642f082d30b6a) (w 0x33410289e50376 0x1c8257ec96d0ada 0x19dc294823d09ce 0x2fcc31285eb0526)))) (q (q (q (w 0x29fc3b186551916 0x280c405423d8dbe 0x205406d88348527 0x2bfe14d8afc9407) (w 0x21a2583c8a310bd 0x21a65a588670b76 0x2c3e43285c711d5 0x21b24a9c9531001)) (q (w 0x2bf258ac5c10b8e 0x1b2c36f89e50ec6 0x5ae2b6816b052e 0x16dc4dd8b15132e) (w 0x21942ec88f095fb 0x2c1c2e888669637 0x30544e04b219146 0x177443349c19596))) (q (q (w 0x10841ca4acb8ba2 0x195433a43d987b2 0x8f453f84810ec6 0x81211ec6250dbe) (w 0x16fc4964aff95fe 0x2bfc3198a0b0b12 0x1b7c2b686c90e02 0x146404745bf93ca)) (q (w 0x27b2483c9070a7e 0x3f429f8519066a 0x289458d89070bb2 0x12c462685bf138a) (w 0x15b447d803706a2 0x26ec36485b71382 0x451e8b15132e 0x21ac2ec8904866b)))))) (q (q (q (q (q (w 0x57c0878a5e8b7f 0x12a400380230172 0x1a7c42e84f7094e 0x1146ef85ad0486) (w 0x12e425a836b0732 0x16dc35c86d1091a 0x2b2c5838595006e 0x313c296864d02da)) (q (w 0x1e00088690dbe 0x14fc47c85d301f9 0x341400389af1706 0x16dc36f864d189e) (w 0x45658b0710d2 0x16dc2358976800f 0x15b431286c90002 0xc64272410f800e))) (q (q (w 0x18942b689a90ec6 0x16dc35c848d021e 0x1b12121c0070002 0x155405c80450822) (w 0xb9429684b9096a 0x12a4253802306f2 0x2c3c1e3891f09ee 0x1b44246824317ae)) (q (w 0x1c2b886b90002 0xf42e380fc8173 0x19d428c851f0ca6 0x16dc5eb8481123e) (w 0x8f457742438c4a 0x42db8243021e 0xcd4003c0b9000e 0x400384b115fa)))) (q (q (q (w 0x2ac10088b0800f 0x43e1cc8b7a8173 0x14b425a839917b9 0x1b4424686df189e) (w 0x90e00380010b6e 0xb9643f85bb1101 0x42dd815711d5 0xc640ab88e88633)) (q (w 0x205218cc0370486 0x2b1429684b90202 0x230c240897f12da 0x1b4424685d10b76) (w 0xcd600380010b6e 0x14b425c81011025 0x12044bf896d158a 0xcd447a85c51182))) (q (q (w 0x1c2db86d1091a 0xc6618c82430002 0x123425384f7123d 0x55c01b43358d72) (w 0x13dc4da883086d7 0xdac48f8943076a 0x189436486b9091a 0x57c41148fb8632)) (q (w 0x23ec43e89430442 0x18943648571006e 0x2b52110c0070632 0x1b2424688fb8dbe) (w 0x250a483c3190c4a 0x189436489070de6 0x1b2447d46f38632 0x194c18f48fb8c4a))))) (q (q (q (q (w 0x19d4136899d074e 0x171443b84811502 0x90c11086f31102 0x42db83190c4a) (w 0x886003803706a2 0x90e40985bb1029 0x64427f83790669 0x88600383190442)) (q (w 0x1b2c3b18b050409 0x17442dd88c28633 0x23042e288f4866b 0x14fc6864335866a) (w 0x540078376874f 0x53c01b44ff8026 0x8840008965006f 0x188e55e86228de7))) (q (q (w 0x2306352869f0e19 0x241e41985cb1071 0x24b6356829b1161 0x25de0da896d0596) (w 0xe64368848d1939 0x25fe3798007197e 0xdac47687a71021 0x1bcc2b8896306d2)) (q (w 0x32721b4c6b90da2 0x38440a436b8732 0x154c2e0897f1102 0x88400083690ad6) (w 0x22142e0888086d3 0x5cc6e182aa8ad7 0x12a41bc84f70966 0x1c364848d12c6)))) (q (q (q (w 0x138a3d3c6b90de6 0xda436487a701c2 0x32fc1cc84b50a5a 0x1b4424686f3000e) (w 0x32fc1cc8b7b066e 0x206a19bc6f3000e 0x2052110c221006e 0xcdc11085c1006e)) (q (w 0x19cc16540378002 0x16343838319035e 0xcbc16b82970322 0x1ae42468a0d014e) (w 0xdc37980070b6e 0x1bcc01b83110002 0x17044614007800e 0x175443f4037918e))) (q (q (w 0x5ec4a6422190ae 0x6b601f81ac866f 0x1eaa1b4c3491261 0x5543fe87dd0656) (w 0x27c449544e38296 0x1bce003880c8ce7 0x1bca383c1bb0409 0x174c41446f382a2)) (q (w 0x25360a7888e8f4f 0x10ec544497f800e 0x1a64148891d0976 0x146428f88d4923b) (w 0x16b41ed86da933b 0x183449486690c7e 0x15b42f0858b0b1e 0x72c0e388cf0d92))))))) (q (q (q (q (q (q (w 0xac4241817302f6 0x19448e88bb0fda 0x40408b807100d6 0x218446686bb1b5a) (w 0x165436886eb10f2 0x1c40686f3000e 0xac60da87e08397 0x20b2106c20d0b01)) (q (w 0x1a9442e43db8a46 0x25fc4f881f08db7 0xb4a0e5c1cb0962 0x1bce4b681f18536) (w 0x20323f0c28f055d 0x18e20e5c0070396 0x13542d680bd0bc2 0x235442784470896))) (q (q (w 0x4bc09a84ef085e 0xf6c6cf809b1182 0x235204dc82d0656 0x26c4a6444b88fa) (w 0x33c00384b1119a 0x258204dc1cb01b2 0x54404d41cb876a 0x2ba04dc00710f2)) (q (w 0x3aa277c031005a 0x3ae40387250e7e 0x26e003809b1019 0x1cfe21084450025) (w 0x1c42460c60d14a5 0xbcc56e47118d92 0x111e22383c0923b 0xcda494c6af0595)))) (q (q (q (w 0xb6c1af494d819e 0xd1442649618506 0x14fc62743298652 0xb54570819e909b) (w 0x67e192829716c6 0x197632e834b18a9 0x156a01bccc7006d 0x197c390497f88d2)) (q (w 0xbe612682f89353 0xc623a2c5450e89 0x18c446a4319984e 0x2bc44ce853f0e12) (w 0x270c4b6499d86d2 0x27160a2882c936b 0x1adc1f281c315f1 0x9ce13982048387))) (q (q (w 0x1e0a1f2c1bd0595 0x6ec67041fb83f6 0x282e48889048f07 0x16442c6856d0bf1) (w 0xde43068173144b 0x1bc547866f03a6 0x212a529c3c704c6 0x206a425c5fd0bfe)) (q (w 0x2252540c8150b82 0x20e2544c8970b76 0x20e2547c8350b82 0x21da55ec82b0bae) (w 0x202a565c8810b8a 0x225a56ac8150b8a 0x20f2577c89d0b82 0x225257ec9d30686))))) (q (q (q (q (w 0x286257fc89d0b96 0x1641e04a198686 0x351a582c5ad0b5e 0x197a583c1b505ae) (w 0x134412385ab0892 0x1c7c39086a715be 0x67e365819e961f 0x2c6e2e6837f176d)) (q (w 0x24144628bdf11c1 0x1322594c86b11fe 0x812596c54309a6 0x1b9c5cb85ad0402) (w 0x1f3c38e86a50dca 0x23da100c3490c9a 0x175c2e588c51156 0x804599c9050b7e))) (q (q (w 0x5444764b358b6e 0x293c3538b2c966f 0x25e428288d2967b 0x27c41b149799212) (w 0xedc59e88ed12f2 0x2cd457b824d0692 0x2c7a5a1c8e1120a 0x150c578836305e6)) (q (w 0x2d3e1a4845f11da 0x9345a78b431189 0x2cd44828af71096 0x231259ac8e111fe) (w 0x2b640b8886b0bba 0x234a56ccb330c9a 0x27a2599cb8106fe 0x2ccc47b83ad0586)))) (q (q (q (w 0xc1c4628883106e 0x2c7c4b68b6d1552 0x263439086a51212 0x17f4330864d189e) (w 0x20de2a188ff0c06 0x113e22782d703c9 0x242426f896d13d9 0x178c22788831552)) (q (w 0x150c30185fd0ada 0x20dc505444f836a 0x2c2c3a4835e9667 0xd2459a82d50f9e) (w 0x14ec4bc4b0b91fe 0x21ac59988ed1416 0x23fc31e81051132 0x55c476453b91c2))) (q (q (w 0x25e647088991666 0x177c47b817b1675 0x23fc4bc8b350402 0xedc2f485b092f3) (w 0x2ed438c85b29417 0x2cee35c88d29667 0x1ecc54d80ef09b9 0xa5c084810b102e)) (q (w 0x14ee59d853a89bb 0x226443589110759 0x137416a82d7058e 0x23fc47b8ad90a76) (w 0x113c47644dd91c2 0x2c6457b845f049a 0xeb459a88c51132 0x21ac0da8ad71156)))))) (q (q (q (q (q (w 0x137444186bb12f2 0x23fc47b856d15b2 0x134c05d43ad91c2 0x234c1bf88c5076e) (w 0x23fc41b884b08a2 0x80205dcb8106f2 0xeb435b8b350bce 0x1adc05d444f91fe)) (q (w 0xedc04189148177 0x117c23188c50fee 0x274482884b08a2 0x2ec4768aa91212) (w 0x2e041bc844f1132 0x180c2fe897910d6 0x23fc1d686b711c2 0x174c2e88b28813b))) (q (q (w 0x106a05dc3ad0b96 0x2ec04e88831616 0x308204ec3ad0d6e 0x1aa442a81fd00ea) (w 0x53c44c8349149e 0x27459b85950a86 0x1414561407591c2 0xeb60a888168177)) (q (w 0x3e40388d3711a5 0xe645968ce7118a 0x1a9c36785c70b3a 0xb64527888310d6) (w 0x34430085ff05aa 0x205c03a83ad11da 0x226203ac09d11c2 0x2b0204ec8831552)))) (q (q (q (w 0x122c26840d18c9e 0x106e4c484a8875b 0x3aa227c60d1551 0x1cac3cd8dfd0a02) (w 0x106430f40eb900e 0x10dc34a84b488c7 0x173c334443797a6 0xc0453644dd8c1e)) (q (w 0x14642af450181ca 0x17fe16c896a8a77 0x18064ed8c3910fd 0xfee34c829107f5) (w 0x1ece0a7814d0fcd 0x21ea3fbc05905a5 0x203241bc879000e 0x21ae003884b938a))) (q (q (w 0x1b84455c53f0c41 0x18346cf882c8dc3 0x5ec19b8b5301b2 0x255404d883711a2) (w 0x36640685d30962 0x233c06c852310d5 0x267206cc3af10c2 0x36636f80d90d92)) (q (w 0x1d8414589850595 0xc940cb834506be 0xb5442d8b63052e 0x216e1d984c88ec3) (w 0x36606c8c991195 0x2d7a435c54112fd 0x2d6443d48c586fe 0x242600380cf01c2))))) (q (q (q (q (w 0xc943b08bf1033d 0x67e1d786cb16c6 0x203c6cf8145105d 0x23723b0c0d9000e) (w 0x238c31889118f4e 0xebc43186e106d2 0x67c43d880f1212 0x1d8430680d9000e)) (q (w 0x1504269885a81b3 0xe6431f8a84833f 0x343c3048374875f 0x11a41d9819f0772) (w 0x1f7a370c54109a6 0x16d23b0c14d028a 0x217a383c56d0e0e 0x3623efca09131e))) (q (q (w 0x1c46a40d99932 0x1aac2da485b91c6 0x1aac26449098992 0x110400983c2922b) (w 0xdcc1ba8a7492ab 0xdcc1ba84c892d7 0x1bfc340870292f3 0x195c1de85ac8dff)) (q (w 0x42c08483708e07 0x185c3078cfe92ff 0x37cc22387209313 0x26762a189ec888f) (w 0x1666f980590c39 0x1be24f9c30b13e5 0x2242060c6ff0182 0x294a53ac88f0002)))) (q (q (q (w 0x1b5c3764a5388c2 0x62c0f14a858db2 0x28e422e84b69583 0x28e618b836088bb) (w 0x1fc256bc0c30219 0x9dc680866d08c2 0x113c2c64ad9849a 0xaac15781730d26)) (q (w 0x1c466444f8606 0x2c2e35a8c8695ef 0x21dc42b82211af9 0x2cb2110c87913b6) (w 0xd5a58cc5431232 0x18943884b298606 0x2cd600087ca8e23 0x137259bc5431319))) (q (q (w 0xe741e84b3b84c2 0x8c6a74b4397a6 0x18c63188590969f 0x369a5a8c6df14fd) (w 0x12442544b5781ae 0x50e0a1855496b3 0x12a25b1c3c309a1 0x14dc2aa4b6596b6)) (q (w 0x2d9e2eb8b348a6f 0x244a5c0c0e11371 0x2489c37b0c2a 0x13ec5df4b898bae) (w 0x1a4c3788bd889f7 0x27be35a89ee8de3 0x36c5b24b958a0a 0x2d6c5574b978d6a)))))))) (q (q (q (q (q (q (q (w 0x1ae45b24b5b8a22 0x183c1bf8b7296cb 0x2e8e1a487209733 0x1f6a4b7c96f0afd) (w 0x1b2c5bb4ba7829e 0x13dc5614ba9852e 0x2ebe28689129757 0x36c4218c790529)) (q (w 0x2ede06787cb01c2 0x15525dfc0711a6d 0x1a445144bd38a0a 0x2f760a887da97b7) (w 0x102c202854311de 0x5a43dc4bdf8802 0x45c0a28071052a 0x1ef43ed80f9176e))) (q (q (w 0x2c245ee88ef165a 0x10042058405174e 0xdd41b98bdf09a2 0x210c05f87b8852b) (w 0x295422880e11afa 0x15fc27b86950ac2 0x1f4a5dbc37f134a 0x1f2c5db860f01b2)) (q (w 0x2e9c5848b2d0f7a 0x2f7c200840b080a 0x1adc2e5837506e6 0x5444774bb78fb6) (w 0x102c20287db176e 0x2ede14a87bb0802 0x2edc47185d91669 0x2cd62058401080a)))) (q (q (q (w 0x5ba5efc60f0f4d 0x1ee41b980010b82 0x2edc47187cb166a 0x5be20284010816) (w 0x2dca3dcc6bf0df1 0x1b1c52a85850552 0x2d9c0b74b3586fe 0x10142008bb711c6)) (q (w 0x14f4635416f8816 0x1b9c05c85ac96cf 0x19342f386a50dca 0xce42c840b9989e) (w 0x78a5f2c2b50673 0xfaa5f3c2d70366 0x121c2b24bf188f2 0x1a4434089ca97eb))) (q (q (w 0xb546ed863c8d03 0x287c56e49cb852e 0x1b0c49a84a6943f 0x3461de80d0926b) (w 0x2ca2137c26f062d 0x1a4c4574bfb84c2 0x371414d820497ff 0x29261de8a48980b)) (q (w 0xb640da884113a5 0x30c063812a9083 0x13ae275812093a7 0x30606081270dfd) (w 0x49e18786170dfd 0x4d2605c5dd1ab5 0xe2a175c12d05d6 0x1a544b7438b8822))))) (q (q (q (q (w 0x1b1c6b384ab05e6 0x1ea622a87a892df 0x2aea606c53d192d 0x8241554c118d32) (w 0x18bc3c542098416 0x189c2f6867e8417 0x20fc1d9800e8f17 0x110c2118258907f)) (q (w 0x1484628444389ce 0x92c0504c158806 0x291e523871c982f 0x8123e4c7c90b69) (w 0x11ec12c4c198492 0x4244214c1d88de 0x8e42af4c1f8216 0x210a11cca6119d6))) (q (q (w 0x89c60c4a618c12 0x3066174867f0cfa 0x299638e8a6506bd 0x158a610c31706c5) (w 0x1a043dc4c2398fa 0x1ee61318d3a8d03 0xedc43b89db13a9 0x208a612c87f0732)) (q (w 0x194436e4c278296 0x1eaa36ec317064e 0x802137c75704de 0x42e388810b6e) (w 0x30b60a8887c8eaf 0x1d5c43d8c398a86 0x26fc37e4c519006 0x17da629c6b90a0a)))) (q (q (q (w 0x87e33f8427043e 0x11ec2b08c3f06c6 0x9643178c5310fa 0x1a9436a86e50ca6) (w 0x188401087210d3a 0xd441a48c5101aa 0x860e0875710f6 0x8413e8c510f6d)) (q (w 0x19346288ba28043 0x11dc5fc40218042 0x1d5e313850e8bef 0xf0e5de8c830785) (w 0x1caa226c44d182d 0x15aa033c06700c2 0x22125d1cacb0902 0x121c5fcc8770bae))) (q (q (w 0x443c4c178906 0x2632629c87b18a3 0x309a62fc4450886 0x21f421182590a3a) (w 0x200a18fcc5f063e 0x317e43e8c2782a2 0x31866f980590781 0x175c42b80b91109)) (q (w 0x200a05cc8770bba 0x307428d882302b2 0x1f9443b85d7110a 0x200a60bcc5f182e) (w 0x146c631c823103e 0x21ec60b846904b2 0x21e418f88870846 0x292c12c4c1798be)))))) (q (q (q (q (q (w 0x305c05c8c6588d2 0x108c2218c5f1746 0x21ec6328c5e8173 0x2e421188790002) (w 0x122420385269747 0x2e8c18f84230913 0x314c48c8a489747 0x156405c8443088a)) (q (w 0x5144114a499746 0x2e8c52482590a36 0x313a524c4231006 0x110c60e84e989d2) (w 0x13a42934ba39492 0x292418f84231746 0x56441144e98886 0x120c12c87e50a36))) (q (q (w 0x108c613887d08d2 0xe7413345279006 0x12bc1ea8491074a 0x200c2b9806d0952) (w 0x8e43f284d910f2 0x21f42ac8487183a 0x13dc2288883184e 0xc7c44386b50886)) (q (w 0x21dc27488810172 0x15cc620406d8a4e 0x2ef436783990b3a 0x244c17e81271032) (w 0x136428d88791046 0x2e435a84f710e6 0x149c43b806d110a 0xc7c44384e91102)))) (q (q (q (w 0x244e48c89168473 0x8e412c8955088a 0x13a429384230886 0x149c03684230912) (w 0x15642444239863e 0x108c293806d0472 0x1ebc056406d863e 0x2e40368c528473)) (q (w 0x1114220891280db 0xc7e40c859c8173 0x162a221c15710f9 0x8c4cc448995e6) (w 0x149e493893089d3 0x13a625384e90951 0x2f0a2acc0d910f9 0x309c2ac49178a86))) (q (q (w 0xd8a2acc43f10e2 0x25c2184955849a 0x17c46374a49871e 0x15244c64af3890a) (w 0x3425dec6531747 0x178c0db40d18bbe 0x1b42af41b78ada 0xdb4253406d8ac6)) (q (w 0x424167436d81be 0x14bc2744bc3853a 0x150c03644e9891a 0x14be107858480db) (w 0x26325e0c6e51781 0x1b7c38f885d0492 0x305e033879a90bb 0x137e2b685e309bd))))) (q (q (q (q (w 0x180643f860f0c01 0xdfc30789a314a9 0x1c6c37380aa9347 0x10d421b4c6b8cfa) (w 0x2e4e34f8b92886f 0x1b044e4869313e5 0x16cc5f482d29393 0x27ce2f381b50b26)) (q (w 0x1484636c47d0ac9 0x31c60a888cc98df 0x206a3efc7df022d 0x31ce40085dd14a6) (w 0x347a27dc6bd09f5 0xeec6854c7981f6 0x261e24d898698f7 0xb4a641c96d0199))) (q (q (w 0x6ec52e8c878492 0xb4c1748c829917 0x7fc36682970ada 0x320e06584990d4e) (w 0xa5c17482c30575 0x18ec05e8014992f 0x163c2c58429072a 0x334276831d056a)) (q (w 0x7fc00686cd0ada 0x126c06584990d4e 0x32c64b8c828197 0xa5c66686cd018a) (w 0x7fc10186cd0ada 0x313437280148197 0xafc06281dd0d62 0x163c2c58429044e)))) (q (q (q (w 0x15b40dd8205032e 0x33606586cd052e 0x126e16987150d61 0x1b3414b80c3018a) (w 0x3162b680cd0b5e 0x65c2c58227057d 0x279410240cd8d9a 0x15b406580c5019a)) (q (w 0x127455340c5852e 0x18a420382bf040a 0x26542c583c103ba 0x32e366800b0336) (w 0xafc31d831d0409 0x162c0ee8393019a 0x66c4ca80cb0b1e 0x16b452e81bd06e6))) (q (q (w 0x1b3414b856d0b5e 0x31ec1ca40cb818a 0x1cdc2c5819b16ea 0x1ac424e84030c76) (w 0x1b3414b856d138e 0x32c326816b018a 0x77463d837082d7 0x65c066858f006a)) (q (w 0x31436682970ada 0xf020b5c16b019b 0x16c402b8373132a 0x5ac0dd865b1916) (w 0x32c06282970ada 0x5ae3668c128197 0x316a0b7c16f0fa9 0xefc685473780e2))))))) (q (q (w 0xc74327863a94bb 0xe4c15f858b001e 0x15b41b8803516ea 0x19343ea431d8d9a) (w 0xc742c7819b176e 0x6ec066820513b2 0x1b3414b85b10b5a 0x15b40658a5d018a)) (q (w 0x1394382863a863b 0x125c10286b10376 0xe4c15f800f13b2 0x66c2c7858b03ba) (w 0x1b3414b80cd06e6 0xedc2b68a5d018a 0x316065831d077a 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6980034645),(3,16979255381),(4,1135026966690889852),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,702641815212294172),(13,563009332753956893),(16,8892199937217837563945),(19,936845489248256133),(23,98967322140813),(25,70126220951341722898841734),(27,131956832010345),(30,1035947774888738918),(32,3689691127350883926025),(44,132506655170695),(51,14647043593583743614985),(54,1013428677844041780),(57,16779034796),(58,876630),(68,109962438246537),(69,12080873621),(70,44531328547216897752445456897255014404),(71,139103590662364),(77,139103724535895),(78,7084360440965059412075),(81,8449500604049652498496),(82,76473450452714097404715028),(83,125906699329705),(84,76171182104311845520310405),(85,132503634845865),(92,999917878962168015),(93,563017030140862524),(94,1085494518957596873),(95,12953493673),(96,20771540461080422522242258778469007381),(98,127558852845749),(104,1085494519158989007),(106,16175055020),(108,16980385985),(113,9003096601389706879145),(116,9298172442926566744188),(117,20771337599837721755763337266649415684),(121,69823878703367138647023751),(123,563007134804648013),(126,981897982156013608),(130,127005741097110),(131,101166613864598),(135,109407246131222),(138,3837138962656239230997),(140,783720903699816595),(141,9224371956933029240979),(146,55617266090229096805867612),(147,563012082002665501),(148,8523301086745326698628),(153,7564052382712138514580),(157,106115691421877),(160,106115221495965),(161,53332488618047),(180,12953395357),(181,8892375604550803300525),(182,139104396042430),(183,131951194325124),(184,1071983720276877513),(191,454899300049461268),(192,454892702778163205),(193,860287045972762772),(194,10773348923201055662084),(195,138551351017497),(206,851279296895164548),(207,1013428127752904905),(208,1085489560282365976),(210,1085493417432424617),(213,32038674249289998237229062),(214,1324114368627269641),(219,1040457422433755271),(225,4058770141607484596265),(226,9335047910077265846336),(229,139104395829405),(235,70124486754715918436475046),(237,126455716831369),(238,73753035317191153793925269),(247,106115490054316),(248,104466155356310),(249,4612176961917619044372),(250,8560194582591138570249),(252,16174817449),(253,1436706559140151340),(256,132506722296001),(258,12483674284),(260,29140346839060),(261,8892375591354986004653),(262,168799330070611756824142206481096799272996),(266,1040435979876712617),(271,22290587530357466705311277388095123794250033373352),(272,68916151226403644051456025),(273,4612208489316315996180),(284,7121280961706701455496),(286,9335137996365947805877),(289,126459138875416),(296,10469515288),(300,981897982156111924),(302,9335151480773329404068),(307,262470492295739760873408970758),(309,102266461036689),(311,106115221397649),(313,1085469776657350801),(329,900805693085909013),(330,1031442521966821508),(341,32988905898004),(344,70126220951341722898866310),(345,1139543212245614780),(347,846777897163456660),(352,828761848849604741),(369,4612109407376003186714),(370,1035953270701236276),(371,15089819494548301324294),(373,623988277804270929959699251340),(380,797212457570738214),(382,563013731270221853),(392,125906229469205),(393,4612208486565724725284),(395,106115557081245),(396,1139543211641315502),(399,160632054641749060741287430213405925392428),(404,139104395731133),(409,139103724609693),(410,126459139653737),(411,76472675126447617643716628),(412,5091488994475082526054840580472988),(418,12953575596),(428,16980123832),(436,16980238529),(437,896281203543040082),(438,19275956102105927014381308689546125318),(439,563013732343971899),(440,108311694327940),(441,109411205955716),(442,116008275722372),(443,124804368744580),(446,508962288800735305),(451,11953868506667541897220),(452,11953940561512800755716),(453,11953940565911451246596),(458,112163609419908),(459,125357748953220),(461,139104395583660),(465,1085491220154384591),(467,123710025072664),(469,815233455163146264),(470,999917328065019987),(471,594281647124804217713315405895),(472,12027736550504854511622),(474,139104395698333),(476,999917878962102407),(480,963883583378350214),(481,69521425968616984666554568),(482,1035945575865442438),(485,8892402623947866505385),(492,114912321380484),(493,1139534415614607388),(494,8707894637619850805385),(497,4538430527368699109414),(498,1040435979876712583),(500,7969916788280344584325),(505,896281203341713490),(507,5111761501465224958596606862622853),(509,2028451431934945550567630908325894),(510,563009333223759925),(512,112709740839044),(514,113809252466820),(516,9298244508218461790415),(517,120406322233476),(518,1134975281522974741),(522,68725181653069),(525,4280059002999605207060),(527,1139536064949289024),(533,12819341489),(539,4353900032387388678223),(543,12080128052),(545,123157382438964),(547,596759038545247566966921085062),(549,8302016732800855711828),(550,16040190086),(551,574473396463276075697048035348),(555,123314603042287727034376258),(558,9223840467846710214678),(561,13429734148748914237484),(563,562997787881807901),(565,604186074354943536044875063464),(580,4949492321115697447272464794386473),(586,160630891364396463137371789459258297491460),(589,73753293558088589276135574),(590,119861130453138),(599,50583239688212),(601,9003051565391419875492),(603,51682885550102),(606,139104060407996),(609,8265145763751085457574),(621,4706088545150464936051577227116678),(622,4612194985665198686249),(623,1139537714687090857),(624,522469789684899860),(625,1139516820945641496),(626,8892375605650314879142),(628,157908632550740746630493008076852240678984),(629,121508518387858),(630,104465954152598),(631,936857034120347781),(632,3837251556495415623687),(634,1013430877135978650),(636,139103724880047),(637,563009333828001883),(639,124809201172684),(640,382843356084346909),(641,9335052421372735963200),(645,85770296369245),(647,9003096605238333579460),(649,2150173130585465956269840052797468),(651,64877293658137),(659,139103590539457),(663,35062833733974058477264941),(667,53332488618063),(668,4280113056093489889316),(669,1139534415682822360),(677,6936804533563372576901),(679,2662693),(680,1315893708569132548068715563213403113769811972),(681,1008905279020638229),(684,16980017204),(686,1139536614571491485),(693,1080990366486569012),(695,15436906723),(697,98966516178965),(698,309520677154868823049275588645),(699,35062575457030233252995092),(705,1026875696326549525),(707,68725181423645),(710,1062977070777794724),(713,1071984270166614182),(715,309520072839564499570345607236),(716,12483657775),(717,126456790687912),(735,131952670498921),(737,4353940564784773193801),(749,4169292949822187552793),(763,8892375604549394178224),(767,869299193432580246),(768,37887054807487030066596735832459477012),(770,1135037413527748780),(771,571997516717080012237426573445),(772,8560262142083443769477),(773,153825576576400220382518374987587110961168),(776,35063018201414797586178116),(780,68726255427661),(781,9335065933270660391060),(782,132506655170726),(783,13429734148748914294828),(784,16779034817),(785,131956832239721),(792,76473561133181838802059428),(795,9335043405927480148125),(796,76473413554722349822222484),(797,1135039063399170220),(798,12953493654),(803,563003285440184340),(804,4169450606598088564777),(805,33551602663459632861003820),(814,123708951240879),(815,1080995317645164718),(821,76473376643203855874261020),(824,1040457421158785193),(825,1139544861647274177),(832,4612172462718655832137),(834,120410953269398),(835,262470492037476332793191841836),(866,30225949719762040749342724),(877,9335151504415446786222),(878,5111763977345377460464585245327517),(880,1044958823038181577),(886,309519165997544756919495245870),(888,563017579627978772),(889,102815881281686),(890,20771479616321144268780476713712910342),(895,68726725247036),(896,139100905914525),(897,1044962122311327951),(899,8781690636507039613100),(903,53332152991769),(904,1139543212379906212),(905,382838957635182617),(914,1751936540138848260),(915,16443621569),(916,103915996954781),(917,1787965337157812228),(918,4612100396326377136148),(919,1751958533056086060),(920,1013431426018943123),(921,508966138500735024),(922,1099002568590901426),(923,328801260268757017),(924,73751153519582914949652628),(925,563013732344012859),(927,1076480171736342663),(928,1139542110183596189),(929,906206264896267624863316426793),(930,139103724904655),(931,8892362091551220162729),(932,106115557138606),(933,1085493418036633764),(935,3252517),(936,72846340947958439605567645),(937,3136216737647807332357),(938,3350821),(939,9003096602489420095684),(940,16174817461),(941,3252519),(942,604184865318429917036764512392),(943,896317492863058052),(944,10470162457),(945,139100905971886),(946,1783483730447679532),(947,139100905996469),(948,1819512527466643500),(949,1842030525603495980),(950,277330607695589446404865884176),(951,8523427187534893187208),(952,14352044320389790793794),(953,14499618272979467206722),(954,869299194036658321),(955,101167016542358),(956,2535563671855448907461402672087084),(957,1085494516138713224),(958,558499133841965080),(959,106114214838422),(960,277331515939669825596911108140),(961,127558852591791),(962,9335065932723052347456),(964,1085491220020134093),(965,8892362082205639770281),(966,3318085),(968,563003285574426644),(969,8892375604549595300013),(971,14942340130748496445506),(972,1139542662556663982),(973,14610298737421724516418),(974,5922750836580945777829956307550212),(975,8523301086745326813320),(976,309519165997544756919897989124),(979,486444288650321940),(980,20605326109423714648438051064108302364),(981,106115490054289),(983,106115355779217),(984,4353927054535982366771),(985,12886081561),(986,123710025072775),(987,132506050896044),(988,4169432557562143907857),(989,1026900988382969956),(990,900800198816596040),(993,132504104681649),(996,571996609764312226408547811408),(997,80273342496852),(999,132506654875825),(1000,864771401797632064),(1001,1134987379439861884),(1003,963850593599782998),(1004,1035908187637710950),(1005,80273342496792),(1007,7379454313387733991444),(1008,522450546083667988),(1012,657604719426961424),(1017,1035953268285317136),(1019,896320791397974151),(1023,138554573168781),(1028,1008886589873487968),(1036,279808000370424893023302664236),(1039,562997787881611289),(1043,132504104665245),(1044,3984965149811403989012),(1051,139102583685172),(1054,104466155503782),(1055,981902929958609095),(1056,8560329687830778683528),(1057,810728206269186100),(1058,127008962322503),(1059,5704802357),(1060,139102985756733),(1061,1278036),(1062,1126032413497762011),(1063,123709823844559),(1064,16980492481),(1065,4612122914324513988628),(1066,122058140172460),(1069,1139530566855147724),(1070,139104597295324),(1076,126459139391593),(1077,8302025743849005637833),(1082,3837377668281373466665),(1093,1134992872366907445),(1101,4612122914324849532953),(1105,125357748199465),(1107,19275956037725488262696618093675855876),(1109,137454054760641),(1111,563017031214735420),(1112,8560329705972452130985),(1113,8892402627798036652237),(1114,106115355779241),(1115,8302016714654820188293),(1116,1013429776952729733),(1120,9003042556540749717573),(1122,35062833733975160203681865),(1130,119860593524820),(1137,981902380337037398),(1143,1008926177124515936),(1148,1026940575633997924),(1149,76473450452639872719429652),(1155,1080989265364328476),(1156,71939609662750368669941926),(1158,463922444504809545),(1159,463924093772251215),(1160,68916667410933452959457300),(1161,8781650096964708720838),(1162,1022439175701061830),(1163,9335133491666540486862),(1164,15973728467),(1165,8117549263472565567628),(1166,851235858467405865),(1167,139104396026076),(1168,112163609419941),(1169,1013428127551529110),(1170,4279914870218672021529),(1171,139103590424767),(1172,116011228922022),(1173,139104597278908),(1174,1044962119156859049),(1175,139102986444981),(1176,16980238526),(1177,137455128600766),(1178,31435797966661147733557284),(1179,101709120864280),(1180,869299194305134737),(1181,137454927200428),(1182,8560329705974398525606),(1183,8338387735762541281304),(1184,2292174759936801965527034092388358),(1185,139104597409980),(1186,1013428127148458119),(1187,9334908288592877338778),(1188,414377900465750036),(1189,594274090083926928477748560008),(1190,76472675329111253364154409),(1191,382835107800752147),(1192,1139543212447031489),(1193,125355600715800),(1194,106115624304689),(1195,12953551032),(1196,8486403092793753395252),(1197,1139548159779184797),(1198,139104395968693),(1199,1139543211641512124),(1200,8892199942722308972713),(1201,47834460618772),(1202,131956697014296),(1203,139104396091583),(1204,139104396091623),(1205,8302007728896109232260),(1206,1564844),(1207,5131994354776956119706213340618772),(1208,116010826121366),(1209,1139534415481462938),(1210,522464290582978580),(1211,1044962119492403369),(1212,8191327264453851922564),(1213,139104060407987),(1214,9335137996365679403184),(1215,118210721669252),(1216,454896551270359060),(1217,6493961058811382923397),(1218,869298094524981415),(1219,9003029041895120978067),(1220,170160459558590289102537251372722829803526),(1221,743151116342337574),(1222,16980492510),(1223,109960826789897),(1224,1139548160047816861),(1225,2150190453584585897409895756611588),(1226,8560320698774204096645),(1227,1080990365681262694),(1228,262473514794756239832910438404),(1229,4169401049959085973511),(1230,139103322169534),(1231,7674768858908179153032),(1232,139103590662337),(1233,309520072839546483521494786068),(1234,3984965149814021595204),(1235,1126034062429536443),(1236,8855473105354496655534),(1237,3837377660034230853670),(1238,4169419059958408093734),(1239,1026943871617933408),(1240,522471988305362964),(1241,9335151503865624019122),(1242,1085498367650955455),(1243,9335137996365948010660),(1244,3726625148993387438100),(1245,131956697530473),(1246,8412616123095850721344),(1247,106115624206397),(1248,131954818482281),(1249,1085498367650955437),(1250,10469670937),(1251,16845750444),(1252,4612194960922965811241),(1253,12953493639),(1254,810733700538114069),(1255,1067421839351775324),(1256,414377898519330836),(1257,846763051743076492),(1258,3726571104149598183449),(1259,1130507418708377692),(1261,8412616116498780954676),(1262,4612100396326712680468),(1263,4612235521359776161861),(1264,81919790981188),(1265,1098981675520925860),(1266,127558852845743),(1267,4169401049959085973512),(1268,1031425481885720733),(1269,4612100396326712680473),(1270,16980361406),(1271,563009333223923732),(1272,139103724642493),(1273,72846562322414616415027369),(1274,981897982156275784),(1275,7084401004151520624668),(1276,563013731270418492),(1277,563000536661000252),(1278,4169419070955336572998),(1279,73753035317191154129543332),(1280,382843355278901268),(1281,1035913683047981077),(1282,9002839869819446468756),(1283,382835108740366361),(1284,756683907134595081),(1285,8523413693780588830886),(1286,887272903971323924),(1287,105563586043929),(1288,589329282504707858800415850583),(1289,1139543210634780829),(1290,887272904441110610),(1291,4949482415780776796520441406890021),(1292,1126006022332702874),(1293,16980492478),(1294,7674638263315883761806),(1295,37783211962496406251806761),(1296,4612208486565724725268),(1297,1040437078246555688),(1298,604187283428337088971148689572),(1299,562996686222671901),(1300,563017031214735452),(1301,563017031214342189),(1302,7084252354570109820981),(1303,123709957996637),(1304,131956697792617),(1305,1085498367650930864),(1306,13825794191),(1307,3837251556495415623705),(1308,869299194036600989),(1309,131952670482456),(1310,1080962877890568244),(1311,4612208482718910226452),(1312,1044962122512515238),(1313,14362534021),(1314,8523413684433733386406),(1315,75566719032368898040463504),(1316,71334740861516989435453573),(1317,1040455223679312073),(1318,118761685827731),(1319,137454054727873),(1320,463926291520200745),(1321,4949502223727066353885304951480337),(1322,454910297112125460),(1323,68916151280401209981665300),(1324,109413756452999),(1325,122608030015634),(1326,1044962122311327879),(1327,15717068780756244143063044),(1328,4706053881015717925524559109341236),(1329,1135039062794535017),(1330,619042563678297136745300852920),(1331,4169432575156343152648),(1332,3800484189480675614761),(1333,1085494519158989001),(1334,382843355748802580),(1335,1040435979876712623),(1336,106115221569702),(1337,846777897163235461),(1338,117660629925952),(1339,846777897162416149),(1340,126457259827241),(1341,2064501),(1342,562997787881611284),(1343,1139548160853319868),(1344,131956831232024),(1345,51682885672982),(1346,37783470270965980770877486),(1347,73753035317191151377784965),(1348,1035953271506542656),(1349,1013428677844189334),(1350,106115490054193),(1351,1080990364875956252),(1352,9261364533069014925476),(1353,508966136420106257),(1354,131956697014313),(1355,1040432680938946695),(1356,4612194982366663966756),(1357,8449437547608159715461),(1358,131403989008559),(1359,139100570402991),(1360,101167217893526),(1361,4353927054535982620710),(1362,1013428677843796115),(1364,563017030878896181),(1365,56631627399206),(1366,463926292795432998),(1367,562996688168656916),(1368,563003285440069692),(1369,563017029335531597),(1370,1080943081043664937),(1371,792725353370058887),(1372,170158797759864815615706548080821821030404),(1373,562996688168853533),(1374,1080973872201539612),(1375,15973466291),(1376,55617081735402543207481477),(1377,68727664771132),(1378,132506050871468),(1379,9298059818841827450941),(1380,15302295669),(1381,1035937877538447412),(1382,623994321104915166432152141844),(1383,9298185943824139460677),(1384,105564390883353),(1385,1026930678283706420),(1386,126457259827224),(1387,117657878831238),(1388,554650638950702930466108670025),(1389,4169432557562009690129),(1390,454896551270432809),(1391,138001461330070),(1392,9002857885867424759941),(1393,14315051745353585434628),(1394,292763115253374996),(1395,4612172464368527310884),(1396,1013429776953188485),(1397,3726656680789190877209),(1398,55617265986633110162939977),(1399,1080990367291875392),(1400,16980361409),(1401,1085498365570261137),(1402,1139548161054449852),(1403,139103254085719),(1404,60480052568102),(1405,4279883343371408932869),(1406,8560158546095726968968),(1407,1080989267780247616),(1408,1098984424568430756),(1409,1080994217999442092),(1410,71939646596776410226475208),(1411,127006345175209),(1412,981897982156210240),(1413,562985691106394148),(1414,7674750854955835465861),(1415,1080985970789564566),(1416,1067415241476603984),(1417,106115624247446),(1418,131952670482535),(1419,302093037177397447633133936690),(1420,1071980420802355398),(1421,4612194980717128228937),(1422,37783212016546201601851460),(1423,138546250604604),(1424,125357748715625),(1425,2535588435189964629980699823538204),(1426,106115490054320),(1427,37783101295547713162223652),(1428,562985691710398512),(1429,563013731270230075),(1430,1013428127752855750),(1431,3726535066004918345748),(1432,307042983687532610109160570924),(1433,70126220901793330300764310),(1434,309517654655852341341196984373),(1435,139104194666711),(1436,1098984424568430740),(1437,4612194985665198825513),(1438,1013428127148851393),(1439,132506050896053),(1440,1135025313731870844),(1441,35667149065323535231688772),(1442,563013731270139949),(1443,563007134804615245),(1444,563013731270271035),(1445,126459138875433),(1446,4353900032388126400519),(1447,17614360203194986091019809019274780693),(1448,139104396026044),(1449,59380540940324),(1450,2515281263158786803703400460992540),(1451,14647097636781151133702),(1452,522468140014272531),(1453,562996686692261908),(1454,1085495069048963248),(1455,4280131071041889673284),(1456,563012082607079492),(1457,569519521387309359252768997510),(1458,563000536660934676),(1459,8302021240249378291847),(1460,132506655113406),(1461,8781695141208057897161),(1462,1085494518957662409),(1463,72846340826363998915141768),(1464,3837283095438648746009),(1465,4612172464368527114300),(1467,1139544861311647922),(1468,3837377657284981891077),(1469,47834460635158),(1470,1085495069048881318),(1471,549702806031294986360667471910),(1472,3726625148993387438105),(1473,139104395993295),(1474,139104395632813),(1475,104465551245351),(1476,62128246136905),(1477,2271899778577775274351287710793772),(1478,75566645376010738036424871),(1479,1085495067505197165),(1480,68725584339004),(1481,1103514415360712870),(1482,563009333559468052),(1483,4612100396326376939545),(1484,37783101295547712356819004),(1485,1085494518689226953),(1486,130857119236286),(1487,68174016315416),(1488,522468140417458244),(1489,139104194584783),(1490,7674638254518985408645),(1491,80273342496833),(1492,139103389237429),(1493,121504424476732),(1494,7342259045035504115737),(1495,4612208498112274735177),(1496,9261364504478491115668),(1497,999917328870326343),(1498,70126220933327874010955926),(1499,968354193227153521),(1500,1085473625686343825),(1501,8892267488467496321164),(1502,139104395911375),(1503,3136275284443231625238),(1504,1080990369306075342),(1505,118209849376915),(1506,8523395679932774531204),(1507,137455128264879),(1508,15053002578593220976646),(1509,562996688168656921),(1510,4612154448320548937801),(1511,277331515718200808123054522372),(1512,157909629654286698483545790378371950616637),(1513,563003286044188752),(1514,7084310912915574169664),(1515,126457260343401),(1516,32988906012692),(1517,563012082607030355),(1518,80273342496865),(1519,4612194980714175078420),(1520,51682885672985),(1521,454914145603756037),(1522,41709477842739876053441254036644208796),(1523,6678514081137014407303),(1524,122608969900183),(1525,119859250946199),(1526,119861130453143),(1527,1035950524204638342),(1528,70125261608051102956265608),(1529,1139548160853319900),(1530,1085491220020134033),(1531,3837377677628094857224),(1532,1080973873812152372),(1533,4612194960923569856553),(1534,8744279165676485886020),(1535,563012082606768179),(1536,35667370430758769427865673),(1537,35667149065323534828748807),(1538,869295894830612630),(1539,139101979844796),(1540,121509458256037),(1541,328789163828871193),(1542,1013430327178879126),(1543,53332488675408),(1544,562996686222680093),(1546,8301958157414505267333),(1547,2150158270771006149771421596925961),(1548,8892375593003582464176),(1549,6678478045741919027240),(1550,8892344073304956895284),(1551,968372886065676340),(1552,869299193499730077),(1553,1013431976446255294),(1554,4685801184088555420459489250582553),(1555,12080390196),(1556,4612194982366798454852),(1557,10810269458237556883522),(1558,123157382332441),(1559,4169432575156343218193),(1560,1035925232349929606),(1561,8892393620598513279152),(1562,4612140928723895689241),(1563,8449437547608159789189),(1564,1004420926483628057),(1565,454914145604149268),(1566,4280153591239049781284),(1567,1085491220154343625),(1568,54432000286740),(1569,68725986992195),(1570,132506050871471),(1571,8302034753247283642569),(1572,8892344075504718635209),(1573,1085491220154384529),(1574,1044962122311262409),(1575,137455128600798),(1576,98963026534452),(1577,117659824619572),(1578,130856984895678),(1579,132506252337342),(1580,382841706011574301),(1582,4899495977),(1583,15033860148),(1584,8892371100950370828488),(1585,6641530496802624282676),(1586,571996308160240326075376631860),(1587,105565196288025),(1588,8818075149170713051206),(1589,8892402627797566750889),(1590,1013430876934611089),(1591,1013428677172764817),(1592,15033073689),(1593,73753330465064438785572881),(1594,81919455436868),(1595,8892402629995650343087),(1596,1787965337627713540),(1597,1044962122311213191),(1598,14027448510),(1599,8781695141207319584934),(1600,1135039063399170237),(1602,4169459613797343305769),(1603,1076458179221831830),(1604,8892253978219175354504),(1606,1062977070777794597),(1607,1049465172316979241),(1608,1085495067505451184),(1609,4612208489316181753924),(1610,120411020517526),(1613,64877025181766),(1617,123709958094929),(1620,806208109000695828),(1621,1031425481885646996),(1624,69822882502617717389164677),(1625,8301958157414907936913),(1628,1648378493358686247),(1631,127008962560169),(1633,119860593524760),(1639,73752924623204367514050724),(1640,131957436235919),(1641,138001662804143),(1644,72846562344937562689806512),(1646,869295895099072681),(1649,10470162529),(1651,1013428127752831126),(1652,1013431975909367965),(1653,1085491220154261661),(1656,127006546477225),(1658,999917878961823879),(1662,130857387729065),(1671,122060287959187),(1672,9335137996365947863216),(1674,702607724915138581),(1676,130305081458861),(1677,8707908163811694452869),(1691,382835107062530056),(1693,3837138962656239230993),(1695,995359295028215876),(1696,139104060145757),(1697,1139540463197847709),(1701,4612194982366663966780),(1702,134702926594214),(1703,2150190453584401461496005454520324),(1706,262460819671553603842240454660),(1707,563013732344225877),(1708,122601385664537),(1709,3837251556495415607321),(1712,4612194981816908029993),(1715,382843355748802585),(1716,950323299224297492),(1717,563013729055580196),(1718,3726625148993857298457),(1721,2150098845719447346883892655210500),(1722,3837377666631099293704),(1727,8302034753247350694033),(1728,508942496182009897),(1731,15089828501747556081668),(1732,563013732343963701),(1735,4612194981816908292169),(1736,508942496182009901),(1737,108307734503444),(1738,4501284810151336255514),(1739,1013431976714748049),(1742,563017029469773901),(1744,4353900032388126728239),(1745,35667149065323534828773383),(1746,71939609680768615469858967),(1749,17614319690372888063741565640026431525),(1753,105565196656692),(1757,3837377657284981751813),(1759,3837233542096905895941),(1770,8302030241949530955840),(1771,468400752277233669),(1772,531488534885449778),(1774,106115020243110),(1775,1085494517279801510),(1776,508966138500735047),(1779,292763115857453076),(1785,132506655170758),(1789,14610330271413866733609),(1790,119688268305299409180672066),(1791,97868078956694),(1799,1783483730917580844)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2080943 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2dda065c63512d9 0x53c40d40cd8932 0x193e06285df063b 0xa5c3278ddd1139) (w 0x193e06285a90bbe 0x18c2382c4971365 0x1b340cd800f0726 0x1f5623e80b28c63)) (q (w 0x26ce4008a530fb9 0x1c1431880cd176d 0xefc36682970ada 0x2c02066c64f077a) (w 0x5cc0b0888d0646 0x217e405885f15b6 0x2766230898f07a9 0x27644008a0907a9))) (q (q (w 0x1d7a42fc85f08c2 0x276614b8bc3186e 0xb4a01cc0ef0071 0xe45db81090196) (w 0x74c0b985910ffe 0x263c130873706f2 0x1fac3f187e70fba 0xa5c2b6808910be)) (q (w 0x178c2f085b70d9a 0x276416a83bf0732 0xe606285df0b52 0xb4c4b681970e71) (w 0x1b3414b810901da 0x1644216891a8113 0xdcc0cd839301de 0x15b401c80950112)))) (q (q (q (w 0xefc06285a90d9a 0x26cc40540398806 0x33c014894b0fbe 0x1ffc31a8425057e) (w 0x66c1c9859117ca 0x42426283730d62 0xb2c16982d501f2 0x16dc36682970ada)) (q (w 0x16a42ef85e30bc2 0x33401c83bf018a 0x31cc3ee40298c9e 0x32c01440399016) (w 0x66c1c985908113 0x158426b40cb8d9a 0x109c5e182c5178a 0x1c5c0cb859107b2))) (q (q (w 0x2edc24c86b112da 0xa5c2b680890196 0x3142d485e10d9a 0xa6014864f077e) (w 0x1cd2044cc810b21 0x52065c00f092e 0x33614b84990e6a 0xa406680cb06e5)) (q (w 0xefc36682970ada 0x4341674029877a 0x32e14b82d514b2 0x1dc46c384930975) (w 0x116c22a87870f1e 0x302c5b880250716 0x33636882610e6e 0xb3c1a280c31409))))) (q (q (q (q (w 0x223c16a80cb0596 0xe6414b880d019a 0x22ec46588a511a6 0x16dc366857110c2) (w 0x3142d485e30bc2 0x28144b640cd8052 0xd419c438b852e 0xdcc0cd80ef15c2)) (q (w 0x1ac41c580c30196 0xb3c1e0840717da 0xa5c2b682cb14b2 0x3142d485e10d9a) (w 0xcc404440cb8052 0x22f2044c6cd056a 0x4431880f1ab6 0x218c4488261056b))) (q (q (w 0x178c2f085b70002 0x203c0a788908663 0x32c16a80010673 0x3142db8029019a) (w 0x33600088e48197 0x16dc01480cb11ae 0xafa014c0c50bbe 0x32e3668197065e)) (q (w 0x81438381bb190d 0x1c1a1c5c029052e 0xc543a483c1953a 0xa5c16a8b39140a) (w 0x333a1ecc0290d9a 0x19a2212c6cd032e 0x193e400881b04c2 0xd143a481971601)))) (q (q (q (w 0xf9454e87078d9a 0x6f42da829705aa 0x1c1a1f2c0290ada 0x1c1e16a84ed1542) (w 0xc543a483210781 0x1c1c061816f15c2 0xa5c16a83d907ca 0xa406285df0d9a)) (q (w 0x177c18e889c8783 0x135a1ecc3c1018a 0x29341f2c4d10a86 0x1c5e08487078932) (w 0x16d416982490e51 0x5cc0d1882f057e 0x203c15a85db02b6 0x98400082970e0e))) (q (q (w 0x1c1e0a7880e8493 0x15b400082490212 0x178c2f085b70d9a 0x9261ec8029018a) (w 0x5cc0b7810b0569 0x1b3414b82bd1536 0x1cd60858706856b 0x113427787b30071)) (q (w 0x1cd40b7819b0b22 0x321433484510c1a 0xad416385b50c7e 0xf0401485e10ada) (w 0x16dc36682610002 0x3142f183d90bbe 0x230437f40398492 0x20743fe851113f6)))))) (q (q (q (q (q (w 0x68c0dd85db0e52 0xbcc1ab833b05a6 0x1b3414b856d057e 0x68c6ff424984c2) (w 0xa5c0b98197039a 0xe2a15ac0c50b6e 0x922277c31b065a 0xf641308039056a)) (q (w 0x9260a7880a8073 0xe601c80c50bc2 0xa406285e10e2d 0xb4c2d3871c856b) (w 0xa5c1c5896d0dce 0x53c4004717818a 0x3142f180390e6b 0x1ce60a7880c8073))) (q (q (w 0xc1c5b240398072 0x115437a47878a22 0xcec642866906ae 0x6f42da82d30c7e) (w 0x20743c383ab0076 0x33c14b8c5d029e 0x1bd639c824904c2 0x1ac4212848b1419)) (q (w 0x1c5c32b871501fa 0x6f42da82d30d0a 0x218c3c388211836 0x218443786b90002) (w 0x1b3414b856d0dea 0xf6401485e10b6e 0xe406780c50bc6 0x42c3c383aa8deb)))) (q (q (q (w 0x40a7880f103a 0x1c408b4715819e 0x1cd438a88bb101a 0xe406786f501f2) (w 0x3142f185e10b6e 0x22401680ac8073 0x30542da82410496 0x224c16389f70122)) (q (w 0x54454d82bf104a 0x53406780db0fce 0x5bc038819b022e 0x3e4084810b100a) (w 0x177c36682970ada 0x22342f188590052 0x223c00088910bc2 0x2261e080c50b6e))) (q (q (w 0xe2c01d82df1281 0x5cc0cd819702de 0x3142ef85b70b2a 0xb7e2888b968497) (w 0x223c17984ef104a 0x92c15f44ef8782 0x22643668297056a 0x16dc44780011122)) (q (w 0x178444684ef00e2 0x22406285e310b2 0xe41e0889f07b2 0x224c23e8ce88497) (w 0x5140a88b09104a 0xb4c34286570e32 0x5ba15ac2970b6a 0x2092277c0ed01de))))) (q (q (q (q (w 0x6f427786f5828a 0x294c3f3824b056a 0xa42ef86cd0ada 0x178444685e310b2) (w 0x16dc44780011122 0xe404483c1018a 0xf0401c880507b2 0x6ec163825c8073)) (q (w 0x18cc4a382048113 0xd4162811f0b22 0x1d8c15f82b909de 0x18c404485b50cb6) (w 0x1c14085816f0336 0x177c36682970ada 0xd601c8029018a 0x2264068007101d))) (q (q (w 0xd4125ca75029e 0xe41e080c50b6e 0xd4084824a806b 0xe41e080c50b6e) (w 0xcbc6038424806b 0x1b8c2a0838b002a 0x293435884d109ae 0xd412587050932)) (q (w 0x16dc2f080290782 0xa5c3668039018a 0x1c64169425d8ada 0x18c40b781bd0b6a) (w 0xd412587050a92 0x16dc2ef80290782 0xa5c3668039018a 0x32a15ac25d0ada)))) (q (q (q (w 0x256c4b6863101e2 0x133c26b899d0e8a 0x1c1412e86df056a 0xf0401c80350496) (w 0x3142db85e10052 0xa62b682970d9a 0x42c2d885e109a9 0x227a01ac1bd0ada)) (q (w 0x54c3f84039945a 0x1abc1f284d4818b 0x339a065c34905a6 0x135426b82dd12e2) (w 0x239c5fd889081e3 0x3c2125c8e510c6 0x32fc01480350196 0x6f42b685b10bc2))) (q (q (w 0x1bcc102403582de 0x178c25989e5031a 0xefc1dd84d48197 0x239c513882e81e3) (w 0x1fb212ec8cb10f6 0x289c41542b5829a 0x239215cc8bb1192 0x235c485883908ce)) (q (w 0x5bc0788034858f 0x223c5fd88d8806b 0x92a078c86111ae 0x10c2078c0f10002) (w 0x3c4629402f805e 0xcc4472424b9382 0x164404d81731196 0x25b431a824b0b12))))))) (q (q (q (q (q (q (w 0x296416886a30676 0xefc0de80290ada 0xa416e80570776 0x92e01482dc8137) (w 0x2704629897b01e1 0x92c52c82d10676 0x6f404d8429084e 0x15c1dd83bf0026)) (q (w 0x1c7204dc02902de 0x169438e40f18cb2 0xd8a125c56d08d6 0x1c742d2858b033a) (w 0xa456f824b0ada 0x6f41a482d30d46 0x81431a816f00ae 0xb4c14d8adf01e2))) (q (q (w 0x5bc02b81bd0692 0x26e0b780130136 0xa6c2c5818d1161 0x15b4065849b0852) (w 0x21e2065ccfd0bc6 0x2b62078c88718c6 0xae4163819d8bae 0x2b32078c25d01e2)) (q (w 0x21da125c8d70ae6 0x2234563829307f6 0x92c0ce88a11176 0x4cc2ad80f10d32) (w 0x163410c8421084e 0x48431a818d03ce 0xb4c4b6834d0e32 0x32c35186b30d92)))) (q (q (q (w 0x1dfc31f849d01ea 0x15c04d85e319fa 0x15c41df83bb009e 0x4c0de803b0052) (w 0x269201ac03502de 0x13f4171404f86fe 0x3024388409b891e 0x1f22065c6250a1e)) (q (w 0x159c25d83990792 0x3c62c285810d2a 0x26a2099c2d919b9 0x4cc1a48cf10a86) (w 0x23e291808e8267 0x339a0cec36d095d 0x122c43e811701f2 0x175c62986b90956))) (q (q (w 0xf241e683991006 0x37c395425d88be 0x67412e8dfd01a6 0x21cc441845b0792) (w 0xe741d288030d72 0x1a3c634872281a7 0x2c544cb425d8daa 0xb1e29f853a8573)) (q (w 0x1b6a171c3470bfd 0x148c62543318d3e 0xe2e37288aa86db 0x36221e0c4d310d5) (w 0x125c5b343cd8d82 0xf962f585f687b3 0x355a05cc5490171 0x149431b44258d7e))))) (q (q (q (q (w 0x10a62e88bf6884f 0x112a22dc6c31189 0x3460a444b88e2 0x119e2158c18801b) (w 0x244a24dc47518c9 0x17ac11e449d8a92 0x12ee2e58b98847b 0xc4a21bc6d3086d)) (q (w 0xdfc49a43138d82 0x16602c84468a1f 0x2622223c6bd143d 0x3844b7453b8d82) (w 0x16460e08a528b0b 0x2d4057823f0141 0x23242e28902847f 0x240c2dd88fc8b97))) (q (q (w 0xd1445a81d68bef 0x75e0da8b070686 0x242a2ffc48116b9 0x240a318c86f0bb2) (w 0x1045bd46378b82 0x12342548417022e 0x22a32dc9630d72 0x22e16c80bf0282)) (q (w 0x2a0c001843b1331 0x404001cb7b0cb6 0x196e0b485728877 0x2a3c2e08abb1205) (w 0x42b581690496 0x1ac624686b9000e 0x31ec1b980c914e1 0x15b465f8129036a)))) (q (q (q (w 0x2fc2db86b105b2 0x5a448340c98002 0x196c0648a6314fa 0x3260008007017e) (w 0x1e7c420818b0689 0x32404080a90c46 0x42db800705b2 0x13f421d408b8116)) (q (w 0x3844b184a9082e 0x28ec2b88029147a 0x26ec2df82b90c62 0x123435c80070116) (w 0x2162045c3c70002 0x113a054c89d0bb2 0x42db80e11b26 0xa451e40c98d72))) (q (q (w 0xae400386310192 0x2a600080a91376 0xff4189860d1919 0x4a61818379094a) (w 0x22c00080a91475 0xae631b890a8153 0x10ee00381871039 0x123465f83991935)) (q (w 0x2a022dfc6d10152 0x42df8aef0192 0xa2dfc08b0876 0x105c2bd83fb0206) (w 0x2c7c15582af12c6 0xc0c07089eb1722 0x211c2df8aff12ca 0x1ae400383c70002)))))) (q (q (q (q (q (w 0x2592081c08b0876 0x22c0008aff029e 0x2a44228b7a8117 0x105c001443b8116) (w 0xc444b184a909c2 0x4541843b0ad6 0x2a435c83c7091a 0x40404585710206)) (q (w 0x2a0401488028007 0xc4604581030002 0x12cc15f837918e9 0x644179828d11fe) (w 0x2c7c6ec85c10d9a 0xc4400189051106 0x1b4405481030116 0x123435c80070002))) (q (q (w 0x189c017874a8007 0x22e13e8792805f 0x1ba418b811d1431 0x2762fe809c8153) (w 0x2e82081c38d0ead 0x13f45c8842517a2 0xc4635c848d07ea 0x4c00783731be5)) (q (w 0x193433a43f5802a 0x16dc05e83f50c4e 0x15b400184810002 0x10ee372884c817b) (w 0x158205ec003017a 0x280c51f44b38a36 0x34fc2b044e1906a 0x30cc10b858d06f2)))) (q (q (q (w 0x14fc38f896d0c52 0x16dc24686b90dca 0x15ee00184810002 0x241c681a501a9) (w 0x20f22dfcc6b0ca6 0x7840ea863192da 0x1d2c1f281a50156 0x16fc2a28009071a)) (q (w 0x15ec00185b70902 0x2f448185c710de 0x225a2dfc0070002 0xf2045c0d50116) (w 0x270c0cb86530e96 0x22c064888101aa 0x42db88151ab2 0x15ec05e80030902))) (q (q (w 0x1d2c07e408b8b7e 0x30cc3298279042e 0x32624086291386 0x85e2e385b701aa) (w 0x16fe31482791865 0xa6c16681df05a5 0xdc4102810d07d6 0x1ed400a800f17de)) (q (w 0x20f4055410d8a8a 0x1d2c1f281d503c2 0x171c0648481021a 0x2ae3a382170b6e) (w 0x25b40558be11001 0x12c406482170a5a 0x15ec05e80030b6e 0x22e000808b0b8e))))) (q (q (q (q (w 0x42db80070811 0xd8a055c0030116 0x1d244b040bd8ea2 0x2f441a85871102) (w 0x17dc3178655068a 0xa0c33f83cb000e 0x42db808b10d2 0x138205ec0030902)) (q (w 0x2f401e853f0966 0x17dc24686b90156 0x22c0008481000e 0x207c2fb40ab8006) (w 0x40458243000e 0x2f40b48832817b 0x443480ab0b76 0x20c3f940ab8116))) (q (q (w 0x21a42db83eb02c2 0x12042b040bd8732 0x2f41bc84a709ee 0x12345bd8a830a5a) (w 0x2ac54480030902 0x2ae35c80010116 0x109418885791741 0x2f635c800109fa)) (q (w 0x22c12181010155 0x54c40240ab8002 0x2d7457987cf0fba 0x42db84810c9a) (w 0x44a980ab0006 0x1f3c5ae408b8116 0x271c11d85ae8193 0x3564627410d8d4a)))) (q (q (q (w 0x16dc3268b5d021a 0x22c00184810002 0x19344e141df8156 0xc24080ab03be) (w 0x23e2001c0010b6e 0x11ec4fa83f50ba2 0x193421d89c308de 0xb0c38f40ab8b6e)) (q (w 0x1b9429f81e703da 0x11ec1ca800f005a 0x6940c6867f08de 0x2f5c19a82790c52) (w 0x1fd2055c5b70156 0xa1444b81a582a6 0xf423d878b0506 0x2c820efcbd7066a))) (q (q (w 0x16632689f300b2 0xa1444681530fd5 0x27d423d878b0506 0x2f5c19a81df0b8a) (w 0x25b42a2853f00b2 0xc05584b101aa 0x2c01a40598002 0x15b465f82b10022)) (q (w 0x242a0efc40307fe 0x19c210bc8c90bae 0x27042c38bf9142a 0x8ee28880371462) (w 0x27042db84b103bd 0xc02c80371462 0xfcc65f41df8002 0x270451880370da2)))))))) (q (q (q (q (q (q (q (w 0x40018059091a 0x135428d855e8623 0x33f415884490026 0x5ba158c56d197e) (w 0xac455e43cb801e 0x77c188852d0476 0x27045188037042e 0x1ae400384b100b2)) (q (w 0xc00085b7091a 0x77e014887680b3 0x77c2ee802910ad 0x23a452888ea83bf) (w 0x11ec23788f8842f 0x237400388ce8477 0x26431784308563 0x80c32f893a8623))) (q (q (w 0x4245b143f383fe 0xd1416543f58022 0x16444844b385aa 0xc3449244e1911e) (w 0xe442c745798d82 0x178449e457b8bc2 0x150c2af458f8ada 0x19406f81168bef)) (q (w 0x37e2438bba80cb 0x18de238847d0079 0x1c46f83ff122d 0x196c2a1836c8cb7) (w 0x158232dc00711be 0x18dc32d803d0a82 0xf600388df0a46 0x101c29e836d122d)))) (q (q (q (w 0x234400388df007a 0x36444b403d834a 0x38c102403d807a 0x168a0d2c6ad0536) (w 0x158a1b6c233046e 0x108c2b140b98172 0x19644e3453d8abe 0x1640a888f28a83)) (q (w 0x64c0f64637903a 0xdae1b58df28cb7 0xa2a338c38d17e1 0xd8410c8a4719a6) (w 0x236210cc34906ca 0x2ec2145c8e70c6e 0x124413343618d3a 0x1ac625784a9091e))) (q (q (w 0x2d7a359c297059d 0x2f22369c6b70b76 0x6d457e46db85ce 0x8a421786048dc7) (w 0x215c01088788453 0x124226442f8be2 0x21e2374c0b1016a 0x221a379c87b00b2)) (q (w 0x10fc43845598ab2 0x1c561bc87368e23 0x160238bc77115c5 0x1a3c36b82371b56) (w 0x1af41b788af06ae 0x2d1c13084dd0872 0x8de2e7860f0c92 0x21f42a1849b188d))))) (q (q (q (q (w 0xdbe62984f70a0a 0xf1c282814d08c9 0x27bc65c81148e33 0x1dcc3d187c70e32) (w 0x137433784390ee2 0x109430c88731106 0x4562ac860f0b9e 0x96c1b780c113dd)) (q (w 0x1af4441811504a6 0x10fc2e788810c1e 0x91c08c40c18ab2 0x16c404880931086) (w 0x4d4097803b0b5a 0x13dc3f286db0ace 0x115406789cd05e6 0x13c61789d50afe))) (q (q (w 0x276c11086010976 0x21cc06088770bf6 0x183c35e86610382 0x15c42ac8c250002) (w 0x21e444085cf18a6 0x70c26e40c19006 0x10941c341158c1e 0x10443b486870f1a)) (q (w 0x190c0d3859e8233 0x1c842a18c52825f 0x57459141a78692 0x141451441c38a12) (w 0x21e2110c7170db2 0x96e06085591b1e 0x183c27d82210d0d 0x21cc44181c30443)))) (q (q (q (w 0x21f20e1c60f0d7a 0x190412d81c3034e 0x4540bb817d0c7e 0x1b3c3698c3d025e) (w 0x183c35e85cf06a2 0x156440180c10ad2 0xc1408c8648822b 0x173c369823705ee)) (q (w 0x220c32186410c1e 0x200c1308b7910e6 0x45443885cf0182 0x9842ac84dd0ab2) (w 0x21e208cc11510e2 0x21cc44186f90ef2 0x206436b86430c82 0x15a408c8bcd10e6))) (q (q (w 0x156435e860f0182 0x220c11b40c18b9e 0x454438855910e6 0xbdc06084dc82ef) (w 0x4640388d7502ee 0x200c08a887104c2 0x9ca060c5cf0ab2 0x62c658411584fe)) (q (w 0x5de2ee8b708233 0x1de20bec6a30349 0x293453041a584a6 0x1c420d3c4d30936) (w 0x346a0e1c1b50efe 0x8741ee8085005a 0x6340f2876f04ee 0x32fc2f1805712ee)))))) (q (q (q (q (q (w 0x5844384085836a 0x276c43c423784ea 0x22142308ad307ae 0x179c0e1808510ee) (w 0x200c3f2823703ca 0x1f60da805b00fa 0x9dc3f282371005 0x319a0f1c1b503c6)) (q (w 0x200c11bc29d14e2 0x12c03e825b9086 0x1f60e181b503c6 0x200c02582371085) (w 0x3c4307888683c7 0x3c643d88370da2 0x3c45e1810b174d 0x42c078423781f2))) (q (q (w 0x21c4678829d1086 0x78c3bd8885046e 0x6d403e81730316 0x21dc564887f01f2) (w 0x1f60e1808515a6 0x291432c8be90e45 0x1aa4356829b040a 0x6d403e896d042a)) (q (w 0x46412d407d8386 0x1f42f480f312ee 0x1f60da81c3010a 0x1f603e82d90e21) (w 0xec2042c3b71665 0xf4c1eb8795086a 0xb4a078c11105ce 0x174c62940f3898a)))) (q (q (q (w 0x314a088c07d10ae 0x22cc12c4119947a 0x269a0e1c64d0876 0x36720f1c205138e) (w 0x14cc39184e90daa 0x123428284b50a5a 0x70c1cc887d10f2 0x313408c864d1be6)) (q (w 0x1f444183c70bc2 0x221c35a887b0da2 0x44443f856d106e 0x4640ef8c528233) (w 0x44603e811110fe 0x150c1008db310f9 0x317a08ccb9b0bca 0x30443f85e1034e))) (q (q (w 0xedc005807d10ae 0x21dc08c888510ee 0x33c65989cc8233 0x164408b82590fca) (w 0x1b9c07c8beb0cae 0xe2c58787210d3a 0x1c42ee8543149e 0x21fc21f88711006)) (q (w 0x21e408c88850182 0x30b403e88570222 0x4665b480c19006 0x150c43e80211b65) (w 0x215c43c80c10232 0x110a060c11100fa 0x8443887210a86 0x44403e88570c9a))))) (q (q (q (q (w 0x200c61c8b0e80fb 0x4440608c1f00fa 0xd24388407d90f2 0x8c42d1407d80fa) (w 0x25405840c1845e 0xb3208cc4790223 0x196a0bec2e302fa 0x307c37941a78102)) (q (w 0x16fc1a281a702fa 0xa0c16c85b71596 0x215c172843f10e2 0x314403e88810b8e) (w 0x19fa0becc2710fa 0x194c12c862f085e 0x150c06a83490e42 0x21ec52786e70f86))) (q (q (w 0x21c41c58c1d02fa 0x69e613887d087e 0x38c4118c3510fd 0x221c010885702d2) (w 0x21e421f887101b2 0x35440181a710ee 0x293c2a1869d0d4a 0x309c43e817d10f6)) (q (w 0x12da010c43f10e2 0x150c43d89590202 0x123c18f40e38a5a 0x2abc620812705fa) (w 0x21cc41185730a22 0x49e35a8baf0d9e 0x18fc1a480e30e41 0x309c43e843f10e2)))) (q (q (q (w 0x8620bec80300fa 0x49c0a0c14104de 0x309c43e80d9110e 0x15ac442843f10e2) (w 0x220443b88790042 0x9341b2412780fa 0x221c09380d30cda 0x21c4613887d01b2)) (q (w 0x220443b8879087e 0x842b5888502fa 0x10fc438834900fa 0x22e43d78ba481a7) (w 0x164408b87e50ae6 0x1b9c66880f9183e 0x293c3908b0f0d3a 0x1c41a4838b01c6))) (q (q (w 0x200c06982d910ae 0x21e46298d8f10fe 0x364443888110ee 0x10fc4388c2710fa) (w 0x1f4010856b110a 0x314c269806c81a7 0x842b58c2710fa 0x4ca010c0d300fa)) (q (w 0x293c59e86a90766 0x1f600f8dbe80db 0xeb2069c6270cf1 0x38e4fe8a550732) (w 0x2f02093c91516d5 0x5343f74133880e 0x1c84215867a82fb 0x238c2a2865308de))))))) (q (q (q (q (q (q (w 0x189453f85190a3e 0xe8a0d3c6df17e6 0x1d2401041c38a8a 0x12042f280c883bf) (w 0x85619280208193 0x238a11bc41713bd 0x5aa12cc53f0a8a 0x1c7a0b5c56d0bbe)) (q (w 0x141c46c425b8dca 0xedc269812684e7 0x1a1c12a8b8a824f 0x8401488948537) (w 0xb962a3813285c7 0x88a173c0e110a5 0x12ba111c6c701c2 0xd6c36e430588c6))) (q (q (w 0xc9602c88d6863f 0x10645e7435b91ca 0xd144e382f086df 0x272c0104387840a) (w 0x206c0a888f08747 0x26ec0eb8622875b 0x206a0ebc2d50b6e 0xb5401043b182a2)) (q (w 0x30dc0a2883887bb 0x159220bc2d5052e 0x10be23a84d30a42 0x20e412586990af1) (w 0x1ad420b8021085e 0x2cf2125c0d91216 0x24411f442f907e 0x16c41c87f90906)))) (q (q (q (w 0x8469b8145029a 0x101c60680f9082e 0x235c269824b085e 0xc41f8424b8016) (w 0x1fe4241807f047e 0x1b8400584d3029a 0xc612581c10bea 0xc601883b71679)) (q (w 0x92e085810902dd 0x5ba1f8c4d31549 0xc412583f1128a 0xd6a018c32511ca) (w 0x1b8a036c86d00da 0x1b2192c2d90bd2 0x231c1d6881b0062 0x1b62a180d48063))) (q (q (w 0xf021adc42d0c09 0xf061ff84070a56 0xfc601089cd1a29 0x82a20bc543187d) (w 0x3241e2420b84fa 0xac1ff848107d6 0x2602064c38f0016 0x20b443088cf061a)) (q (w 0xf1615083f100b2 0xfae4658587105d 0xf142f580c90e95 0x179418f40c987d6) (w 0x2d4c06788d1026a 0x2184467817b0f4e 0x3844888862863f 0x1834001c31f0006))))) (q (q (q (q (w 0x148404b8a49005e 0xe3c24082d90192 0xa8406c84170516 0x20419284da805f) (w 0xe3c1ff800b0be2 0xbc41380c8812f 0x105c1458481012e 0x22c407402f81b2)) (q (w 0x16415a408b901a 0x84521863c812f 0xbe20b808b005e 0xd241c58c57001d) (w 0xad607089d08193 0xbe018802f0191 0x32641780591059 0x235218fc5eb1865))) (q (q (w 0x315c192c8e300b2 0x821c7c3490716 0xe3c01843f18eb2 0x2934606883e871f) (w 0x4a217c4d30212 0x134c08583d91246 0x134c217896a87b3 0xe3e017838f07b2)) (q (w 0x2a921ecc10b1289 0x134c1ec84010212 0x237c02c88d087b3 0x10fe59f8020885f) (w 0x2ca04bc09702f9 0x12c0458097050e 0xfaa028c48100a2 0xf9401083c5878a)))) (q (q (q (w 0x25c1438cb30eb2 0x22c0fc80d90516 0x14420080c70186 0x17c4105810680a3) (w 0x8a400140c385b2 0xc5c32a867b0c1a 0xf14290882706c6 0x12041a4863d0042)) (q (w 0xe1f280d90516 0x30c0018287012d 0xe3c1ec808b00a2 0x27d2001c031005e) (w 0x150c675838b18ae 0x16445e80310692 0x2f62017c0031176 0x2324028c30d1822))) (q (q (w 0xa4c1f888bb01b2 0x22ec018802f1056 0xf3434340038006 0x25e10882aa805f) (w 0xd7c4b087cf1861 0x41e00088cc8187 0x7e601087590061 0x1c4a105caf711b5)) (q (w 0x261c00a429385ea 0xe3e1c9800e85eb 0x96a1e2c6931551 0x183c34043cd8a7e) (w 0xfae1e282ae87b3 0x22544478b811119 0xd1e1a38a6e8887 0x2012241c4eb0255)))))) (q (q (q (q (q (w 0x146c00744438886 0x1054343449b8a42 0x1c3c88636896b 0x183c35e8596898b) (w 0x16cc39f83ee89b7 0x28ac01743ed87da 0x268c2508b34805f 0xfbe2e6860f09b6)) (q (w 0x2e9a274c65718a9 0x147c0078013002a 0x1eac09d877489f7 0x142657486088277) (w 0x12e025805507d9 0xfb64488307105d 0x1b6a1e5c0130795 0x146c1e5452b88aa))) (q (q (w 0xf2a299c5210e62 0x1c44843cb802a 0x14ac08b4559911e 0xbcc53b452b87ae) (w 0x1b0c5cc89a31532 0x2e8a2b5c5cd06fe 0x14941e545978cae 0xa7c17a45258a3a)) (q (w 0xbd623a83ca853f 0x157c427853f0795 0x129437f447598da 0x157e3608b73055e) (w 0x19a433784131031 0x168e1bc844e8827 0x157e3078bff0abd 0x822dfc48d1925)))) (q (q (q (w 0x16e461443238646 0x19ec36a89ce8b73 0x9bc3f145cd8e36 0xd440a8893702aa) (w 0x9bc0a5882084df 0x173e570802084df 0x3f423e814d0fc5 0x24dc1a4838b18fa)) (q (w 0x9bc432814106a2 0x218c02c88608beb 0x180613788650a86 0xd8c2fc846b10cd) (w 0xc5c59e860d0c1e 0x13a4224886313de 0x14cc02c80e10cba 0x1a74352886109ee))) (q (q (w 0x180438f87210ac2 0x24dc16a80210bea 0x3640a0834910de 0x9bc432866106a2) (w 0xb540a2882085ab 0x87c07e42d59002 0xd8c68c869d0d4a 0xd245278c5716d2)) (q (w 0x121c3db827d0716 0x16443185431896 0x21b4137886510c2 0x20040a687e305aa) (w 0x3f41e3800281fb 0x3f6137886505aa 0x281a10fc5e518fd 0x38434b86950aee))))) (q (q (q (q (w 0xb562f285fe84df 0x112632a8c770e39 0xf0a2bbc6c11441 0x2a421e1c4070a8e) (w 0xcb401044078d3a 0x6560ca8020865b 0x820c4c1890041 0xb0401042bd857a)) (q (w 0x13b627680208583 0x8215dc2bb0041 0xc840104315862a 0xafe15f80208643) (w 0x8215bc2b70041 0xa8407a454b8a96 0x3be077802081eb 0x82076c0ed0041))) (q (q (w 0x1b3401045f58d96 0xb6e16d80208bff 0x820c7c18f0041 0xa5c01042d785ae) (w 0xa6614c8020852f 0x8218dc31b0041 0x65c01041918322 0x66e0cd8020832f)) (q (w 0x8216ec2a105b9 0x278c010432f865e 0x18164fb80208c03 0x8230cc7290041) (w 0x29cc010463d8c7a 0x19763b180208cb7 0x82340c7670041 0x2c4c01046cb8eea)))) (q (q (q (w 0x1b4e4ae80208d9b 0x8236dcb850041 0x24bc01046dd9602 0x1bce4f480208dc7) (w 0x82388cc370041 0x2bb401047179956 0x140e28180208e33 0x154a092c1250041)) (q (w 0x166c01045538542 0x15ce15085728b37 0x821d5c3ab0041 0x29c0104105820a) (w 0x2fe05f8020814f 0x11aa0c1c1830041 0x2654010446b8542 0x8f611e80208e53))) (q (q (w 0xbaa18cc3190041 0x2f9c01042eb8542 0x1cd65d480208e63 0x8204ec2a10139) (w 0xa401042a189de 0x12ce25980208053 0x82277c6b30041 0x75c010436186c2)) (q (w 0x30e061802083af 0x820b5c16b0041 0x15ac010413b8276 0xe144ba81808043) (w 0x12ac34c8a068303 0x113a00ec01f003a 0x98c0e943858d76 0x15b42bd456b8bb2))))))))) (q (q (q (q (q (q (q (q (w 0x39c3a982aa8af7 0x74c2ec80028d67 0x218c12681791816 0x3241a4816906c6) (w 0xbcc06c828b0b0e 0x1ae4073801d0d66 0x1cfe407801d9196 0x192c4cc82350bb5)) (q (w 0x934334866f0872 0xbec27e86f706c6 0x2acc25484ab05e6 0x1a2434586cf055e) (w 0x3845ef86b90d1a 0x176c55c468b8bb2 0x103c0d180ff01f6 0x1c8438e825915be))) (q (q (w 0x1d1e07c88a911c2 0x74402180fb1571 0x44e45488e10226 0x10c2b284f70d61) (w 0x44c1e385db09aa 0x19a4336861508a2 0x38447087470c7e 0x10c2021c3491196)) (q (w 0x22f404a8113871a 0x114422c84550fde 0x1166334866d0c1a 0x183445e85e108d5) (w 0x19bc46f81770d4a 0x190421e87270e3a 0x14cc22c863f0872 0x934021843311c6)))) (q (q (q (w 0x19841c583490d72 0x3845ef88dd0bb2 0x161c064816910c6 0x10e06c828b1196) (w 0xb4c5a681bb11bd 0x8b41468697114e 0xd8c1798317055e 0x23842ec868b0086)) (q (w 0x1cfc07c86b91152 0x5a4431834901c2 0xa2c46585870192 0x14843c4404381b2) (w 0x315c1e388e309aa 0xe2c02188e50006 0x232c2c380c90692 0x5f2021c0d90516))) (q (q (w 0x824046417d97ea 0x1cf430b830b02ea 0x2efc63c814d0086 0x3240b4801d10c6) (w 0x2ebc454858701c2 0x232c35c80d90516 0xf743658218803b 0x74407408d8692)) (q (w 0x163200ec661011a 0xf5434f81a3075e 0xde40b9860d0cda 0x2a4c230859103a2) (w 0x98c0378a670ad6 0x7042eb83c70cc2 0x760e0801c80df 0x23600e80bf10c5))))) (q (q (q (q (w 0x2342c381690191 0xa2c465801d10c6 0x10c69b401d81b2 0xaac1fd817500be) (w 0x38435c88a9055e 0x1bdc305408d9196 0x8da104c4fd0a1a 0x12bc24886c50d22)) (q (w 0x253c39542198952 0x8641048dfb038e 0x34dc032805f00d6 0x23417d830b0086) (w 0x23842a685d917be 0x36414586b91152 0x7646580e1003a 0x32400e816910c5))) (q (q (w 0x36414588cb0b0e 0x504064401d901e 0x203c1ee8661028a 0x1484471401d803a) (w 0x5f41a4838b18ae 0x161c064880f09aa 0x239400183f1078e 0x232c06c828b003a)) (q (w 0x48452d8132803b 0x19fc210858c8087 0x37457d405f8c4e 0x15141a48c2280cb) (w 0x23600e88da80d7 0x1a943558b8d0b65 0xef42a487030cae 0x16bc51984fe81bb)))) (q (q (q (w 0x206c4b28d4a8243 0x11a417a41699026 0x82654e865e82fb 0x30fc0be8a4b0265) (w 0xf8a099c5430ac6 0xb2439142198d12 0x1a9c26786571212 0x1822131c3b70992)) (q (w 0xb244bc87230b4e 0x126435384cf19ea 0x45a17ac3b70992 0x1b041f543af819e) (w 0xfae018889c87c7 0x136c17e80251aa9 0x1c6a210c60f15ce 0x18da21cc6e50a8e))) (q (q (w 0x11ec2b14459800e 0x16d426083bd1612 0x313c39082c90d4a 0xb262a1864d0876) (w 0x118644a89bd1639 0xb72234c45102ed 0xdd452b8a97197e 0x1344357848b0932)) (q (w 0xfa43d9446b8496 0x98c5458b090496 0x22341db84d31496 0x181409a42638a86) (w 0x17ec06e87831baa 0x34dc1d780910052 0x5343f38145104a 0xf1c44781c100e2)))))) (q (q (q (q (q (w 0x132612580f904c6 0x1cc13582c51581 0x1b9427a811d0e3e 0x375411f88b9092e) (w 0x42c0a288250122 0x5343f3810917aa 0x159c23040738a86 0x195c3a285b5113e)) (q (w 0x216451180a300e6 0x223c35c85950992 0x227413185d7078e 0x14cc41240738496) (w 0x13041de81450bee 0x34584407380e6 0x1a1401d849906ea 0xe64295882519ce))) (q (q (w 0x45c21480cf01b6 0x223c2ca84b11112 0x28e06e80710bae 0x268a135c7850a05) (w 0x1cdc051804501e2 0x17ec06e826b113e 0x222444a8443137a 0x223c35c85950962)) (q (w 0x98c2eb83c70a86 0x1160e08073113a 0xe3c3bb86350b11 0x1a8435780a39612) (w 0x150c673868508d6 0x15b40398263078e 0xa416e888f01c2 0x281a078c1c1008a)))) (q (q (q (w 0x181c14686a3142e 0xb742b68b09071e 0x285a135c1c10052 0xa343518a070e2a) (w 0x223c21c826a871f 0x24c234823e84d7 0x227c2c388250f66 0x16ac1358b37010e)) (q (w 0x3c41c782cf0eee 0x223c0398263078e 0x29740e0802905ba 0xdd2078c0450ada) (w 0x1a8435784990146 0x3c41cc8ce70d0a 0xb742b6807314ba 0x28e0e080450052))) (q (q (w 0x1a9c4b885a70e35 0xb74039854319ce 0x3c60e080450052 0x169416786a90e35) (w 0x1cc2a180f10b52 0x704022802905ba 0x11406e80a2808b 0x634543875c808b)) (q (w 0x1a8c14e892d06e6 0x115460b40a38ada 0xf4427e849101e3 0x9ae25784ab07a6) (w 0xde46518b110b19 0x2ebc4128dd504d6 0x137c0c6889f0b0e 0x33f431f80a31bfe))))) (q (q (q (q (w 0x175c35c88991112 0x28e1cc810501c2 0x1244247837d01e1 0x225452b80e30852) (w 0x2ed41cc83bf0146 0x150c44c888901ba 0x223c08280e1078e 0x13442d28b368147)) (q (w 0x295c4d1848b113e 0x38405185e3112a 0x11442c8a23020a 0x98c1e385d700e6) (w 0x22742a1888f0d72 0x1ce2a180b8808b 0x4d2051c22109b5 0x1b1c20d40b98906))) (q (q (w 0x17540348dba81c7 0x189c2f5858880d3 0x107430f40f1871a 0xc0c36086fd1552) (w 0x236282808c8443 0x239a131c27106bd 0xc04181882f1a86 0x10ac33b426b85e6)) (q (w 0x4a4558437d9436 0xe3e28289dd0606 0x236c1dec151101d 0x106e448801d077f) (w 0x5e434b812f114d 0x4be15582af02ea 0x1a9437280f111dd 0x11a602b87f688c3)))) (q (q (q (w 0x1c72235c6b50df1 0x92c366449792da 0x132661581848983 0x6561968195057d) (w 0x156a26dc197057d 0x11c0d544df82fa 0x13d624584aa8357 0x1a1c3bc86d71585)) (q (w 0x3f607e8ad089ff 0x150c281c4d31afd 0x3842d18d668a57 0x20022adc3030d7e) (w 0x3bc09a40fd81fa 0x117c5e945638122 0x134c0be82f48acb 0xa217aca4b0a86))) (q (q (w 0x1154333456b871e 0x3840f982b48b23 0x168e07280e283e7 0x39462c869911f5) (w 0x126408484d08b4b 0x123c1bd8c2a89a3 0x12a42578025030a 0x1ac2012c0e1056a)) (q (w 0xafa1bdc6c716ae 0x15f418945a793c2 0x141418183fd1562 0x20fc329849c8b53) (w 0x16ae06782be893b 0x12f22d9c45f0f51 0x148c59b899d0e82 0x60607381808b6b))))))) (q (q (q (q (q (q (w 0x151c25e896713d9 0x84c297451d8a3a 0xf5c21a84288427 0x10d637b84ae87af) (w 0x137a297c5430da5 0x137e2698543058e 0x13c227dc51909f5 0x147c4af44f18bba)) (q (w 0xfc02384288bab 0x1c2c581870c807f 0x17ae000880c8853 0x17de14b81830595) (w 0x181e540802912c9 0x157a093c5e5024d 0x42c15046098606 0x16ba305c183020a))) (q (q (w 0x842fd85670586 0x11941e783c70afe 0x1dcc11a87a503a2 0x1ccc5a381570c96) (w 0x9840a986490c7e 0x182430580fd0c9e 0x205c403873b084a 0x19844b682070d6a)) (q (w 0x183c0a487fd0b2a 0x203c1a488051026 0x1ff2161c80d0002 0xf542288587143a) (w 0x79c226839900b6 0x33f465f818d036e 0x3f449f81b50bc6 0x1f745948bfb049a)))) (q (q (q (w 0x1654000880f02a6 0xb0c40680290ada 0x25b41a488050676 0x167412a81aa836f) (w 0x206459d86690b3e 0x1cec40684250706 0x204c2b4860f0b72 0x1ad43678817100e)) (q (w 0x14ac40541e7900a 0x10cc22a88110a66 0x1f743b5868708ae 0x19a4333826504aa) (w 0x198440b88071032 0x29e05380fc8587 0x1bfc1fe864905e6 0x1094161850d0822))) (q (q (w 0x61415644118e76 0x202c2e183810d2e 0x8ac2f782f3065a 0x634049874f0b1a) (w 0xa6c07e87dd0eca 0x3214126826504aa 0xde42b888170cda 0x201c10388190c1a)) (q (w 0xa844a285f88537 0x163416b82c51022 0x1bcc30c8157057e 0x2ca414b85ff032e) (w 0x17ac40788050cc2 0x81c0db881503ce 0xcec1a4834f12da 0x2d2425287e088af))))) (q (q (q (q (w 0xfe427f446585ee 0xcb423282f30536 0x1f740c680930456 0x99412a866501fa) (w 0x185422b824d04c2 0x201c1bc84110c1a 0x201435a86cf102e 0x20540f385eb101e)) (q (w 0xd244b68207036e 0x2d5c023859c8457 0x15dc3b2868f0432 0xa6e1818b490dfa) (w 0x6141d487b10559 0xab63a780e716ae 0xf441d2839d01d5 0x29b406b85031016))) (q (q (w 0x150c14d84f70d66 0x198c0ab87dd1022 0xc0c594826504aa 0x1ad43678817100e) (w 0x12b2132c615101a 0xbdc37b8819091e 0x33c07e8d81190a 0x1bcc30c82bf05ae)) (q (w 0x99414b85ff032e 0x203435a8207100e 0x1bdc2d3429b8c2a 0xa5c2ff81970c32) (w 0xa6c3328b2906ae 0x79c2f5880f100a 0x25b410381b7102a 0x8ac19d8349069e)))) (q (q (q (w 0x16ac4a4429b901a 0xbcc14b85ff032e 0x11ac37f83fd0d22 0x1cec21282c30a1a) (w 0x1ad4406822b0536 0x79c2f5880f100a 0x25b410381b7102a 0xd2440282510692)) (q (w 0x22c1c78810832f 0x6d44058a0b101a 0x2a0451d85d70ada 0x65c2db89650c0e) (w 0x65e1a488050cc2 0x6de2a284f70b99 0x124050844d0386 0x121c0498a1d016a))) (q (q (w 0x54c12688110fba 0x1ff435a835702ae 0x6dc09a41c38292 0x1241d580a1089a) (w 0x20442438a1d016a 0x4543fe809302ae 0x70c17981530fba 0x201435a833b0292)) (q (w 0x25b41a6834f0692 0x70a050c1971036 0x65c40d80a10606 0x201419d834f12da) (w 0x264c60140a18692 0xa3c1488179025e 0xabc155868d0d2e 0x16f422d41158b92)))))) (q (q (q (q (q (w 0x4d602c880c825f 0x6de3fe85871019 0x70e28582731075 0xe120f3c3b71659) (w 0x7b407e422b819e 0x1b8c216894283db 0xe1a10ac5f5042a 0x64407e411f823e)) (q (w 0x9ce14c82f08323 0xaea14dc5bf08b1 0x20ca15dc69d0d52 0x176400042f18296) (w 0x20c40a387f085ef 0x2fc2cd414799c6 0xe162e08000817f 0x3f21c3c6290cf5))) (q (q (w 0x110433e41e983d2 0x37cc3268c610f9e 0x1a9462743f98bbe 0x2da2208c5490e06) (w 0x115e2a484418692 0x11fc1b18327028d 0xb4a0a3c62f0cf6 0x51c0f181bb1b4a)) (q (w 0x1a7435286a70d52 0x115c47787cf0e3a 0xd24220864d0872 0xfe46268460828f) (w 0x1a9434e81470bbe 0xc9e32683490e3a 0x28cc5ae8c7d11dd 0xd2438e86e50f9e)))) (q (q (q (w 0x26bc08343f98c9a 0x179c0a388db064e 0x53c449410787f2 0x23ba193c811020e) (w 0x10b447143f98c56 0x56c44f442d89ce 0x2d6c1d544579076 0x186222dc0cf103a)) (q (w 0xb5c14b82cb035e 0x4d609a880e88c3 0x1514661847d0221 0x91c12287210a7e) (w 0xa5c1698c31037e 0x1c8a088c7fd0142 0x4c3da813109e6 0x11c423e85330cbe))) (q (q (w 0x24c55b80af04fe 0x4a122c053009a 0x91e62b8487133e 0x1f5405984710025) (w 0x9cc08e82470512 0x186412289c7040a 0xb4c02680530372 0xd4414b81110142)) (q (w 0x42c09a404d8ffa 0x1df40a987dd009a 0x14e0ab88110292 0xcb404989d30171) (w 0x14fc49d40b983fe 0x11c423e8cc30dca 0x44605680af0482 0x2bc08884870511))))) (q (q (q (q (w 0x42409a40ad815a 0x2b605680910fb6 0x1f6c04381090115 0x2894409408b9022) (w 0x37c40d863b1b1e 0x202c37582bf0c32 0x37c34e871e81bf 0xac0168543101a)) (q (w 0x290c048800d00fe 0x205414b80ad0116 0xae05c896d1022 0x1b944e3809f1985) (w 0x342a1893b005b 0xe9c49d408b9486 0x1f6c0638cb3005a 0x2e4015844d0116))) (q (q (w 0xd4402680530756 0x1ff40ab877d1022 0xae0a987dd0292 0x8143ed80c704e5) (w 0x6bc05c854b0576 0x60c2fb84ed08c2 0xb616b87fd0756 0x25b413b81890e61)) (q (w 0xb40d980770596 0x54c3ee802b05ae 0x10a015c2970292 0x158c625812d0636) (w 0xb604880ef0a86 0x4d2021c14f0055 0x53c3fe404d829e 0x1b9c39140538292)))) (q (q (q (w 0x4ac24d84eb0cae 0x1c8203bc0910ac6 0x28403b86190cb2 0x1f6c3be83ab0fba) (w 0x1534021814f02a6 0x52408581090a86 0x2042026c04d00a6 0x134045c157029e)) (q (w 0x158c1a68482809b 0xa840b780770122 0x150c5cd82f480ef 0x1a42788a5e815b) (w 0x1dc13089a3016e 0x204c35b89531036 0x2b440585430346 0x18644068059101e))) (q (q (w 0x28416981bd0376 0x1df407e8029052e 0x2da4082854d0246 0x203402c880f0a86) (w 0x1df40a980a10fba 0x10c026854d029e 0x1a604580530246 0x1fb203bc1570189)) (q (w 0x216a056c7ef00b2 0x250c49884e70c56 0x1b6c4b6892b0da6 0x24c421640b78bea) (w 0x25b449586d31286 0x1972062c6db0bea 0x2dc063c32f0736 0x151c0a883f8816f)))))))) (q (q (q (q (q (q (w 0x25b44f68943133a 0x37e2fa86db177a 0x2bd205bc0b7018e 0x15241e540c78dbe) (w 0x17c407e41058a8e 0x56c30d80168223 0x2cdc32a87db01ea 0x1004205885b0a86)) (q (w 0x3643e8816f080a 0x3d63e98bdd1012 0x96208ec48102f9 0x180c04e41238a86) (w 0x4b61118458813b 0x4ca09ac6c11ad5 0xd2c131413389a6 0x60e1a58bc682fb))) (q (q (w 0x12ca065c6c90195 0x12641fa41b9852e 0x88e2fe878083ff 0x1162027c5d1009d) (w 0x17f45c540bd817a 0x6063638180848b 0xf8a123c68304dd 0x1afc5d742598606)) (q (w 0x976344825c84c7 0xf5a137c6c31345 0x1b041f742738ba2 0x9d613a80fc84ef) (w 0x3f213cc27901f9 0x62407e418b8316 0x9a613480fc8313 0x3f213fc28101f9)))) (q (q (q (w 0x17b407e42818506 0xa262f180fc8507 0x3f215dc5ef01f9 0x17a407e42f58bce) (w 0xb6616c80fc8637 0x3f216dc2db01f9 0x75407e4285850a 0x9b613680fc83ab)) (q (w 0x3f20ecc1d901f9 0x1ec07e40838106 0x63e0c780fc80f7 0x3f216bc2d701f9) (w 0x6c407e41af835e 0x6d60da80fc8363 0x3f20c6c18d01f9 0x20407e41938326))) (q (q (w 0x7860f080fc8103 0x3f20d9c1b301f9 0x7ac07e41e583ca 0x6fe0e081be81fb) (w 0x21a0f5c1c10bf1 0x70416e40878382 0xb7635e84208383 0xdd407a83770e69)) (q (w 0x4741f340f58fa6 0x6d42d8434b89a6 0x4440418b6e8737 0xe9c0b187e8874f) (w 0x4441a588ef0fb6 0xdcc0b783710f7a 0xd2e202840b0802 0xb2a1b8c3c51615))))) (q (q (q (q (w 0xaa461d43a7957e 0xdfc282850f1562 0x5ec0f98b528757 0x1eea1e2c7db01ea) (w 0xf161e283d7852a 0x5bc5c08b6d0f79 0x1f6c1e287d906ee 0x17441a543c587ae)) (q (w 0xdcc2d643d78f76 0xdce1bb816f0c9a 0xdfc09784351ad9 0x10d46b3437781c2) (w 0xf8e07081f30afa 0xf8c2bf837f0695 0x3d436083d7048e 0xa543dd83c50fb6))) (q (q (w 0xa560d7831681eb 0xdce0b782f506e5 0x20221e2c0f50f95 0x1f5c3ed8059025a) (w 0x2ee21e2c7cb078a 0x53400b87e90646 0xf143ed816f028a 0x5c1e283dc802f)) (q (w 0x5c0a787d0802f 0x1ae45ac40178fb6 0xf5e57c88fc82df 0xf9e0da83bb1bbd) (w 0x25b4162818b03d1 0x61a042c081010a 0x9fc592418786a2 0xb1644f82d905e6)))) (q (q (q (w 0xb16162814d0ff5 0x1aa434e80ef0329 0xfbe16d835e832b 0x294424f84a313a1) (w 0x9b410243f582f6 0x14141fe43f984f2 0x64c1c883f687fb 0x6d416c8a708327)) (q (w 0xa04141867e87ef 0x1642200c47b0c4e 0x12405844058c82 0x150438f4049816a) (w 0x42c168440b8e42 0xbfc6c844218366 0x23346a082b485ff 0x10d6474817b0c1a))) (q (q (w 0x2f0c166834f037d 0x9042ae8638869f 0x286c49883630a4a 0xd2426044618656) (w 0x1de142807688e3 0xd3e14e8109069d 0x26aa23ec1910e2d 0x8d44d5447f8ba6)) (q (w 0x1f8211ac25309ba 0xa4475448385f6 0x127e2e985c711d2 0x128e165842b03c9) (w 0x23c4449814711d5 0x31c2a388ee828f 0x27c42cb86c91342 0x1b7c2a38620895b)))))) (q (q (q (q (q (w 0x2e0440844b38416 0x31c35183f7119a 0x2bc42a388ef042a 0x12b447489f10b2e) (w 0xda447744ad8416 0x51441844c1842a 0x1e6412083630656 0x1de226ec34910a2)) (q (w 0x16842cf822d087a 0xb640d1831702ea 0x144416682d31062 0x38c155828d0d2e) (w 0x22b40708713055e 0x23341a482f311da 0x1fc2116c10711d6 0x34dc0a6805b1912))) (q (q (w 0x1b942a488ef119a 0xc5c1388183188a 0x8b407c81451062 0x41c47586cf0d6a) (w 0x23cc1f883491022 0xe8c06182ca80b7 0x30e1a483dd052e 0x18c46028055037d)) (q (w 0x5f414087c304fa 0x1fc202ac34906be 0xd8c143817d829a 0x16c1a488110307) (w 0x77c0d781b880b7 0x151c06a41b98642 0x2de05b88f2845b 0x1c2432e84230891)))) (q (q (q (w 0x17d436f862b018e 0x2de05b881084e3 0x2b7457c8b4f165d 0x23b445688e9042e) (w 0x2332143c30111d6 0x19ac10382870b4a 0x27b4627863f01aa 0x82c33085470872)) (q (w 0x169447442878dbe 0x23340728ae502f6 0xb340e58830859b 0x224c05b828711de) (w 0x2de479820b177a 0x151c21c866b13d9 0x2ef433081cb11de 0x524479820b1062))) (q (q (w 0x195421c42879126 0x2ef4138865d1612 0x168c44742cd8652 0x71441282f309ee) (w 0xb341948bbd123e 0x283c402435f96a2 0x12ba0e2c1c50847 0xa14671443d937a)) (q (w 0x2ef40e244498cfe 0x112423b843c89cf 0x1c0441280e50a0e 0x9c4315837d0caa) (w 0x359c402443d911e 0xbcc21e8111137a 0x18ac138888f097a 0x151c08d8422887b))))) (q (q (q (q (w 0x1b7c273843d1612 0x10f61af8017177a 0x5ec072850713a1 0xc64412888f01cb) (w 0x10e432a81c50236 0x22545de86df0a8e 0x72c412411b86be 0x2c24138888f01ca)) (q (w 0x2ef444a843d0236 0x15208dc01706be 0xf7c342405585b2 0x5444024319992a) (w 0x1b7c2a3862106bf 0x3c0e5842287bf 0x4821efcbbd07be 0x39417a8a2307f2))) (q (q (w 0x19341a681cb104a 0x2254447827102da 0x3963268439177a 0x20942b9850701c5) (w 0x48625e82f3076a 0x18b4315822d0025 0x2ef40e28bbd0242 0xd2416c84208243)) (q (w 0x19540d783a6838b 0xbd40d884e4845b 0x4c00a80168363 0x147c28c83a7801e) (w 0x23e411d84308843 0x248211dc37906fe 0xfe42c489b712fa 0xacc5f982ed0d4a)))) (q (q (w 0xbb614186c90c4a 0x9b42b38bfd0ced 0x9b617a86510362 0x2efc21ec6951699) (w 0x112601284a90d62 0x359a23bc0d9111d 0xacc05282f306f2 0x84c59840a581c2)) (q (w 0x4bc257848f1686 0x26f452b85691ada 0x1bac07080a5112a 0x171444486610d72) (w 0xa5911a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,6980034645),(1,123708011053128),(3,16979255381),(4,1135026966690889852),(6,1013422626637512837),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,9798992004),(13,563009332753956893),(14,123709421002838),(16,55615199897253658359308340),(18,1293587517855566759585947921142780916461273113),(19,936845489248256133),(20,15504023604),(21,126448199696408),(22,4665511348356415504533287695589428),(23,170161456479584663999728471862468642512942),(24,131954348261448),(25,70126220951341722898841734),(26,594281042772655960527213838468),(27,131956832010345),(28,9298023790044271583285),(30,1139537164662710374),(31,454910296507867143),(32,3689691127350883926025),(33,15435571252),(34,72544072586067930838990873),(36,936845489248239751),(37,574474001738252496559116836999),(38,10133970996),(39,486444291267928137),(40,562996686222499860),(41,1278017),(42,1085493966987034664),(44,15100207189),(45,76171218975289692994207840),(47,8892375604549393973412),(50,4279883343371408973829),(51,14647043593583743614985),(52,532532),(53,123709555335361),(54,132506252402860),(55,1031386441974095889),(57,123709555400911),(58,876630),(59,1085490667377401896),(61,110510113611816),(62,468412297619251205),(64,110510113595432),(65,110510650499112),(66,574474001627504472622743199784),(67,900795251014271017),(68,16980295704),(69,1835073),(70,7896075727001489162325),(71,1139536614907429021),(75,490925348289355796),(77,563001636575420442),(78,105561505751093),(80,12818817048),(81,93546427826572506037128848040828197957398311920304132),(82,344405802779988092467481212308086306807833),(83,125906698272808),(84,986394433817002141),(85,1085491218677604457),(86,123709420601360),(91,8892339555405973422121),(92,6383280597668063223860),(93,563017030140862524),(94,504453191883726920),(95,15436619828),(96,4353900032386247565359),(97,132504104697908),(98,9335137986467590750260),(99,139104597156028),(100,123709420699676),(101,9335137995816192155848),(102,1080981565830135893),(104,1085494519158989007),(105,72846562326921515114274992),(106,16175055020),(108,16980385985),(110,127558852731087),(111,9335137987017346285593),(113,414377898989232148),(114,5132046386646686936980235060256832),(116,9298172442926566744188),(117,20771337599837721755763337266649415684),(118,86321663205428),(119,86321663090740),(120,9003096601389707141321),(121,7933050320630641475750),(122,7932757550916841414709),(123,563007134804648013),(126,8560118009300832550952),(129,9003096602489420095689),(130,131956362371276),(131,1085494518823264352),(134,9261337509272361509036),(135,109407246131222),(136,132506789158952),(137,71335072956955161272066188),(138,157909795746946364684211885827934518583316),(140,7564070390513578156174),(141,626470505591998917006433460288),(142,123709689569481),(143,539800194735999713831216709778),(144,5132046381809655132601060275257397),(145,123710025072726),(146,55616048501530842670792756),(147,72846562322415717403254985),(148,574473393843658247406673633301),(150,436896998315434009),(151,486445391383535689),(153,15101255881),(154,68723436593188),(157,106115221299252),(160,131954348851357),(161,53332488618047),(163,8265109680521260826688),(180,8855464044819665879064),(181,1085494519158644788),(182,139104396042430),(183,50583239294995),(184,1071983720276877513),(187,360328107062009881),(190,123154966773785),(191,454899300049461268),(192,55531041890309),(193,72846045642425623959568409),(194,10773348923201055662084),(195,138546787131417),(196,95118829191208),(197,95118829854760),(198,125905692565544),(199,90718635196456),(200,125905154768936),(201,5111761501465224981105808101122088),(202,1130498624762978356),(203,105011749986328),(205,125905155432500),(206,2353021985120352418747718345891846),(207,1013428127752904905),(208,1085489560282365976),(210,170159960956075394195327871815983623929897),(211,9335137994716412035158),(213,32039153918680209994088487),(214,1324114368627269641),(215,11745419304),(216,1085494518957334568),(217,11208286248),(218,15503515688),(219,85770296008728),(220,106115556081704),(223,1035923583015108649),(224,105565531840553),(225,138548934877277),(226,118210453102632),(229,139104395829405),(234,97317987590184),(235,1080989267847356468),(236,101716705206312),(237,126455716831369),(238,73753035317191153793925269),(239,106115557081140),(240,101716705189928),(241,1099002567986626732),(242,8560118009300832780328),(243,1040455223410835657),(244,8560118003803140194344),(245,1080992019110232105),(246,8560118009300698333224),(247,106115490054316),(248,104466155356310),(249,4612176957519572533273),(250,8560194582591138570249),(252,106110388863028),(253,1436706559140151340),(255,8486502191234996043923),(256,132506722296001),(258,12483674284),(260,8855513642149189451954),(261,139103255052384),(262,168799330070611756824142206481096799272996),(266,139101979811892),(267,69521647351997886754103337),(268,554003234286264358),(271,8892402627247341117606),(272,901258132033129809411611992108),(273,33853944789819433645621292),(276,138554371768461),(277,70126147029221700077625397),(278,1085471976150392872),(282,37783101295547710209122345),(283,563017031415865413),(284,7121280961706701455496),(285,328071418562606862946166848695417455583301),(286,1139543212245458996),(287,7674773355910401163398),(289,126459138875416),(290,277331515718263861816842534956),(291,454917993894682649),(292,13422362689),(293,131955824976004),(296,10469515288),(300,563009331411722260),(301,14899962046),(302,8191210120283186585670),(305,563012081533165641),(306,19640322202034658816640754495122685211391811747864),(307,262470492295739760873408970758),(308,106114751782952),(309,71334925355913894225748021),(310,596756920858518937872718397480),(311,37783101295547712356818964),(312,139104395829300),(313,3726625152293264719880),(314,106114751766568),(315,37783101282028116576337973),(316,132503030833192),(319,106114751537192),(320,132504104607784),(321,132506789388328),(322,132503030603816),(323,1085490668384518240),(324,128108608659496),(325,16913186940),(329,382841706414252057),(330,869298643139797032),(331,1466420),(332,12550823988),(333,522470888928092228),(335,9003029034749436321939),(336,1080950232232017972),(341,32988905898004),(342,2433691227575066044113307092194609515432728911984596418581),(344,139103523487844),(346,414377898519330841),(347,846777896022474804),(348,1135039062928752745),(349,128108474212392),(350,9002839868169239298100),(351,9002857882567748780084),(352,828757449729155124),(353,2397543824946004535291937130705643499614994456),(354,9297717494691874013209),(355,139103322202328),(356,72846304040971588133380160),(358,9335137987017413492788),(362,1085494518890438832),(363,12415565864),(364,12953526312),(365,106115287646248),(366,170159960956102633712411874417619782402077),(367,562996686692261913),(369,1040437073750261812),(370,131956832166103),(371,4612122914324513988633),(373,623988277804234892915739033653),(374,76473450452716847795601448),(376,125354795368545),(378,132506789404712),(379,62128246136873),(380,797212457570738214),(382,563013731270221853),(383,508942496181952557),(386,901254202544546668358113001492),(392,72845898136035275568423069),(393,563000534983155748),(394,106115557187636),(395,106115557081245),(396,986406529921523862),(397,128108608430120),(398,16107044929),(399,8892393618949245837488),(400,106115557072948),(401,106115556941876),(402,1013429777288773836),(403,132506655129696),(404,139104395731133),(406,103915459944500),(407,139100905906228),(408,1139535515060002990),(409,139103724609693),(410,126459139653737),(411,76472675126447617643716628),(412,14362869846),(418,12953575596),(419,1040437629144154287),(421,7932757550916841308200),(423,8486470648991214256169),(428,16980123832),(429,1135037413527888044),(431,12885696576),(432,1130504672546816052),(436,16980238529),(437,72846304058932653953048658),(438,4353900032386247680047),(439,33853944789817235360546820),(440,563009331411722276),(441,1040411787265081384),(442,116008275722372),(443,37782732347146642385182745),(445,8052379083746471807875246555832326),(446,9335137999664952705213),(450,62129319895125),(451,8892402626147359522989),(452,11953940561512800755716),(453,15101288641),(455,70126146709437536547643445),(458,112163609419908),(459,125357748953220),(461,1044962122311188520),(465,12953116724),(467,14631420108),(469,37782769240641387679522869),(470,16107962480),(471,81915294171144),(472,16107044961),(474,139104395698333),(476,999917878962102407),(478,14362091606),(479,15034138710),(480,9298172441277165543580),(481,1035948325315731656),(482,80273342496821),(485,131956026753228),(486,15101288638),(491,9298185902041758228518),(492,4612194980716792684617),(493,1139534415614607388),(494,12953526324),(495,76473450389648305231241280),(497,4612176966317813178393),(498,1085493418036633776),(499,1085494517279285288),(500,7969916788280344584325),(501,131948912115776),(502,7896071240446439505981),(503,7121298999746991915048),(504,16174817332),(505,9224453027224081776827),(506,3800484189481346703401),(507,127006546477096),(508,132503634845736),(509,2028451431934945550567630908325894),(510,4612172460519162650677),(512,8892362091551488745512),(514,4169450606599632183369),(515,1130533264211607716),(516,9298244508218461790415),(517,127008492732588),(518,1134975281522974741),(520,1085495069049020623),(521,18777536198221792527885992874081648684),(522,68725181653069),(523,132506252402889),(525,14362001472),(527,1139536064949289024),(528,139103322218702),(529,105563586043968),(530,68726725238869),(531,1139523418150256797),(532,76473782561672415852069036),(533,12819341489),(534,8744761115165628940374),(535,126458938441830),(538,5132014198088569115800096649584665),(539,468430991934496847),(540,15973703895),(541,132506655138011),(542,4353900032387119767559),(543,132506050895924),(544,132506655113409),(545,8412616123094441304105),(547,4612140932571314167849),(548,723424706477552024411765563133417808945534877603012485140),(549,1013429776952729684),(550,16040190086),(551,574473396463276075697048035348),(555,1135012669683630105),(556,8322211925),(557,76167824368984686791655448),(558,9223840467846710214678),(560,9335133471323226087572),(561,13429734148748914237484),(562,37783211890426168165752885),(563,1085495067505320125),(564,109414159106183),(565,68727664902236),(568,1080982121021997108),(570,1080987620392763537),(571,139103321096256),(574,1031425479670136872),(575,454892702644117542),(577,563013729055580180),(580,4949492321115697447272464794386473),(586,160630891364396463137371789459258297491460),(587,16779165868),(589,1013431426018943109),(590,72845824385093276045770953),(591,1008864047334326313),(593,70124671235668553455927336),(598,9335092955969210810441),(599,50583239688212),(601,1139533865725468768),(602,20771337592412197324946041076980236332),(603,51682885550102),(605,4612194980716322824252),(606,139104060407996),(608,9335061427473284333620),(609,8265145763751085457574),(610,53332153114644),(612,17614299407963284412071133995791065092),(616,122060220711059),(621,73752924452052736723288116),(622,76473413563731748435263513),(623,9335133488917425873097),(624,123709420994624),(625,1139516820945641496),(628,127008694198462),(631,101166211055668),(632,328789163828887559),(634,950323298754396180),(636,139103724880047),(637,1139534415615606849),(640,382843356084346909),(641,8302034753247283585169),(644,70125999554385140944257157),(649,2150173130585465956269840052797468),(651,64877293658137),(654,9335137989218182594717),(658,1139542661952815261),(659,139103590539457),(663,1139543211977138228),(665,1080987620459790493),(667,53332488618063),(668,4280113056093489889316),(669,20771479616315401206964439781539463174),(670,123709958062285),(679,2662693),(680,1315893708569132548068715563213403113769811972),(681,1008859098793811989),(684,139102583783488),(685,70126146709430938135601177),(687,37783101295547712356712501),(690,4612194978517903646793),(693,70126220964803586600640577),(695,15436906723),(697,85767611654165),(698,309520677154868823049275588645),(700,562979093835128857),(701,9003051565391755378821),(705,1026875696326549525),(706,626464154635858901331324870681),(707,68725181423645),(710,1062977070777794724),(711,1040457422434017446),(713,1071984270166614182),(715,139103724822735),(716,12483657775),(721,414377898989232157),(724,4612140935321771057205),(729,2515298597341651348065471051612188),(730,1139540463198068893),(737,4353940564784773193801),(741,1135033563357347945),(743,9002857885867223064628),(746,1139543211977056444),(749,4169292949822187552793),(762,16980549684),(767,16443547700),(768,1098981675520786484),(770,7084401000295847854108),(772,37783101295547712356753461),(776,35063018201414797586178116),(780,103915527053364),(782,132506655170726),(784,16779034817),(785,131956832239721),(792,102816686637222),(796,76473413554722349822222484),(797,1135039063399170220),(798,12953239604),(803,563003285440184340),(813,846777894210412596),(814,139100905914420),(815,1080995317645164718),(824,70126147069782688925884552),(825,1139544861647274177),(832,139100905996340),(834,120410953269398),(835,262470492037476332793191841836),(856,287234129043011769866463117318),(857,46733271146501),(866,30225949719762040749342724),(873,139104395968564),(878,1098984424568291380),(880,1044958823038181577),(884,1076474671963185292),(886,309519165997544756919495245870),(888,563017579627978772),(890,105563585773593),(895,68726725247036),(897,1044962122311327951),(898,9335151503865624060082),(899,14362001473),(903,53332152991769),(904,8449437545957482864692),(908,55615199843208263807606836),(914,1751936540138848260),(916,8560320698774203703348),(918,4612100396326377136148),(919,1751958533056086060),(921,508966138500735024),(923,328801260268757017),(924,688193),(925,563013732344012859),(929,906206264896267624863316426793),(930,139103724904655),(933,1085493418036633764),(935,3252517),(938,3350821),(939,9003096602489420095684),(941,3252519),(943,896317492863058052),(944,10470162457),(946,1783483730447679532),(950,277330607695589446404865884176),(952,14352044320389790793794),(955,101167016542358),(956,2535563671855448907461402672087084),(971,14942340130748496445506),(972,1139542662556663982),(973,14610298737421724516418),(974,5922750836580945777829956307550212),(976,309519165997544756919897989124),(981,106115490054289),(983,106115355779217),(985,12886081561),(987,132506050896044),(988,4169432557562143907857),(993,132504104681649),(999,132506654875825),(1005,80273342496792),(1036,279808000370424893023302664236),(1043,132504104665245),(1044,3984965149811403989012),(1055,981902929958609095),(1059,5704802357),(1060,139102985756733),(1061,1278036),(1064,16980492481),(1066,122058140172460),(1070,139104597295324),(1082,3837377668281373466665),(1093,1134992872366907445),(1101,4612122914324849532953),(1105,125357748199465),(1107,19275956037725488262696618093675855876),(1115,8302016714654820188293),(1158,463922444504809545),(1159,463924093772251215),(1163,9335133491666540486862),(1164,15973728467),(1166,851235858467405865),(1167,139104396026076),(1171,139103590424767),(1172,116011228922022),(1177,137455128600766),(1179,101709120864280),(1180,869299194305134737),(1181,137454927200428),(1185,139104597409980),(1190,76472675329111253364154409),(1192,1139543212447031489),(1194,106115624304689),(1195,12953551032),(1204,139104396091623),(1206,1564844),(1209,1139534415481462938),(1215,118210721669252),(1217,6493961058811382923397),(1218,869298094524981415),(1221,743151116342337574),(1222,16980492510),(1223,109960826789897),(1224,1139548160047816861),(1225,2150190453584585897409895756611588),(1228,262473514794756239832910438404),(1229,4169401049959085973511),(1230,139103322169534),(1232,139103590662337),(1237,3837377660034230853670),(1238,4169419059958408093734),(1240,522471988305362964),(1242,1085498367650955455),(1244,3726625148993387438100),(1246,8412616123095850721344),(1247,106115624206397),(1249,1085498367650955437),(1250,10469670937),(1251,16845750444),(1252,4612194960922965811241),(1256,414377898519330836),(1259,1130507418708377692),(1262,4612100396326712680468),(1266,127558852845743),(1267,4169401049959085973512),(1269,4612100396326712680473),(1270,16980361406),(1271,563009333223923732),(1272,139103724642493),(1276,563013731270418492),(1277,563000536661000252),(1279,73753035317191154129543332),(1280,382843355278901268),(1288,589329282504707858800415850583),(1289,1139543210634780829),(1297,1040437078246555688),(1300,563017031214735452),(1301,563017031214342189),(1303,123709957996637),(1304,131956697792617),(1305,1085498367650930864),(1306,13825794191),(1307,3837251556495415623705),(1308,869299194036600989),(1312,1044962122512515238),(1317,1040455223679312073),(1319,137454054727873),(1320,463926291520200745),(1322,454910297112125460),(1325,122608030015634),(1330,619042563678297136745300852920),(1332,3800484189480675614761),(1333,1085494519158989001),(1334,382843355748802580),(1336,106115221569702),(1338,117660629925952),(1340,126457259827241),(1341,2064501),(1344,131956831232024),(1345,51682885672982),(1346,37783470270965980770877486),(1348,1035953271506542656),(1349,1013428677844189334),(1350,106115490054193),(1351,1080990364875956252),(1354,131956697014313),(1358,131403989008559),(1359,139100570402991),(1361,4353927054535982620710),(1364,563017030878896181),(1365,56631627399206),(1366,463926292795432998),(1368,563003285440069692),(1369,563017029335531597),(1370,1080943081043664937),(1377,68727664771132),(1378,132506050871468),(1383,9298185943824139460677),(1386,126457259827224),(1387,117657878831238),(1390,454896551270432809),(1391,138001461330070),(1395,4612172464368527310884),(1397,3726656680789190877209),(1400,16980361409),(1404,60480052568102),(1410,71939646596776410226475208),(1412,981897982156210240),(1414,7674750854955835465861),(1415,1080985970789564566),(1419,302093037177397447633133936690),(1420,1071980420802355398),(1421,4612194980717128228937),(1426,106115490054320),(1427,37783101295547713162223652),(1428,562985691710398512),(1429,563013731270230075),(1435,139104194666711),(1438,1013428127148851393),(1440,1135025313731870844),(1441,35667149065323535231688772),(1442,563013731270139949),(1444,563013731270271035),(1445,126459138875433),(1446,4353900032388126400519),(1448,139104396026044),(1449,59380540940324),(1450,2515281263158786803703400460992540),(1451,14647097636781151133702),(1454,1085495069048963248),(1456,563012082607079492),(1460,132506655113406),(1462,1085494518957662409),(1464,3837283095438648746009),(1470,1085495069048881318),(1471,549702806031294986360667471910),(1473,139104395993295),(1475,104465551245351),(1476,62128246136905),(1479,1085495067505197165),(1480,68725584339004),(1481,1103514415360712870),(1482,563009333559468052),(1486,130857119236286),(1487,68174016315416),(1493,121504424476732),(1494,7342259045035504115737),(1497,999917328870326343),(1502,139104395911375),(1503,3136275284443231625238),(1505,118209849376915),(1506,8523395679932774531204),(1509,562996688168656921),(1517,563012082607030355),(1519,4612194980714175078420),(1521,454914145603756037),(1533,4612194960923569856553),(1536,35667370430758769427865673),(1538,869295894830612630),(1541,328789163828871193),(1543,53332488675408),(1552,869299193499730077),(1559,4169432575156343218193),(1568,54432000286740),(1569,68725986992195),(1572,8892344075504718635209),(1573,1085491220154384529),(1574,1044962122311262409),(1575,137455128600798),(1579,132506252337342),(1591,1013428677172764817),(1592,15033073689),(1596,1787965337627713540),(1602,4169459613797343305769),(1607,1049465172316979241),(1608,1085495067505451184),(1610,120411020517526),(1620,806208109000695828),(1640,131957436235919),(1644,72846562344937562689806512),(1651,1013428127752831126),(1653,1085491220154261661),(1671,122060287959187),(1672,9335137996365947863216),(1691,382835107062530056),(1693,3837138962656239230993),(1702,134702926594214),(1703,2150190453584401461496005454520324),(1712,4612194981816908029993),(1715,382843355748802585),(1716,950323299224297492),(1718,3726625148993857298457),(1721,2150098845719447346883892655210500),(1727,8302034753247350694033),(1728,508942496182009897),(1735,4612194981816908292169),(1738,4501284810151336255514),(1739,1013431976714748049),(1744,4353900032388126728239),(1745,35667149065323534828773383),(1770,8302030241949530955840),(1771,468400752277233669),(1776,508966138500735047),(1779,292763115857453076),(1785,132506655170758),(1789,14610330271413866733609),(1790,119688268305299409180672066),(1799,1783483730917580844)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2080943 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19d433d8c8f07f1 0xc2457584488427 0x36c2e286b901c6 0x12a421e86b08567) (w 0x171435c8071022e 0x18a413c867e822f 0x42c67343098506 0x180400b875f0d42)) (q (w 0xa5c41286050582 0x3b415b443d83fa 0x3b64128605087a 0x10f641d888b0b45) (w 0x375421981170049 0xc341858377104a 0x222427b80e101c6 0xc3636786bf1132))) (q (q (w 0x2aaa076c1fd01d9 0x2d0c0ce803f074a 0x26f444a856901ee 0x171436786bf1132) (w 0x194c58c403f911a 0x148428d8009107e 0x2362004c5431892 0x3de46c89b9081a)) (q (w 0x2d74086c9c30219 0x6344ff419d8c9a 0x1b9c1e58659040a 0x1c7c12d87210d3a) (w 0xe4c203425b8ada 0xf2a0ccc6350332 0xf121c9c4e9079a 0x3e00780150026)))) (q (q (q (w 0x20b441a83771065 0x1c7c372800e8027 0x323a007c54318ae 0x11bc329867d070e) (w 0x28cc23783a6802b 0x10ec17a828116ba 0x18bc33d43cd8c9a 0x3e422e440d88f6)) (q (w 0x1ff42b980508893 0x6de0db881c80a3 0x42c22ec46919cd 0x19fc6478199078a) (w 0x1a9c354806d0c5e 0x11ec2a18a4f03fe 0xe2c1a48c57074e 0x19ec3138c8e878b))) (q (q (w 0x77c3e186551466 0xc5606183150372 0x89c11286e90425 0x119c1a183450506) (w 0x1fec24387ab06ca 0xb64413883b02b2 0x19424a41598502 0x19648686990926)) (q (w 0xfbc36e81890689 0xf2a109c2810372 0x822035c38b00d6 0x293c39083b70d52) (w 0x150c1a48b3d05b2 0x18cc0c6858a8413 0x62430042258d92 0xd0e0a88814844f))))) (q (q (q (q (w 0x224a1f7c15706bd 0xfbe1f784678116 0xb5c0d9810b09dd 0xb5c19782268367) (w 0x1a5c3ce42278bea 0x1d942e182ad0e9e 0x10a2156c8190d0e 0xcbe3408227014e)) (q (w 0xcba214c06914e9 0xcbe16b86df0bea 0x11a60c2874f0f81 0x14da249c271074d) (w 0x2644091445388a6 0x207224ac6df011e 0x11142b04187830e 0x150c48b8b370a46))) (q (q (w 0x139e1f7818709cb 0x13a640e815b1075 0x11d2273c4e700a5 0x56c06444758a46) (w 0xa2c0b080ad08ea 0x16427384d5101e 0x3684156416187de 0x96415786170d2e)) (q (w 0x11d61818b910906 0x1bfc20283a501d5 0x3ae515861704ba 0x976181833d0559) (w 0xb0c34b83a50a75 0x9740fb8da106da 0x211c23a80d701d6 0x3ae13183031722)))) (q (q (q (w 0x1cec232866504c9 0x2ca417f8255055a 0x206c131819701d6 0x2e4435988470d72) (w 0x882075c6cf0606 0x1d543b887c50b86 0x84434b81850e9a 0x1bc415782ab0a1a)) (q (w 0x3ac07089eb04b2 0x2e4435988470d72 0x5a2075c6cf0606 0x3ac2b8837f06ee) (w 0x191433640eb8606 0x1dc4397845504aa 0xaac10881850e9a 0x98c070829304b2))) (q (q (w 0x211c48088150976 0x2ca20b4c3031722 0x84423a82ad04aa 0x96413782ab04c6) (w 0x211c2b988390906 0x65e1818b910b0e 0x1b3c0cb854301d5 0x3ae35c83030d66)) (q (w 0x2ca417f82550559 0x98c070829308ea 0x3ac472880f1b1e 0x1acc5c881690d9e) (w 0x1640b0809d0606 0xdc42386b907de 0x1834097841e81d7 0x5862a185b5092a)))))) (q (q (q (q (q (w 0x5844128a2f0565 0x245c59b8433088a 0x150c44c884700b2 0x13220b4c8970d9e) (w 0x1a4c34b8a2b0b86 0x1acc5c882af0556 0xd020cbc263108e 0x1bdc62041f783f6)) (q (w 0x7ee36785c3080a 0x3041e489b10b3d 0x20642098667045e 0x9427e86f70ef2) (w 0x120c0cb830b03f6 0x5a444f8d8f04c6 0x227440286cf01c2 0x3ac44c84e1112e))) (q (q (w 0x1ae401b83ef108e 0x56c272882a81d7 0x22f4464888d1016 0xea42ce416980b2) (w 0x1a5c1fd881904ab 0xaac28682110f42 0x27ac6b38259055e 0x1acc40580e10526)) (q (w 0x2e4446386091142 0x1b3c01b86b90606 0x3ac44681691186 0x5a603480eb87de) (w 0x29c23e82f308b5 0x97640981b305ae 0x6cc16b82a108f9 0x363c16f8895104a)))) (q (q (q (w 0x2274402832f113e 0x7ec3584265912e 0x363c053889484df 0x994179832f113e) (w 0x5a42708897113a 0x2232075c0eb07de 0x223a075c0eb02d2 0x3ae07581698e72)) (q (w 0x207431685b504a1 0x2d3469b425180da 0x6143a6872500c2 0xabc15586970522) (w 0x1b3c12880e11ada 0x81c42386b30d72 0x52441a406180da 0xf60308903007a))) (q (q (w 0x3aa030cb830841 0xbb201ec3ef007a 0x3ac19a85cb00c2 0xf4124426587de) (w 0x35b4158403d84ca 0x22f414581a70112 0xfbc02c80eb007a 0x18b421084bc807b)) (q (w 0x1b40c38089977a 0xf417983ef01d6 0x81417789728493 0x17540448655074e) (w 0x2264ce8b37177a 0x352132c521074d 0x9ac2ea862d0246 0xf417982490516))))) (q (q (q (q (w 0xf61f7805901d6 0x29b425082a70ae9 0x2b0c55488130a72 0x26436a83090476) (w 0x100c23d862f0a42 0x1ff462b800f0e3e 0x150c18186b90142 0x266367806d0b0e)) (q (w 0xaac37884690441 0x1acc0708d6d13d6 0x26440a42218606 0x198403682070442) (w 0x2661f7803d01d6 0xfbc04c80ab00d9 0xf8c1b7409981d6 0x3846b386b304b2))) (q (q (w 0x26403682071016 0xc0c1f780eb0cc2 0x25c12c4099807a 0x22f440780e10442) (w 0x198401e83030132 0x1a41f7805901d6 0xe9c2378c90807b 0x17e141819100be)) (q (w 0x217201ec03d0e71 0x108405240978842 0x1b3c2708bbd0a5e 0x29c01f4099911e) (w 0x3b416f851105e6 0x312c3d9403f8312 0xfa055c30d014b 0x150c03680ab05ae)))) (q (q (q (w 0x26444f888d112e 0x223c2708897100a 0xf61f780eb007a 0x299201fc27503dd) (w 0xd2436f83690656 0x5441ac881c8133 0x3b626e881081d7 0xb6407541ef91e6)) (q (w 0x88601e81ef01d7 0x54411dc1410ff9 0x104a124c58705b2 0x9427e86f7151a) (w 0x65c179830b03f6 0x20442a98d8f0906 0x12c403a824911e2 0x1b3c42386b905b2))) (q (q (w 0x9260a8880a804b 0x47a012c025117e 0xadc0f682a104ea 0x63c32d81af0be6) (w 0x11c453880a70212 0xb6414b81b90c7a 0xd0c475411f838a 0xdc01e811f004a)) (q (w 0x9611084d70786 0x2074110c32900a9 0xc5a141c15104d7 0x1ff41a48055045a) (w 0x54402ac351126e 0x54412e422d8b0e 0x8b416d86eb0e32 0x92401e80250506))))))) (q (q (q (q (q (q (w 0x1714110805a845b 0x9411688eb117e 0x36440e4025807a 0x5040a2883a8443) (w 0x8b611080d905b2 0x8ee1a889370475 0x65c17987ab0ec1 0xddc16c81411072)) (q (w 0x12c403a86b90d9e 0x5020cbc0e10b0e 0x8ec0cb883505b2 0x47a0cbc22d0b0e) (w 0xfc1b3411f85ca 0x47a01fc2db0646 0x65e01e8025032e 0x50446485871055))) (q (q (w 0x65c08f80d905b2 0x15208fc025007a 0x22202ac26b0b0e 0x100400941978652) (w 0x161c1a4800f1842 0x7f4140805502b2 0x47c0cb85430f6e 0xf2007c03d004a)) (q (w 0x3c0014013887e 0x150c08f86610026 0x2032007c03d004a 0xb641b2401398e2) (w 0x2712012c2810692 0x271202ac2d90282 0x15440682d9104e 0x3e007803d101a)))) (q (q (q (w 0x3c01b80010779 0x3c01b800111b6 0x23ac2e288be806f 0x456a80e1098a) (w 0x3c01e83510836 0xe84387880c80ab 0x22ec46888cb119a 0x112202ac00f00aa)) (q (w 0x9d41348c05138e 0xe8416c834906ca 0x7402c88bb0b8a 0x3c01e8055085e) (w 0xcd42ff821280ab 0xd4401b841b0002 0xde01e8055001e 0x29c0d18aad119d))) (q (q (w 0xb6c14b81b914e2 0x22ec46888cb023f 0xf402a800f006e 0x16408f88ba806f) (w 0x15401b801d085e 0xd7a007c03d001e 0xf7c08d40378116 0xe9a01ec89f0242)) (q (w 0x2ef40e583b50a3a 0x13dc2b98d6880ab 0x245c26f8523033e 0x64c1c8822a8237) (w 0x204c1a582bb0102 0x207430483b91a1e 0x61208fc3c71036 0x8442be83890a9e))))) (q (q (q (q (w 0x1acc1558a6d0a1a 0x38418189eb04b2 0x150c0a7811e8243 0x47e35d811b09a6) (w 0x161c3ed849b0ff9 0x20741dc8d0f0dc2 0x24274415989a6 0xf1c0ac81210013)) (q (w 0x150c62480610222 0x113c15c4111823e 0x1b841a589170722 0x1aec1e383b91a1e) (w 0x188c2db84d30a86 0x47e0078a8101c2 0x150c62480610011 0x90c184806c8013))) (q (q (w 0x13dc240800913d6 0x44408f85431892 0x67a088c00f07de 0x13dc6ea84a90916) (w 0x134c6bf87b2823f 0x161c412811f0a86 0x2014070811b113e 0xe407141598d76)) (q (w 0x312427b8061023e 0x44440280e102b2 0xfbc2a186bb001e 0x120c11182588073) (w 0xe601c81688223 0x82c47981211021 0x3c1e381570243 0x16438341598072)))) (q (q (q (w 0x56601c8159030b 0x8c4cc8415181d 0x2f414d84c5121e 0x123444c86bb078e) (w 0x17042dd828b0a0a 0x29d42ac88911126 0x3c0ac889709c2 0x18c2011c1690072)) (q (w 0x1d2c1fc81e103aa 0x315c29f832507ca 0x1204184896d01aa 0x173c0d7865c8073) (w 0x1ddc4b6824b0596 0x17d414b82d7044e 0x56618382de817b 0x8c03441939062))) (q (q (w 0xe9c14b8704833f 0x2ef411e82710ade 0xe0c30841d58bea 0x7f60678b9483c3) (w 0x1ca4370865f1739 0xb2c0d785430576 0x7b2105c29705ae 0xaec053820b0856)) (q (w 0x7b60c7808105ae 0x82e27e86f70825 0x109439984b50cdd 0x343c0f680168423) (w 0x7b626985430366 0xadc49d8a9d0c31 0xa5c15082c106c2 0x2f2c2888bda8427)))))) (q (q (q (q (q (w 0x22540c78213104a 0x343c0f688050696 0x150c1e381b305ae 0x67c44f866109a6) (w 0xfbc0118661017a 0x75405e41ed801e 0x206a0eac023001e 0x84a115c00f082e)) (q (w 0xb5c687834b031e 0x242c0ac88390366 0x134c2a183c7113a 0x146c24e83a6845b) (w 0x150c62484d30a42 0x8ac20b822c8477 0x8c00781ed03aa 0xfb400d41d587de))) (q (q (w 0x6bc30c401b8192 0xaec0c880a70946 0x10a20d7c2d7052e 0x191a0f6c02303aa) (w 0x108a115c50513f2 0x67c4498a89035e 0x8e0f68023001e 0x16ec472803911b9)) (q (w 0x8c02c842f0b82 0x8e00781ed03aa 0x8e011819f111d 0x1f7201cc1511039) (w 0x26441d3419f82aa 0x6be36f852705ca 0x1b944e3809f0795 0x2c9c1548b94813f)))) (q (q (q (w 0x2074409855f0c1e 0x23ac1c288da83ab 0x146028881c83db 0x6ac0c686310b31) (w 0x167c2ce858d0346 0x8dc23588190c1a 0xde43488695091e 0x12bc32382fb0616)) (q (w 0x1ae436785050456 0x1b143208254831b 0x1bf430a87a10d1e 0x14145588b910dfe) (w 0x8ae13f835c8357 0x39c0d582f3033e 0x2074367818d01ae 0x1ae40188807102a))) (q (q (w 0x5442b882d90692 0x6ae0d784b100ea 0x20c115829501f9 0x5f4041c2d904fe) (w 0xd241e381ab1022 0xb641ac417d8576 0x18345ca82c48357 0x38c25783790b1a)) (q (w 0x38e0e189d102e6 0x38c418858711e5 0x5f42b981ab00a2 0x3c01182bb06a2) (w 0x20c0b187f481c7 0xf1c01885c10692 0xae2041c2bb1502 0x20c0d58a8f0b0e))))) (q (q (q (q (w 0xc407185c111d6 0x20e00783c70046 0x264311815103a9 0x1bc458b40e385b2) (w 0x2d4c4f7855f0546 0x1b3c2b4860f16c2 0x23ac2a988f311d2 0xb6435c809901c6)) (q (w 0x138c02840998c46 0x2a7c1798ca880a3 0x1b7c1b4879914ca 0x57441d40e38692) (w 0x161c514883282bb 0x70c254869102ba 0x15cc35c805101c6 0x20c42c381ee80a3))) (q (q (w 0xc4041809900a2 0x8c16c800f078e 0x2cf41d9820880a3 0x146011800f00a2) (w 0x3840c680e30515 0x211c16c82bb101e 0xf1c011803103da 0x446f88e1001e)) (q (w 0x12a2041c0510d72 0x2c9c37f86910552 0x1ae40468a290c1e 0x6ac14540998002) (w 0x20c46e809901c7 0xc402881ed0002 0x20e00783c70046 0x170446f812d1501)))) (q (q (q (w 0x8c01881ed0106 0x20e028800f078e 0x20c00ec0590039 0x1ff2028c02300a2) (w 0x51441940838296 0x2645ed86468133 0x33c0e180830072 0xb743218aa28107)) (q (w 0x1b3c28882df061e 0x204447988e91062 0xadc077808311d6 0x29c0c781a303ae) (w 0x2f423880750596 0xc41a482970372 0x14416d800f078e 0x822041c4b10046))) (q (q (w 0x20c01f80bd0782 0xfe0118051001e 0x8c02881b9014d 0x28c10786fe8107) (w 0x2343078b2717c6 0x190c32088510516 0xb2c0d18af90c7e 0x15a40f08349052e)) (q (w 0x238446f880f11ba 0x20c31180011152 0xb6c01f801d03da 0x8c01886b900a2) (w 0x28e2007c00f078e 0x212a018c36504d2 0x8c00782d90282 0xfe0a8880c801f)))))))) (q (q (q (q (q (q (q (w 0x3e0118025001d 0x223444a83ab113d 0x22742eb8a748047 0x55c4084025911a) (w 0x3ca041c80500a3 0x8944b681e30d5e 0x29044f2856d0d92 0x23ca046c1b50512)) (q (w 0xa2404681650ab6 0x19c1394099801e 0x123c28a8b550f5a 0x29540f084af0922) (w 0x23a4123860906fe 0x211c0b288bf11e2 0x1ae404c8a3102b6 0x19e07084b100ea))) (q (q (w 0x20c03381511125 0x236c5c488f080cf 0x940288151117e 0x28412d402580ce) (w 0x3740468543103a 0x94007814f0512 0x13c2d9866680a3 0x16d41d3860d09b2)) (q (w 0xd3431f87fd084e 0x2cdc3a284f90a02 0x204c40e837f133a 0x211c2a1805900ea) (w 0xc0c2af8812809f 0x28c4405881b009e 0x940078051029e 0x1460228804809f)))) (q (q (q (w 0x13e0078025009e 0x203c163855b0515 0x44005803509aa 0x29042d780330cae) (w 0x3c0da856d0512 0x1614407400b80b2 0xdfc145874509f6 0x175c00588dd0c12)) (q (w 0x13c27088bd11ca 0x2e007802500b2 0xdd2008c35f1125 0x2a2c28484990096) (w 0x134c52583b703ce 0x2c18d8707004b 0x13841f78059001e 0x2c18d83ef004a))) (q (q (w 0x32c48f400b801e 0x12e0da861c806b 0x10e41d380771465 0xbd4326881d177a) (w 0x131c169404f801e 0x2df42d78593173a 0x193402781b50142 0x13e007800b05ea)) (q (w 0x250a025c04b001d 0x19e326896906fa 0x2c0278151064d 0x288c30e404f801e) (w 0x2c2203bc00f0016 0x227c5de80e50872 0x22542e883ab0c9a 0x13c446889300ee))))) (q (q (q (q (w 0x87a027c00f0016 0x2c027864d036a 0xcc4582404f801e 0x19f433b8473085a) (w 0x9b40b387ef050a 0xd446e837f0ba2 0x236c45e816d131a 0x193435c84590516)) (q (w 0xe3a03bc00f05ea 0x1744000408385ea 0x20c407880b0b06 0x3c44d850513ba) (w 0x1744474407780ee 0x22fc46d80010096 0x12e027800b00ee 0xbd40da8b9300cd))) (q (q (w 0x160a03bc00f0516 0x141404189dd0b52 0x12c1e380770242 0x12e027800b001e) (w 0x224c448812d1009 0xe9a025c04f0096 0x1a940ce870308f6 0x13e21d8543189e)) (q (w 0x125c09182790819 0x6d42d786a50e36 0x12c02c82f50c9a 0x3ac005c00f0016) (w 0x22fc25688f28097 0x12e005800f0096 0x202c40d8b1b1025 0x79203bc28902a2)))) (q (q (q (w 0x19640f182750316 0x1ab41b980770b26 0x7145e18d4d1252 0xd2416c81b507ee) (w 0x12e025800b001e 0x1fc415782f30455 0xa344088553029a 0x12c1a482d907ee)) (q (w 0x12e00586b9001e 0x31c2a385250a51 0x27c436489a10ce6 0xdfc13b40778b2e) (w 0xfdc356839a8107 0x12c18d83b7011b 0x2a025c00b001e 0x22f204cc04b01c6))) (q (q (w 0xa2400088dd07b2 0x15c01940a38b6e 0x6d41a482d1011a 0xce1fb86ad05b2) (w 0xcc2db80a30199 0x3f2019c00b001e 0xdcc0f1808104ea 0xa742c983bb0cb2)) (q (w 0x2346a689290d5a 0xd2416c81b507ee 0x3c28280330636 0x43c1cd40338016) (w 0xb4435685b701f2 0xb640da83f70002 0x3c01988db0692 0xce04c804b0016)))))) (q (q (q (q (q (w 0x193421c8411074d 0x1b542968c4e8097 0xa2c28286f90aaa 0x2544228860d0096) (w 0x41c5ae86771466 0xcc140864d05ea 0xce00586b9001e 0x12e1fb86a9149d)) (q (w 0x3c0058033003a 0x9618d80248017 0x206c40580831025 0x227c0b288f28067) (w 0x15e00580bd103a 0x1a44468b1b1129 0x20e0c988928103 0x20444e81591071))) (q (q (w 0x25b405082c10106 0x2f0c0d982cb06e6 0xa5c16b81b50052 0x15e02b800b001e) (w 0x6cc165808506e5 0xa5c16b81b51786 0x2c00780570636 0x81414c82bc80af)) (q (w 0x6442ff81b103ba 0x20617a856d02d6 0x1a7c0c784a30c01 0x2f0c0d985af06e6) (w 0xbd414b82d7036a 0x2c00780570c9a 0x89c4b682ca80af 0xa2c14b82d7036a)))) (q (q (q (w 0x20e02b800b001e 0x7a415b807b15ad 0xb2c4b681890946 0xa5c16b81b5059e) (w 0x7f4092407b8636 0xdca042c5050c1e 0x6c46268205053e 0x6442ff81030af6)) (q (w 0xf9c17a856d02d6 0x225438c888c811b 0x55c16b802900f6 0x15c005800f0106) (w 0x174403d88be8107 0x236c000802911d2 0x2c00780570106 0x20e14b83f680af))) (q (q (w 0x15e007800b00ae 0xa204cc543012d 0x25a051c00f0016 0x25e2a185f50e8a) (w 0xb2c15080b912d9 0xb5c0da81b3059e 0x30bc41d87fb052e 0x2324567881d02b6)) (q (w 0x28c518890b113e 0x2c02b8097004a 0x8441c4097801e 0x1140ac882b1066) (w 0xdcc4b680a10582 0x6d45e181b30596 0x28c012829705ae 0x25c00780570016))))) (q (q (q (q (w 0x25e005832e804b 0x1ec46e80211179 0x2c00782d70052 0x25c145805700b2) (w 0x15c02c802511ca 0x1ee5c18492804b 0x17c04681d90101 0x6a02fc43b0c3a)) (q (w 0x19d430680590262 0x8a417782e908f6 0x19d41fc835b1266 0x11ec51989c3033a) (w 0xa2c02f8409074e 0xbd421d804f00f6 0x2c00780250c9a 0x3c005808300ae))) (q (q (w 0x2c466803f0017 0x6c0a784768037 0x112012c00b101a 0x3c00d804b029e) (w 0x1ce201fc00b101a 0x15e406440458016 0xb645388031051a 0xfc022888f0692)) (q (w 0x6d4406802511b2 0x9600d800b001e 0x5a2018c53f0649 0x3c00d8025079a) (w 0x134447401b8016 0xb5c0da8083059e 0x2c00d800f052e 0x3e1d2899a8017)))) (q (q (q (w 0x29a43fe81af1025 0xd7c0a5824902a2 0x1f7200dc00b0116 0x9040a887fd0232) (w 0xd24428879919a2 0x15240a58155074e 0x6c1af82e515e2 0x1c20d83430116)) (q (w 0xdec3cd40078116 0x98c00784530a62 0xe428288470aca 0x92400582f700ea) (w 0xf84059400f800e 0x6e64a83190d0a 0x6c125807f1305 0xfcc39187af19a2))) (q (q (w 0x343a00dc3490dca 0x1e407a84d107c2 0x42c587402580fe 0xe9c04a8479047e) (w 0x2c3a00dc3490036 0x27c49d403f8692 0x2c34057827b19a2 0x11b401f824b0122)) (q (w 0x6e012801b07fe 0x2d451a81f10f5d 0x76c058403f815e 0x3d414e82d3146a) (w 0xd2401f807f00f2 0x131c25f83e8807f 0x25401fc03f0496 0x151c2aa83a708a2))))))) (q (q (q (q (q (q (w 0x1f7400d852d0a92 0x14140a88155036e 0xdc003800f0072 0x2c17b83bc800f) (w 0x5ba003c343000e 0x1c1d8400f81ae 0xde0768892800f 0x4540fd81a50415)) (q (w 0x120c2e386f11456 0x9bc39640458d72 0x171c5df80ff008a 0x11e401f40458d72) (w 0x15242a383a7012a 0x22fc0a687f10036 0x224c47688ad008a 0x161c41885531022))) (q (q (w 0x23c40f6803711e6 0x1c005808b11d6 0x18342da8052800f 0x150c4c6863f0cd2) (w 0x2c2e38261030e 0x22340b086f48037 0x6c44f88050236 0x6e00380590d72)) (q (w 0x14cc22a85031015 0x1bb440c8433190a 0x14c10887dd0c2a 0x54c19e833f029e) (w 0x27245fd8b9104c2 0x35fa01bc5430606 0x1f9c44684d3023e 0x1ae4423814d008a)))) (q (q (q (w 0x20140708587104a 0x171c2a1801b006e 0x16403a88470016 0x3344013401b800e) (w 0x1c8407487af1682 0xd243fd86e7161e 0x8840a680d9149e 0x9e00382e50a86)) (q (w 0x204c405806f0fb9 0x22da01bc98f1a6e 0x4cc01b403f8f5e 0x3e41258cd1007e) (w 0xd243738b0f0e42 0x1c1728543149e 0x2c00d80271ac2 0x2efc07c8b0e8037))) (q (q (w 0xc7444e83eb0692 0x6c40d8543004f 0x205200dc0070016 0x1fd201bc01b029e) (w 0x92c668814d007e 0xd2458787210dce 0xdc44b8a4f0716 0x6c00388150a86)) (q (w 0xde00e83388037 0x1e00d800700b2 0x1bb454282fb1b29 0x279c02381d104a6) (w 0x1f341bd874300c6 0x14c409c87970f36 0x98c42384530286 0x14142ec845f0aca))))) (q (q (q (q (w 0x1165ab88a68037 0x1154031839f07a9 0xbec36c80ba808f 0x14944a684608097) (w 0x52c0a888130ffa 0xd7c03b85970692 0x176400381570072 0x2a411c40578016)) (q (w 0x19c407a83cb0122 0x19c2012c02509a2 0x151c1d3836305f2 0x6f451a8317004a) (w 0x178432b86590346 0x7541db81710b1e 0xd7c3fe880b0142 0x55c0a8801b033e))) (q (q (w 0x1d42ec80070b2a 0x2c2c386eb0962 0x10d4414401b80ae 0x1c4f8807711d2) (w 0x2c2ec84670016 0x15e00d85531022 0x2dc425484551bf9 0x641cc848b18f2)) (q (w 0x3e45e284cf0996 0x211c26b88bf177e 0x1fc200cc5531022 0x6f451a80250f72) (w 0x178432b86590346 0x641db81710b1e 0x115413340199022 0x962ec8b710e6e)))) (q (q (q (w 0xe042ed8c791bf5 0x122c26184ab0346 0x26c0128399099a 0x3e407d80ff026e) (w 0x211c26b88bf177e 0x1ae42a984831022 0x7d4336405f8a5a 0x68c18b895503a2)) (q (w 0x17841c6863f0cb2 0x17c1db81710b1e 0x642a48547074e 0x1c04588930692) (w 0x176435c84b100ea 0x2f7c47485871062 0x2c2a9805711e6 0x19a200cc3ad0036))) (q (q (w 0x6e1308d811092 0x1b2400d8a4f0885 0x26431f833b09be 0x1d1459b899d0842) (w 0x176400c80070dbe 0x2efc464401b8016 0x1a9c58781e701f2 0x227c2a18a4f0692)) (q (w 0x1c00d881d029e 0x202a00dc00b0032 0x10cc2998503008e 0x1f7410880450dda) (w 0xcf4707814f00a6 0x54c4238b91067e 0x1ae44e486b31652 0x27418182610bb2)))))) (q (q (q (q (q (w 0x2c00c854306a2 0x34dc01940478036 0x271c01f8199131e 0x92c0858659089a) (w 0x1c841c981e701f2 0xd2435386e7161e 0x1c0288a4f0716 0x6c00580190a86)) (q (w 0x9c40d4007808e 0x2c00c8543000e 0x6617b83be800f 0xbdc01b80070016) (w 0xfaa00dc0070016 0x16dc2ee8a95071e 0x164000845911e2 0x2c003801b11ca))) (q (q (w 0x23ca00dc069000f 0x5445cf40278072 0xde04580070067 0xdc44982e50981) (w 0xe601380070116 0x8542cb84b3074d 0x1c01b808b1126 0x1ff2013c0270072)) (q (w 0x214409814b0e22 0x5441ee829708e2 0x1c013815706be 0x26141918830806f) (w 0xe8c53881bf028a 0xa5c034889307ba 0xdc00580071022 0x9344c582128073)))) (q (q (q (w 0x77c0a28b251062 0x11c453883470346 0x1a444983dd0746 0x176400382971022) (w 0xe601c80370016 0x24419182a10255 0x80c3f8883114b6 0xd3c0df814d028a)) (q (w 0xf741d1847114e2 0x20440458893052e 0x1fc41f488be808f 0x53426384bf0042) (w 0xf7431e847111d2 0x224c02381050052 0x9c01c88110116 0x860058037000e))) (q (q (w 0x227a013c087047d 0x99c27a4037817e 0x941cc839d19ce 0x4dc09f80fb0136) (w 0x33c15083af0076 0x136a012c0710d72 0x2c3a01cc5ff065a 0x2254012803912da)) (q (w 0x225c4468d8f052e 0x12c403a8543100a 0x2c2698069006e 0x2fc003802109ca) (w 0x13dc4fd4025800e 0x163401682f306f2 0x2e42ff863b057e 0x2254077800d0336))))) (q (q (q (q (w 0xa5c084824b0fce 0x225c446814d1b1e 0x1a401b81eb100a 0x84272800b09a6) (w 0x1c05f8025000e 0x14f403983a6801b 0x3401085430786 0x502006c0210266)) (q (w 0xd14205402587ba 0x1a40128050805b 0x360038021001a 0x2012012c14f0de9) (w 0x2fc003802500d2 0x255a006c00d000e 0x144016832107ba 0x84006854300d2))) (q (q (w 0xc842e7400d800e 0x8623888550d3a 0x82012c00d0759 0x6c44e8a4f07ba) (w 0x150c0068007052e 0x2c00c800d804a 0x7403488908033 0x64003800b05ee)) (q (w 0xa44804019801a 0x239400085c7152a 0x2c003800d0032 0x1ce2006c013000f) (w 0xfc3f64019800e 0x42c125844d029a 0xd2458787210dce 0x644478a4f0716)))) (q (q (q (w 0x342a18007101a 0x183c6f0802e8037 0x15140184021846a 0x3400d808f1322) (w 0x247425e40258dbe 0x7c30686131a9e 0x176452885690b02 0x234200fc17b0d76)) (q (w 0x33c00f86390666 0x5ec4d6833703a6 0x20b41ed8025119e 0x98445288d30292) (w 0x2c46b85d908ee 0x11dc0348007001a 0x1c46c8007001a 0x96003880c803f))) (q (q (w 0x2eaa016cc6f00d5 0x6c3108d970daa 0x24e2017c00d003e 0x188401786e705e6) (w 0x144c37c402f8692 0x44c46740319bc2 0x25401880210c1a 0x12dc1928691081e)) (q (w 0x14b42a285570972 0x112c01684d5005e 0x5140a6882d0fda 0x229446981010a2e) (w 0x7c35a854d0bb2 0x235c00d88cb0da2 0x341c5800b000e 0x940038019111e))))))))) (q (q (q (q (q (q (q (w 0x1fb455a8d3a801b 0xf74538813b0346 0x176414b8019111e 0x34005800711ae) (w 0x1f45004007804a 0xa1a006c17901ce 0x661a8800702ae 0x6e22c803d0835)) (q (w 0xe9c00d8a130ff9 0x27b45de85470296 0x207422c80070836 0x154419401f9022) (w 0x23cc19481828043 0x1c00f8151050e 0x37a012c33b0032 0x2e7c01988f3059a))) (q (q (w 0xb600384590836 0x383a012c019004a 0x23a2017c33f008a 0xe9a018c8bf14d6) (w 0x275c1b1403381e2 0x91201bc7cf1266 0x10640ba836f08a6 0x2ac45c886ff0626)) (q (w 0x99a01cc5050d66 0xdbc247845309e2 0xaa45ca8647095e 0x7dc11981cd02f2) (w 0x201c01c830b05f6 0xee282800f02a2 0x4d4119830b03ed 0xec0bd89ab088e)))) (q (q (q (w 0x29ac446403b8a0a 0xd0c01fc201112a 0x171c2ee85d3008f 0x1984005803b0b6e) (w 0xee2588075000e 0x54440283f1000d 0x6b201dc03b00a3 0x5ec4d581d30466)) (q (w 0x94045803a80a7 0x14d409e8a828077 0xee045803b0836 0x171c000805b11b5) (w 0xec449810711d6 0x2c01286eb0116 0x10641114025800e 0x2ac423186fe8077))) (q (q (w 0xc145ca40578a0a 0x375c257405f8a0a 0xdbc257406b80fa 0x88a037c505172a) (w 0x1ce37e86fb0a1a 0x23245a08b87146d 0x1a9434e80f10332 0x70402640778d52)) (q (w 0xf5c0d182cb15be 0xe9c481881d00ee 0x1aa4372863f0c9a 0x150c38f80d50e42) (w 0x1c62b800b133a 0x1c1c1a880250676 0x1bf2026c02500b2 0x1ae41a98077945e))))) (q (q (q (q (w 0x1b5437283a708f6 0x9462b85430e3e 0x1e6026833b000e 0x14217863f0aa1) (w 0x3402289330e3a 0x1a436a86890d1e 0xcec35c866100e6 0x9402c88a9000e)) (q (w 0x383c19f833d0016 0x6a4017400586a6 0x1a40c089ab00a6 0x1d4707875b06a6) (w 0x1400586b91152 0x16403a804d00f2 0x17940864005804a 0x1204326893305aa))) (q (q (w 0x1361e383c4805f 0x227c001843f04fa 0x150c00386610016 0x11ec35c807680a7) (w 0x10fc67581b680ef 0x223203cc007100a 0x1c4001889501e2 0x7dc11981d100f2)) (q (w 0x1a7403a807705c2 0x1b941d386d50d4a 0x19340298c570e3e 0x26742a18ac50e42) (w 0x1c330841b0676 0x2c012800500b2 0x10c40ca839680e3 0x9f410d8443104a)))) (q (q (q (w 0x14446248c8f0cfe 0x1de317847b09ee 0x11fc57c80c3112d 0xbcc17081f70466) (w 0x1c42b880770dfa 0x18fc03a800b0d72 0x1c7c37283a70daa 0x1c84326805318ae)) (q (w 0xcec4ce8543158a 0x1402c80070836 0x1b940194005804a 0x2d2c53c869d0d4a) (w 0x2c2a1804f0e3e 0xce2db800718ae 0xcc217802f1179 0x1c00585c70bba))) (q (q (w 0xce2a18ac4805f 0x72c46e857302fd 0x14fc20d81a700f6 0x1c610380d50246) (w 0x148404a80cf05d5 0x1a405680c91bce 0x2c03881530292 0x354091801d0836)) (q (w 0xbc00282070066 0x1c19d802500b2 0x761818068800b 0x9600283570032) (w 0xb44798151003d 0xf601e8892803f 0x27440bd82f111d1 0x2d4425e857309ee)))))) (q (q (q (q (q (w 0x18ac02a803d0652 0x27b45de8547074e 0x1c005802d003e 0x8dc02085a0803f) (w 0x12a425786910d2a 0x7340e88b7f0552 0x34025899308fe 0x1ae43678505001e)) (q (w 0x1d40058051007b 0x122202ac8890002 0x1be42ef861d0c1a 0x1ae4003800b0046) (w 0x2db402885050dd6 0x1c7c5ce869d0daa 0x224c02a88970c9a 0x8e012801f000e))) (q (q (w 0x2c423803d0685 0x1c5b4800100ea 0x1c011805b00a2 0x8e012801f0dd6) (w 0xaa425783cf00dd 0x11fc0e681d10072 0x3c006804b1326 0x94008400d8a0a)) (q (w 0x54400688148023 0x2c42380070cc2 0x14142aa800100ea 0x1c35c80370a5a) (w 0x4402d80510a0a 0x9400f86eb0046 0x16c449400d800e 0x8e1a4889e8023)))) (q (q (q (w 0xd24016801b000d 0x6c1a480b68037 0x1c0058019005b 0x741ab4037801a) (w 0xf60a880a0803b 0x42025c06304cd 0xdc375801d007a 0xefc0068005000e)) (q (w 0x6c00f400d8002 0xc4a01bc0010836 0x5d401b85050616 0x1bac00f40378016) (w 0x106c449896d00b6 0x14201ec001000e 0x81c012803d006e 0x53c128400d801a))) (q (q (w 0x4383800d000e 0x1c7c37283a6806f 0xda01ec54318ae 0x14a002c005003a) (w 0x27b401987210c9a 0xb3200ec543000e 0x22448f8c490886 0xde2a1819700c2)) (q (w 0x1c01b80230039 0x2ac446401d8016 0x225c029c8250476 0x1562a187210c9a) (w 0x15413e804d0005 0xdc330858700f2 0xf4019801d0016 0x1c2a187210c9a))))) (q (q (q (q (w 0x5c4bf845c809b 0x37540ca81ff0622 0x19340198c570476 0x1a9c01e847b0e42) (w 0x5e2a1871f0d52 0x1ac0b786950aa1 0x14445e582fd01b6 0x225c3678017104a)) (q (w 0x7403a86b91112 0x1e431f8033040e 0x1c84326803d009a 0x420d80370a86) (w 0x34002800b000e 0x106c2a1804d087e 0x1c0068001000a 0x225c0298804802f))) (q (q (w 0x7400383490a86 0x177c1a484428067 0xcc326804f024e 0x2c00385430b0e) (w 0x37540524033803a 0x4003841b0a86 0x6541ca8406806f 0x270c38d821d191e)) (q (w 0xdc2378653002a 0x106c11d85430016 0x5cc6758001000e 0x150c11d888d1816) (w 0x1b40058033100a 0x4003841b001a 0x201437a8017000a 0xde00b8349000a)))) (q (q (q (w 0x26f444a8bad19cd 0x49c1648805111a 0xd242a1864d1232 0x2c01b804f0bbe) (w 0x400380050836 0x682002c017001a 0xd4464400d8a86 0x1a7c033401794d6)) (q (w 0x5c45188fd16da 0x174c2ee85b7000e 0x11c0a340178016 0x171c2db80070cc2) (w 0xd600585d30bba 0x225c0fc812d1029 0x2c2ee85c711d6 0x1c33080350836))) (q (q (w 0x224c1b58894806f 0x2c2e985b70402 0xd420d848d0da2 0xb8a01ac037000e) (w 0x9401a403d8402 0x4cc53c4025800a 0x1400585c7085e 0x4744da4047804a)) (q (w 0x1934027843b117a 0x2c2ee85b7008e 0x1402c802f000e 0x55c05b4005804a) (w 0x2d2401d402586a2 0xc0c28283fd1562 0x71c1ce83d2805f 0x119409a841d048a))))))) (q (q (q (q (q (q (w 0x211c12b873b1692 0x368a01dc3031722 0x1d9403980450d1e 0x211c12b824f0076) (w 0x44201dc3030d66 0x154c4f580458a1a 0x1ae4330802f1022 0x6412b824f0ae2)) (q (w 0x10c0058005000e 0x1efc1aa8056805f 0x1ae42828b490e5e 0x6c49380b6808f) (w 0x1c005801f0046 0x8e17d8b2a8037 0x20544c9805d039d 0x38407382a916ae))) (q (q (w 0x1db43df805f00ae 0x1c33087650e5e 0x145a2800f108e 0x1ae4282800b0046) (w 0x1bf410c88148047 0x73a029c50505ce 0x2acc25382a90082 0x86406086950c8e)) (q (w 0x3c35c86cf0b3e 0x106118822f0a0a 0xbcc0208363112d 0x8c117823100a6) (w 0x1d4002824d0d72 0xe2029c00b0002 0xd2401188970082 0x1984005884700a6)))) (q (q (q (w 0x403a8005000e 0x6c2b880510047 0x6c3758011005e 0x23f200dc007005e) (w 0xe0c10640218042 0x2b7443a8697051e 0x1294155402f82f6 0x85c0bd84470083)) (q (w 0x55c02188e90606 0x6600d800b0032 0x1c005802d003d 0x15a41fa869a8037) (w 0x1bbc15288150d9e 0x2b9c18989d1056a 0x1ae4005802302f6 0x1bac00880510a0a))) (q (q (w 0x4600380190036 0x3141278355005d 0x20bc1da8b510562 0x106c002828b02be) (w 0x2c00080070cc2 0x54401540198d72 0x95c00c80470b52 0x4420d88db049e)) (q (w 0x1984005800100ea 0x240a008c005000e 0x1fd42428d11008e 0x23fc12f824f04ae) (w 0x2d2c53c803711d6 0x442db85c70ba6 0x93400386610016 0x93c0234011800a))))) (q (q (q (q (w 0x6635c8505168a 0x106a00fc6c900cd 0x2c01280010036 0x1d5c1d3401b800e) (w 0x34a011c69d0dca 0x151c2aa83a708a2 0x18a466c40258a5a 0x1b944e38023074e)) (q (w 0x34401289e50e3e 0x4432685050bbe 0x8e0038005049a 0xf541e885310095) (w 0x19e422984510aaa 0x8c4b6803f0c52 0x1414326824d001e 0x6c0ab841b00ea))) (q (q (w 0x15c4000800b000a 0x446f983990bbe 0x15c42ef803d000e 0x3e00381570022) (w 0x22541a489bf0071 0x202a011cc430cc2 0xad430686770bca 0x8c1d5817b15ce)) (q (w 0x1414008864d049a 0x2c002801b02ae 0x55c028800f000e 0x18c09a8d72801f) (w 0x35c09483d3038e 0x8c022872c8047 0xc41cc83030d66 0x15c42ef8df30052)))) (q (q (q (w 0x95c12788ed115a 0x8e2ca8661028e 0x5ec223804110e9 0xa603480258606) (w 0x1ae4002802311d2 0x19840a3800b0036 0x236c0088595000e 0x2372000c001001e)) (q (w 0x1c00b828b003e 0x3e00585d30b6e 0x5e000801108b2 0x42db856b0021) (w 0x23dc00c401b802e 0x174c00386610036 0x5c00580050002 0xdc200bc001006a))) (q (q (w 0x204424f845903e6 0x41c018889311b6 0x17742e981c9002e 0x1c00580110002) (w 0x312c3fd4001800a 0x992008c543123e 0x13dc030843d0a36 0x97c12680150022)) (q (w 0x1c03680050016 0x400380090002 0x240a480208013 0x23f2004c043000e) (w 0x19340278b370bbe 0x2600080070012 0x2446e81a70515 0x260008059000e)))))) (q (q (q (q (q (w 0x240c11d8a691191 0xbcc18080891076 0x461278661005e 0xf1c0978c8f171d) (w 0x8ec22b40178ae2 0x207424380171192 0x4436989030ff6 0xd44003824d0d72)) (q (w 0x24002800b04be 0x1a2008c0010a86 0xb5459b88c901ee 0x412680110c9a) (w 0x24002800b000e 0x2600080590e0e 0x402c801d0835 0x23d4030891e8023))) (q (q (w 0x171c2e9800f1206 0x1c00580110012 0x9a004c00100b2 0x312c04980490936) (w 0x54415800f890e 0x14126800b0fd6 0x460008543000e 0x6635c86cf0075)) (q (w 0x643fa800f1069 0x93433080150022 0x150c002825f000e 0x242c3800b0002) (w 0x46314831e801f 0x1b4007823b1066 0x1c002824d0b0e 0x402c80750012)))) (q (q (q (w 0x94021400f8086 0x3e007800b0012 0x24014814f1025 0x402785df0016) (w 0x1b2007c00f000e 0x13c46188f50022 0x16dc2e385dd0ba6 0x14126800b001e)) (q (w 0x40c280070002 0x66019804c801f 0x106c00c814d0019 0x1c000800f00b2) (w 0x7621f87e68037 0x300200fcdd51895 0x144406d81171882 0xe1c31f801f104a))) (q (q (w 0x225c3678017112a 0x121c036843f002a 0x9341e3801b003a 0x1d42a18009000a) (w 0x106c0058019001a 0x1c000800f00b2 0xc099888c801b 0x1984007841b001a)) (q (w 0x360008059000e 0x1cda00ac5430881 0x2c16480a11766 0x193448c87210012) (w 0x544de888d0a86 0x177c002824d05aa 0x402c841b009e 0x1eda004c00f000e))))) (q (q (q (w 0x2d2c53c88970022 0x150c004800d0b8e 0x402c800f0836 0x1c0058005049a) (w 0x4a002c7390003 0x9f41e240098002 0xe9c23d831500da 0x361c5834918ae)) (q (w 0x10dc032852d0a79 0x232c26a83a102ee 0x11ec18a880d001a 0xf1c62b83a7081e) (w 0x171c00183490716 0x234c33088d10d9e 0x2c4478007114a 0x14004847714f6))) (q (w 0x6ec4e340038002 0x1a94354840d1422 0x2da438e83a70a5a 0x54465834918ae) (w 0xc32687cf0876 0x1444780070012 0x2 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h15 h16 h28 h44 h60 h64 h76 h81 h91 h106 h127 h128 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u80 := (R u16 Z777 16)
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
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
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
  have good : Claims4 f s2080943 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3922 u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1064 85),(R u101 Z1890 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z183,Z4043,Z183,Z183⟩,Z1225,Z2054,(R u57 Z2915 57)⟩,⟨⟨(R u15 Z519 15),Z4150,(R u15 Z519 15),(R u15 Z519 15)⟩,Z1512,Z2339,(R Z3183 u190 190)⟩,⟨Z903,Z1727,(R Z2563 u178 178),Z3604⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3943,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1108 85),(R u101 Z1932 101),Z2777⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4079,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1288,Z2124,(R u121 Z2933 121)⟩,⟨(R (R Z670 u69 69) u79 79),Z1537,Z2370,(R (R u127 (R Z3262 u123 123) 127) u128 128)⟩,⟨(R Z934 u81 81),Z1773,(R Z2618 u179 179),Z3670⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3987,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1159 85),(R u101 Z1985 101),Z2812⟩,⟨⟨(R Z429 u137 137),Z4106,(R Z429 u137 137),(R Z429 u137 137)⟩,Z1340,Z2205,(R u57 Z2953 57)⟩,⟨(R u16 (R u15 Z733 15) 16),(R (R Z1575 u27 27) u63 63),Z2413,Z3415⟩,⟨Z989,Z1813,(R u60 Z2652 60),Z3813⟩⟩,⟨⟨⟨Z150,(R Z4023 u106 106),Z150,Z150⟩,Z1200,Z2030,Z2859⟩,⟨⟨Z475,Z4127,Z475,Z475⟩,(R u21 Z1449 21),(R u37 Z2287 37),(R u121 Z3137 121)⟩,⟨(R u16 Z794 16),(R (R Z1655 u80 80) u128 128),(R (R Z2485 u80 80) u128 128),Z3517⟩,⟨Z1026,Z1853,Z2676,Z3898⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3927 u76 76),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1077 21),(R u101 Z1896 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R Z192 u76 76),Z4065,(R Z192 u76 76),(R Z192 u76 76)⟩,Z1230,Z2058,(R u57 Z2919 57)⟩,⟨⟨(R u91 Z554 91),Z4158,(R u91 Z554 91),(R u91 Z554 91)⟩,Z1517,Z2343,(R Z3205 u128 128)⟩,⟨Z920,Z1735,Z2588,Z3635⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3948,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1112 85),(R u101 Z1937 101),Z2792⟩,⟨⟨(R u16 Z373 16),Z4083,(R u16 Z373 16),(R u16 Z373 16)⟩,Z1305,(R (R Z2140 u44 44) u170 170),(R u121 Z2941 121)⟩,⟨(R u16 Z684 16),Z1541,(R Z2377 u106 106),Z3319⟩,⟨Z946,Z1784,Z2630,Z3696⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3997,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1170 85),(R u101 Z1996 101),(R Z2830 u63 63)⟩,⟨⟨(R u65 Z446 65),Z4112,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u91 Z1384 91),(R Z2217 u123 123),(R u121 Z2977 121)⟩,⟨(R u16 (R u15 Z780 15) 16),(R u127 (R u91 Z1586 91) 127),(R u127 Z2425 127),Z3471⟩,⟨Z1002,Z1819,Z2657,Z3821⟩⟩,⟨⟨⟨Z157,Z4027,Z157,Z157⟩,Z1213,Z2042,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z480,Z4133,Z480,Z480⟩,(R u85 Z1475 85),(R u101 Z2310 101),(R u121 Z3150 121)⟩,⟨(R u16 Z803 16),(R u37 (R u1 Z1666 1) 37),(R u57 Z2490 57),Z3524⟩,⟨Z1039,Z1866,Z2683,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3931 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1083 21),(R u37 Z1906 37),Z2765⟩,⟨⟨Z284,Z4069,Z284,Z284⟩,(R u57 Z1245 57),(R u57 Z2074 57),(R u57 Z2924 57)⟩,⟨Z567,Z1521,Z2348,Z3209⟩,⟨Z924,Z1754,Z2592,Z3644⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3952,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1133 21),Z1957,Z2796⟩,⟨⟨(R Z403 u80 80),Z4088,(R Z403 u80 80),(R Z403 u80 80)⟩,(R (R Z1312 u28 28) u154 154),Z2170,(R (R u121 Z2945 121) u123 123)⟩,⟨(R Z721 u80 80),Z1545,(R u15 Z2386 15),Z3325⟩,⟨Z969,Z1791,(R Z2644 u123 123),Z3749⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4006,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1188,Z2011,Z2839⟩,⟨⟨Z460,(R Z4117 u106 106),Z460,Z460⟩,(R (R u91 Z1392 91) u123 123),(R Z2222 u123 123),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u16 (R u15 Z784 15) 16),Z1606,(R u16 Z2439 16),Z3493⟩,⟨(R (R Z1014 u28 28) u148 148),(R (R Z1839 u44 44) u164 164),(R u60 Z2661 60),Z3854⟩⟩,⟨⟨⟨Z161,Z4035,Z161,Z161⟩,Z1217,Z2046,Z2888⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4137,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,Z1496,(R u101 Z2320 101),Z3168⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 (R u65 Z1692 65) 101),Z2541,Z3553⟩,⟨(R u21 Z1046 21),Z1870,Z2692,Z3909⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3935 u76 76),Z35,Z35⟩,(R u85 Z1104 85),(R u37 Z1911 37),Z2770⟩,⟨⟨Z293,Z4073,Z293,Z293⟩,(R u121 Z1268 121),(R u121 Z2106 121),(R u57 Z2928 57)⟩,⟨Z650,Z1530,Z2358,(R u127 Z3257 127)⟩,⟨Z928,Z1765,Z2610,Z3663⟩⟩,⟨⟨⟨Z87,Z3957,Z87,Z87⟩,(R Z1154 u151 151),(R u37 Z1961 37),Z2802⟩,⟨⟨(R u1 Z408 1),Z4100,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1336,(R (R Z2193 u44 44) u171 171),(R u60 (R u57 Z2949 57) 60)⟩,⟨(R u16 (R u15 Z728 15) 16),Z1550,(R u15 Z2395 15),Z3353⟩,⟨(R u91 Z979 91),Z1800,Z2648,Z3769⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4019,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1194,Z2021,(R u127 Z2850 127)⟩,⟨⟨Z471,(R Z4122 u106 106),Z471,Z471⟩,(R u91 Z1425 91),Z2276,(R u57 Z3112 57)⟩,⟨(R u16 Z788 16),Z1634,Z2472,Z3500⟩,⟨Z1020,Z1845,(R u60 Z2665 60),Z3871⟩⟩,⟨⟨⟨Z174,(R Z4039 u106 106),Z174,Z174⟩,Z1221,Z2050,Z2908⟩,⟨⟨Z512,Z4143,Z512,Z512⟩,Z1506,Z2330,(R (R Z3179 u64 64) u190 190)⟩,⟨Z897,Z1712,Z2553,Z3599⟩,⟨(R u21 Z1057 21),(R u37 Z1879 37),(R Z2698 u124 124),Z3914⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3923 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1066 85),(R u101 Z1891 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z186,Z4044,Z186,Z186⟩,Z1226,Z2055,(R u57 Z2916 57)⟩,⟨⟨Z521,Z4152,Z521,Z521⟩,Z1513,Z2340,(R (R Z3184 u64 64) u190 190)⟩,⟨Z904,Z1729,(R Z2565 u178 178),Z3610⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3944,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1109 85),(R u101 Z1933 101),Z2778⟩,⟨⟨(R u16 Z364 16),Z4080,(R u16 Z364 16),(R u16 Z364 16)⟩,Z1293,Z2126,(R u121 Z2934 121)⟩,⟨Z671,Z1538,Z2371,(R u127 (R Z3263 u123 123) 127)⟩,⟨Z936,Z1774,(R Z2619 u179 179),Z3689⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3990,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1166 85),(R u101 Z1986 101),Z2813⟩,⟨⟨(R u65 Z434 65),Z4107,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u91 Z1372 91),Z2209,(R u57 Z2954 57)⟩,⟨(R u16 (R u15 Z734 15) 16),(R u91 Z1580 91),(R u127 Z2414 127),Z3417⟩,⟨Z990,Z1814,Z2653,Z3816⟩⟩,⟨⟨⟨Z151,Z4024,Z151,Z151⟩,Z1201,Z2031,Z2863⟩,⟨⟨Z477,Z4128,Z477,Z477⟩,(R u21 Z1452 21),(R u37 Z2290 37),(R u121 Z3138 121)⟩,⟨(R u16 Z795 16),(R (R Z1656 u80 80) u128 128),(R (R Z2486 u80 80) u128 128),Z3519⟩,⟨Z1036,Z1854,Z2677,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3928 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1078 21),(R u101 Z1898 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R Z193 u76 76),Z4066,(R Z193 u76 76),(R Z193 u76 76)⟩,Z1231,Z2064,(R u57 Z2921 57)⟩,⟨⟨(R u91 Z558 91),Z4163,(R u91 Z558 91),(R u91 Z558 91)⟩,Z1518,Z2345,(R Z3206 u128 128)⟩,⟨Z921,Z1737,Z2589,Z3637⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3949,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1128,(R u101 Z1938 101),Z2793⟩,⟨⟨(R Z376 u136 136),Z4084,(R Z376 u136 136),(R Z376 u136 136)⟩,(R (R Z1309 u28 28) u154 154),(R (R Z2141 u44 44) u170 170),(R u121 Z2942 121)⟩,⟨(R Z718 u80 80),Z1542,(R Z2380 u106 106),Z3321⟩,⟨(R Z957 u27 27),Z1785,Z2639,Z3742⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3999,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1171 85),(R u101 Z1998 101),(R Z2832 u63 63)⟩,⟨⟨(R u65 Z447 65),(R Z4114 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R u91 Z1389 91) u123 123),(R Z2219 u123 123),(R u121 Z2979 121)⟩,⟨(R u16 (R u15 Z781 15) 16),(R u127 Z1588 127),(R Z2430 u79 79),Z3475⟩,⟨Z1005,Z1822,(R u60 Z2658 60),Z3823⟩⟩,⟨⟨⟨Z158,Z4028,Z158,Z158⟩,Z1214,Z2043,(R Z2882 u184 184)⟩,⟨⟨Z481,Z4134,Z481,Z481⟩,(R u85 Z1481 85),(R u101 Z2311 101),Z3158⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 (R u1 Z1672 1) 37),Z2511,Z3525⟩,⟨Z1040,Z1867,Z2685,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3932 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1085 21),(R u37 Z1907 37),Z2766⟩,⟨⟨Z287,Z4070,Z287,Z287⟩,(R u57 Z1254 57),(R u57 Z2076 57),(R u57 Z2925 57)⟩,⟨(R u16 Z570 16),Z1524,Z2351,(R Z3210 u128 128)⟩,⟨Z925,Z1757,Z2593,Z3645⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3953,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1140 21),Z1958,Z2797⟩,⟨⟨(R Z404 u80 80),Z4090,(R Z404 u80 80),(R Z404 u80 80)⟩,(R (R Z1314 u28 28) u154 154),Z2188,Z2946⟩,⟨Z722,Z1546,Z2387,Z3327⟩,⟨(R u91 Z970 91),Z1796,(R Z2645 u123 123),Z3756⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4009,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1189,Z2016,(R u127 Z2840 127)⟩,⟨⟨Z463,(R Z4118 u106 106),Z463,Z463⟩,(R (R u91 Z1393 91) u123 123),Z2254,(R u57 Z3013 57)⟩,⟨(R u16 (R u15 Z785 15) 16),(R u16 Z1609 16),(R u16 Z2444 16),Z3495⟩,⟨(R (R Z1015 u28 28) u148 148),(R (R Z1842 u44 44) u164 164),(R u60 Z2662 60),Z3866⟩⟩,⟨⟨⟨Z163,Z4036,Z163,Z163⟩,Z1218,Z2047,Z2889⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4139,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,Z1500,(R u101 Z2322 101),Z3175⟩,⟨Z883,(R u101 (R u65 Z1698 65) 101),Z2547,Z3559⟩,⟨(R u21 Z1048 21),(R u37 Z1873 37),(R Z2694 u124 124),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z3936 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1105 85),(R u37 Z1912 37),Z2771⟩,⟨⟨(R Z296 u69 69),Z4074,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u121 (R u91 Z1274 91) 121),(R u121 Z2109 121),(R (R u57 Z2929 57) u185 185)⟩,⟨Z651,Z1532,Z2359,(R (R u127 (R Z3258 u123 123) 127) u128 128)⟩,⟨Z929,Z1770,Z2613,Z3665⟩⟩,⟨⟨⟨Z88,Z3959,Z88,Z88⟩,(R u85 Z1156 85),(R u37 Z1969 37),Z2803⟩,⟨⟨(R u1 Z411 1),(R Z4103 u106 106),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1337,(R (R Z2194 u44 44) u171 171),(R u60 (R u57 Z2950 57) 60)⟩,⟨(R u16 (R u15 Z729 15) 16),Z1553,(R u15 Z2400 15),Z3359⟩,⟨(R u91 Z980 91),Z1801,(R u60 Z2649 60),Z3773⟩⟩,⟨⟨⟨Z141,Z4020,Z141,Z141⟩,Z1195,Z2023,Z2851⟩,⟨⟨Z472,Z4124,Z472,Z472⟩,Z1431,(R u37 Z2278 37),(R u57 Z3124 57)⟩,⟨(R u16 Z789 16),Z1643,(R Z2482 u128 128),Z3501⟩,⟨Z1021,Z1846,Z2666,Z3872⟩⟩,⟨⟨⟨Z177,Z4040,Z177,Z177⟩,Z1222,Z2051,(R Z2909 u128 128)⟩,⟨⟨(R u15 Z513 15),Z4144,(R u15 Z513 15),(R u15 Z513 15)⟩,Z1507,Z2332,(R (R Z3180 u64 64) u190 190)⟩,⟨Z898,Z1723,Z2557,Z3601⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1885 37),(R Z2699 u124 124),Z3916⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3925 u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1894 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R Z189 u76 76),Z4046,(R Z189 u76 76),(R Z189 u76 76)⟩,Z1227,Z2056,(R u57 Z2917 57)⟩,⟨⟨(R u15 Z525 15),Z4154,(R u15 Z525 15),(R u15 Z525 15)⟩,Z1515,Z2341,Z3193⟩,⟨Z906,Z1732,(R Z2567 u178 178),Z3613⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3946,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1110 85),(R u101 Z1934 101),Z2790⟩,⟨⟨(R u16 Z370 16),(R Z4081 u106 106),(R u16 Z370 16),(R u16 Z370 16)⟩,Z1294,Z2135,(R u121 Z2939 121)⟩,⟨Z677,Z1539,Z2375,Z3317⟩,⟨Z942,Z1775,Z2626,Z3690⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3993,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1167 85),(R u101 Z1987 101),Z2816⟩,⟨⟨(R u65 Z441 65),Z4108,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u91 Z1373 91),Z2211,(R u57 Z2955 57)⟩,⟨(R u16 (R u15 Z778 15) 16),(R u127 Z1583 127),(R u127 Z2416 127),Z3418⟩,⟨Z992,Z1817,(R u60 Z2655 60),Z3817⟩⟩,⟨⟨⟨Z155,Z4025,Z155,Z155⟩,Z1202,Z2033,Z2875⟩,⟨⟨Z478,Z4129,Z478,Z478⟩,(R u21 Z1456 21),(R Z2299 u173 173),(R u127 (R u121 Z3143 121) 127)⟩,⟨(R u16 Z796 16),(R (R Z1657 u80 80) u128 128),(R (R Z2487 u80 80) u128 128),Z3521⟩,⟨Z1037,Z1857,Z2679,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3929 u76 76) u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1080 21),(R u101 (R Z1904 u69 69) 101),Z2753⟩,⟨⟨(R Z269 u5 5),Z4067,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1235,(R u57 Z2067 57),(R u57 Z2922 57)⟩,⟨(R (R Z560 u76 76) u79 79),Z1519,Z2346,(R Z3207 u128 128)⟩,⟨Z922,Z1750,Z2590,Z3639⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3950 u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1129,(R u101 Z1939 101),Z2794⟩,⟨⟨(R Z400 u80 80),Z4085,(R Z400 u80 80),(R Z400 u80 80)⟩,(R (R Z1310 u28 28) u154 154),(R Z2142 u170 170),(R u121 Z2943 121)⟩,⟨(R Z719 u80 80),Z1543,Z2382,Z3322⟩,⟨(R Z962 u27 27),Z1787,(R Z2641 u123 123),Z3745⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4001,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1182,(R u101 Z2000 101),(R u127 Z2837 127)⟩,⟨⟨(R u65 Z450 65),(R Z4115 u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R u91 Z1390 91) u123 123),(R Z2220 u123 123),(R u121 Z2981 121)⟩,⟨(R u16 (R u15 Z782 15) 16),(R u127 (R u91 Z1592 91) 127),Z2435,Z3488⟩,⟨(R (R Z1011 u28 28) u148 148),Z1825,Z2659,Z3824⟩⟩,⟨⟨⟨Z159,Z4030,Z159,Z159⟩,Z1215,Z2044,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z491,Z4135,Z491,Z491⟩,(R u85 Z1482 85),(R u101 Z2313 101),Z3166⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 (R u1 Z1677 1) 37),(R u121 Z2516 121),Z3545⟩,⟨Z1041,Z1868,Z2686,(R Z3907 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3933 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1102 u150 150),(R u37 Z1908 37),Z2767⟩,⟨⟨Z288,Z4071,Z288,Z288⟩,(R Z1256 u27 27),(R u57 Z2080 57),(R u57 Z2926 57)⟩,⟨(R u16 Z576 16),Z1527,Z2353,(R u127 Z3252 127)⟩,⟨Z926,(R Z1760 u106 106),Z2594,Z3651⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3954,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1142 21),(R u37 Z1959 37),Z2798⟩,⟨⟨(R Z405 u80 80),Z4093,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1325,(R (R Z2191 u44 44) u171 171),(R u60 (R u57 Z2947 57) 60)⟩,⟨(R Z723 u80 80),Z1547,(R u15 Z2389 15),Z3328⟩,⟨(R u91 Z971 91),Z1797,(R Z2646 u123 123),Z3765⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4013,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1191,Z2017,(R u127 Z2841 127)⟩,⟨⟨Z466,(R Z4119 u106 106),Z466,Z466⟩,(R u91 Z1421 91),(R (R (R Z2273 u76 76) u106 106) u124 124),Z3105⟩,⟨(R u16 (R u15 Z786 15) 16),(R u16 Z1620 16),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3496⟩,⟨Z1016,(R (R Z1843 u44 44) u164 164),Z2663,Z3868⟩⟩,⟨⟨⟨Z164,Z4037,Z164,Z164⟩,Z1219,Z2048,(R Z2906 u128 128)⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4141,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,Z1501,Z2325,Z3176⟩,⟨Z894,(R u101 (R u65 Z1703 65) 101),Z2548,Z3560⟩,⟨(R u21 Z1049 21),(R u37 Z1875 37),(R Z2695 u124 124),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z3938 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1106 85),(R u37 Z1913 37),Z2774⟩,⟨⟨(R u15 Z308 15),Z4075,(R u15 Z308 15),(R u15 Z308 15)⟩,(R u121 (R u91 Z1277 91) 121),(R Z2112 u106 106),(R u121 Z2931 121)⟩,⟨Z654,Z1533,Z2365,(R (R u127 (R Z3259 u123 123) 127) u128 128)⟩,⟨(R Z930 u81 81),Z1771,(R Z2615 u179 179),Z3666⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3981,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1157 85),(R u37 Z1970 37),Z2804⟩,⟨⟨(R u1 Z414 1),Z4104,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1338,(R (R Z2195 u44 44) u171 171),(R u57 Z2951 57)⟩,⟨(R u16 (R u15 Z730 15) 16),(R u15 Z1556 15),Z2409,Z3375⟩,⟨(R u91 Z982 91),Z1808,Z2650,Z3774⟩⟩,⟨⟨⟨Z147,Z4021,Z147,Z147⟩,Z1197,Z2025,(R u127 Z2852 127)⟩,⟨⟨Z473,Z4125,Z473,Z473⟩,(R (R Z1446 u76 76) u124 124),(R u37 Z2284 37),(R Z3129 u63 63)⟩,⟨(R u16 Z790 16),(R Z1653 u80 80),(R Z2483 u80 80),Z3505⟩,⟨Z1022,Z1848,(R u60 Z2667 60),(R Z3895 u76 76)⟩⟩,⟨⟨⟨Z179,Z4041,Z179,Z179⟩,Z1223,Z2052,(R Z2910 u128 128)⟩,⟨⟨Z516,Z4146,Z516,Z516⟩,Z1510,Z2335,(R (R Z3181 u64 64) u190 190)⟩,⟨Z899,Z1724,Z2560,Z3602⟩,⟨(R u85 Z1060 85),(R u37 (R Z1888 u5 5) 37),(R u37 (R u21 Z2710 21) 37),(R Z3918 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z3926 u76 76),(R u1 Z10 1),(R u1 Z10 1)⟩,Z1076,(R u101 Z1895 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z191 u76 76),Z4048,(R Z191 u76 76),(R Z191 u76 76)⟩,Z1228,Z2057,(R u57 Z2918 57)⟩,⟨⟨(R u15 Z530 15),Z4155,(R u15 Z530 15),(R u15 Z530 15)⟩,Z1516,Z2342,Z3204⟩,⟨Z908,Z1734,Z2574,Z3632⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3947,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1111 85),(R u101 Z1936 101),Z2791⟩,⟨⟨(R u16 Z371 16),(R Z4082 u106 106),(R u16 Z371 16),(R u16 Z371 16)⟩,Z1296,(R (R Z2138 u44 44) u170 170),(R u121 Z2940 121)⟩,⟨(R u16 Z683 16),Z1540,(R Z2376 u106 106),Z3318⟩,⟨Z943,Z1782,Z2627,Z3691⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3995 u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1168 85),(R u101 Z1995 101),(R Z2827 u63 63)⟩,⟨⟨(R u65 Z443 65),Z4110,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u91 Z1375 91),Z2214,(R u57 Z2956 57)⟩,⟨(R u16 (R u15 Z779 15) 16),(R u91 Z1584 91),(R u127 Z2420 127),Z3420⟩,⟨Z1001,Z1818,(R u60 Z2656 60),Z3820⟩⟩,⟨⟨⟨Z156,Z4026,Z156,Z156⟩,Z1206,Z2035,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z479,Z4131,Z479,Z479⟩,(R Z1470 u157 157),(R u101 Z2304 101),(R u127 (R u121 Z3144 121) 127)⟩,⟨(R u16 Z797 16),(R (R Z1658 u80 80) u128 128),Z2488,Z3522⟩,⟨Z1038,Z1865,Z2680,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3930 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1081 21),Z1905,Z2764⟩,⟨⟨(R Z272 u5 5),(R Z4068 u106 106),(R Z272 u5 5),(R Z272 u5 5)⟩,(R u57 Z1242 57),(R u57 Z2070 57),(R u57 Z2923 57)⟩,⟨(R u16 Z566 16),Z1520,Z2347,(R Z3208 u128 128)⟩,⟨Z923,Z1751,Z2591,Z3641⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3951,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1130 21),(R u101 Z1941 101),Z2795⟩,⟨⟨(R Z401 u80 80),Z4086,(R Z401 u80 80),(R Z401 u80 80)⟩,(R (R Z1311 u28 28) u154 154),(R (R Z2143 u44 44) u170 170),(R u121 Z2944 121)⟩,⟨(R Z720 u80 80),Z1544,Z2383,Z3323⟩,⟨(R u91 Z967 91),Z1788,(R Z2642 u123 123),Z3746⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4003,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1187,Z2009,Z2838⟩,⟨⟨Z459,(R Z4116 u106 106),Z459,Z459⟩,(R (R u91 Z1391 91) u123 123),(R Z2221 u123 123),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u16 (R u15 Z783 15) 16),(R u127 (R u91 Z1597 91) 127),Z2437,Z3491⟩,⟨(R (R Z1013 u28 28) u148 148),Z1831,Z2660,Z3825⟩⟩,⟨⟨⟨Z160,Z4032,Z160,Z160⟩,Z1216,Z2045,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z502,Z4136,Z502,Z502⟩,(R u85 Z1487 85),(R u101 Z2317 101),Z3167⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 (R u1 Z1678 1) 37),(R Z2537 u81 81),Z3547⟩,⟨(R u21 Z1044 21),Z1869,Z2689,Z3908⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R Z3934 u76 76),(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u85 Z1103 85),(R u37 Z1910 37),Z2768⟩,⟨⟨Z291,Z4072,Z291,Z291⟩,(R u121 (R u91 Z1265 91) 121),(R u121 Z2102 121),(R u57 Z2927 57)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1529,Z2354,(R u127 Z3253 127)⟩,⟨Z927,(R Z1762 u106 106),Z2606,Z3661⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3955,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1144 21),(R u37 Z1960 37),Z2799⟩,⟨⟨Z406,Z4096,Z406,Z406⟩,Z1335,(R (R Z2192 u44 44) u171 171),(R u60 (R u57 Z2948 57) 60)⟩,⟨(R u16 (R u15 Z725 15) 16),Z1548,(R u15 Z2391 15),Z3351⟩,⟨Z972,Z1799,Z2647,Z3767⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4017,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1193,Z2019,(R u127 Z2849 127)⟩,⟨⟨Z469,(R Z4120 u106 106),Z469,Z469⟩,(R u91 Z1422 91),(R (R (R Z2275 u76 76) u106 106) u124 124),(R u57 Z3111 57)⟩,⟨(R u16 (R u15 Z787 15) 16),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2462,Z3498⟩,⟨Z1019,(R (R Z1844 u44 44) u164 164),(R u60 Z2664 60),Z3870⟩⟩,⟨⟨⟨Z173,Z4038,Z173,Z173⟩,Z1220,Z2049,(R Z2907 u128 128)⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4142,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,Z1504,Z2329,Z3178⟩,⟨Z896,(R u101 (R u65 Z1704 65) 101),Z2551,Z3598⟩,⟨(R u21 Z1050 21),(R u37 Z1876 37),(R Z2697 u124 124),Z3912⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3941,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1107 85),(R u37 Z1914 37),Z2776⟩,⟨⟨Z336,Z4077,Z336,Z336⟩,(R u121 Z1280 121),Z2122,(R u121 Z2932 121)⟩,⟨(R (R Z666 u69 69) u79 79),Z1536,Z2369,(R (R u127 (R Z3260 u123 123) 127) u128 128)⟩,⟨(R Z932 u81 81),Z1772,(R Z2616 u179 179),Z3668⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3983,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1158 85),(R u37 Z1972 37),Z2806⟩,⟨⟨(R u1 Z420 1),Z4105,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1339,Z2203,(R u57 Z2952 57)⟩,⟨(R u16 (R u15 Z731 15) 16),(R u15 Z1561 15),(R u127 Z2411 127),Z3412⟩,⟨(R Z985 u81 81),Z1811,Z2651,Z3810⟩⟩,⟨⟨⟨Z149,Z4022,Z149,Z149⟩,Z1199,Z2028,Z2855⟩,⟨⟨Z474,Z4126,Z474,Z474⟩,Z1447,(R u37 Z2285 37),(R u127 (R u121 Z3132 121) 127)⟩,⟨(R u16 Z793 16),(R Z1654 u128 128),(R (R Z2484 u80 80) u128 128),Z3506⟩,⟨Z1023,Z1849,Z2674,Z3896⟩⟩,⟨⟨⟨Z180,Z4042,Z180,Z180⟩,Z1224,Z2053,(R Z2911 u128 128)⟩,⟨⟨(R u15 Z517 15),Z4148,(R u15 Z517 15),(R u15 Z517 15)⟩,Z1511,Z2336,(R (R Z3182 u64 64) u190 190)⟩,⟨Z901,Z1726,(R Z2562 u178 178),Z3603⟩,⟨(R u85 Z1062 85),(R u101 Z1889 101),(R u37 (R u21 Z2716 21) 37),(R Z3920 u76 76)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
