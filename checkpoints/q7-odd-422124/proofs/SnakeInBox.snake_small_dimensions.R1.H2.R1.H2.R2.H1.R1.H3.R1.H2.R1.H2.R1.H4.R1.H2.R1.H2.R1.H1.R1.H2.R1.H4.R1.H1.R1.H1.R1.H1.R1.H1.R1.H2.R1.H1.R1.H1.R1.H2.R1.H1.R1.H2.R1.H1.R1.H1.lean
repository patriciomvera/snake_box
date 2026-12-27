import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2751070 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 138550545711156) (lf 548869) (lf 548869)) (lf 1368103) (lf 114912858284177) (lf 14093884496544902529118)) (node (lf 95117487743109) (lf 3959873587) (lf 53332555702301) (lf 3424567)) (node (lf 87421443301523) (lf 1135011022429913244) (lf 843875) (lf 3539303)) (node (lf 1302559) (lf 14027399367) (lf 8855513644349823500462) (lf 131951596797976))) (node (node (node (lf 1409359877) (lf 15435874371) (lf 1409359877) (lf 1409359877)) (lf 19864535048) (lf 1794259) (lf 3416479)) (node (lf 10035389081661512728584) (lf 846776247694688404) (lf 1826911) (lf 3211591)) (node (lf 48929945346057) (lf 2621500) (lf 1071983720075411622) (lf 3252619)) (node (lf 18144022470681) (lf 6241787981) (lf 974899) (lf 138548935098396))) (node (node (node (lf 4765048839) (lf 138551887888456) (lf 4765048839) (lf 4765048839)) (lf 4094009381) (lf 14899888278) (lf 3424537)) (node (lf 1220629) (lf 12215287960) (lf 140202833862863) (lf 3342673)) (node (lf 32437673631771) (lf 5167980613) (lf 7584194637) (lf 3506559)) (node (lf 88521357631641) (lf 5436465223) (lf 7986798647) (lf 12080021539))) (node (node (node (lf 1677860873) (lf 16913358972) (lf 1677860873) (lf 1677860873)) (lf 12819243183) (lf 14832853147) (lf 3522857)) (node (lf 99516071190661) (lf 4094074925) (lf 12986944728738600517712) (lf 3440993)) (node (lf 85837127663781805736230924) (lf 13490512007) (lf 69826572574767) (lf 131951059927056)) (node (lf 1351843) (lf 8781650092566125265038) (lf 1711436586065690684) (lf 1925283)))) (node (node (node (node (lf 1106053) (lf 109963377180726) (lf 1106053) (lf 1106053)) (lf 3691307015) (lf 123709085556937) (lf 140204511576254)) (node (lf 95118293049477) (lf 12148170899) (lf 8389369885) (lf 3359035)) (node (lf 10268893319) (lf 140200551866551) (lf 195720318304292) (lf 3244399)) (node (lf 88521357615255) (lf 647235) (lf 62129856946257) (lf 10469269532))) (node (node (node (lf 2483200005) (lf 1597547) (lf 2483200005) (lf 2483200005)) (lf 10994736881380318609442) (lf 5973254165) (lf 3383707)) (node (lf 7674638256168252850316) (lf 1396146124410372118) (lf 53332689936415) (lf 3408201)) (node (lf 10330573015638421454868) (lf 21475328032) (lf 16108011720) (lf 3375485)) (node (lf 2214846481) (lf 7315628109) (lf 811091) (lf 98966650126366))) (node (node (node (lf 11208351879) (lf 15772418144) (lf 11208351879) (lf 11208351879)) (lf 11068532865973856010252) (lf 6510288969) (lf 3293467)) (node (lf 29139004497941) (lf 11585104750433446281242) (lf 14967070879) (lf 3473749)) (node (lf 102815008792731) (lf 630853) (lf 8389500973) (lf 86871082516496)) (node (lf 123705863954585) (lf 7449731143) (lf 8389615675) (lf 548899))) (node (node (node (lf 79791760533807327459983364) (lf 139654083887216) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 16040452263) (lf 9224371956933029675162) (lf 3260715)) (node (lf 810733704834072708) (lf 8389107757) (lf 12986944727638820388896) (lf 3539297)) (node (lf 121506572230805) (lf 8486430125394151096454) (lf 110620845065368920025317422) (lf 86871619387416)) (node (lf 1351717) (lf 44535523123217) (lf 139104127525053) (lf 16912769148)))) (node (node (node (node (lf 1204359) (lf 15772074038) (lf 1204359) (lf 1204359)) (lf 56628540137479) (lf 132505178579089) (lf 3187075)) (node (lf 9961593105863934074886) (lf 1387141674136125476) (lf 139103053766813) (lf 3350935)) (node (lf 10671546503) (lf 140200551833759) (lf 61029808136231) (lf 3408241)) (node (lf 122606218076311) (lf 1679555) (lf 202317723697232) (lf 10469531676))) (node (node (node (lf 13221666949) (lf 16913031292) (lf 13221666949) (lf 13221666949)) (lf 1925293) (lf 1531272257321074708) (lf 3211535)) (node (lf 82814444134824463330082835) (lf 1396180759362191382) (lf 12913153249393756454942) (lf 3539273)) (node (lf 10268893333) (lf 680003) (lf 876643) (lf 3473789)) (node (lf 53328528777241) (lf 14027432077) (lf 2056419) (lf 109961766567966))) (node (node (node (lf 13356032135) (lf 15435915366) (lf 13356032135) (lf 13356032135)) (lf 11611185293) (lf 1549291054346862616) (lf 3522847)) (node (lf 3556974613) (lf 12819325083) (lf 17114587295) (lf 3359067)) (node (lf 837756402579759250) (lf 112163408068740) (lf 132507057627309) (lf 100065222246416)) (node (lf 123705863938193) (lf 16040730831) (lf 16980599003) (lf 13422362659))) (node (node (lf 84122371432581) (lf 132503030849681) (lf 53332555816989) (lf 3375413)) (node (lf 30238247673875) (lf 103916399665309) (lf 123709890896033) (lf 3457381)) (node (lf 103914654638221) (lf 48933703852041) (lf 132507192058063) (lf 100065759117336)) (node (lf 434213) (lf 62127843418185) (lf 1139548160517701820) (lf 12080144436)))) (node (node (node (node (lf 1597587) (lf 13422362691) (lf 1597587) (lf 1597587)) (lf 1035923583015338118) (lf 8855378520966094717072) (lf 3260675)) (node (lf 113811198713999) (lf 1387141674136010772) (lf 139103053652125) (lf 3473729)) (node (lf 1253401) (lf 1144019321196298398) (lf 13208400242012120989734) (lf 3506545)) (node (lf 8191210140627843104918) (lf 1794243) (lf 1085498367919390896) (lf 126454307012636))) (node (node (node (lf 2617319431) (lf 126457259802696) (lf 2617319431) (lf 2617319431)) (lf 1532067) (lf 14967005335) (lf 3178773)) (node (lf 10403111059) (lf 855784546461073558) (lf 123710025195679) (lf 3260747)) (node (lf 10805780617) (lf 1728707) (lf 1925347) (lf 3383707)) (node (lf 53328528744465) (lf 14832738445) (lf 1728691) (lf 15771877406))) (node (node (node (lf 4899020807) (lf 139653412798566) (lf 4899020807) (lf 4899020807)) (lf 15906218125) (lf 8255152219) (lf 3408169)) (node (lf 86321931657363) (lf 1548349) (lf 53332690051153) (lf 3211615)) (node (lf 981886983952621714) (lf 12027628456416746422278) (lf 69826572574823) (lf 123154966773776)) (node (lf 303139) (lf 13893165199) (lf 2072701) (lf 15435874339))) (node (node (lf 900803497552822404) (lf 1466419) (lf 6510321741) (lf 3506485)) (node (lf 30238650327059) (lf 139100905971885) (lf 1013431976714698912) (lf 3408231)) (node (lf 8117414157133615939732) (lf 12101460469257547055112) (lf 140203773452495) (lf 123155503644696)) (node (lf 99517413499013) (lf 62127843385361) (lf 1720444884832141422) (lf 126455917625396))))) (node (node (node (node (node (lf 548871) (lf 139650057355316) (lf 548871) (lf 548871)) (lf 3691372583) (lf 132506252353743) (lf 140203773386943)) (node (lf 112709673787525) (lf 3691405331) (lf 68725987057693) (lf 3473719)) (node (lf 10268893331) (lf 1135011022429847708) (lf 1053968771877191842) (lf 3178861)) (node (lf 18144022454295) (lf 13490512009) (lf 9372026984762365821102) (lf 138548666662936))) (node (node (node (lf 2483101701) (lf 15436636262) (lf 2483101701) (lf 2483101701)) (lf 19864518664) (lf 1728659) (lf 3449251)) (node (lf 6493974569610265067656) (lf 1499191) (lf 69825498701915) (lf 3227975)) (node (lf 48929945329673) (lf 21475328032) (lf 1974503) (lf 3449251)) (node (lf 2214846493) (lf 7315529805) (lf 1007715) (lf 139648446742556))) (node (node (node (lf 9597689991) (lf 139651399532616) (lf 9597689991) (lf 9597689991)) (lf 7315234853) (lf 14094483606) (lf 3473689)) (node (lf 29138736029715) (lf 1531963) (lf 123710025097375) (lf 3375445)) (node (lf 50029859676187) (lf 598085) (lf 7584194605) (lf 3539327)) (node (lf 88521357631633) (lf 6376005711) (lf 2056315) (lf 12080930868))) (node (node (node (lf 40133852274697) (lf 17046683755) (lf 40133852274697) (lf 40133852274697)) (lf 11879702671) (lf 14967070875) (lf 3162411)) (node (lf 99516339626117) (lf 4094074909) (lf 12986944728738600517664) (lf 3473761)) (node (lf 103914654638235) (lf 15503843527) (lf 62129856700463) (lf 138548129792016)) (node (lf 1368227) (lf 1712209) (lf 1711436586065559612) (lf 16107044899)))) (node (node (node (node (lf 1204357) (lf 123157516910646) (lf 1204357) (lf 1204357)) (lf 6912663591) (lf 114912724066449) (lf 140203706269886)) (node (lf 112710479093893) (lf 6863008549520194945170) (lf 105181121531399715726917660) (lf 3391803)) (node (lf 12282175639) (lf 140200551866527) (lf 195719646969892) (lf 3285391)) (node (lf 122606352326811) (lf 745551) (lf 1657386792662171728) (lf 10940022812))) (node (node (node (lf 4630683653) (lf 16107044931) (lf 4630683653) (lf 4630683653)) (lf 1433773) (lf 6241689621) (lf 3178761)) (node (lf 7674638256168252850312) (lf 1396180759362289702) (lf 69825498701855) (lf 3424585)) (node (lf 10330573011789929414664) (lf 1597507) (lf 1925227) (lf 3391869)) (node (lf 53328528793617) (lf 7315496973) (lf 811059) (lf 100066161770526))) (node (node (node (lf 13355835527) (lf 131956428636256) (lf 13355835527) (lf 13355835527)) (lf 11879686309) (lf 6510288921) (lf 3440925)) (node (lf 1946361877) (lf 12819341499) (lf 140202699612319) (lf 3490133)) (node (lf 120407194837147) (lf 565253) (lf 110016824881924623630434348) (lf 9663963152)) (node (lf 123705863954577) (lf 7449862223) (lf 8523833435) (lf 1597475))) (node (node (node (lf 84122371432583) (lf 139654889193596) (lf 84122371432583) (lf 84122371432583)) (lf 12819226767) (lf 1810525) (lf 3309867)) (node (lf 810733705035423876) (lf 8389107741) (lf 123710025212113) (lf 3375461)) (node (lf 121506572230797) (lf 1646665) (lf 110621361578709332567638062) (lf 10200834072)) (node (lf 3557138469) (lf 62128917192783) (lf 139105000063196) (lf 17046683683)))) (node (node (node (node (lf 1335431) (lf 131953610063926) (lf 1335431) (lf 1335431)) (lf 88859811120685952352403462) (lf 132506252353737) (lf 3195139)) (node (lf 87420906365063) (lf 1387141674136125460) (lf 139103322218701) (lf 3375425)) (node (lf 12282224791) (lf 140200551768223) (lf 13208400242012121219142) (lf 3441009)) (node (lf 105014032031887) (lf 1794253) (lf 16175194349) (lf 13087506460))) (node (node (node (lf 7231862348606289805445) (lf 17046683715) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1433763) (lf 1531274456344330260) (lf 3522833)) (node (lf 10134659219) (lf 12282388631) (lf 12913288357382577569822) (lf 3162443)) (node (lf 10805780631) (lf 811075) (lf 1007723) (lf 3506557)) (node (lf 2214830097) (lf 14832738501) (lf 2056403) (lf 123155906297886))) (node (node (node (lf 1122313) (lf 15772467302) (lf 1122313) (lf 1122313)) (lf 15906218149) (lf 1794139) (lf 3211553)) (node (lf 3557007381) (lf 12550824091) (lf 140202699514015) (lf 3391835)) (node (lf 981871590655615122) (lf 1630279) (lf 139104127393965) (lf 9664225296)) (node (lf 123705863905425) (lf 14027448463) (lf 16980598971) (lf 13423108168))) (node (node (lf 110510650499205) (lf 132503030833297) (lf 8389369947) (lf 3391797)) (node (lf 17044108140551) (lf 139100906021045) (lf 123709958095056) (lf 3506533)) (node (lf 121508719763613) (lf 12101460473106039095364) (lf 140203907735759) (lf 10201096216)) (node (lf 303109) (lf 62128917192781) (lf 139104060407996) (lf 13087703092)))) (node (node (node (node (lf 873787397950718084) (lf 13423370312) (lf 873787397950718084) (lf 873787397950718084)) (lf 2617548809) (lf 1728595) (lf 3293443)) (node (lf 113810124955783) (lf 12685058227) (lf 1135030266232520908) (lf 3506497)) (node (lf 18143619768341) (lf 1144019321196232862) (lf 108203214782563297027211302) (lf 3539313)) (node (lf 8191210140627843104910) (lf 1053962173398220994) (lf 1007735) (lf 10469859356))) (node (node (node (lf 4764803079) (lf 13422649416) (lf 4764803079) (lf 4764803079)) (lf 1925307) (lf 14161600663) (lf 3277079)) (node (lf 12013723795) (lf 1499317) (lf 15101321423) (lf 3293515)) (node (lf 720660063086346376) (lf 1859779) (lf 2056427) (lf 3408255)) (node (lf 6509830169) (lf 15906480269) (lf 137454121795762) (lf 131951999451166))) (node (node (node (lf 1677795333) (lf 16107044971) (lf 1677795333) (lf 1677795333)) (lf 8707709976289488437388) (lf 104576584825608357357961242) (lf 3424553)) (node (lf 99516339626131) (lf 4094124085) (lf 53332690051105) (lf 3318163)) (node (lf 1286173) (lf 12027736546106338197510) (lf 62129856897103) (lf 126453501706256)) (node (lf 319523) (lf 16040845519) (lf 68727732019261) (lf 15436374118))) (node (node (lf 1155085) (lf 3691421747) (lf 8389402717) (lf 3522869)) (node (lf 30238650327047) (lf 139100905971869) (lf 123709957996704) (lf 3424615)) (node (lf 8117414157133615939724) (lf 12101460473106039095304) (lf 140203773452463) (lf 126454038577176)) (node (lf 98967590576290) (lf 62128917192721) (lf 1720444884832141406) (lf 12080472116))))) (node (node (node (node (node (lf 548883) (lf 12214362166) (lf 548883) (lf 548883)) (lf 3154436103) (lf 123709085573265) (lf 140204511707358)) (node (lf 95118293082253) (lf 12282405043) (lf 8389369933) (lf 3506487)) (node (lf 87421443301511) (lf 1135011022027194524) (lf 7315431461) (lf 3309933)) (node (lf 10551960966121102983190) (lf 936859236700815496) (lf 9372022478413690945710) (lf 139648178307096))) (node (node (node (lf 4630585349) (lf 876611) (lf 4630585349) (lf 4630585349)) (lf 483373) (lf 6241853509) (lf 3514795)) (node (lf 7674566190327676371080) (lf 30239992635415) (lf 53332690034719) (lf 3342663)) (node (lf 48930482233353) (lf 21475328032) (lf 1892553) (lf 3187075)) (node (lf 18144022437905) (lf 6241755205) (lf 1007699) (lf 10603487262))) (node (node (node (lf 10134560903) (lf 126458870415456) (lf 10134560903) (lf 10134560903)) (lf 7315365933) (lf 14899789974) (lf 3490073)) (node (lf 1677893651) (lf 4094124083) (lf 140202833862815) (lf 3391829)) (node (lf 10404224882845128286226) (lf 4899512325) (lf 68727060930637) (lf 83572547584016)) (node (lf 123705863954589) (lf 7449747535) (lf 8523849851) (lf 12214255651))) (node (node (node (lf 4899086345) (lf 17047576702) (lf 4899086345) (lf 4899086345)) (lf 16040468655) (lf 14698569883) (lf 3195179)) (node (lf 702645114753925252) (lf 8389107765) (lf 12986944728738600452128) (lf 3490145)) (node (lf 121506840682651) (lf 13893165191) (lf 69826438291535) (lf 139647641436176)) (node (lf 1466531) (lf 53331750412361) (lf 14020088513050138345532) (lf 16107462768)))) (node (node (node (node (lf 1335429) (lf 126456051843126) (lf 1335429) (lf 1335429)) (lf 6912532487) (lf 132506252353741) (lf 1148555359906676926)) (node (lf 774704907479523460) (lf 1482805) (lf 139103322218715) (lf 3244349)) (node (lf 10671546515) (lf 105015642808479) (lf 195720318058532) (lf 3342703)) (node (lf 105014166282391) (lf 12175328519692063703106) (lf 202317723713644) (lf 98966515908636))) (node (node (node (lf 9463472261) (lf 16107724912) (lf 9463472261) (lf 9463472261)) (lf 1417379) (lf 1531274456747098180) (lf 3326217)) (node (lf 7674638256168252833928) (lf 1396180759362289686) (lf 69825364451359) (lf 3457353)) (node (lf 10330573015638421454856) (lf 565315) (lf 893035) (lf 3416479)) (node (lf 6509830175) (lf 14832771277) (lf 679987) (lf 10603749406))) (node (node (node (lf 11208417415) (lf 138553498501216) (lf 11208417415) (lf 11208417415)) (lf 12685025453) (lf 5973286937) (lf 3490077)) (node (lf 29138736029701) (lf 12685107379) (lf 17114587343) (lf 3539285)) (node (lf 102814874558611) (lf 112713432342661) (lf 139104396091597) (lf 10939924496)) (node (lf 88521223381137) (lf 14027448519) (lf 8523833403) (lf 1335363))) (node (node (lf 110510650499207) (lf 16040583343) (lf 6510321755) (lf 3326251)) (node (lf 1237015) (lf 68723570810909) (lf 123710025212065) (lf 3391845)) (node (lf 103914654638229) (lf 48933166964805) (lf 110621361574202983892762670) (lf 10939990040)) (node (lf 368677) (lf 62127843434513) (lf 139105000063164) (lf 17046986878)))) (node (node (node (node (lf 1597575) (lf 138550679928886) (lf 1597575) (lf 1597575)) (lf 100617059360903) (lf 123709085524113) (lf 3227907)) (node (lf 96217938927759) (lf 1387137825643986964) (lf 123709890863261) (lf 3408193)) (node (lf 12282159239) (lf 860289795624386718) (lf 13208400242012121219110) (lf 3457393)) (node (lf 105014031999119) (lf 1695939) (lf 16175194321) (lf 109961632350236))) (node (node (node (lf 1105927) (lf 17047249022) (lf 1105927) (lf 1105927)) (lf 1532079) (lf 1531274456746983444) (lf 3391763)) (node (lf 10403094675) (lf 12819292311) (lf 15101321435) (lf 3195211)) (node (lf 10268893321) (lf 1614019) (lf 1941739) (lf 3539325)) (node (lf 6509830173) (lf 15906480325) (lf 2056371) (lf 126454441230366))) (node (node (node (lf 1677795335) (lf 131956831289446) (lf 1677795335) (lf 1677795335)) (lf 12684992653) (lf 6376104027) (lf 3309863)) (node (lf 3556941829) (lf 16845856923) (lf 9371954918371161129118) (lf 3178845)) (node (lf 981886983952629915) (lf 56630151028807) (lf 1080994218401956012) (lf 13087408144)) (node (lf 725166411895472272) (lf 14966972615) (lf 17114816731) (lf 15033172003))) (node (node (lf 110511187370117) (lf 97318457409680) (lf 6241869853) (lf 3424565)) (node (lf 30238650343447) (lf 139100906021021) (lf 1013431976714698912) (lf 3539301)) (node (lf 6936696433977169445004) (lf 99135164195684672269221896) (lf 140203907735727) (lf 13087473688)) (node (lf 3557138469) (lf 62128917192777) (lf 2089087) (lf 109963242962996)))) (node (node (node (node (lf 1089541) (lf 15033172035) (lf 1089541) (lf 1089541)) (lf 19864535076) (lf 745555) (lf 3326211)) (node (lf 927837190414786694) (lf 12685058213) (lf 1008927827197264028) (lf 3522881)) (node (lf 13745439023113) (lf 1144019320927797406) (lf 15504007367) (lf 3359091)) (node (lf 8191210140627843072142) (lf 1679437) (lf 974947) (lf 15771861020))) (node (node (node (lf 2617434119) (lf 15772221512) (lf 2617434119) (lf 2617434119)) (lf 1053944579064430754) (lf 14966907031) (lf 3375385)) (node (lf 14161240211) (lf 1499289) (lf 17114603743) (lf 3342667)) (node (lf 1269787) (lf 1613893) (lf 1941613) (lf 3441023)) (node (lf 6509830161) (lf 8707854109071898083468) (lf 8523800679) (lf 138549069316126))) (node (node (node (lf 40133852209157) (lf 16108052592) (lf 40133852209157) (lf 40133852209157)) (lf 1433647) (lf 14967087323) (lf 3457321)) (node (lf 86321931657349) (lf 4094124061) (lf 53332689952801) (lf 3375457)) (node (lf 33537319477269) (lf 13893181639) (lf 62129856897071) (lf 9664552976)) (node (lf 417827) (lf 14966972559) (lf 68726792364093) (lf 1925155))) (node (node (lf 9887797121270329483268) (lf 3959857203) (lf 6510321693) (lf 3359031)) (node (lf 10256524826167014998022) (lf 139100905906333) (lf 123709823778976) (lf 3457383)) (node (lf 8117414155484147122316) (lf 12101460473106039078920) (lf 140203773255855) (lf 10201423896)) (node (lf 94569074278532) (lf 101553901283135817486237712) (lf 1720444884832075870) (lf 15772057652))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 13087719478) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 6912598055) (lf 132505178595473) (lf 140204511707326)) (node (lf 112710479126669) (lf 12550840499) (lf 6241755165) (lf 3522871)) (node (lf 10671562903) (lf 105015911309471) (lf 195720318304324) (lf 3211631)) (node (lf 10551960966121102983182) (lf 745549) (lf 1974385) (lf 86871887822876))) (node (node (node (lf 4630618117) (lf 1925187) (lf 4630618117) (lf 4630618117)) (lf 483375) (lf 6241853461) (lf 3547567)) (node (lf 7674638247921714299016) (lf 65424633159703) (lf 69825498701903) (lf 3375433)) (node (lf 10330320810210796666888) (lf 2621472) (lf 1974473) (lf 3219847)) (node (lf 2214846489) (lf 7315497029) (lf 1007667) (lf 10940039198))) (node (node (node (lf 13355786375) (lf 15033262176) (lf 13355786375) (lf 13355786375)) (lf 7315234829) (lf 122059885166742) (lf 3522841)) (node (lf 3556941843) (lf 8254890043) (lf 17114587355) (lf 3424597)) (node (lf 87421711769747) (lf 4899512325) (lf 8389501005) (lf 85771570872336)) (node (lf 88521357598865) (lf 6375989319) (lf 8389615707) (lf 12215148598))) (node (node (node (lf 4899151881) (lf 138554572243056) (lf 4899151881) (lf 4899151881)) (lf 11745419407) (lf 16846119067) (lf 3244331)) (node (lf 810733705035423890) (lf 4094009373) (lf 12986944728738332016672) (lf 3514795)) (node (lf 86322065875085) (lf 15503777927) (lf 69826438291503) (lf 85772107743256)) (node (lf 1859747) (lf 62127843434569) (lf 1711436585126035516) (lf 16912449571)))) (node (node (node (node (lf 1597573) (lf 12214689846) (lf 1597573) (lf 1597573)) (lf 56628540203047) (lf 123709085556881) (lf 3162371)) (node (lf 43432789811215) (lf 33538661720085) (lf 123709890977949) (lf 3277117)) (node (lf 12282159251) (lf 140200551833775) (lf 1892455) (lf 3375473)) (node (lf 105014032031895) (lf 1695949) (lf 202317723713616) (lf 100066027552796))) (node (node (node (lf 11074117765) (lf 16912449603) (lf 11074117765) (lf 11074117765)) (lf 1532077) (lf 1531274456747098132) (lf 3244301)) (node (lf 1543675923) (lf 11437512780695877238806) (lf 69825364353055) (lf 3490121)) (node (lf 10330573015638421438472) (lf 581699) (lf 909419) (lf 3441021)) (node (lf 2214830105) (lf 15906513101) (lf 13651140118577370775602) (lf 13087522846))) (node (node (node (lf 13355901063) (lf 139653010145376) (lf 13355901063) (lf 13355901063)) (lf 12684992677) (lf 53332287234073) (lf 3490079)) (node (lf 1677893637) (lf 12685107355) (lf 14966972575) (lf 3211609)) (node (lf 102815008776339) (lf 109964384813188) (lf 139104396091565) (lf 98965710602256)) (node (lf 123705863938201) (lf 14966989007) (lf 17114833147) (lf 1597603))) (node (node (lf 110511187370119) (lf 16040452239) (lf 68725987057755) (lf 3522861)) (node (lf 17044108140563) (lf 95509714816837451367415836) (lf 123710025113761) (lf 3424613)) (node (lf 121506840682645) (lf 44535120453641) (lf 140203907735783) (lf 98966247473176)) (node (lf 3557072901) (lf 53331750395977) (lf 139104999932092) (lf 100067638165556)))) (node (node (node (node (lf 1335443) (lf 139650191573046) (lf 1335443) (lf 1335443)) (lf 127005338427527) (lf 132506252353681) (lf 3252619)) (node (lf 113810124972175) (lf 11363464594523139899412) (lf 139103322218653) (lf 3440961)) (node (lf 6715326495144419672198) (lf 1144019321196298414) (lf 13208400238163494748198) (lf 3482023)) (node (lf 8191075032088930599054) (lf 1794255) (lf 16175194289) (lf 123155772080156))) (node (node (node (lf 1543577607) (lf 123158724870216) (lf 1543577607) (lf 1543577607)) (lf 1925295) (lf 14967005383) (lf 3490067)) (node (lf 14161191059) (lf 12282290327) (lf 140202833862875) (lf 3244363)) (node (lf 10805780629) (lf 1630403) (lf 1958123) (lf 3359103)) (node (lf 2214797329) (lf 15906611405) (lf 1859795) (lf 10604077086))) (node (node (node (lf 40133852209159) (lf 138553901154406) (lf 40133852209159) (lf 40133852209159)) (lf 15906349229) (lf 6241869907) (lf 3375401)) (node (lf 83417800140907063963435012) (lf 9224227824150620029082) (lf 1843297) (lf 3277149)) (node (lf 981886983818403986) (lf 56629748359175) (lf 1957999) (lf 109960827043856)) (node (lf 1335331) (lf 16040714439) (lf 17114816699) (lf 15033720928))) (node (node (lf 110511187435657) (lf 131953275027628) (lf 68725718605853) (lf 3473717)) (node (lf 30238247673863) (lf 103915996946589) (lf 123709958095008) (lf 3359079)) (node (lf 8117288054694580748428) (lf 12101424440460528091144) (lf 132507191861423) (lf 109961363914776)) (node (lf 3557072901) (lf 53331750363153) (lf 14093884496544902529118) (lf 123157382692916)))) (node (node (node (node (lf 872488965) (lf 15033983072) (lf 872488965) (lf 872488965)) (lf 162730271342600) (lf 679955) (lf 3350935)) (node (lf 927837191354310790) (lf 12685058197) (lf 1135028616763637916) (lf 3547567)) (node (lf 48930482233367) (lf 21475328032) (lf 16040911047) (lf 3391859)) (node (lf 1318945) (lf 5436448837) (lf 974931) (lf 131951865233436))) (node (node (node (lf 4764917767) (lf 131954818023496) (lf 4764917767) (lf 4764917767)) (lf 1417261) (lf 14899888326) (lf 3408153)) (node (lf 7748434236364146507923) (lf 1482905) (lf 15101321375) (lf 3178833)) (node (lf 17044376608787) (lf 5167980613) (lf 8389533805) (lf 3473791)) (node (lf 87046200935750735069642768) (lf 1695823) (lf 8523800631) (lf 139648580960286))) (node (node (node (lf 4899020805) (lf 16912449643) (lf 4899020805) (lf 4899020805)) (lf 7449468967) (lf 14832853203) (lf 3506473)) (node (lf 99516339658901) (lf 8389107771) (lf 53332555735073) (lf 3408225)) (node (lf 85837127663781805736280084) (lf 15503794375) (lf 69826572574799) (lf 15771762704)) (node (lf 811043) (lf 16040714383) (lf 1711436586065690716) (lf 1335403))) (node (node (lf 86321394720901) (lf 3557187603) (lf 68725987057741) (lf 3408183)) (node (lf 10256632915856606773254) (lf 851282596235411612) (lf 1859683) (lf 3506535)) (node (lf 8117414157133615890572) (lf 13490512069) (lf 9372026984762366017710) (lf 15771828248)) (node (lf 98967120789636) (lf 123709085573321) (lf 1720444884563640414) (lf 131953475846196))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1904436c7230dc1 0x21c62e285fa90df 0x169421648738b7e 0x16942fd48758bbe) (w 0x1cb437648778b3e 0xa4a43dc71110f3 0x21fe13d887d81a2 0x19f2440c4cd087d)) (q (w 0x221631e88838e72 0x1caa443c4ab10e5 0x222e36f88898e5a 0x1812446c5590bf1) (w 0xb3c0ac488f8b66 0x224e0bb817f1123 0x17ec44ac5a70559 0x130c25c839a912f))) (q (q (w 0x226e2e785ea9133 0x1cda44ec1070881 0x2286394889f8e72 0x228e25d835d0889) (w 0x22960d780cb024d 0x177c453c8890e21 0x226c40148a98b16 0x140428948ab9002)) (q (w 0x19d4391864a915b 0x22c63968694915f 0x17ba459c7270d69 0x1ce436e48b58b9e) (w 0x22e627388b78e6e 0x1c76314871d0b5d 0x22ee4228525106d 0x19c245ec7230ce9)))) (q (q (q (w 0x16a428548bf9106 0x230e39686c49183 0x22bc14b48c58dbe 0x1b9c37248af82c2) (w 0x139c463c69b0dcb 0x19ca465c3251193 0x233e18f88cd9162 0x1b1a468c35f0885)) (q (w 0x10cc32588d38e46 0x12fc220464b82c2 0x235e2e785ec91ab 0x134446cc3610889) (w 0x237639c869291b7 0xa6246fc8830d25 0xc7c470c697117a 0x23960e0819691c7))) (q (q (w 0x1c3a473c67d0555 0x237c19348e98e72 0x1936312864c91d7 0x1642476c72d0e21) (w 0x1b6c35d48ef90f6 0x23c6114838d0cd6 0x19b2479c3610035 0x13a2336c2290c3e)) (q (w 0x16ac28548f58dbe 0x23e617d85ee91ef 0x4ea44ec4d11139 0x231c19348fb8382) (w 0x19ca47fc4e711fb 0x15342f949018e5a 0x19e2482c4991207 0xa54483c6cb0dce))))) (q (q (q (q (w 0x1c5c36449098862 0x142c218890b8de2 0x243e46284e8921b 0x8f2488c3610885) (w 0x237439b43098612 0x10ca489c32711bb 0x10d214bc2970b5a 0x1b9c3654915921e)) (q (w 0x246623d8782922f 0x17ca479c33711e5 0x12fc222491b8a7a 0x247e39c86f6923b) (w 0x172c2fd49218dd6 0x24962e884689247 0x8a2493c49309e5 0x11ac27e466b8cd6))) (q (q (w 0x72426284fa9253 0x23a647487369257 0x125c47c492d8bf2 0x16f446e888c925f) (w 0x1e9c3d7801a9263 0x41c08481030f5f 0x24d646f83229267 0x1cba49bc8bd0e5d)) (q (w 0x24dc2f149398e46 0x7c447149378532 0x24f646682929277 0xca249fc0770275) (w 0x11244204941833e 0x251622487f49287 0x19cc4a3c1f10521 0xc9c4a4c6950c42)))) (q (q (q (w 0x253622487769297 0x178c15588830e51 0x252a4a7c5c50b7e 0xaec3b8494b835a) (w 0xafc3f749518ede 0x25464a88953857a 0x8724aac4491011 0x12842fd495783e2)) (q (w 0x256e349832292b3 0x24d62df89350555 0xc8c4aec8b10e55 0x19cc396865892bf) (w 0x7c4148821d0ce7 0x196c391869692c3 0x25962d6829292c7 0x1da24b3c53f0b21))) (q (q (w 0x6b41934969835a 0x188c32d895692d7 0x25be39186aa92db 0x25ce1bd89718dc2) (w 0x1a024bac5cf0c09 0x17ec155873d0e46 0x25de03287448d03 0x199c4bcc7210c29)) (q (w 0xbe411e497b800e 0x25fe391865a92fb 0x1ada4bec2f312f9 0x25e61c6800712f2) (w 0xa42445c88b0bc5 0x168c284498184f6 0x1b1439686a89307 0x52c2488468930b)))))) (q (q (q (q (q (w 0x26261a18372930f 0x16fc4c5c27b0555 0xbd417e823c931b 0x26460f8850a931f) (w 0xc5a4c9c8b70bf5 0xc5e0ce819705a2 0x141a30ec61f0c39 0x1bb4216861f8b52)) (q (w 0x138a376c6210d8a 0x17142ef49958dbe 0x2666071817e932f 0x16ea4cdc5a90861) (w 0x34c217499d8ba2 0xd0c216499f88fa 0x268e14682c09343 0x269627188c70645))) (q (q (w 0x204a4d3c5ad0859 0x257c2f149a98a7e 0x26b646782929357 0x138a4d7c3f509d1) (w 0x175c11e488b9116 0x26c64ae85e08baf 0x26d617289b38652 0x197c4dbc6e70d5d)) (q (w 0x191e31386469373 0x14fc4da49bb825e 0x26fe076812c937b 0x1cba4e0c0cb0f19) (w 0x169421749c391a6 0x189439786cb0bc6 0x189633a86790c46 0x185630b8615000d)))) (q (q (q (w 0xa6230bc62911cd 0x1b1c217467583e2 0xa4c39785ad0c46 0xdd2363c6250bc6) (w 0x4ba473c435130a 0x16b421749c58c7e 0x27260a48198938f 0xc9a4e5c53f107d)) (q (w 0x106c22049cd8376 0x19c1bc49cf8942 0x274e1a187f493a3 0x1b1e06882e50d8d) (w 0xba416f866d0e19 0x275e1a1880893ab 0x196a4ecc0670f29 0x189c330486d90da))) (q (q (w 0x1a1e31386868cc3 0xfd41bd49db8556 0x189c33d49dd80ce 0x25ee4bd82288cf7) (w 0xa4a4efc97109d1 0x1b1c17285a70c4a 0xfd41b9462581a2 0x199e33382288d8f)) (q (w 0x4ba4f0c5ab0555 0x1b14310863f00ce 0xaaa4f1c343086a 0x168c28349e58b4e) (w 0x188435489d093cf 0x1adc1c649e98d8a 0xbdc178823c8d6f 0x27ae4ae85e685e3))))) (q (q (q (q (w 0x1cac21685a50bc5 0xc9a310c6210d8a 0x1c5c38a49ed8d2a 0x16444f7c6e30e2b) (w 0x1a5c19349f189d2 0x188e32d862313e7 0x16d4150465b8442 0x4b24fac2fb11f2)) (q (w 0x21e435449f780ce 0xa7412781fa93f3 0xa760658794849f 0x1c6a4fdc8790cb1) (w 0x189e34e85910c4e 0xaaa4fec0d10529 0x128422049ff8b7e 0x16fc47582aa9403))) (q (q (w 0x1ab638b86ac9407 0x3444e04a058c86 0x281e2d385fa9383 0x19f439b8a098556) (w 0x139c36e8a0b8c52 0x5fa506c5bf0376 0xb8c49d4a0f80fe 0x284e19e84309423)) (q (w 0x28562df80f50561 0x4b2473c0cb11cd 0x230c31f4a17910a 0x286e23c842c9433) (w 0x183e308860f000d 0xca2308c3431081 0x1c5c32e4a1d8d2a 0x27f2510c643143f)))) (q (q (q (w 0x14ec2eb4a238cf6 0x10bc50c81288baf 0x7640ee89fc944b 0x28a607b812c944f) (w 0x1a5c320c7230c81 0x181a516c1291457 0x22c43624a2f8b9e 0xac42d082a88d8b)) (q (w 0xac623e878e8553 0x26aa458ca2b0259 0x19f415749ab8b8a 0x28c607a86298c52) (w 0x4b2519c0850151 0x9cc0544a05940a 0x28de03387b0946b 0xc9c51cc8c709d1))) (q (q (w 0x28f60da847d1477 0x28fe37386f30a19 0x1a02520c0710149 0xb8c3cf46818b7e) (w 0x291639c86569487 0x67c193467d8cfa 0xca4069893c948f 0x233e4678290927b)) (q (w 0x177a524c2e5035a 0x7c45244a4b8a7e 0x22cc36c4a4984f6 0x12ce25986d9871a) (w 0x272459c07f1481 0x1c5c398409d84ce 0x255c2d3865d0bc2 0x99e29f82e512c2))))))) (q (q (q (q (q (q (w 0xc1232ec8770859 0x1632180c301045e 0x29062fb830591d2 0x1b141934a4d8ac2) (w 0xc9c46f82a8949f 0x294e25f84f494a3 0x113411089b906f1 0x163252ac0670686)) (q (w 0x198410e4a578a7a 0x296e226883694b3 0x142252ec7390dd5 0x298614a8a5f8b56) (w 0x285e07a8a171429 0x1632531c0670441 0x32c3c7492d925a 0x299e04a80aa94cb))) (q (q (w 0x1cda534c5590bed 0x23a42c7473794ba 0x2976391873c91d3 0xdf2535c57b0479) (w 0x24e43774985930a 0x29b625d843e9273 0x29be21084b5087d 0x29c61a188c10861)) (q (w 0x29ce03380610ead 0x182253ac6e70dfd 0x29d43574a77898a 0x29d61bc85170d5f) (w 0xde253cc49f09e5 0x159c4784a7b93f2 0x1c8c3894a7d8aca 0x145437d858d14ff)))) (q (q (q (w 0x14042ac853f1503 0x2a1643d858c9507 0x34c1768489052d 0x2a1e2d18512852f) (w 0x2a26249840909f9 0x2a2e21989c30bc9 0x2172377c7230ddd 0x141a546c83d0a4e)) (q (w 0x14f42f6490b9216 0x297652e86fa951f 0x1fcc3fe88990f51 0x1bf638b86fc9133) (w 0x13ea548c4bf09f5 0x13f2549c4030976 0x123c27b4a95892a 0xf8c4944a97896a))) (q (q (w 0x1bde52286f69533 0x1482522c53f0bc1 0x2a6e100855706a6 0x1792365ca3f0d95) (w 0xa5a49cc50d1272 0x10ca14bc6c90cee 0x1c5c3784907920e 0x1aae53f86aa8de3)) (q (w 0xfe41be87178b22 0xd4c28b4a3f80ca 0x2a760a482d694ff 0x164254fc5ed10c1) (w 0xdf2453c5df114e 0xebc27e4aa187f2 0x187630e80069547 0x1112552c5c5114d))))) (q (q (q (q (w 0x1941be4aa7897a 0x2aae04a819c9553 0xc0a184c30f0611 0xf8c27d4aad846a) (w 0x2ac62808514955f 0x1632559c4bd0881 0x23b42c64ab58ab2 0x14fc4d8472b8e56)) (q (w 0x1a7634f869c91db 0xfe42c849b1864a 0x2ae62e285e2956f 0x1d1237dc7230df5) (w 0x27ac192472387f2 0x194255dc53f064b 0xbac3c746518d3e 0x15d42eb4abd902a))) (q (q (w 0x1e6255fc60b0c12 0x1822560c85705d6 0x2b0e2eb823d0616 0xbe017825103f9) (w 0xba04ec0490139 0x794145402f83c2 0xa2e29b858484a3 0x15fa2c0c5370b01)) (q (w 0xcdc1b4457f8a6e 0x140e19d850286d3 0xd3a1a8c33506a1 0x78c10c4335866a) (w 0xd3e29b85828433 0x7f22aac5350aa9 0x7840ff41fd83c2 0x7ee0f081fa83ff)))) (q (q (q (w 0x152a127c1e1049d 0x76c109454b8a5a 0xd6619783588427 0x15aa1adc32f06b5) (w 0x14bc2b6456b8a5e 0x15a629785688adb 0x22ca2c1c11111b5 0x16f44464585839a)) (q (w 0x236e2df85fa9167 0x285a4eec44f13b9 0x14bc53e4ac5834e 0x22562cd889494fb) (w 0x1a30dc61b000d 0x186400346138c26 0x186631a80b0800f 0x8a2058c6370161))) (q (q (w 0x199411446358cc6 0x8a633482288c6f 0xb22124c66f0491 0x1a2c16446638d12) (w 0x1996359838c8593 0xe32334c6b50719 0x1aec1c6466f8d72 0xe3635e838c8d13)) (q (w 0x116a345c6d108b5 0x1c7c2d7445b8da6 0x198e39c86628b5f 0x1862345c7390d15) (w 0x1cb416446198e5a 0x116e396845a8593 0x19122d7c72d0b5d 0x1b9c32746458dce)))))) (q (q (q (q (q (w 0x2c637380b08c9f 0x922319c69f0c65 0x1c9431a42498d3e 0x199639286648c6b) (w 0x18da309c7270c25 0x1c9c33446378e4e 0x1a7e39086a28cd3 0x8a2003c70b000d)) (q (w 0x1c2c33742298e16 0x192636d86488cdf 0x1a2230dc6db0c35 0x1a4431646898db6) (w 0xe561ca801a8c5b 0x6a19cc3390035 0x20a400d46918f96 0xcae195801a8d47))) (q (q (w 0x6a19bc3370035 0xe4400d433b8676 0xe661cc801a8723 0x6a359c81b0035) (w 0x20d400d46b59062 0x1aee416801a8d73 0x6a35ec8070035 0x1dd400d46d19046)) (q (w 0x1b6e40f801a8da7 0x6a373c7f30035 0x1e4c00d470b8eaa 0x6600c839a8037) (w 0xe6a38fc7cf0735 0x541cd400f801e 0xe6e3f0871e802b 0x1a42281c1e70a05)))) (q (q (q (w 0x1f7c351469183ae 0xcae3e6832a8d47 0x1aca19dc1e70675 0x1fa435a46b38fa6) (w 0x1ae63f686b88d6b 0x1af235dc7e50d75 0x1f6c36846bd8f8e 0x1b4e3b686d28da3)) (q (w 0x1b9a36dc7d70db5 0x1d3438546e78f86 0x6e3c5801a8e17 0x298238fc5bd1505) (w 0x7c4286472183e2 0x7c447b82908e4b 0xb8c17287a08e4f 0x9fc13e897a8e5b))) (q (q (w 0x1ce614c829303de 0x1c9e48088790e4d 0x1a543a6c8790a11 0x14fc4de83290b46) (w 0x297c148475583e2 0x1cd4397867b0dde 0x1dd60f8853f0bc2 0x1e4e25b84c10029)) (q (w 0x1f2e2aa82570bdd 0xc523e7c53f156d 0x173c4ba860904da 0x1ffc2ac87f88fc3) (w 0x201e1a188428fe7 0x206e17282eb0f19 0x13ca3e5c7cb0bd5 0x208e260881f8806))))) (q (q (q (q (w 0x20a633b86f10a11 0x7c43ba82910b46 0xb943aa482d8a7e 0x169c41647558376) (w 0x258c10e47758eea 0x14842ab85f8905b 0x26ba418c5b10b86 0x9ac0514835889e)) (q (w 0x134418a48f784c2 0x26f65178975135f 0x1a54444847b0bcd 0x177a530c53f0652) (w 0x182c2e185570e56 0x168c2ef472b8c12 0x2a0e43c88890a12 0x2ade20f841d12f1))) (q (q (w 0x10d2563c69d064d 0xfd41be4ac98196 0x4bc50c84349597 0x2b3e23e80cb159b) (w 0x27c24efc9df06f9 0x27ca568c54107e6 0x2b4e09789f38c82 0x2ada56ac1bb14c1)) (q (w 0x293c2174ad780aa 0x2b4c02d8055156e 0x81c106897a95b3 0x2b6e2e7860892f7) (w 0x185256ec0530159 0x82c28a4adf81e2 0x248a570c5010ab2 0xfcc1c64ae38946)))) (q (q (q (w 0x16cc2214ae587d6 0x2ba61058ab095cf 0x16ea575c4a509c5 0xa1c54e4aed8872) (w 0x14b4297858c953b 0x76c0ec821c95df 0x1324210898695e3 0x43405f49878ba2)) (q (w 0x36c0a382890846 0x3fc003863a817f 0x33c062803d01ff 0x191c097812d0442) (w 0x2b5a579c66115e2 0x32c097842f00b6 0x10b256bc44b08fa 0x7cc2828209156e))) (q (q (w 0x187257ac2230442 0x4b406780c501ee 0x3140944af7825e 0x15430e4af981e2) (w 0x2be457b8afb80b6 0x11e4253838c95f3 0x2be457284e909ce 0x22dc2714afd8896)) (q (w 0x11b42518ae3116f 0x15042af838c95ff 0x1b8c38a85910b1e 0x112c57c8afd15ca) (w 0xa0407882ac9603 0x824101866d0c3a 0x88c11081f303da 0x3c414182ac9607)))))))) (q (q (q (q (q (q (q (w 0x2c1457d8b02960b 0x2c0e236842c95f7 0x11b4583c4a309c5 0x2c2e2688ada9613) (w 0x4a2575c46d15d5 0x1874586c0c501de 0x2c461db8554961f 0x230c44f8877085d)) (q (w 0x2c4e27186df0dba 0x10bc2d6859f0559 0x18fc31e88c31106 0xa8258ac0f50252) (w 0x8f458bc0e303f2 0x3040f482a09633 0x1a5c3208b009637 0x174c2f74b0195fe))) (q (q (w 0xbbc114868e963b 0x1a3e23c8ad08453 0x112c5758b0f15c9 0x11c62388b06961f) (w 0x1404583c20b0a2d 0x2c8625585fe963f 0x2bea591cafb0719 0x2b82592c6870cc2)) (q (w 0xedc2f74ae18b7e 0x2ca61ae8880964f 0x144a355c6ab06f9 0x2cae28085590b7a) (w 0x11f456b83eb09d1 0xd0c1be4ad78d1e 0x5435c4b2d80ce 0x144a597c865001e)))) (q (q (q (w 0x13a2598c5010ab2 0x3cc0964b3387e6 0x77c2844b3580aa 0x3dc56f4b3783b2) (w 0x2ce607a82ac95bf 0x61246cc11111b1 0x225a59dc7430ca2 0x1b743438897913e)) (q (w 0x11ec4cb4b3d8dd2 0x141a4cbc8151352 0xccc4178b3f8a7e 0x17145224b41865a) (w 0x14fc23d8a829687 0x163c1e584e69507 0x2d165778ae5071a 0x1112488c1111221))) (q (q (w 0x17242f14b47899e 0xcc4196842c9693 0x204c57c838c9697 0xf410f4b4d90b6) (w 0x19843238055025a 0x2d4608d8434969f 0x14b433287030a95 0x2d4e015850c8e07)) (q (w 0x19961fe86650d7d 0x25d235fc35f087d 0x204c40688170ade 0xcbc19689d096ab) (w 0x2d66298850896af 0x87a5adc5ab0a2d 0x1bb25aec1db03b2 0x2d225afc5470692))))) (q (q (q (q (w 0x279c2ef4b4985be 0x20525b0c547073e 0xfc28b4b5596aa 0x16c067812e807f) (w 0x10d41a48ab696c7 0x144a5b2cb4b085e 0xfa5b3c3c70796 0x1344304403f807a)) (q (w 0x21ac26887bc96d3 0x2db6280850696d7 0x184a5a9c1f316a5 0x2dbe59a812d01de) (w 0xe1e1c5838707f9 0x3c00a80190d79 0x1adc062861487fb 0xa842da85ee96e3))) (q (q (w 0x14cc29785f696e7 0x2dde1d4850696eb 0xc8a5bcc4d10f55 0x14f42f54b7b85b2) (w 0xf142fb4b7d8b9e 0x2d622fbc4a709ce 0x279c2f04b598a5a 0x2de65bc881696ff)) (q (w 0x4ba5c0c2df0645 0x191c02a8b4f1636 0x28a602a8a289637 0x2d3e0f9805b0445) (w 0x2e0e3218a1f0441 0x2e160978a210445 0xd6a2fbc5a30bed 0x44c15c4b8787ca)))) (q (q (q (w 0x2e2e25084449713 0x2e361cf83a30dd9 0x20125c5c3531715 0x2e3e30986370406) (w 0x2e4629685310a0d 0x25d25c9c5cd0bf1 0x153c46b4b958ae6 0x5ac0544b9785f2)) (q (w 0x542678407032e 0x2a20b5c1110126 0xf820cbc097080e 0x25c203857106c6) (w 0x6419b4571899e 0x2cd458689789733 0x1ada4bccb6315d6 0x23f42714b9b8d3e))) (q (q (w 0x25f25cfc47b173b 0x2e8645a89750aea 0x25c6273897106f9 0x17ec2fe85bd0ad1) (w 0x2d244ae8b808ad3 0x12cc4f989789703 0x2e8e07f812c8967 0xf0c2598b5f13d9)) (q (w 0x80c32d4ba589d2 0x2bec2a3838c974f 0x220c444897f0bbe 0xc9c34986950d2e) (w 0x16fc2e284a70946 0x25ce4b984e895f7 0x2c6c0978b6316e1 0x17342b44b718c8e)))))) (q (q (q (q (q (w 0x15a633488f10e0e 0x2c8a383c41d0859 0x4ba591c88312fe 0x166c2fe4a2b9456) (w 0x17fe44f85fd8bfe 0x2ea619388dd0bf9 0x2ba45d5ca5d0bf9 0x220c44b4bad8b7e)) (q (w 0x2ebe1938693112f 0x28125d8c6470259 0x2ba25d9c37d01ea 0x1bdc1104bb58b82) (w 0x190c356837c976f 0x142c4fd821e9773 0x17ea5ddc5010416 0x7a43654bbd913e))) (q (q (w 0x17b4150842d0a7a 0x1b2e2d985b90836 0x4b431e88830551 0x145a5e0c20b177f) (w 0x17042808ae90792 0x3d41544bc38416 0x2f1e3808687178b 0x2f0c28b86a506b1)) (q (w 0x1b74323891f15f2 0x2f2610585010dd2 0xd645c686f90a2d 0xe1c35285010cca) (w 0x230c5b243878d82 0x187457c80c50c7e 0xd4c2224387870e 0x28a25c6c0ed0d83)))) (q (q (q (w 0x2f2e3748bc90c8e 0x177a5e6ca4f16c9 0x222435b88950a8e 0x1a4c34a86151106) (w 0xc9c25284a9018a 0x1f4423d8b9f162a 0x225607a88191076 0x17041058bc715d1)) (q (w 0x25d42ab856f1072 0x2f4600c86b2979f 0x2c8423c83c50cc9 0x1ba43a184e309ce) (w 0x16fc2558aff158e 0x22544208bcf1086 0x15402d8587146e 0x202440c883b00c2))) (q (q (w 0x22dc438466580ce 0x82c2e08386912b 0xe1c1e184e2870f 0x20e42e08bc909d2) (w 0x16c2c3847b0a46 0x20ec3e8806100aa 0x2b0a45bc0671032 0x2e5c56d897504da)) (q (w 0x22164428b049643 0x1adc1c6861515f2 0x3c00a86b2972f 0x2f3e41e80bf130e) (w 0x15402d80cb1799 0x2f241c384e8979b 0x27645e785711072 0x2e5c1ce8479179a))))) (q (q (q (q (w 0x16c2c384a70946 0x1f44539806100aa 0x16fc03388191076 0x17cc2a68bce9793) (w 0x27645cb82fb077e 0x16c235847d08f2 0x206441d87d100aa 0x2f3657f8b9d00ce)) (q (w 0x2c8442185bf1792 0x1f4c33288b71082 0x19960338809107a 0x11ac23e88f913b1) (w 0x3c00a8bd0916f 0x32c4ec88f90932 0x131c26688b7162a 0x22da5e4c83d0b9e))) (q (q (w 0x1d0c27188db0b86 0x2f244218ac70dd2 0x202451b8b9f1082 0x21c245bc4a100ce) (w 0x210251bc5bf1226 0x210c2df8a37179a 0x199425088b709a2 0x112c03382bb1012)) (q (w 0x22de15d88088ccb 0x1bb25e4cb830259 0x153c2f64bcd8a7a 0x45a5e8c23d12fa) (w 0x2f4e220843f009e 0xfbc34d86e50965 0x277c19384a50952 0xce25eac47b173e)))) (q (q (q (w 0x16ec00780150032 0xa1c2b984910932 0x173c4ba8ba10a06 0x2d5440a850f0fc2) (w 0x1f142c385f517aa 0x203c40287c71022 0xaec3d58acf0f1e 0xd6c4b7837896ab)) (q (w 0x2dbc4bc86a10dc2 0x143c4f98b3516c6 0x12ac4b883ef07ca 0x2c345b1861496df) (w 0x1adc4f98b35966a 0x2dbc40685bd15fe 0x2dbe4b883e507de 0x275c5aa88170956))) (q (q (w 0x203c40287c50f56 0x2d5633288b70576 0x7b417485491271 0x2a402186bc9273) (w 0x7e412581c3015a 0xfdc1508751005e 0x2b344ef80c107c6 0x205417b85b508f6)) (q (w 0x20445908abf0c12 0x2b3c3c780bf0f8e 0x51434586dc8087 0x1924251841d1612) (w 0xf941f7866b11e2 0x2b344ef8939018a 0x516567847b0b8a 0x277c358847916e1))))))) (q (q (q (q (q (q (w 0x7b4286424b965a 0x17cc47886f50a7a 0x1926235846d16e2 0x1ba43238b1b1745) (w 0x2b3427180c5019e 0x64c05446498c92 0x70c139808502ea 0x3041f183f70ea2)) (q (w 0xbc45618acd13be 0x10c40a831308f6 0x1e3c3e388111642 0x8141104043959e) (w 0x1a5c216897f156e 0xfbc57983270d9a 0x277c067814507ca 0x51623d8acd1702))) (q (q (w 0x64e4b884a70495 0x2dc411287430ad1 0x64c26c83e50c92 0x174c2a7823d04ba) (w 0x11e447c85f30b6a 0xbec2c3846b08da 0xd5c1068a548327 0x12640078571101a)) (q (w 0xd435e807f02fe 0x8160e189871022 0x2adc0968a190859 0xfbc3a8820501fe) (w 0x31406783f707ca 0x64c56689df0182 0x205c0a2881505f6 0x2b3c3c780bf0086)))) (q (q (q (w 0x203c5aa818113ae 0x1f1440887c7100a 0x10e33288b70576 0xff2112c1170885) (w 0x131c26688b50932 0x205a125c2fb1022 0x2e7c40a824b16de 0x203c40287c50942)) (q (w 0x2ec2125cacf0f1e 0x33c374820501fe 0x2b3427180c1018a 0x51440a819305f6) (w 0x2fc4b883f70ea2 0x1e3c12587ab16f2 0x201440789d7159e 0xaec3e288110f8e))) (q (q (w 0x199445b80430942 0x3fe34387008087 0xbc40a2c313157d 0x128c344419385ee) (w 0x128c35b4205894e 0x2214096424b894e 0x1ac21fecadf0c2a 0x1a7c1ad89d1164a)) (q (w 0x129c2df824b071a 0x82c32d44d98946 0x192629188390ae3 0x1a2e2e682810d01) (w 0x2e5a442c47b15f5 0x28da579c34b0692 0x24145e74885910a 0x32c5894afb85f6))))) (q (q (q (q (w 0x27cc0964b1388fa 0x24e25aac0f5164b 0x1874335838d0b8e 0xfbc06280cf0c36) (w 0x11ec4ef8acd07ca 0x10745814b6f8686 0x11ec5c08b6e9607 0x2c843da4b6f974e)) (q (w 0x148c42b88530fb6 0x185e30b865696e3 0x7b433382210502 0xd0c5dd81f307fa) (w 0x2e062e08bbf01ee 0xbbc1108963063d 0xff43468b81044e 0x17045dd81f303da))) (q (q (w 0x89e5df80f70686 0x11ac23d89f5105d 0x87c5a580c103d2 0x191c33088c3025e) (w 0x2d5c3c886b10d52 0x142a177c343159e 0x7640ef8b5d13f6 0x1a361a18b6f07fb)) (q (w 0x11ac46b8bcd0c7d 0x3d45d082fb025a 0x215c42987db0f32 0x2d76567852316e2) (w 0xf941f780cf172d 0x16fc57f89df159a 0x1a5c1f28b2293bf 0x136419389710d26)))) (q (q (q (w 0x16fc57f89df08f2 0x2cba26cc34307fa 0x21624efc8650032 0x1a345ae84d90a46) (w 0xd0c32d82090416 0x2cbe56386b09647 0x2c8e5918b5d96ae 0x82c591852310a1)) (q (w 0x2efa324c6490cb6 0x17fc36e4b2381ea 0x10c33286488bff 0x282e2df8a0a8c93) (w 0x2dbe42184d10f61 0x29525b8c89f10e1 0x28a457b86a506b6 0x29565c1834307fa))) (q (q (w 0x2e0643184d10f6d 0x2efc11380f70d19 0xff41f28a551702 0xd0c1778acf12e2) (w 0x2c8c250828d16de 0x2e5c2368b9c844f 0xd0c4b883ef07ca 0x13443d6468d96c6)) (q (w 0xa9c34649719066 0x27cc10481db025a 0x12845b78b8112e2 0x2bea113c22716aa) (w 0x1ec44208795099e 0xff45c88b96854f 0xf945df80f705de 0x10ac23d8479054e)))))) (q (q (q (q (q (w 0x4bc5b184e30196 0x282c31e86dd0dd6 0x2d542df8aff141a 0x28dc15342ef8942) (w 0x2dd2153c4a11626 0x2d7426c8b910e6e 0x2d542df82a70686 0xbbc104820b0942)) (q (w 0xbec4824227844e 0x10c1138648854f 0x2edc28b40438cca 0x89e28085c10416) (w 0x25e2021c44b0085 0x1a5c34d86410dca 0xbbe5d483270abe 0x204a1feca210259))) (q (q (w 0x80432d44d98576 0xfd45978b2c8c93 0x10c45b84d90ccb 0x14f417d88d689b3) (w 0x15b4541858d1082 0xaa410582030436 0xe2c2368b65023a 0x2b5c3868b4513b2)) (q (w 0x190438a86e515f2 0x1a6434d88831186 0xc9c34986950d2e 0x1f4402a805b1086) (w 0x1a3c03388191076 0x16fc58089cc8d1b 0x20fc40c883b0fa2 0x19c41f868d116f)))) (q (q (q (w 0x2bd42b6858c8d1b 0x1c345a2838b08da 0x25fc38a86e515ee 0x1a6c10588c30c82) (w 0x196c34a86970d32 0x1f4434788b7064e 0x20fc5d388191076 0x11ac37648b78d1a)) (q (w 0x173c46b85ef0a7a 0xde43528b8692f3 0x19044b78af7165a 0x196c34b820b0412) (w 0xd0c3f1882b064e 0x136445b868d0cca 0x63405240438086 0x112c0214195832a))) (q (q (w 0x138c23c8b968087 0x11ec27144d99612 0x1a362e08bca8ccb 0x14dc29d860510c9) (w 0xa0c518863c916f 0x1a84352861315f2 0x2f1c5e1851706b2 0x1704280805b00aa)) (q (w 0x5bc07249d98416 0x3b41a98446941b 0x28c61b384429443 0x28de23d853f0dd9) (w 0x141a021c1bb0085 0xd845cc4a5590f2 0x17045834a8386ba 0x1b945718afc95eb))))) (q (q (q (q (w 0x1a5c34d889f0c82 0x2bde2df83270d26 0xbac56a4afb8f7e 0x1a6c3728ba495ab) (w 0x11ec5cf84a5064e 0x112c5cf4afd8896 0x6400a86ba9603 0x191c59a4b5590ba)) (q (w 0x12a425986b70dd2 0x11ec5688b9f094a 0x201440787c50896 0x15b2252c8151026) (w 0x80c53083eb13aa 0x2bbc2c8858d0416 0x21e438a82a9166e 0x1a4c34a86991106))) (q (q (w 0x2bf2259c53f064e 0x12cc415885b0fc6 0x2bac5a249d581ea 0x190438a86e515f2) (w 0x1a3c34b86990d36 0x20cc3f5844b064e 0xbba568c869102e 0x203c3e2844b0d1e)) (q (w 0x2b442558813100a 0x3d42558bae85df 0xbbe56882ef0b7e 0x1a4c568c8830559) (w 0x225e2df889695f3 0x2b5640a8ad51025 0x13962c889ef09c9 0x2cf257ecae50b1d)))) (q (q (q (w 0x28a41c34b3d8b7e 0x13a438083c30c8e 0x1704105851709c6 0xd7c42a85010d1a) (w 0x216c415836b06a6 0x12ca1c3c44b0fc6 0x2d760768b458bea 0x145c5b2cac70e01)) (q (w 0x215c28085c10416 0x10fc1a9835f16ba 0x177a5aec4d10882 0x2b945b7c47b0b8e) (w 0x2e1e17583249703 0xd745ccc4cf087d 0x230c3728ad6973f 0x1c0437c86ff0c8e))) (q (q (w 0x1a4c1934ad78896 0xe6a5d1c8971743 0xcec19b81e5133a 0x1a8c57b86ba974f) (w 0x1a4635c86910656 0x12840768b3d09cd 0x2bda59ec43f0886 0x1e7a3aec7530eba)) (q (w 0x1e6c3c8878915ee 0x1d843ae87648f13 0x15645d6474b8e96 0x82c56b85168ebb) (w 0x1fac42c85010b82 0x2b5e434883310c6 0x27c229cc5390a05 0xfec29f844b08f6))))))))) (q (q (q (q (q (q (q (q (w 0x2bee57d87ba975f 0x2ec623d868d09c5 0x20cc3f5886b10b2 0x89c42c4bb78896) (w 0x21545d78856978f 0x8825d7c061044e 0xfec47f486d90da 0x2f2e2558ba891ff)) (q (w 0x215c5e6c20b14a1 0x2f565308814979f 0xe1a5ebc20b0439 0x2bec3d54387975e) (w 0xbbc3d687b70f4a 0x1e242508b1285df 0x108c08680bf0882 0x18f45a647898896))) (q (q (w 0x282c5d6839d078a 0x12842678b5509ce 0x44448884450842 0x20ac177869106c2) (w 0x112c57f820b0fc6 0x1a4640988690b7e 0x110c25080ed1745 0x12640bf4afb887e)) (q (w 0x38c0e1807f001e 0x1e8c3a5898705f6 0x21945e38ad700c2 0x2bbc4108af695af) (w 0x25fc38a8ae115e2 0x1a4c34b8699123e 0x3d45e64af7864e 0x2d363dd88551627)))) (q (q (q (w 0x2ebe3de80f5179d 0x8f43a880810329 0xc2c18983fb0d7a 0x27c405f83830702) (w 0x160c220843f0e56 0x2de44d4847b0f1e 0x129440a8ad50f56 0x112c3e388110bea)) (q (w 0x10c15d85271026 0x8ac2c089bc8103 0x235c2f783b70aaa 0x173c2dd82870536) (w 0x149c15d8b290102 0x20602185250a72 0xce418583131631 0x1e3c16c85830e56))) (q (q (w 0x1eac5bc89a908f6 0x129440a8ad517aa 0x204c3e388110bea 0x16e402182bb0a4e) (w 0x16020cac0810846 0x2b6c4ba84a584da 0x26f659388d68e57 0x1a6c23e86e509c5)) (q (w 0xb6417d83290f1e 0x2b5639584a1137a 0xe1258cc811002a 0x25d422283d1008a) (w 0x2c641c784cd06a2 0x149429386bd06c2 0x2b540074b198576 0x7e45614ad59022))))) (q (q (q (q (w 0x38c13681170542 0x2b6c4ba844505f6 0x13341ae87cb093a 0x2c640048ad5071e) (w 0x16e42118421032a 0x1f1c22580810b66 0xaec26b81191022 0x20602185250a4e)) (q (w 0x160c220810d0d75 0x2ec20cacb4d09a2 0x1eb43d287b50896 0x2eba0fccbaf13aa) (w 0x128422080ed168a 0x2d742fa836b03f2 0x1494293819515ab 0xe1a0cac0810086))) (q (q (w 0x11ec268843f06a6 0x149c56a8b4d10ce 0x7404080430a4a 0x3b41544195832a) (w 0xd743438445070f 0x9b457485810e02 0x134444786090aae 0x170410589d50f76)) (q (w 0x16cc2fa885510ce 0x2b5607684b293ab 0x9b42c0835d088a 0x7e4250888f0c12) (w 0x16cc2fa836b175e 0x12cc42b41f993aa 0x220c07682a90416 0xc9c1ae8693088a)))) (q (q (q (w 0x223c304826d0b02 0x17d44ea81f909a2 0x149429381950b66 0x8920cac0810086) (w 0x14d40078a83002a 0x134426388d7137a 0x1cac0f282890536 0x149c15d8b290b76)) (q (w 0x2efa0fcc5cf0a4a 0x89610580f513b2 0x2b0c3e58b170939 0x1aec189838f12fa) (w 0x13442c18adb0e56 0x215422582250f76 0x20ac3f1885d0fca 0x173c293836b09ae))) (q (q (w 0x7e421084230b72 0x46402185250a72 0xa262aa88d6844b 0x1f841c7822f05e6) (w 0x3d4528429b8e56 0x232c5b18b0e85e7 0x1a6c16c86410dca 0x5419389bd0d2e)) (q (w 0x214c3ec86d1006a 0x173c3da882110a2 0xbec3c344b38896 0x5427189bd08fa) (w 0x1eb43d287af0d1a 0xbcc22585cf0f72 0xe12259c4b30416 0x2756039834d0816)))))) (q (q (q (q (q (w 0x214c3ad89d9801e 0x1ee44ec874895d3 0x12cc574820b05e6 0x10dc225836b11fe) (w 0xaec14d84a1099a 0x7e421084230a4e 0x89408c85250a72 0xa6e0218081032a)) (q (w 0xbec38a8a5711ad 0xc9c3e5849d0d32 0x25d43958557071e 0x135c112829b09a2) (w 0x10842e780810a4e 0x149429c819503f2 0x265a040c1190086 0x26a42c687111112))) (q (q (w 0x203440b88150ab2 0x221443341959026 0x20ac42d87e310d2 0x89656a844083f3) (w 0x33c39a8b1b0c35 0x177c2dc866b018a 0x89416f855d15b2 0x2e94540838b0b8e)) (q (w 0x14fc23d82d905d2 0x1a342e0820b0a02 0x1fac42c886b14c2 0x2edc347883310c6) (w 0x6540fc844b15ee 0x2041b582bb0a4a 0xc9a112c0430a4e 0x2eda14dc5c51262)))) (q (q (q (w 0x7e41128af70942 0xdac2938525032a 0x65602182bb0102 0x129c125869f06b1) (w 0x8962ac8ba883f3 0x892179c2d9151d 0x2cc4558820d03f2 0x16f42258b650d1e)) (q (w 0x204c40688170ab2 0xaec1b58805101e 0x20402185250a4e 0x89607f82a883f3) (w 0xd4c07684378a2e 0x82c2df8afb0882 0x15945d644b38a02 0x230c50d4885894e))) (q (q (w 0x15434a8af3172e 0x12cc20d865b064e 0x1f8c415820b10b6 0x22142df844b15fe) (w 0x136431e8a288967 0x221425984a11416 0xbbc3c48691003a 0x112c2df820b0d1a)) (q (w 0x216c3f1886910aa 0x2040fc836b1056 0x10c15d85270a4a 0x43456b86b88967) (w 0x244421f844106a6 0x23e43d144d9973e 0x1272348c46b08fa 0xc436587cb05f6))))) (q (q (q (q (w 0x1b2e2d9833d069a 0xe141a9835d15ad 0xfec3a580730d96 0xce434884e907c6) (w 0x13642d984230842 0x1fac42c844b0d1a 0xdac26b88330fda 0x7e425982ef11b2)) (q (w 0x149c2928081032a 0x1ae226cc0430576 0x21c0e189111332 0x1e8c2d982fb017e) (w 0x1d2c235847d0d22 0x1a3447f84e313be 0x112c25084c9099e 0x20cc3f5885909b2))) (q (q (w 0xdac25982ef15ee 0x1494040819503f2 0x10e02182bb0a4e 0xe12040c4230671) (w 0x6ec021419586a2 0xbbe2dc82a083f3 0xd6a1a8c3d1069d 0xf1c27344b38d4a)) (q (w 0x141a1e3c3e506e6 0x139a26cc3410a8e 0x1041ac468d96ce 0x2b7c10882ae8d23) (w 0x84633586670c36 0x1b2e1e283c10a25 0xb4054468d8d1a 0x12a4273402d8156)))) (q (q (q (w 0x1d2e263843e8157 0x1782108c5c10421 0xf5c1b4478985ca 0x56247fc51f110b) (w 0xffc27d49318172 0x1cea4ccc4c3132f 0x171452049d98b5e 0xc72520c5bd0ab2)) (q (w 0x24b218cc319046a 0x1f3a18ec53f0b8a 0x2a2a355c3f90d56 0x10ca496c5a30b52) (w 0x16943798a57922e 0x179649685e50a0e 0xda2496c8ff0c09 0x41c46a4a8b808e))) (q (q (w 0xf5c28f8580951f 0x2b5e1fd859095ab 0x110c22083d506d1 0x15642fe4ad98846) (w 0x163c4f784e895d3 0x2bde04280ac95e7 0x138a564c3431591 0x90c38149939326)) (q (w 0x29a62de8a6895f7 0x1272587c501167d 0x18c550449d871e 0x2c6652e85f8962f) (w 0x10c2564c44d1591 0xd0c21a4b1b8c3e 0x14042844b278892 0x2cfe20984fa9663))))))) (q (q (q (q (q (q (w 0x2d160ed81dd0555 0x74409680630ea5 0x2b1c37a4b4d833e 0x6b4199832d1322) (w 0x1a0c37e8b06958f 0x17045684b5d855a 0xd7c43f88210ce2 0x3b421f880504f6)) (q (w 0x2b4623284630882 0x19e4322844d0251 0x6bc56888190526 0x52c3c882e30192) (w 0x201413d8773022e 0x1194231844101da 0x2d96172877495a3 0x2b1c5b3c4f71039))) (q (q (w 0x110408387ad0266 0x1184231846515a2 0x118c23284410172 0x119405c8440958f) (w 0xd7c2814ad188c6 0x2e5e3568b568a07 0x19c22688a50c86 0x209c2dd85031032)) (q (w 0x140e3c882bf0ee6 0xccc19785c116b9 0x11345678b6696bb 0x20825b3c32d00ce) (w 0x2d9c40c835f16ba 0x1e440d7850304f2 0x3b408b81890296 0x119c4028441087e)))) (q (q (q (w 0x2b44230846308ca 0x2b1c3f882bf0ee6 0x140e0d88ace88cf 0x2b1e44384ab1675) (w 0x2d2a567c52711fd 0x6ec0944ad188f6 0x32c23e84349677 0x148c583882096bb)) (q (w 0xcbc1b983f51056 0x1bf43568333065a 0x2e9634a832096cf 0xcc413d82e50b5e) (w 0x2d2a5d6c5c50666 0x104c2794baf8912 0x2ede07a87ac9763 0xbac5e3c4891355))) (q (q (w 0x67c0e78791179f 0x2f66045889297ab 0x2f6e0e781c902a5 0x2f7600c800f0655) (w 0x209c1d68bdf8806 0x2f8e069829297c3 0x2c1a5f2c1470f21 0x2f7a583c333065e)) (q (w 0x134c3054bdf881a 0x2f943d64be78ae6 0x10cc362832297cb 0xcb419880d305c6) (w 0xafc0fc87728d8b 0x1b145f5c7f117d3 0x2fb63c8847d036a 0xab2527ca4f0859))))) (q (q (q (q (w 0x14944104bef91d6 0xccc196899097e3 0x10b436486f117e7 0x1bd25fac32d0662) (w 0x2fde1058a5994b2 0x149441081f117e6 0x2fd65fa84491032 0x2fd45fcc2bf0fe1)) (q (w 0x6ec2258a4e97eb 0xcb41988bf50ee6 0x2fd60fc87f0949f 0x173c38e85bf1065) (w 0x2fee19983310b86 0x19ec43f82d90bde 0x34421886cd0d86 0x9ec19683310896))) (q (q (w 0x14f438a859097fb 0x1fc3a94bff8d32 0x30060cf81bd02fe 0x30042f78bfb1741) (w 0x2ff43b980dd04f6 0x1aa2600c32b100a 0x206422483790e4e 0x41c09d805300ea)) (q (w 0x1dcc06e832d065e 0x58c0ac846b17fa 0x1fc460082d9059e 0x2fb4527846b17d2) (w 0x293e40284670656 0x2fb62e7831314ed 0x13f426183af001d 0x125c25f84f697fb)))) (q (q (q (w 0xb3c0ac8157038a 0x7145fe84f69803 0x17cc2f785d302b2 0x2ff66008827092e) (w 0xafc3b9844d147d 0x1d4c0d986c50fe2 0x20645f084051056 0x130c196899909f6)) (q (w 0x18c566499988d6 0x32c4518819089a 0x72c0c487730ea6 0x3c4cc819f0392) (w 0x17b423584930a7a 0x55c0a982d50bde 0x20746008bfd0f22 0x119c1968827149e))) (q (q (w 0xafc3b949998656 0x2f8620284fa949f 0xa545fec67b0de9 0x20641ae84429803) (w 0x11041ea84429807 0x2f44138019180b 0x1b145fc4c078172 0x20743c881b50d8b)) (q (w 0x17bc23584930932 0x138c4628b5c9813 0x20743c881bb0896 0xcb423584930932) (w 0x30243b985ef1402 0x280605c80bd180e 0x2f92603c1c7127d 0x141a5f2c1ad036a)))))) (q (q (q (q (q (w 0x17cc29e85fb0e6e 0x128425d80190926 0xccc19688270882 0x1cde2df80b9017a) (w 0x110422183d509a9 0xafc02187729813 0x1a7419182e30fe2 0x110425085fb0e86)) (q (w 0x30240a387910b7e 0x2f439b881d17ca 0x170c2e788330172 0x241c14940439402) (w 0x1cde196833101a6 0x241e0f886590445 0x4ec029832d0e4e 0xb6417d81630fe2))) (q (q (w 0x1b12500c0b9016a 0x235440e8be508fa 0x2e405e879102aa 0x10c1678a010d8b) (w 0x2d762258b5c9403 0x207419186951186 0x1e440aa81af11aa 0x193c33c4be5865a)) (q (w 0x3d40d3887f030a 0x51c17d87ad0fe2 0x4f422084a117ca 0xb3c16c80b9017a) (w 0x26640218a010ee6 0x2c1a021c467100a 0x1334220464f8b82 0x2666327882090ff)))) (q (q (q (w 0x1eb4267844706c6 0x1b0c48f889f110e 0x21fc419844915a2 0x6ac3a9487f9806) (w 0xf741e78ac70b0a 0x1eb40a981171066 0xd745cf8b29087e 0x20bc233813d100a)) (q (w 0x2e419580ed0086 0x64444387ac8357 0x646440843f1066 0x182a1eec1bb13ed) (w 0x161605c8bd3031e 0x56416a82d10c19 0x2e42338585113a 0x1eb408387728b0b))) (q (q (w 0x1614419888707ba 0x227c0c8843d07ae 0x2b4436686c30c8e 0x3b40d588190892) (w 0x20bc40e880510fe 0x9ec3f841918086 0x221c39d82bf0b5e 0xccc19881070f5a)) (q (w 0x27320d5c5c50b7e 0x2b4436683dd8d3a 0x6ac3b985858896 0x20842e085128357) (w 0x1b0c2ab8579123e 0x112c0c78ad10c1a 0xccc1978773022e 0x2074021882f100a))))) (q (q (q (q (w 0x280657c832290ff 0x20840d682e50b82 0x18343f8857904f6 0x1eb40ac82d1057e) (w 0x6ac419887f020e 0x119c40280ed0872 0x16cc40e8043105e 0x223a0d5c1910846)) (q (w 0x133422284cd07ae 0x112c52787f08873 0x230c2d78ad104f6 0xcc43d688870e76) (w 0x21fe2e285bf0666 0x1124222835d1031 0x1c7413d8bea949f 0x293c56886c3158f))) (q (q (w 0x16fc2e2887f099e 0x6440d584391066 0x207440283330662 0x2b1a0c8c043105e) (w 0xccc19885bf0b8a 0x2d020d5c6c3105e 0x20bc56886c90de2 0x21fe29189988873)) (q (w 0x1b0c48f84391056 0x10e6417881d15a2 0x293e16a82d10c11 0x1b12563c1ad09c5) (w 0x1d41958147029e 0x6ac21980c10276 0xcb4198818b12e2 0x41c0c0882f08f6)))) (q (q (q (w 0x1e4406987f0829f 0x30409d81c1057e 0x1b0c48f8b068317 0x20842e0818b0866) (w 0x108c19c835f00ea 0x41c0a78441088a 0x11ec19683310f9a 0x291c09d414f905e)) (q (w 0x2c03a815301ba 0x6ae105898a8317 0x1b162e082bf0fe2 0xcac05e88d11331) (w 0x247c366869d0316 0x1284304418b8d86 0xb5416881ad030a 0x20cc0c580ed1262))) (q (q (w 0x1b0c328889f110e 0x1eb4417813d0d9a 0xcc15f81fa8317 0x3c03a808b069a) (w 0x24c41958153045e 0x2fc216ac8270172 0xc8c34988830d8a 0x67c15f87f105ca)) (q (w 0x110a443c8050276 0x1d419580bd0706 0x10cc06082d5110e 0x1dcc40c814f0316) (w 0x64421c844b0892 0x119c402832d0662 0x10c417881d08f6 0x53e4138bde817b)))))))) (q (q (q (q (q (q (q (w 0x55411782d1157d 0x53c27d892b039e 0x2eb43f841558f9a 0x20ca0c5c5bf057e) (w 0x27644394191897a 0x12f441985bf0b8a 0x9ec19983310942 0x5543ba882a85a3)) (q (w 0xb94168818b1066 0x144a0aac2bf0fe2 0xcbc2ac88b314ba 0x55405e418b8666) (w 0x20142338043105e 0x55643c8b40817b 0x21ca168c4bf0f59 0x16fc58386fd0e7e))) (q (q (w 0xbac4d542d58942 0x67c0b2846b0f22 0x1bd20b2c4fb09e6 0x67c557432b8d3a) (w 0x1a744db832706ee 0x19c5a086f50de6 0xcb419785251032 0xc9c0d382d08873)) (q (w 0x20bc43987430d3a 0x248458342d18942 0x7c460044679682 0x113453d477597e6) (w 0x20ac40c8b4100ce 0xcb419785230a4a 0x206422689d0910f 0x26dc5a0882b0a4e)))) (q (q (q (w 0x2c1c37c86ff10f2 0xcbc44388210b82 0x10c05e8773065a 0x72c27d4043900a) (w 0x23461978226817b 0x19c46888871041 0x266621081589263 0x441b08583087e)) (q (w 0x2764498881893b3 0x10c40284bd149e 0x10fc02784409263 0x1034201801493b3) (w 0x20820b2c82702ca 0x20bc2e2818b0872 0x276421081651056 0x24c441982d1105e))) (q (q (w 0x1b220b2c8050086 0x161440e42d196ce 0x2d2a0b2c82f02ca 0xb4623d844905a2) (w 0xafc074849509ed 0xb4440e8bdb0276 0x11c1b28819002a 0x2764222842106c2)) (q (w 0x4240048011104e 0x12f416a883281d3 0x149c233882a85ab 0x207416888190873) (w 0xb5641780e905aa 0x227c25e88731065 0x2d0416886eb103a 0x148c292882b1032))))) (q (q (q (q (w 0x3a425082d51042 0x20140b28773105e 0xed42aa40e98086 0x30415087f082cb) (w 0x191c43c812b17e6 0xb461bc86b10d52 0x4243b9844d00ce 0xb56196832f01da)) (q (w 0x113403380f505a1 0x61a168c32d065e 0x194048813b033e 0x88c101863100a6) (w 0xe24170898b171e 0xc00088250f92 0x19ec1488805000a 0x30434386610ca2))) (q (q (w 0x26440f887750dea 0x1dcc15f87f104f6 0xb3c0fe82d505a2 0x56411782c305a6) (w 0x2014199832d0f5a 0x10c0048011027a 0x27d2000c5251032 0x142c3c887f103d2)) (q (w 0x304235847d17e6 0x1aa421889a110f2 0xfd45b389890d92 0x425f881d0892) (w 0xcb4198832f0942 0x20ac07488050666 0x629288190a46 0xb540ac822f03f9)))) (q (q (q (w 0x276422285b90222 0x2242001c0090022 0x422280030222 0x206402183670022) (w 0x118c4ec40018a4a 0x6021800108ca 0x17c2001c2cf0bd9 0x55c17d82a102d2)) (q (w 0x16cc2dc84210006 0x27643f881e90a7a 0xcb45f9850b0a0e 0x1b1a001c0110666) (w 0x246196832f0892 0x1dca0abc3650889 0x20cc3d68a150d8a 0x5a610584bd097e))) (q (q (w 0x25c415f898d0fe1 0x5a440e820b12d6 0x1284504897082d3 0x82c0b48773178a) (w 0x1a1c43c873f0006 0x1c0437c86fd0d3a 0x3a40008821160e 0x2df2000c043100a)) (q (w 0x26845a0850708d6 0x24435488c310f2 0x149441588190892 0xccc19683310a46) (w 0x293c4cc40039066 0x2a9c25e811113b2 0x20cc1b38003103a 0x42e085bf1042)))))) (q (q (q (q (q (w 0x60218011100a 0x162a001c1cf09ed 0x13da021c50710f6 0x34421840e9838a) (w 0x26420b4c32d0662 0x148c415809113f2 0x18220c3c333065a 0x27fa161c605094a)) (q (w 0x169c168c7010d0e 0xcbc2ac818b0a36 0x111a0c5c20b0666 0x16cc2f742d386ca) (w 0xe262d989d885ab 0x2362231caa30be5 0x102427a4465897e 0x7145db8b4c88cf))) (q (q (w 0x16160d383228a37 0x13ca0a7c015029d 0x545ee4631897a 0x100c413814e8d8b) (w 0x1b1641386c4829f 0x55a363c2610b31 0x30409d41578212 0x1f2625a89248eeb)) (q (w 0x209625a84bb0d89 0x21ee25b85d508d1 0x1fc413d82ed0e6d 0x22464178791057e) (w 0x24962358493092a 0x1e44498c2e31279 0x9ec27e819f039e 0x249649282bf0fe2)))) (q (q (q (w 0x12fc3d680f51745 0x67c0c889718942 0x20cc0d089708323 0x1e4425f84bd0f5a) (w 0x1dcc0c884fd092a 0x11344fb4191924a 0x25c60d383268343 0xca2476c8ed0645)) (q (w 0x10cc366869d05d6 0x67c41787910196 0x13ec2358493092a 0x24943b9819109e6) (w 0x646402832d0662 0x1a5443c85d91681 0x10ca492c2eb0652 0x6824ccc32d0662))) (q (q (w 0x191c1b1844501da 0x1b1406589990d9a 0x11ac492882f091a 0x2084292881909e6) (w 0x1dcc0d7891f0c9e 0x125c44341a1857e 0x209427981a10f22 0x193c41082bf0ee6)) (q (w 0x73c16041a1923e 0x221c41284fa910f 0xb8c3c848878322 0x1bd433d8291110e) (w 0x1fc413d899103e2 0x2014199832d0342 0x131405e41a18322 0x2f143a987ad017b))))) (q (q (q (q (w 0x1c04110868700c2 0xafc3b9820b160e 0x262c40247ad8b82 0x2c1c38086870fe2) (w 0x195c3d685c10416 0x62c41988050342 0x2d5a0c5c8050b82 0x1fc415f8773089a)) (q (w 0x208429288191322 0x68435386eb0316 0x20620c5c333065a 0x1dcc29388d100ce) (w 0xb8c39b41a1857e 0x11ac16081cf0f22 0x68440287f104f6 0x208441284f309f6))) (q (q (w 0x6440c5882b0a46 0x1134473418b900a 0xcbc235848f0f22 0xb641904191865a) (w 0x1e4428d81790343 0xcc42188baf0182 0x191c34e8001100a 0xdd435488c30d62)) (q (w 0xcbc196818b07c6 0xf8c033819100ce 0x27620c8c44d0316 0x123c44843758842) (w 0x2f5427b451b88d6 0x1084000887b1066 0x20640c887730a36 0x2fc239bc5d9100a)))) (q (q (q (w 0x108435f44398872 0x10e621c85c11042 0x1afe2ec88050e6e 0x193c10085211041) (w 0x1a9c330891f0442 0x1d4c03283770d62 0x10141e883cd1032 0xcbc35f86c507fe)) (q (w 0x62c1f18805065a 0xddc0aa86a88d7f 0x20643a9815580ca 0x53c1ff84051056) (w 0xf8c196832f0d8a 0x10e440c47378bb2 0x11a428d87730322 0x435f85b10b6e))) (q (q (w 0x20140c587370bb2 0x14842db843e8323 0x193c10088210873 0x1a9c330891f0442) (w 0x1d4c03283770d62 0x10141e883cd1032 0xcbc24686c507fe 0x1f2a28dc3e3065a)) (q (w 0x80441085210b62 0x198448f82210c9e 0x1941bb86b10d4e 0xf441e688190ea6) (w 0x1b140a783ff080a 0x53e1f1832d065e 0x53c2e8842108d1 0x62c00088050a36))))))) (q (q (q (q (q (q (w 0x64128191105e 0x20cc5fd82a5112d 0xebc1d685eb0b9e 0x198443c82211682) (w 0xddc35886a90d4e 0xcb419784a100ca 0x102440c83e3100a 0x103c3a9840d1056)) (q (w 0x1a5a0a7c18b0002 0x194194837712de 0xcb419785f305b2 0x5520c8c4f7033e) (w 0x53c0c8832d065e 0x20641d783ad07c6 0x1d4c206882b0812 0x60c58001081e))) (q (q (w 0x53e0008be91039 0x1be443c8bf30fe2 0x201429288210c9e 0x1bfc4db809082ab) (w 0x20740aa88190c9e 0x2082048c8050002 0x53c3f88091030e 0x440e81551032)) (q (w 0x53e17282908123 0xab20c3c8b90bf9 0x112c312418b81da 0x21e44c88bf88323) (w 0xccc402887f0df2 0x24619680911056 0xa9620880870159 0x2fd40b48b970d91)))) (q (q (q (w 0x1dcc000881d089e 0x60aa88190122 0x1102048c0ed055d 0xe4c26a41558842) (w 0xcce25e860482d3 0x2234c4c11729 0xbec150451b857a 0x18961858a9c8b63)) (q (w 0x9c411e85d705e2 0xd9c040464f84e6 0x25a2040c4450882 0x35430e46bf8376) (w 0xc4c5b446c5818e 0x6436947378b9e 0x1d4e3bf800f002a 0x1e4624684210f91))) (q (q (w 0x1eb61ff84090029 0x8f23e4c309145d 0x17ac12b88058596 0x3c5aa42578bde) (w 0x10843a5482590ba 0x41608288fa8e97 0x160243fc10b0889 0x2bc2137c26f07be)) (q (w 0x7e43ea48878cfa 0x195c4418b449123 0x7740a748b995e2 0xbac445414f83b2) (w 0x18456944838906 0x2bc44fd8b369117 0x142a3f1c7e30a7e 0x239e43c88d18686))))) (q (q (q (q (w 0x21fa47dc10b0885 0x1840974925897a 0x1f642e088b892d3 0x22e615d87c50a4a) (w 0x25f446b853d0a11 0x27fc3d287eb17da 0x1f740eb81dd178a 0x220c32c887903be)) (q (w 0x1f44033821f0cae 0x1dac0ec81db1172 0x75e15d87c5057e 0x1f5415f81f90ed5) (w 0x15bc51741d783ae 0x1f4650f8af08f4b 0x14523eac3f50b1d 0x148c3f147dd9756))) (q (q (w 0x1f142e087d90fc7 0x22e60eb87e70576 0x75e0eb87e30fcd 0x3b43f58353154d) (w 0x247c15789ff0a2e 0x77c0ee81db1106 0x77c32b8af083bf 0xaec3e281d70fb2)) (q (w 0xafc3b588911172 0x18342d9844683af 0x1d363a6865883bf 0x1f023ecc3f709d1) (w 0x246a0a7c1d7029e 0x9642aa47e385b2 0x11e459942598776 0x224624b85ee8aab)))) (q (q (q (w 0x13f245cc67b0e01 0x250427e491b879e 0x27e6343898a9333 0x26323e8c7d10ced) (w 0x1dac15e87c5110e 0x75c3e081db144e 0x21e459b41db8fa2 0xb6446b86590a7a)) (q (w 0x76c14887eb15e2 0x75c3e081d903ba 0x53c3f341d78fa2 0x13da0a7c7d103ae) (w 0x105c54841d7897a 0x76e2a785f283b3 0x145a0eec49308c5 0x105c27d44638d82))) (q (q (w 0x297453446c183a6 0x146e28d87728ed7 0x2d7a281c44b0a05 0x4456c4773890a) (w 0x1f162e789bc8f83 0x222a3e8c1ad1795 0x70c0b547e7836e 0x39c00580ea82d7)) (q (w 0x3ae2268b2c81cf 0x1f723f5c3a116c1 0x4450647dd8b7a 0x11e41c648878012) (w 0x14044c8488b88da 0x29cc4bb8776937b 0x17cc12c817e92ef 0x82c2e089f884b3)))))) (q (q (q (q (w 0x170430b821c93f3 0x185e0f8827b0416 0x5624c2c9850859 0x5f40bf800b038a) (w 0x23e2017c02f03fa 0x142a0bec5d10922 0x14524fdc29517fa 0xbe42f949e193c2)) (q (w 0x12f43604a098a9e 0x285624b8258941b 0x16a41a085410a0d 0x2a762108446944f) (w 0x35a551c25f0ad9 0x35e0a7860f0c72 0x291231cc57b0c19 0x14dc53549839306))) (q (q (w 0x90c2a54a6b8a42 0x90e2d4850b0a0e 0x13e22a5c91b09ed 0x1c8248dc40d092a) (w 0xba42f14aaf90f2 0x2b4e0db832895a3 0x5e413582551009 0x6660cc88e502ee)) (q (w 0xab4155803d01f9 0x114023844481fb 0x23a647485fc900b 0x14241d3854311e1) (w 0x29ba56cc14f0a16 0x1b40ca4af186be 0x1a741904af98012 0x21f2594c735160f)))) (q (q (q (w 0x1014007487d84fa 0x53c53e4b2d881e 0x1ce60a7873894fb 0x183a4bdc14f12f5) (w 0x53c003460f829e 0x184e0a78612800f 0x187255bc14f156d 0x53c30a461d829e)) (q (w 0x186e0a7861a8c2b 0x19b2335c14f0cd5 0x53c333466d829e 0x18d60a786348ccf) (w 0x15a231bc14f0c6d 0x53c4784569829e 0x8a60a7822891e3 0x2b7a599c14f1669))) (q (q (w 0x53c1084adf829e 0x53e0a786c48423 0x141a362c5a1140d 0x2152503c8f10682) (w 0x19aa59ac55f0aca 0x1b144a54b378c36 0x3444d6494b8956 0x252c4d887429683)) (q (w 0x183c315494b835a 0x18ae0f882948c1f 0x1b6a5a2c3f511d1 0x212400c800f002a) (w 0x1697 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1491011),(1,1013431976714281113),(3,1805979735667294212),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(22,7674638256168252850309),(23,4564086920332305395242191732056212),(31,13208400238163494363143),(33,4169459615997574643780),(64,1040453570586132612),(72,11437661434118532382758),(78,113260906021007),(85,106389051190798420002734111),(88,129660319644891343849947155),(94,1148541613997547665),(95,99516473909395),(107,163423802254450952530827460612),(115,98966516727957),(116,1013431976714297501),(117,180325276262425),(126,767606849055078314029862813714),(127,2941239),(130,5866771764703707332743),(162,77077913330971473979130015),(167,1842008535035191302),(170,14899962006),(171,122059683471495),(178,131957301747884),(180,9371954918370355814558),(181,40047740004103236510477773172806656135),(190,139102919237789),(195,38387453493361539205955616),(197,1396198905532047410),(200,563003285909708825),(201,5172611206760463164503430465314973),(202,7674764379501364314244),(203,72845418376549429549342860),(204,318541185977412686956187226029941211709588),(208,2621629),(213,1396180762583556149),(235,140202833838240),(236,1085491215993135249),(237,1139543211641372845),(238,1139534414541717664),(239,9408911456362265297046),(252,12147499033),(253,12081004709),(254,11544076420),(255,12080947332),(258,122408425186410819356295234),(264,3456759802610970293228846808983953707041439748),(265,10847144912193109417990),(268,126455515504774),(274,197366028484630),(275,56629546901512),(276,307041168527758110209454997532),(289,110025384225219668114767940),(292,15975366789580596740108),(293,119688342092277903713206338),(295,1548453),(296,837769598330101906),(299,76473782516625421978943650),(300,76473413518675958738165908),(307,68727060471846),(311,131957436235919),(324,9408979020252683141292),(325,1144045712428351662),(331,15643401961846073491485),(333,572025879736934432),(334,900805692213108757),(338,72845344589573134576918664),(339,1139543210634682525),(340,170427993604118),(344,819740900598718518),(353,9408965509455546138830),(356,15385134029617613914138),(360,1616862088905768998),(361,999914579889930375),(362,139102986592444),(375,950362887616233620),(376,8633927506343123763357),(377,139104999022653),(384,138551150149788),(386,210564060921964),(388,9408893424920318804130),(395,628940642055360348704992313486),(396,139650796011678),(398,572025880072560750),(402,563009333223718944),(405,2924865),(409,140204511707361),(410,13423386756),(411,896305396087570564),(412,950348591616016516),(413,124804368744580),(423,1144046262788145326),(424,1144046262788169902),(428,1468216364308684806),(429,1468229558850871302),(436,1035941177416278150),(442,14899961991),(451,170434436194342),(452,16846143623),(454,15053020595190753755202),(456,923326993851793540),(458,932334193106534532),(460,986377388634980484),(461,119860593524899),(483,871608923153180823623779778592),(494,29058932761),(510,10957762314144546209800),(539,35667112149301994902044694),(540,1071983719806976166),(557,126035018123768025208995866),(561,108207051885482860381749286),(562,123708548309127),(563,8302034753246612496544),(564,1148557009375469775),(568,106390158035981287140098077),(577,37783433305411993647448093),(590,1008927827197288604),(594,1080995317645164735),(601,1837524728295251974),(620,1603350193397932105),(626,34156139337734042524712992),(641,436886549196644360),(653,548888),(668,1884387),(677,123709823770784),(682,12987016787981637361696),(692,519972560421519405021911862392804667146284),(693,13503584177088541343790),(694,13503584176538181550126),(696,56628540080136),(703,1144046262788341934),(704,1080995317645164718),(705,140201222725767),(706,175925887229977),(727,15385134061506068627506),(728,9334867750697129189524),(747,1148555905367113890),(754,114852565035847540839776276),(763,7748752016770343659936946055667744),(766,210015244632158),(767,194072326029406),(775,1193490186344906756),(776,138551887888453),(777,1769950938648330244),(778,1787965337157812228),(779,6912663605),(780,126033542186047456325828627),(781,1823994134176776196),(782,1842008532686258180),(783,195720318181444),(784,15385147558010628374588),(785,2433056),(786,77078245219249011094184093),(787,176479200444496),(788,15237542059880044871702),(789,169328347856916),(790,3350793),(792,140202833838288),(793,3547409),(794,1751958533056086060),(795,1769972931565568044),(796,9408965504507206680751),(800,3449113),(802,3514649),(803,3547417),(804,11207442440),(805,227805752716839498075793948684),(806,3514653),(807,5172611206758950477435745191829649),(808,3547423),(813,2550398984),(814,115464960131176044576833604),(816,3547433),(817,15237560077027937501210),(818,12987070831177568550944),(819,1783483730447679532),(820,14499618272979467206722),(821,1819512527466643500),(822,1842030525603495980),(823,14794766178158820032578),(825,2531625),(826,169328817643540),(829,3547445),(830,2548009),(832,4686022485557503213606),(835,3547447),(836,14942340130748496445506),(837,572008833682432038),(838,7261974183562067068803485467795488),(839,508960090113024032),(840,1468216364308684839),(846,3547457),(847,3252551),(849,80273342496875),(853,37783101223474724014792712),(854,3481929),(855,2941257),(857,900800198816596040),(858,1134987379439861884),(859,14610298737421724516418),(860,1143994578694602878),(861,1080944183911415920),(862,819735405523927094),(863,86871619936289),(864,1085491220153835665),(866,210015244501043),(867,8892402629995650343087),(869,13208400238163494838351),(872,1035908187637710950),(873,684627416702812184),(876,12950091770787864870978),(877,1008886589873487968),(882,3514721),(883,810728206269186100),(886,1878060424416133188),(887,3449189),(888,3481957),(891,2941225),(893,3449191),(894,3481959),(897,307042983687519092713074475052),(899,1531274456948473924),(901,657604719426961424),(906,3481969),(907,180877246955600),(910,15237560108916392214578),(911,572025879736934438),(912,1603450799382765588),(913,5608458778881888428056),(914,195720318058549),(915,229252738285621),(917,9408979020254428250318),(918,138548934582325),(923,140204712517791),(924,6247244621162532862840330510303238),(933,17114554566),(934,163284725284900),(937,981897982155882520),(938,563012082338275353),(942,572019281996005431),(949,13245334269153927553118),(953,229256563720269),(954,720660063086247957),(964,1711436586065690677),(968,139103322202266),(969,9408893443614701092999),(978,1148557009375518910),(982,8634089656273023344775),(983,711649014467035166),(992,126457260195987),(994,140204712763580),(996,77078356124919273377595554),(997,1139548160786137292),(999,1657393389932978193),(1000,69826371133471),(1002,1657386792662081609),(1004,106389051208817216156074001),(1006,4685968447312663134246),(1008,9408979010355870482590),(1009,139102985756733),(1011,48380189507601),(1013,1711563579859804237),(1017,8855473082259450224692),(1026,14899290247),(1027,139651399532613),(1037,98966516506685),(1039,1085491220154384591),(1041,1148550411231920335),(1042,1080983771162443888),(1044,169881795051556),(1046,21542256676),(1048,115461677079162465094197366),(1050,106389641527147772021833753),(1078,23689740296),(1079,2892057),(1080,1720444885033467998),(1081,1720444885033271351),(1082,114860497212369227316133956),(1083,210015244501075),(1084,3416421),(1085,9408852908469007302810),(1086,1387141674538803225),(1087,122059079737497),(1088,140201827098822),(1089,3383607),(1090,1076486768202145926),(1091,995384038536683655),(1092,3416445),(1093,15053020599040051101762),(1094,14093884496544902553703),(1095,140203706269907),(1096,1139548159779242141),(1097,544759509646406076895413289100),(1098,314474553264218049228617482272),(1099,1860056471401062422),(1100,8302039248048467902494),(1101,140204713017564),(1102,140201826705561),(1103,3383679),(1104,3137917),(1105,123708951306390),(1106,1261023840260243464),(1107,4612235519711582584912),(1108,37783433377478385121067088),(1109,8707854093673433104436),(1110,1612353545167495238),(1111,1866130252360779871084523250941964),(1112,11843206029682604687368),(1113,1720444884832100455),(1114,140204712886460),(1115,15772401790),(1116,2941237),(1117,123152148201544),(1118,3449141),(1119,2548021),(1120,195718640336932),(1121,3416405),(1122,2892117),(1123,2892097),(1124,11843246596168339816480),(1125,3579091737048506662944),(1126,2629941),(1127,270245118056103968),(1128,195719647010852),(1129,3449173),(1130,123709152288918),(1131,140204713017532),(1132,122059280867463),(1133,1720444884831944759),(1134,3137857),(1135,2629943),(1136,1445688469291827220),(1137,270245117116547092),(1138,67101249760377172994998414),(1139,229254751658020),(1140,572019282465767504),(1141,2547744),(1142,563017031214399520),(1143,196270409744464),(1144,262470492037476332793191841836),(1145,905332937381265540),(1146,15348127969073642995744),(1147,7047444454062500708488),(1148,1139548159443640477),(1149,115462009970841),(1150,2891808),(1151,131405062922374),(1152,3416373),(1153,1139543211641512124),(1154,1139543210634739869),(1155,27917721608),(1156,26599393603823845285068820),(1157,187473981096004),(1158,3615958200298821156884),(1159,12581116358017210253344),(1160,115462211100807),(1161,3137568),(1162,29319845722925072281501716),(1163,3514709),(1164,1134990675491397656),(1165,8892344075503711551645),(1166,123708346982550),(1167,3383655),(1168,2941285),(1169,1720444884563509339),(1170,1148541613326655641),(1171,1139534415682732237),(1172,123709018079325),(1173,1148541613997547673),(1174,9408965499557928034438),(1175,1139548159779184797),(1176,29140413841437),(1177,84122774044702),(1178,4685743240939793858592),(1179,37783433282875301464145940),(1180,563017029805178925),(1181,32988905865236),(1182,270245118056071197),(1183,7416311777694326096017),(1184,21476155452),(1185,1135017065582436441),(1186,900818888030887988),(1187,169328817643570),(1188,176475643224114),(1189,572010483016966175),(1190,900803494868099096),(1191,38388006873147058443141158),(1192,3624304664),(1193,10268098612),(1194,900819987542515766),(1195,19864657958),(1196,1720497661725851766),(1197,27649343520),(1198,3121473),(1199,25568968736),(1200,32988906012710),(1201,2629929),(1202,1387154318989631508),(1203,202318529044560),(1204,10330573015638421438481),(1205,21475631135),(1206,28253265958),(1207,3449161),(1208,21475090457),(1209,240188176162202194881391362056),(1210,140204713033950),(1211,109961364504585),(1212,15385733114479583625284),(1213,262474420603587145679784525828),(1214,9335106447525834768546),(1215,3449129),(1216,1387141674270367780),(1217,114861087508182335874367524),(1218,27808540847432598708322312),(1219,139102919057565),(1220,1477229061658452038),(1221,1396180759362314278),(1222,1396185707164639270),(1223,9335106447525364908189),(1224,195719646969909),(1225,314473646569853338256736452640),(1226,15348127970173423124512),(1227,1013431975842226336),(1228,1441275590582337596),(1229,1531278305037680660),(1230,1139534965237235890),(1231,12544222867670365020189),(1232,1531274456747098185),(1233,12215058485),(1234,3579091739248066789408),(1235,1531274456746983475),(1236,1080963974516547638),(1237,572025878327296032),(1238,270245118056071188),(1239,9408843885324619137198),(1240,29058629664),(1241,563017030878855200),(1242,563017030878797856),(1243,3514697),(1244,2695465),(1245,15975276702193544232968),(1246,195719982514229),(1247,10330856773201741160456),(1248,98966515687445),(1249,3121493),(1250,15348087403687419478024),(1251,1531274456746844180),(1252,67102393593621030745907350),(1253,1080973870121197640),(1254,21475631129),(1255,10067107923),(1256,12101460469257547055129),(1257,109963242938420),(1258,923348437818286213),(1259,109963377156150),(1260,14899888263),(1261,1950123513528860710),(1262,12101573072442572193817),(1263,1144034165945630846),(1264,108210298368320247140114470),(1265,3394597266464088203284),(1266,1396183512369258534),(1267,195721325019204),(1268,12581075815173995397145),(1269,1445724207111176252),(1270,3407904),(1271,3023201),(1272,34156139337732942744649760),(1273,2301984),(1274,9335043392731864080532),(1275,10330573038178879610902),(1276,238051180077109),(1277,3615868112362147184660),(1278,1387137825643986969),(1279,1396185707164614694),(1280,4353701847613021880342),(1281,571987392601571360),(1282,12138353934861957513224),(1283,484580037223537549774615604054156277825580),(1284,1139543211641315501),(1285,1860056471401062438),(1286,1148550411231371409),(1287,66497856775238581375606917),(1288,29139205857300),(1289,1531332181107556372),(1290,76473413541193956875018388),(1291,314463368375831114154378469384),(1292,2793753),(1293,12544222867670365216836),(1294,27917778976),(1295,3481897),(1296,122059884126231),(1297,1950087779065298969),(1298,27808540847406207207653396),(1299,1603343595321532489),(1300,10330573028283274960903),(1301,11843206029682604670984),(1302,11843206029682604687380),(1303,140204713033918),(1304,127007687098503),(1305,62870636653085369849487502),(1306,72845455256526777146785932),(1307,15385147569556104609860),(1308,11843246595068828188704),(1309,436899747296051232),(1310,53332220182557),(1311,4169450597801525805073),(1312,4686036006805302992990),(1313,1080949679992578101),(1314,1711436586065731644),(1315,2621601),(1316,563003283426680863),(1317,1711436586065731676),(1318,38387896309805347112730671),(1319,140202632241307),(1320,30239120162838),(1321,1013430876397371551),(1322,229255422951492),(1323,1932094823180304404),(1324,23958175780),(1325,1008916274136948761),(1326,3137895),(1327,195720317919268),(1328,563012082338332704),(1329,162732620169241),(1330,819740897712480277),(1331,62870636662092569238446216),(1332,14093884496544566927454),(1333,631419243840446821342454792354),(1334,123709152682182),(1335,15101288646),(1336,13135613052737917583380),(1337,109960826658825),(1338,2393579378500919434679052801458184),(1339,1148555359033999519),(1340,76170628670473785308709020),(1341,13171371625532701048840),(1342,314470321470415540720478142508),(1343,13208765037979984740390),(1344,35667481138247558564167718),(1345,70730204146716782342979716),(1346,196270409760876),(1347,13208422764408774385734),(1348,1139534414541824160),(1349,1035941177416278153),(1350,15771500616),(1351,123709152288921),(1352,123709018079391),(1353,132506252337312),(1354,1013424279126278301),(1355,123709756276893),(1356,123705796304977),(1357,1040455766186188839),(1358,122060489146518),(1359,1126029664986824828),(1360,99136086568917154631131144),(1361,13503584176538181550119),(1362,4686036006805302902864),(1363,140202833658006),(1364,12101460473106039078929),(1365,67102393539577835217404049),(1366,1135011021691650204),(1367,1878170376652365844),(1368,1612353545167495206),(1369,140202833756310),(1370,1657394489444892775),(1371,32039596730626465721270276),(1372,1711437685778513980),(1373,563012082002788384),(1374,1135007172124975158),(1375,9408924967160610390178),(1376,1135033560404377661),(1377,77077655076553892289593503),(1378,38386641647440321484890120),(1379,12986944728738600517663),(1380,1531274455740031001),(1381,99136086609457797950636040),(1382,27808540784355812424450056),(1383,132507191795846),(1384,1711436586065559597),(1385,175925887180817),(1386,131957435981998),(1387,1657386792527863825),(1388,59152937987186879314823747241695887396),(1389,140204712902846),(1390,7674638256168252833801),(1391,14647012062339038109700),(1392,1612358493171146807),(1393,1720444884563533915),(1394,123314603042287727034376258),(1395,16845947030),(1396,1720444884228038750),(1397,12986944727089064181791),(1398,1126024166623297687),(1399,24696987755),(1400,127008694296777),(1401,34156213124709237582856224),(1402,1612345298024710199),(1403,62870636653085369849487496),(1404,7674764379501364387975),(1405,307042983687519092713074475045),(1406,1010270297401734465099754324034),(1407,4686004472810677403680),(1408,563003286043754521),(1409,1531277205727543364),(1410,1396180759362084883),(1411,3547196),(1412,12987079838376621965344),(1413,140204712640671),(1414,10330573015638824132627),(1415,1603350194404778052),(1416,131957301944492),(1417,463901000336662553),(1418,27808540725809017671327764),(1419,99136086568917154631196689),(1420,1616862093402620014),(1421,13135613063734040756244),(1422,139102986404027),(1423,1612353544697462839),(1424,631425893486019173392600809631),(1425,26598397344524330000916488),(1426,396334361072549896),(1427,1531277205794529300),(1428,3121212),(1429,1612358493171146822),(1430,8634089656273022886021),(1431,2695200),(1432,195720318345252),(1433,119996218169786276178550809),(1434,1080990362929848399),(1435,262463237744553761983627837444),(1436,11437512780695877181465),(1437,10330613578821393367060),(1438,519994663013840531871741960224),(1439,1085491220154228896),(1440,270245118056071193),(1441,1711437685778686012),(1442,4685981961959768834121),(1443,113812742332566),(1444,208915598639163),(1445,1008926177124515936),(1447,19864428549),(1448,102762089264507195226267671),(1449,195720317673477),(1452,23891632164),(1453,13208400238161615544358),(1454,1531277204183556121),(1457,1261056276323049477),(1458,8389533749),(1461,1135029710100594718),(1462,195720318345284),(1463,1711436585126076507),(1464,1860056473481953374),(1465,9335043396581295685780),(1466,1720444884563615838),(1467,1603335349655412804),(1468,1004402780917907486),(1469,21476384800),(1471,14021128846213328175164),(1472,8276163990502839735544262309847106),(1473,18857902088),(1474,3246789104153330352136),(1475,563009333223489565),(1476,855784546461073567),(1477,10067107911),(1478,14898749463),(1480,23891632196),(1481,1720444884563640379),(1482,1148557009375445199),(1484,115462614073503),(1485,12064648055249806393410),(1486,436900847076180000),(1488,3375136),(1490,3407932),(1491,626461136084909589234153734276),(1492,69826371108896),(1496,1085491220154384585),(1497,1785050137593037871027922682454024),(1498,196819964190775),(1500,10367466530177341227016),(1501,463908148705787912),(1502,1860056473280626782),(1503,26598397344524329598238728),(1504,31133086729749247499091976),(1505,196819494232119),(1506,1396146123605008409),(1507,572025876179583005),(1508,3246798111352585109512),(1510,56628540080150),(1511,69827377233949),(1512,626473226634512921529914081442),(1513,8191300224714951295122),(1515,162734633574436),(1516,4462669916623847844076646281920645),(1520,1013431975841890449),(1521,1387141674136125469),(1523,1148550410023714975),(1527,531454995955187734),(1529,23891304501),(1531,196269738221604),(1534,2924853),(1535,176487521984592),(1538,14094557334),(1539,7416307274094698725521)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751070,get4 s2751070 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751070 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d4a5a6c61d0719 0x14525aac4990922 0x2d5e48f82af0b56 0x2d7e211810f0881) (w 0x1dda5b0c27b0c55 0x141a391c7810e46 0x15bc20c4a7b94f6 0xbfa2b7c3cd06d2)) (q (w 0x2f8a5b3c22b046a 0xcfc5a64b6985c6 0x2df623d8ac6969b 0x8825c7c1f10445) (w 0x82c5e24b978cfa 0x22362e2888c973f 0x17b25d1c5590639 0x29f25d5c5350a76))) (q (q (w 0x2eb62fc8871095a 0x195c44185bd0355 0x296652c8508975f 0xa4210ecbaf0439) (w 0x7c413d82230ce6 0x2ede0308220975f 0x9da5e5c1f90ff9 0x2f5611b82310a46)) (q (w 0x2f6e027804b062d 0xc601880b5066d 0x4ec06e80d9066d 0x91428440b5839a) (w 0x14ec1994bdd8482 0xb843364bdf8a6e 0x23341904be385b6 0x82c0f8821c919b)))) (q (q (q (w 0x9f413f897a843b 0x2fa6033865a97cb 0x18743524beb8376 0x26f25f6c3c906b2) (w 0x183c0344bf18686 0x8ec11b89ae8c1f 0x26be15e89ae97eb 0x181411b86070476)) (q (w 0x1ff25fcc5370a76 0x25fc11181f10576 0xc9c033869717ea 0x2fe43bf4bf58376) (w 0x14ec303860517ea 0x9dc2c38a8d0a6e 0x177a5fac2370462 0x29da5fcc5c708e6))) (q (q (w 0x2d6c1554a778622 0x2fee3438b5b923e 0x2fd45efcbdf1091 0x196443c8bf097eb) (w 0x19c600c1f10446 0xaf415d877f0ffa 0x161c5468bd510a6 0x300e11b823104ee)) (q (w 0x2fac3fe82bf0efd 0x300c408820b043a 0x161c5468bd510a6 0x219411b823104ee) (w 0xaf44084beb97ea 0x214c15f87fd043a 0x2fd65fa886517aa 0x19c5ea8c0110a5))))) (q (q (q (q (w 0x161c5468bf50efe 0x300611b823104ee 0xaa43dc80ed1239 0xd4c32b8883173e) (w 0x204410582270442 0x19c60087fd0576 0x2fac4248bf50efe 0x8c413b8587151a)) (q (w 0x2f565ea8853046e 0x2a7a5f5c0670445 0x14d429d82d905ca 0x110c545813a953f) (w 0x2fd6336870c9517 0x23c2600c05106d1 0xa3c1944c038aba 0x64623d8190851f))) (q (q (w 0x1bde4ab86f71561 0x14dc29d84c50c09 0x302e10286809813 0x171437e873f1165) (w 0x139625084e48e7f 0x2ea23aac7551795 0x7c45e54c0d8942 0x19c0dd86230446)) (q (w 0x150c2a088f09797 0x244e48988da981f 0x2912515ca2b0651 0x125c2f54c119652) (w 0x2682609c5350a76 0x305e2ef8c159386 0x16425d1c5bd1745 0x2a7c1914c1987e2)))) (q (q (q (w 0x1ba40fc869d0ffa 0x12840dd844f09ce 0x14d42cc83e3116e 0x2174546853717aa) (w 0xa4260dc86517be 0x9ec0d58c1d917e 0x1ff42e081f1153e 0x1dfc15e82bf1022)) (q (w 0x217429188531836 0x6ec22589a49837 0x235c16c88b70942 0x14d42f5846b10ca) (w 0xaec17f4c1f8a76 0x21246048c13062a 0x8dc11888d7183e 0x219430385350476))) (q (q (w 0x2042604c5370a76 0x1d544304c1f8576 0x21945ef8c1b1812 0x2f7c4d7877e97bf) (w 0x14ec43288b70c0e 0x8de11d82370a6e 0x21965468bcb0efd 0xca434a88c31591)) (q (w 0x304c16c846b0f3a 0x14d429d8bab0bd6 0xca44b18222916f 0x1ff454f81f112c7) (w 0x6dc2b888110576 0x219442484170ebe 0x148c2cc885300ce 0x14d429b885d151a)))))) (q (q (q (q (q (w 0x24ea29bc77f17aa 0x204415d87fd01a2 0x20f4292885315c2 0x1a6c48f86e5106a) (w 0x8dc0dd83290d26 0x11ac5d582d90efe 0x14dc29d85350bd6 0x247c57088528a6b)) (q (w 0x204441e86930a4a 0x6bc15d88b70652 0x2124609879d05fe 0x8dc11d82310a6a) (w 0x14dc5d582d90efe 0x2c145a786148463 0x1a5c104888312fe 0x8ee193865b0d26))) (q (q (w 0xf8c27b846b1549 0x69c3dc8a91097e 0xba4333823b033e 0x1d544248c1105be) (w 0x20442df831d0ac2 0x14fc03387fd0576 0x14ac292883d16ca 0x21842e2877f104e)) (q (w 0x8ee29b82370462 0x2d945708c1f0ff9 0x218429b82370e7e 0x8c611d88530462) (w 0x223411bc8dd0641 0x12c1b4423b8b7a 0x14d60f88c1c8a57 0x9ec29bc9490641)))) (q (q (q (w 0x20443fe8a9f0a77 0x8c611882bd057e 0xd6a3aac44d1599 0x11cc383469f8d3e) (w 0x25ec28b47078686 0x1dfe0f682228ebf 0x1e760f9834b0a15 0xfbc1a08b7709d1)) (q (w 0x1ee6033837c8683 0x18523fec41509e9 0x199a408c6670412 0x17ca413cadf0ac2) (w 0x1714534483d85b2 0x214e23c84e89093 0x22ca42ec3a10b21 0x168c28a4861950e))) (q (q (w 0x3f4003863a90cb 0x3f6104861a800f 0x230231dc3e30709 0x6f4193488d8686) (w 0x230606a8614916f 0x252634481ed0cd5 0xf0e1e583c30b1d 0x10b20aec15d0641)) (q (w 0x27d24d7c34916ee 0x116438e49f5892e 0x19bc36b848a88b3 0x15262a485e08cdf) (w 0x178236bc0610445 0x25ec4ab45e18b92 0x7c417182988e3b 0xb840fa829894d3))))) (q (q (q (q (w 0x15261748548951b 0x88a54fc2df0bc1 0x17ea014c0210052 0x11cc35b4b778b9a) (w 0x125c3ca4bab890a 0x60c3314bcb906e 0x1ef424b87868307 0x2f562d385de8cc7)) (q (w 0x1e6a024c0490431 0x164210cc847092e 0xea442e4bdf874e 0xea61e184550cde) (w 0x21765728bdf0719 0x9f45efc97b0a29 0x25d2604c5ab04fe 0x8c411e457b8af6))) (q (q (w 0x263e118898e847b 0xc22178c23105e1 0x8c44be43098462 0x2b0e1188ac292fb) (w 0x52007c231001d 0x8c400c40158462 0x1e4e11887928033 0x2f42590c2311641)) (q (w 0x8c40b54bd18462 0x64e118819282d7 0x95a541c2311505 0x8c43e442578462) (w 0x193e118864e8f93 0x2cb23d6c2310f59 0x8c40cc4b2d8462 0x8c600786e68333)))) (q (q (q (w 0x304e00780190d79 0x3c60dc0190d69 0x307620483ff0f5a 0x1b4260fc2fb1169) (w 0x30860078019002a 0x64611c0150461 0x309e189823c984b 0x17aa143c2870fc1)) (q (w 0x3443d44c29875e 0x1fc0194c2b8ed2 0x3c00a8c1a985b 0xb6c170866a9837) (w 0x1de406887f6985f 0x30ce24987529863 0x1ffa61ac5010a15 0x1dba61bc78101a2))) (q (q (w 0x30e64e0876701a6 0x1d1a31cc3130c71 0x1d220e3c1c1038e 0x71e0e38787039a) (w 0x22d261dc53f0a19 0x52411e4c3d931e 0x263c0bf8179010a 0xc34183823c987f)) (q (w 0x139c029863a860f 0x5400d463b825e 0x1dc2620c00f0032 0x51c0cc4a6594ca) (w 0xb840fa82908333 0x304e00a8c129887 0x2d32080c1010331 0x33c30e4199868a))))))) (q (q (q (q (q (q (w 0x15842fc4345818a 0x40600b8100969b 0x21e44618501135d 0x12e42618c24935f) (w 0x130e20184f88973 0x272618389c90479 0x2cda622c5610b19 0x163a623c0c701aa)) (q (w 0x32c3c249ef93de 0x32c3bc4c498f46 0x32c3b44c4b8f2e 0x18c3554c4d8f0e) (w 0x2240ba46ab8686 0x8f42eb86248113 0x5360a6823c8baf 0x13f2312c1bd0fb1))) (q (q (w 0xebc27c47d9882e 0x173c26287cb0bd6 0x15de2bb859889f3 0x243e4d083f5121d) (w 0x178a627c2610339 0x279c5254c15982a 0x11f40da890e93cf 0x314634e871a921f)) (q (w 0x62144c7c50511 0x10b2629c48f092a 0x3144193490b9216 0x315e2d18ad898ab) (w 0x31662c883c50b19 0x4b262dc57d0c19 0x1ab41bd4bb99772 0x317e24b878c98bb)))) (q (q (q (w 0x2b0a630c49701d1 0x15e44ba4145828a 0x242e1a1890a9587 0x308e2478c531845) (w 0x318e24684931849 0x1e7a632c3e30b21 0x9bc3064c67839e 0x22f4389460d833a)) (q (w 0x121423988f0917b 0x6e41fd84e898d3 0xc3618682b898d7 0x1d4a636c40d09f9) (w 0x24045b44c6f892a 0x3a626280e898e3 0xc82638cc710cfd 0x232445b4c738c4e))) (q (q (w 0xab263ac3fb037a 0x53c4454c7784f6 0x30f624b8c3c98f3 0x19ba63dc2bd1019) (w 0x34c3d14c7d87e2 0x2034292880898ff 0x2a860328aa09903 0x1422554c3f71551)) (q (w 0x2fde28081f117ee 0x173c30383db15b5 0x6e60dc89689907 0x1c820ccc32d0331) (w 0x1b34364867b0de2 0xa643f18720990b 0x321e2e885ee8e43 0xfac644c56111e1))))) (q (q (q (q (w 0x15842af8c569917 0x315e5bb85fd0bf6 0x2f5a646c6df09c1 0x323e0f88683143e) (w 0x6400780150d65 0x324e2a7823c9923 0x6aa533c27114cd 0x15d43e44c95991e)) (q (w 0x2cc264bc98f05fa 0x23743624c998de2 0x327649a83231937 0x1d7a64fc1af0f2d) (w 0x309a3afc27f04fa 0x125c45a430b8616 0x3286183819c984f 0x1632651c4010149))) (q (q (w 0x16045174ca58e22 0x2a165428b30994f 0x2b4052826304ed 0x1840db8b849953) (w 0x255c33e898a9957 0xebc3e54cad8406 0x32c60e784fc995f 0xbfa653cc83194d)) (q (w 0x32bc2f54cb38596 0x19c0d78a2a995f 0x32d613d8b689457 0xa44dcc9b91595) (w 0x156c60140218042 0x32de0d7893a9807 0xa62507c0dd141d 0x326c4d64cb9919a)))) (q (q (q (w 0x240436282929937 0xc843498695113e 0x9ec46682929977 0x2a762638a9c919b) (w 0x2ada63bc5bf18ed 0x13445904ab78662 0x35e28d80d69643 0x183a0d5c5c10355)) (q (w 0xbc42eb460f8a36 0xa1614282868baf 0x303a143c44d0d55 0x14bc60146ab8a5a) (w 0x2176196885c9807 0x17ea1d4caef0751 0x2d6456c4c0f8b7a 0x40606c810095b3))) (q (q (w 0x95a42ecaef10b9 0x10c265ecadb0af6 0x25f43e24cbf8686 0x7746094cc18ea6) (w 0x1d0c2d589da9987 0x1f762ac8ae90fba 0x324a4edc8c3197d 0x263c2f785f30ba6)) (q (w 0x6dc031812e9927 0x326664c8676998b 0x233245fc8bf0355 0x16d415c4cc785c6) (w 0xc1c55589c89993 0x1b345fd86c2860f 0x2aae0d781289393 0x15b2314c6290c79)))))) (q (q (q (q (q (w 0x13044cb456d97ea 0x2fee64d832297eb 0x326e0da81bb0ecd 0x896105822515c1) (w 0x2b8603081b71649 0x32b44ab80fd185d 0x5760ae832681fb 0x2c963b680cb0f15)) (q (w 0x22da4dcc9b90445 0x28e60de83fb1472 0x316e269831318b5 0x328a665c0710275) (w 0x94c0174ca3812e 0x5f42f98b730ba6 0x94e14e8776805f 0x1fbc14ec0d30f1d))) (q (q (w 0x333e63f8802999b 0xc52668c0d30f31 0x15845d44cd38596 0x125c01788f899ab) (w 0x313c18b402f85f6 0x23e63558506862f 0x313e10588651165 0x12dc3c980190461)) (q (w 0x1dec06587988463 0x25f458e823c8f27 0x240443c8720963b 0x3354335472183e2) (w 0x1ce266ac2db05c2 0x24045574739951a 0x139a652cca5155f 0x317432149ef93de)))) (q (q (q (w 0x3176662806307f2 0x19aa39ccc2f0e71 0x32f266bc2dd05ce 0x88a65ec5cf098a) (w 0xeec449428f851e 0x336e13d8b3899b3 0xa3a66ecc971209 0x20c2147c69d0cc2)) (q (w 0x70c61f483186a6 0x860158020987f 0x232a015c2031315 0x16430d48cb87ea) (w 0x24e04980a499bf 0x19ce11186730531 0x251a670c27b128d 0x9342cc4ce385b2))) (q (q (w 0xb8c3c74ce58a9e 0x8ac117831499cf 0x33ae659828899d3 0x9ec5fb82f3128d) (w 0x2816502837a85e7 0x1f6a676c5d11049 0x3fc5da4cef8a46 0x25d42ab82a919e3)) (q (w 0x2ff414c4cf38416 0x33b667687ca97fb 0x2d2a67ac3ff09e5 0xb644ad4cf79906) (w 0x25dc111495b9106 0x2b0e2608ac299f3 0xbca504ca091639 0xf941c64b1d917e))))) (q (q (q (q (w 0x12042744cfb87de 0x1ac373448187de 0x1941114cfd80e2 0x3406138823c99ff) (w 0x2b2a126c24d04ed 0x251a1a3c05f068e 0xb9c1944d038b5a 0x102c20089de9a0b)) (q (w 0x341e30d8cd68803 0x2db41b983a30e05 0x1ff60e887fc8747 0x32bc2f583bb0151) (w 0x173c17940a98f96 0x1f2e4778b3085e7 0x315a684c1b51261 0x2a6c3ea49239246))) (q (q (w 0x1aa4388895706e6 0x287254dc3f50cb2 0xd0c51b4a1d8e4e 0x315e25e843e946f) (w 0x344685c2bd0ef9 0x343640782bb0ff6 0x343e297852d1949 0x3446687852310b5)) (q (w 0xd0c4fd85ad1219 0xaec3fd4d1383e2 0x21444078d0d1a22 0x2a9c22588469a1b) (w 0x16cc15a86089a23 0x1bc439887889a2b 0x14cc29681f116b2 0x203c2258d0a8f13)))) (q (q (q (w 0x345e15e880e9a17 0x2b6c0d389b510bd 0x2acc08982b50f6e 0x1fec25e85330a5a) (w 0x149c41d45338576 0x34441eb844d0586 0x12f42d98d15111e 0x345c3be850f0a66)) (q (w 0x218c4078d0b108e 0x14c468945339a1a 0x1a8a685c0d1136b 0x343600a800f0032) (w 0x20ec2938d0f10b5 0xaec3fd80d11a16 0x345c3be8533101e 0x2bbe577885a8a67))) (q (q (w 0x2e4641d83431721 0x14c415d8d130ff5 0x203c10c844d0196 0x20ec26b8d170efa) (w 0x866201852709e6 0xaec3fd80d11949 0x216c3be852f0a5a 0x8664078d170432)) (q (w 0x217c15d87890ff5 0x86640782190a63 0x3432298c531101d 0x34323c4c48d0926) (w 0x5542d98c299852 0x10846144d0b8882 0x19c5024c298b66 0xd4c1c0883b089a)))))))) (q (q (q (q (q (q (q (w 0x342c0768c29087e 0x13cc27b83e3033e 0x1df410c85310f12 0x69c5d442199a2e) (w 0x12fc3db877d0a5e 0x14cc68b82190942 0x1df40fc88468433 0x1e264b2842e8a63)) (q (w 0x1fec06889b51075 0x2d624dac83b089e 0x14bc0f888ad1242 0xd7c42885bd06a6) (w 0x111408987b69243 0x18ea502c4a10956 0x106c22580d11426 0x1cec46187430c8e))) (q (q (w 0x4a231dc7410dca 0x110c076844b01a2 0x2dd43a186470c76 0x18ee4908a050376) (w 0x3442918ca510b5 0x26d431d85bd10a2 0x86442385310ff6 0x203c2998d170efa)) (q (w 0x304210cc52d0a5e 0x80c408452d8b8a 0x21345b2884a8a63 0x1f61d5807c8a67) (w 0x5421d5c53f0b19 0x62405c82cf02c6 0x13dc2e881550bde 0x18720b1c791091a)))) (q (q (q (w 0xb3e1c680ef01e6 0x16ea31dc9d31635 0x1d223c8c1e503ce 0xae2408c1b7034e) (w 0xd7421f405180a2 0x26d625d8cf49243 0x14e2502c87916d9 0x147621f85bb0a3a)) (q (w 0x18aa509c34316d9 0x12ec49048299052 0x10c429e861e9243 0x2c6e46188790be6) (w 0x230c43c87210c75 0x265e25d89968c77 0x2dd61e6801506d1 0x58a5f0c4bb17c1))) (q (q (w 0x12fc08b4c29896a 0x2b9c2f54cf58886 0x129c2af85fc9a17 0x343e25e8ada9a1b) (w 0x1fd2520c53f1481 0xe32688c74f00ee 0x9455b446f88de 0x4bc21a842f006e)) (q (w 0x16e421f40378252 0xcdc19c843e8253 0x34660e581d89a2f 0x16cc0988ba70885) (w 0x22442a5825903ba 0xb8c00d8497039e 0x1aec5b286b505b2 0xd0c3938ba49a37))))) (q (q (q (q (w 0x2b3c21f4d1b9a36 0x2ef65de8692959f 0x1fd24b1c06512c5 0x32fa68ec9d30f72) (w 0x309268fcd130b52 0x2aea690c4cd098e 0x206c0d18c731532 0xe6a54cc53f0f1a)) (q (w 0x149c35d4d23891e 0x4c00680170ab2 0x1fa448082f29a4b 0x82c4ab82670cb2) (w 0x1af429386d10fca 0xafc15e85250dce 0x99e009800d002e 0x1b42179cb650dcd))) (q (q (w 0x3400b85251a4a 0x99e13387ed0026 0x14943688cf10355 0xafc15e86e70d7a) (w 0x99c00b8013001a 0x33c65b287e484cf 0xd0c22487271535 0x346c14487d705b2)) (q (w 0x33bc3f28cf10fd2 0x1acc0f3822d0fb6 0x4c15f86e704ce 0x2c72677c017001a) (w 0x1af415f86e70b9e 0x5c009800d057a 0x14d44c54b1d99de 0xafc37382e504f6)))) (q (q (q (w 0x4c00682bd0d7a 0x170458e87e9002e 0xaf435e8cef0416 0x14d6009800d002e) (w 0x3400b82bd0d79 0x22fc4c0498b8026 0x14c4605498183e2 0x8406385a30a82)) (q (w 0x21e431589910a1a 0x11241a18a9b1202 0xb8461782db0fae 0x87429b8d1b0fb6) (w 0x1f340f381f1195a 0x1b9c13d85bf0fbe 0x343f2898b057e 0x863f680170026))) (q (q (w 0x842918c950da1 0x262c2df82bf0dce 0x99c35985350fda 0x86009800d002e) (w 0x1db2133c2e50641 0x125469140218042 0x12c636c84b08a6b 0x25d236cc059156d)) (q (w 0xeb41cd476d897a 0xd541b947db89ee 0xe6a58ec6cb1317 0x133c18d4c0b8842) (w 0x8cc1ae8445099a 0x13341cd431b8472 0x15942584c95898e 0x119e24a846699df)))))) (q (q (q (q (q (w 0x9ec06380d5000d 0xf641ef81de800f 0x31c46041df833a 0x15cc1b4844687bf) (w 0x2306304860b0b66 0x1f52678c3cd06d1 0x2cbc4ee4d2398aa 0x302c5d349dd8376)) (q (w 0x3400b852106c6 0x2e9e0f381e30026 0x302e01081bb1a45 0x1fb44ba8d258aae) (w 0x15646054d278942 0x5c00686d11a4e 0xd4c4ee4c0b8026 0x840f381e30a42))) (q (q (w 0x302e60589dd9a4a 0x17ac692c46b1341 0x349e2ab858b0a7a 0x25d464a8b7b0f89) (w 0x173c3c8841b1a4e 0x27743688ae90fda 0x1a74461889f0e2a 0x1ba436f86dd0dc6)) (q (w 0x3400b8c0b09ce 0x840dd83f50026 0x1a744e680208f23 0x11ec41a49dd8dd2) (w 0x6ec3c887e913ba 0x7e43e147918042 0x11ec51b8c8c906b 0x34468f49dd87ea)))) (q (q (q (w 0xcfc2a2887496f7 0x1e4422780208a8b 0x21d622580208f23 0x1f0a605c5590fa1) (w 0x3040688b250b62 0x16c608c81e103ca 0x1f7c3e68b9b06b1 0x14543488512964b)) (q (w 0x2e6e0dd8b848d23 0x1b9c06681f700b6 0x4c006801703f2 0x29843f440cd90ea) (w 0xb9441a41f78376 0x2cea0fbc7e903ee 0x273434b86410b62 0x14943e9483590ea))) (q (q (w 0x156457e48758f22 0x2bf63ef87cd15c6 0x329c268831b0585 0x1e9c57e87ed0b9e) (w 0x3dc44f87150c3a 0x1a6407680f101ea 0x17044e688350d26 0x1e443e987cd0466)) (q (w 0x21d43688587019a 0x4c006801703ee 0x1b9c2d8893a819b 0x161c14482d903f2) (w 0x4c0068017045a 0x10459240f18376 0x163c289851507e6 0x343445985590b46))))) (q (q (q (q (w 0x1e4407887ed15c6 0x247c0fb88750da2 0x1a6438a8693113e 0x4c0068017139a) (w 0x1b9c2d8862a81e3 0x240407885a10576 0x1af40fb89cd0d2a 0x5c009800d019a)) (q (w 0x11345bd40cd8042 0x7de1d684f681e3 0x17540c687db1521 0x223c3028441062a) (w 0x8cc25e860b0576 0x16a44ed431b8472 0x11344e88a7b0d52 0xb6415080c10686))) (q (q (w 0x8403381e103ca 0x1fb42e28c110a27 0x14fc5b287c30636 0x13f218dc0cd0fae) (w 0x1a742078327033e 0x274462e86b10e16 0x841a1844d0b62 0x124c009800d002e)) (q (w 0x1fa45d380cd0fae 0xd4c47f83630636 0x3400b85250d66 0x16c4512431b8026) (w 0x106c235819f089a 0x10fc27984fb01da 0xd3c1a884bb088a 0x124c27c434f8466)))) (q (q (q (w 0xad43f0839b031a 0x343c25e8579154e 0x8411c8c29069e 0xd3e0f181e70a42) (w 0x13dc27e84bd06a1 0x3041b6812a86a3 0x168c1508adf0a0e 0x292c16c85130cce)) (q (w 0xd4423585e71692 0xaec35e8203148e 0x8cc0f081e50b0e 0x3343eb87df0f9a) (w 0x1a745b287c30a7e 0x1c4444488790c8e 0x19843bf8b4f14c6 0x5c2ab83ab0e36))) (q (q (w 0x840338013001a 0xc6c290834f0fd2 0x78c2c385250d66 0x5c06687d703ce) (w 0x2f120f1c013001a 0x131434987af1106 0x5c27e84f3148e 0x79e0108013001a)) (q (w 0x12dc18dc5d50585 0x14a420483ff0736 0x34368820b03ce 0xb0a0f3c0170026) (w 0xffc27588a70b86 0xd3e235858707c6 0x8b418180e50541 0x78400681e5002e))))))) (q (q (q (q (q (q (w 0xc0e01081190472 0x182c27d81c50629 0x14a41a785350982 0x1c7c2ab87ed03ce) (w 0x1af42e0820b1502 0x8e411985870576 0x1b4428080cd0fae 0x4c006801703c6)) (q (w 0xbcc3f483030a7e 0x4c00680170fd2 0x16c416c8cb883cf 0x1b9c0f881e70042) (w 0x8ce00b800d0026 0xb8c2f984970f15 0x15646528cb90a7a 0x7c411982890fda))) (q (q (w 0x78c368822d0b0e 0x842d880cd0fae 0x3400b86e703ce 0x1564182422d8026) (w 0x17cc3f688b30a7a 0xbec24b8c270b86 0x8b40f186d1125e 0x5c06687d703ce)) (q (w 0x118a0f3c013001a 0x8ce07685ab097e 0x2f1415482ab0f4e 0xc7c3498883123e) (w 0x3940d782a105b2 0x170410581e70036 0x1b4411682bb0d7a 0x5c010811903c6)))) (q (q (q (w 0x784009800d03ca 0x25a2066c0cd0fae 0x44c18341e1836e 0x79629086d083c7) (w 0x12fc21f41e78402 0xce419b81a70f5e 0x41c48e422d819a 0xbce0668d168473)) (q (w 0x10543738d1b0d65 0x125c2c38cb1057e 0x68c0d48c410e16 0x8b43a982390f5e) (w 0xe441ca83370732 0xafc373422d819a 0x21cc3a1868718ee 0x110c076810b0d7a))) (q (q (w 0x1ae43d781a70ea6 0xbcc25084bd097e 0xcdc1cc822d0d6a 0x33419c8391072a) (w 0xce419b8442845b 0x6b43a98933019a 0xe641168b4b0376 0x8b60668391072a)) (q (w 0x33419c833718ad 0x8bc166828885e7 0xacc08b82bf04a2 0x16ec21f844309a2) (w 0xce419b833b0b0e 0x178a128c5cf019a 0x9ec156859b08f6 0x1a5444488830d7a))))) (q (q (q (q (w 0x3b417283230d26 0x42c22586d2859b 0xafc08b42cd859a 0x134416686e70576) (w 0xce419b843f0886 0x1ad41798b4b045a 0xe441cc839504a2 0x4f40bc42cd819a)) (q (w 0x126c0c280df039a 0xb6417586511882 0x26943d781170dd2 0x128426880ed09c6) (w 0x2d2c23d843f0886 0x28e438582bb0d6a 0x8b419c833708f6 0x94435a82f31696))) (q (q (w 0x3341c88399072a 0x1284332413d859a 0xc8c34d86e5087e 0xb3409e86e705ca) (w 0x2d2c1168339066e 0xe5412886b505e6 0x4f606683910732 0x7920c2c44913b9)) (q (w 0xadc5d485570ab2 0x4f435c822d0676 0xce421f84a10886 0x79a0f2c0cd066e) (w 0x2ea45058ae90aae 0x227c06683370676 0x345a0f3c3270d26 0x8b406681e70942)))) (q (q (q (w 0x79435e813d0d72 0x7962428544827b 0x27620f3c4bf0f5d 0x168c485422d896a) (w 0xade2ef82518b4a 0x86c2c8856b1561 0x176c2e2870d0fd6 0x14114866d11e2)) (q (w 0x3c09e4005858e 0x1eb400c82c7904a 0x13f425b82cd8812 0x24a179c4f70a96) (w 0x6bc192430380da 0x103c4ef430585d6 0x1404346433b880a 0x21e4446842c869f))) (q (q (w 0xff411143519186 0x82c2808a5886db 0xf4e1e980a287fb 0xf6e1eb83db0889) (w 0x118e1b98b8b09c1 0x27ea260c36314d9 0x11840ac44c58a02 0x4060e0810082b3)) (q (w 0x118617581b30651 0x31f2262c1f10989 0x12d40aa44f987ce 0x14d62258b328a27) (w 0xc9a2a2c44f13ed 0x147c553456b8352 0x12f43048605056a 0x23fc15a860a8b63)))))) (q (q (q (q (q (w 0x16cc1c48ab318ae 0x16c625e85250b62 0x12542ddc81b0649 0x3094279853f08d6) (w 0xf5c0d383810ffe 0x182c3d488ff159e 0x315c40082b50226 0xe242ea85cf1566)) (q (w 0xa8c4a884bd0b66 0x194661c8acc8bb7 0x274c235849500ce 0x149c27987f5089a) (w 0x16042898c25081a 0xc3c15a83db034e 0x29dc30486050f52 0xaf44a885b10bb6))) (q (q (w 0x2c022edc4bd0546 0xc9a332c1bb0942 0x1c1c35b46b98d36 0x28ec46183ef07ca) (w 0x2bac67d470d88f6 0x187438686df09d2 0x2c345b1854501e6 0x11ec0dd89f30a6a)) (q (w 0x151608184428a6b 0x1c36541835d001d 0x13dc27e840d1131 0x26ac44e88028e3f) (w 0x123c3c681b31036 0x30943a7880108be 0x1034201841718c6 0x6040e4871f08d6)))) (q (q (q (w 0x21cc4508ab888bf 0x4644a8871f9036 0x72422f8a908f17 0x1c54632892a88bf) (w 0x179c29687311006 0xf3411c47918a7e 0x123c25c8c2509f6 0x200a25cc1c9092a)) (q (w 0x3a41f187a7954a 0x1e4440d84b91962 0x12e622f87ff0a7e 0x1e4620784051849) (w 0x13cc09983cd0889 0x2f623d6c4bb0a96 0x4ea3e6c393092a 0x2c645da47d381ba))) (q (q (w 0x4dc01947db8b7a 0xeec1d784fd0272 0x17bc2f5824f076a 0x67c2508912826f) (w 0x200c2e184fd09e6 0x30a461281370b9e 0x200415e87ef0f5a 0x80441883768273)) (q (w 0x1a5c32d889f12de 0x15ac0d480650d26 0x10343c885290e9e 0x1fd44e9813907c6) (w 0x16fc2d98a8f0f52 0x309409b85cf1006 0xaf43f787ad1852 0x1fcc3ed41399002))))) (q (q (q (q (w 0x4e429285270ff2 0x4dc2e185cf1006 0x1fbc61487ad184a 0x228a09bc801057a) (w 0x1fe209cc9970266 0x1941a98363044e 0x74c099874f088a 0x194324424f8976)) (q (w 0x14a43a784390366 0x2a4c5f083cd07a2 0x4e43fa824f09f6 0x318c24b878d0976) (w 0x200415e87ef026e 0x223c29f87a6826f 0xf341e887ff087e 0x93c27d8a9307c6))) (q (q (w 0x4644a881370976 0x82c3fc424f88d6 0x1ffc4bf85230442 0x19418f8abb0d2e) (w 0x74c0e7874f1036 0x4644a88137033e 0xeee2b887f8876b 0x1ffc3e78c510ad5)) (q (w 0x1940d483bb0a46 0x1f3461143bb8fea 0x1ffa21cc00b01ba 0x200c09b8a99141a) (w 0x1e3440d81a31356 0xed41dd874f0872 0x254425c87a9049e 0x1fd423581370232)))) (q (q (q (w 0xed64f58460849f 0x1ea22ddc19f0b75 0x206c19281a30972 0x10e2324c78d0a7e) (w 0x192425c81cf0272 0x11ac12785270ffe 0x12242dd424f826e 0x13da21cc1cf0f1a)) (q (w 0xbcc4018a410942 0x1ffc3fc853f0872 0x93c09b85270a4a 0x5fc04584188b77) (w 0x13f42a582d9141e 0x16ec12781370a5a 0x22e06e81cf0b0e 0x13dc2a587cd0461))) (q (q (w 0x374045880301d2 0x22e127800b039e 0x10e41278c6509e9 0x292c39887150a7e) (w 0x1e3409b84890b8a 0x141c2ce89590116 0x1ca4397889f0dde 0x16ec4e985c51496)) (q (w 0x1e3409b84890a7e 0x75c401408b8116 0x14fc12784390116 0x67c5e7408b826e) (w 0x103465884fd0f1a 0x4dc25d84b5184a 0x8c604587ff049e 0x1d3c1dd887f0fdd))))))))) (q (q (q (q (q (q (q (q (w 0x8c440f86c106d2 0x16ec12781370012 0x1ffc22f87a90a46 0x175430241378116) (w 0x13cc2068595184a 0x4dc40184bd1046 0x22e127808b0ffe 0x13f209bca3f0e9d)) (q (w 0x200a118c1d30f22 0x12543c5424f897a 0x12ec6318c251002 0x93c250846b08ba) (w 0x12843c5824e8777 0x103425a8c248833 0x73c1dd84fd0a96 0x227c25088da8b77))) (q (q (w 0x16ec3ff8a4b0e52 0x254412785c50832 0xba463444198232 0xc74296855f05be) (w 0x171452685bb8b7e 0x10644a985bf0a7e 0x1fc43fd84a1049e 0x19260e987d88833)) (q (w 0x128443988dd0ad5 0x1d3c22f87a9049e 0xeec20c87ff0c92 0x106415e87ee8833) (w 0x17cc12a808c8833 0x10342a683bd1962 0x12ec2938c25066a 0x2004324808b1852)))) (q (q (q (w 0x2522046c3bb0832 0x236c5bb89230b96 0x15842af889f10f2 0x15ac5d486930d2a) (w 0x1ea41ce874f0352 0x12ec25f8c250462 0x16fc04687ff1852 0x106440082bd0fde)) (q (w 0x1fc4250824f0776 0x4cc220408d8ff6 0x13cc27b8caf0b66 0x12241da4231811a) (w 0x8c4400853f1036 0x74c0e7874f0f1a 0x8c63ff808d09ee 0x170c40183d10c09))) (q (q (w 0x123c4538aa5184a 0x13ec54c83e3075a 0x14fc25c87a90872 0x11ac3ff808d1002) (w 0x108c260424f8462 0x4e40ab85290dce 0x22c118824f18c6 0x220c1c3408b811a)) (q (w 0x8841a98657088a 0x82c0328157844e 0x148c29387f90fea 0x22c360874f12a2) (w 0x2caa045c08d0232 0x168c52a408d8e7e 0x14fc2c588a90e22 0x1a740d088d68463))))) (q (q (q (q (w 0x2ed454087010a7a 0x6862e0820b0a02 0x59448f8a7f0709 0x32bc455869300a6) (w 0x6b424c83270cb6 0x33a43d48c2519d6 0x28bc26884c7099a 0x161c0d0855712ea)) (q (w 0x17642e0820b0a02 0x161c29488030b9e 0x14943fc41658a1e 0x28bc2688cd28343) (w 0x63427d424f92ea 0x22c2ed82c084ab 0x34845ca8c24870f 0xb0a1dac4990922))) (q (q (w 0x1fd415a852507b6 0x25d42ab8af307ea 0xeee3ff88010b9e 0x1ba420cc2d91361) (w 0x128469084e30f8a 0x1ea40d688010776 0xeee1c387f70622 0xeec22582bd0edd)) (q (w 0x6821ddc3870fee 0x6863f7894502ca 0x3484301824f0f89 0x6b408387a8849f) (w 0xfd428f8af3088a 0xb043fc85250fea 0x17d40d087ef02ca 0x93c40089750aae)))) (q (q (q (w 0xe1c3fb87ff0776 0x1f0c2e7825708d6 0x16b44d041659002 0x1be434388c30556) (w 0x17041058bb50e02 0x25d43fc85570343 0x11ac3f7824f0a46 0x1fd43e185cf04ae)) (q (w 0x20040b28527128a 0x140a127c3870fee 0x93c151895100ce 0xed43fa89d30f1a) (w 0x1f0c12b81650a4e 0xe1c3fb88010b9e 0x2a40e682c082cb 0x1ffc63983fb0e9e))) (q (q (w 0x1264455853d0a9a 0x34843e282d916ce 0x9ac130830f0fc2 0x1fdc0b282350e6e) (w 0x20042e785f5070e 0x1ea40d689e28153 0x1fdc225847d1616 0x59640080a91a1e)) (q (w 0x93e2938525194d 0x592130c8cb0ffd 0x263c3c6876f1872 0x1f0c56d8d210f8a) (w 0x2004054824f0fea 0x4640d0895082cb 0x9843d287f902ca 0x11f412787f5128a)))))) (q (q (q (q (q (w 0x12843e1898f0f1a 0x1f1416c8a2f0aae 0x1ea40d68adb1a42 0x2a468787f71616) (w 0x31442c641659002 0x1264455853d0652 0x5942ba8b670ffe 0x1fdc3e282d9035a)) (q (w 0x343c69085570f52 0x2a456d8a2f1616 0x1f42054c8010bea 0x200c3fa85270fe6) (w 0x5963fa85250152 0x14943fc87f3189d 0xc9c349891f113e 0x1ffc05488030b7e))) (q (q (w 0xd4c54341a18a4e 0x247c44f84451166 0xc9c5d486930942 0x200c3fc87f30b7a) (w 0x6843f781130ffe 0x1ea43fa85270152 0x6863fa852502ca 0x82c46c84a10fb9)) (q (w 0x3742df87f9027a 0x24fc3f7852501b2 0x1dbc15e874f020e 0x6d40dd81bd0f1a) (w 0x1ffc40181a1033e 0x1ea43fa85270152 0x27943ed416582ca 0x1c04343820b0b7e)))) (q (q (q (w 0x81c35541a1976a 0x1c545588b930b1a 0x12b4257891f113e 0xc9c5d486930d32) (w 0x13ca127c5bd034e 0x228c2228c630702 0x93c3d484bf0226 0x1dbc3fc87f30582)) (q (w 0x5943fb808b0a4a 0x20043f885270ffe 0x5963fa80a91006 0x98627385550495) (w 0x204088810d1a2d 0x113c4dd86cc84d7 0x2d72187c16500ce 0x5941b5830f13a6))) (q (q (w 0x1e3408c8c390362 0x227c43b89a08363 0x138c36f86dd1186 0x25140da80a91006) (w 0x1e3423e816506d6 0x82c4e489a0861f 0x11f41b5894512a2 0x5943fc85bd0f1a)) (q (w 0x11141a984410836 0x200c25587a9020e 0x1dbc18784a10152 0x1b6456541b18362) (w 0x243c1a38541061f 0x1b842af896f13a6 0xfd42748af313e2 0x11f40d885230ffe))))) (q (q (q (q (w 0x1fec3c681b5128a 0x5941b580a91006 0x274c18789a08363 0x15041a3836b0ff6) (w 0x157c461896f061f 0x2bcc4f886df0dc2 0xfd4054880309d2 0x1bb21a3c1650ffe)) (q (w 0x118c36f88c3061e 0xc3e1b589d307ea 0x1b8c4d089cf09c1 0xc3c35486ad1186) (w 0xfd405488030abe 0x274c231430f82ca 0x1c4c38c896f0dca 0x1ea4083830f0b1e))) (q (q (w 0xd1c0dd81ad0ede 0x1ffc0b283f506d6 0x9841e3869e861f 0x136c5a2426187ea) (w 0x2624565805904c2 0x1c644b786e513a6 0x1fec3f8858f0e26 0x2a4401850f06d6)) (q (w 0xd6a130c16507ea 0xfd44c48acb00b2 0x173446d8950868f 0x227c38c85910d56) (w 0x1a841a386a7136e 0x11b423c89d30cd2 0x1fec3f881bb09b6 0xfd4054880306d6)))) (q (q (q (w 0x1a841a343b582ca 0x11b423c89d30cd2 0x2cbc1b587fb0fe2 0x9842b0855f076a) (w 0x143c0548803061e 0x112429187ff02ca 0x1bec4f0426182ca 0x44c160430f8d0e)) (q (w 0x9842944347820e 0x1c0a1dac16506d6 0x2c0c509834f0682 0x21e448f86e30efe) (w 0x1a9c35686611186 0xd0628086b10d52 0x230c43c8243197d 0x1c141a2812f0c7e))) (q (q (w 0x2c0a121c689071a 0xd5c1218b09118a 0x34744e883e507de 0x1fec3f889d30682) (w 0x6ec03385bd06d6 0x59422480a91006 0xed42c382610ff2 0x23445ee80048487)) (q (w 0x22242d786fd0e2a 0x24d433f868310f2 0x14042de828313fe 0x35c4458914800b) (w 0x2cf420d80050c3a 0x1fec3f8835306de 0xe8a002c5bd15fe 0x21e44db832317ba))))))) (q (q (q (q (q (q (w 0x1c0437c86ff0d3a 0x17c02c80050a2e 0x16f43f88aff0ae2 0x15942b3820b0a02) (w 0x11e455b40058342 0x1b121a0ccbf086a 0xdbc4ff846309b6 0x1a1c44f86ad0dbe)) (q (w 0x1b0c36488c31392 0x4ec06083410d9a 0x16f4029805f00b2 0x67c0d085650416) (w 0x12642a68d0a8683 0x261c22284cf184a 0xd3c1a98a74869f 0x6b43d481070682))) (q (q (w 0x254410589d3000a 0xdac3fd82430ede 0x16f40d8844902b6 0x14040b280a91006) (w 0xed42c382610ff2 0x1abc4e840059002 0x30920d8c5010a2e 0x30a45498c6318da)) (q (w 0x100c2068c248487 0x11ac24b865084c3 0xbfc1458ce48683 0x26fc57342ff96ce) (w 0x2434b83690c82 0x5c41de8335063e 0x17cc2e982d905fe 0x12ec612854d0bd6)))) (q (q (q (w 0x67c130834109e6 0x274c61485290486 0x20041b580a9089a 0x1dbc0b280670a1e) (w 0x2a600287f70116 0x69c27b84bf0f51 0x33c5c24243833e 0x20f419442ff83e6)) (q (w 0x191431d869b0a7a 0x4da19ac12f0c7e 0x17cc12c853d03a2 0x74427e41378ffe) (w 0x2c5c1f1874f069f 0xca434b896f1a3a 0x30461c813705b2 0x11343ff8341066a))) (q (q (w 0x1dbc033836b13a6 0x6bc62f8242826f 0x1fe4291876f026e 0x143fb808b0152) (w 0x1e42002c80102ca 0x2a627b84fd096a 0x123c5f084951849 0x2b22054c1d10152)) (q (w 0x30e424485e51386 0x1d3c054878d1036 0x1429f89d3050e 0x4de1b5808b0ede) (w 0x2a4c48d8c2309ed 0x10fa0b2c4bf038a 0x108411684f319e2 0x3cc59b4243891e))))) (q (q (q (q (w 0x2c345688b49019e 0x11ac2268cc5025a 0x159c121826109e6 0x190443885f90942) (w 0x1a5434b889f1112 0x17142de83270d26 0xdac00287fb0fe2 0x2a43a78063036e)) (q (w 0x5943d4808b0ede 0xe1c40185230ff2 0x12054c1370ffe 0x6bc4d5878d0912) (w 0x200c054878d1036 0x22c3b78005070e 0x4de32381268153 0x5961fc81a51771))) (q (q (w 0x16cc1c488ff18ad 0xd5c1bc41a5897a 0x98614085308487 0xcd60f9874d169d) (w 0x16cc1a0cad5087d 0x824314436f8c12 0x167c2d68a2901ee 0x9461288c16870f)) (q (w 0x17e43a1830f0e79 0x5240ba430f8b7e 0x1d2c1ba83688293 0xed608984468747) (w 0x15e02e80570c29 0x1fd21ddc88f1101 0xf341dd40a98152 0x41c0aa43fb87a2)))) (q (q (q (w 0x126a22fc7a90873 0x117c3b74463872e 0x300a22fc1bb035a 0x227c430449b8692) (w 0x1ea225cc559123e 0x133c61244e18992 0x41c60345038992 0x105620a80bc8b17)) (q (w 0x5a22d7c4bd0e55 0x13344ba4169871e 0xcfc50d45e58ae6 0xdf401d835a8c53) (w 0x70c0f1437386e6 0x33c55b842c83c7 0x19460cc842c8c77 0x206a34fca050e21))) (q (q (w 0x138c25587a90386 0x11c04946af833e 0x95c13689748db3 0x13d236ec5cf0c12) (w 0xf9405546e383a2 0x34c4b2899e8ddf 0x1b7c46186e90cf6 0x13dc0e8856e8e0b)) (q (w 0x2dfa2b7c60309e6 0x163239bc8791112 0x1cfe2ac869f8d3e 0xd0c29f861f197d) (w 0x23c230fc8791186 0x1ee42c6825f07ce 0x108c08b474d94c6 0x1e2e25e843f154e)))))) (q (q (q (q (q (w 0x120a181c40b0605 0x3cc30a4483836a 0x4f435d40ef81de 0x33606687e48d77) (w 0x1e1a3c8c4211339 0x38c35d47a5834e 0x69c45847a781b6 0x25dc11047cd92e2)) (q (w 0x1f760d68d228fb3 0x19a41a2841d0861 0x10d23efc6a10d4a 0xba4190463b8c76) (w 0x1f9625a84fa8fc3 0x58a03ec24700f9 0x132421c47eb896e 0x1fb60e68a0e8873))) (q (q (w 0x8b23f9c5bf16ed 0x108c2a2422d8842 0xfee26683fa8a8b 0x77a411c449146d) (w 0x13341dd41df89a6 0x18a622486288777 0xd42183c1c3060d 0x16f425c43518686)) (q (w 0x20c66028a8a8973 0xbfa0b2c06302c9 0x146c00342ff80b6 0x294131809e800f) (w 0x2d34335409f815a 0x34440040a58d12 0xc2455f40ad8f06 0x20d61158aac84c7)))) (q (q (q (w 0xcdc19c88fb0d79 0x10240e58a90907b 0xfbe1f7885290c3 0x2e005801100f1) (w 0x1b6a008c5c51495 0xab203cc1030212 0x21c18142c5858a 0x10142078c908607)) (q (w 0xe247800290a7 0x4aa43ac2bf0fe9 0x14c243bc05b019e 0x1f8614182810fc2) (w 0x7de25f81f71521 0x3082008c5bb0021 0x74454b487f881e 0x13f4202887e9103))) (q (q (w 0x21fe0e884971102 0x6741f0826d0afd 0x13d22bfc11106ca 0x1fe2440c4050976) (w 0x203428482bb03e2 0x21e42fd88db0b3a 0x25c43498695113e 0x14f41d784f30942)) (q (w 0x13cc5ba843e911b 0x226661084bb136a 0x16cc2e18859111a 0x1dec44885f3116a) (w 0x7140e7816d0f6a 0x1fe20b6cc29092e 0x77416c82fb1976 0x75c61084a110b2))))) (q (q (q (q (w 0x3040b6854b09ee 0x1f020b6cc29092e 0x13bc44981770172 0xda421f44ef897e) (w 0x17ac2d984ef0712 0x125c1d783b10812 0x21621d8c38f1852 0x128425e80d117f6)) (q (w 0x13f4279877b033e 0x1fe416c84971962 0x3b43e644ef85f6 0x11143da8063089a) (w 0xf343bd8c611072 0x30843d684bb136a 0x1d6c24b84ef0762 0x5b60b68c2910fe))) (q (q (w 0x73c3da888d0ef5 0x216444c81dd038a 0x17cc45a85b30b86 0x125c614816d1122) (w 0x10fc204836882db 0x16cc1c784f30712 0xab43f082a88763 0x9da277c2a30002)) (q (w 0x1211ac22f046a 0xa8c1604277857e 0x46443fc28d0fc3 0x1cb40d188e2911b) (w 0x1e8406987bd03e2 0xfec60d84390006 0x12f427b84fb075a 0x1cb449e40038f06)))) (q (q (q (w 0x67c0e787a11123 0x9ec3c180031133 0x22761fd84fa8007 0x113403386111599) (w 0x2f43de48a79082 0x1843438763178a 0xd4c28b82270e02 0x170410585b3087e)) (q (w 0x149c42b82c30a02 0x2f625e88a70a4a 0x2f41c78397093d 0x32c0cf846b09e2) (w 0xe042b748a98f42 0x62452780b902a2 0x175443d86050c12 0x554537842106ea))) (q (q (w 0x12f427983fb1836 0x181428f82c28173 0x3b4308816482a3 0x103443385b31566) (w 0x2104226840f0ec6 0x59625e84f30812 0x184422280ed1771 0x1134031816502a2)) (q (w 0x73c0e287830f7a 0x21041fd83e3033e 0x103c3b1840d0812 0x221c25e84f30172) (w 0x140fe82a101ca 0xc5444680090596 0xad440a811719d2 0x18243c1826d031a)))))))) (q (q (q (q (q (q (q (w 0x16cc211888f0266 0x12f42228c570252 0x229c06587a080c7 0x1654279846b092a) (w 0x18141c7851f0586 0x396031819f097a 0xc0a8c2bd1029 0xb0a001c78304ee)) (q (w 0x12f4072835f0a4e 0x3961c780630006 0x7ea0c4c8a90005 0x182c1b780330456) (w 0x2d7c15a80e70d6a 0x22a440a40338576 0x13cc24a83b90066 0x3074293837f0706))) (q (q (w 0x2acc1c980030232 0x12f407283890b66 0x314c0c4403380c6 0x6343de811702ca) (w 0x23fc2d8860b102a 0xe24559803306d2 0xe3c03180e50b66 0xce0018119097a)) (q (w 0xa8442b85b90981 0xdb45df81e90416 0x114004819480c7 0x210438688a30f16) (w 0x140308063089a 0x1fa440a80f5111a 0x13ec0cf80030232 0x1ef425e8c1b07f6)))) (q (q (q (w 0x228c68a8920808b 0x83455b4063897a 0x230c50f842f0442 0x18fc32181ef067e) (w 0x11346628cab159a 0x16c442b80631082 0x13ec0cf83bf10be 0x46405684bd07f6)) (q (w 0xaec400800300c2 0x5bc0b98763008a 0xfec27d81d1038a 0x11ac25e848f1836) (w 0x18e289849e808b 0x17540d2870d087d 0xad4304860b0b66 0x11424f40e5897a))) (q (q (w 0x2f42ca834082cb 0x182413680cb035e 0xe5c21085d50c0a 0x18c072881502ca) (w 0x1fa423580450f42 0x13da001c003097a 0xe25e80030172 0x11627b83ad09f5)) (q (w 0xe25e80030066 0xc7c10482031a0d 0x220c34d82a9160a 0x184452863d0c8a) (w 0x72c35a8763003a 0x67c417885f021a 0x2ec28e403381da 0x16fc4ec8033022e))))) (q (q (q (q (w 0x464001886b102a 0x21042268b148173 0x1ef408b8805070a 0x2ee40a80cb0232) (w 0x10ec05d81110065 0x13ec0cf80b90846 0xc43588150b7e 0x21042268c5c8067)) (q (w 0xd4c291835f10ce 0x2e411388568173 0x145a05cc35300c2 0x82c34186fd0a02) (w 0xc43585bf173e 0x215c1af88a68177 0x1d8c0e587bd0176 0x2e60cf83530172))) (q (q (w 0x111421f85b30065 0x32c40a84fb0172 0x9dc13d88908067 0x67c3d080330f06) (w 0x90a019c81509f6 0x2c7435b8ab700ae 0x11342cf841d083e 0x2e613d889880af)) (q (w 0x2ee0d1872d17f5 0x3aa05ec8d50f79 0x239c32c40e58e2e 0xa04298877f03da) (w 0x45e15682a90b56 0x7dc54883cd1835 0x5960e482390872 0xca0b9c5a914ad)))) (q (q (q (w 0x4cc27680630766 0xce23582bd039e 0x12543d080d30175 0x1f9425084bb1836) (w 0xc435803309f6 0xafc40081650f7a 0x1cb40cf893c8067 0xcc65884fd0f42)) (q (w 0x200415e881504f6 0x25fc5c74033857e 0x6a403283270d2e 0x306c420840f0ec6) (w 0x2e427b84b5183a 0x205415f88010f5a 0xcc0b287bd057a 0x1e8463882ac80c7))) (q (q (w 0x9ec0aa8a9701da 0x6a40768bee8173 0x10141e68763088a 0xeb427880b91836) (w 0x9ec019806309d6 0xafc40a88010b7e 0x21ac0b287bd057a 0x1d43e940338006)) (q (w 0x2d3c3bf853080c7 0x3b407a80bc80eb 0x68205cc0330f06 0x149442b40bb8ab2) (w 0x6dc5e440bd8176 0xc435416580c2 0x149c43340bd817a 0x2efa05ec0bd0313)))))) (q (q (q (q (q (w 0x12fc0cf844501da 0xf8c1a987bd1522 0x82c3dc81b1158a 0x19c29188570c22) (w 0x16fc0198783089a 0x2f4420800310d6 0x106c692419590ce 0x1ef425f843f09ea)) (q (w 0x19c09687cd033e 0x6960198783089a 0x3dc0fdc7df06b5 0xfc41f38353034a) (w 0x3ac05d89d107c6 0x1134417885f0c22 0x1e0c0ca89170c8a 0xc43589b70066))) (q (q (w 0xaa20cac0bd1082 0xbba0d2ca630cfa 0xb1400280b90f4e 0x7430d8531185e) (w 0x12fc13587a10012 0x9043de81af05b2 0xc84104820303d2 0x298c5f58971064e)) (q (w 0x1fa4417885f0a46 0x1a14582865f0d36 0xc43585bf032a 0xcc3c180bd1082) (w 0xaac11987bc8173 0x215c1058b9f0552 0x65434286ff0172 0x1e0c001886b0b7e)))) (q (q (q (w 0x323c15740b98066 0x1b342d58a22817b 0x3440f880f11a26 0x21e453840f1889a) (w 0x11345f586591186 0x3c415d8004832b 0x1e0c42080b9102a 0x6260c481fd8066)) (q (w 0x247c315879d0ebd 0x196432b890110f2 0x215c28085bd0446 0x20bc42f835306be) (w 0x24242d5890c8457 0x2e415d88148467 0x9040f888008483 0x218403087628487))) (q (q (w 0x228c2228c1b0456 0x1ef408984bf0a26 0x1564542824f0a86 0x20540198783105e) (w 0xc43581fd0172 0x90c0c482411002 0x2e629281fc8007 0xe05c800310ad)) (q (w 0x90400180330159 0xce6568c2e8007 0x2342056c1ed07f9 0x230c3788a9b09fe) (w 0x2e61a181f10d92 0x6620c4c61b0e71 0x10d4217841d083e 0x19a43998bf883fb))))) (q (q (q (q (w 0xd6c65f86a1122e 0xf9c01e8511156e 0x4ac5a789d107e2 0x1c442c88a630b1a) (w 0x14fc31f86590d52 0x8ae03383430c3e 0xf04120c79d156d 0x3ac4e885a9070e)) (q (w 0x230c43c86ad197e 0x2b3431f8643090e 0x19c1a181af025e 0x7942f0874c8487) (w 0x1c444db83430a7e 0x1c1c378873110f2 0x79622686f3122e 0x9062d484d90481))) (q (q (w 0x2682162c3450965 0x2ca42f042ef8b52 0x22c3b7433f85be 0x208c4b787f701d6) (w 0x14fc2c887110e26 0x5343734341800a 0xd403f808504ba 0x18540bc817f0cda)) (q (w 0xe3416c82df05d2 0x2d4c062846b1756 0x1bb43838b7f0182 0x230c43c88890c3e) (w 0x14fc3f887fb0f86 0x10b201ac44d000a 0x79448b82df18d2 0x2adc27f85070de6)))) (q (q (q (w 0x1042ab825f0a42 0x27441d5820106a6 0x1c445a78a630efe 0x19c29f86590d52) (w 0x74401a414d889a 0x11340a6861f1382 0x1fdc3a7808b0ede 0xfd41f883e707f2)) (q (w 0x1fec3fa89d30682 0xc1201ac0050fe2 0x149401a41e58912 0x157433640358ff2) (w 0x17242e3885d0756 0xd0657a89508403 0x46401a85010dfa 0x344419e838506a6))) (q (q (w 0xfd43fa83e315ae 0x1fdc002853f0b22 0xba4100436f8116 0x1cc423d8a4b0bce) (w 0xfac01a87fb06de 0x1fdc002853f0b22 0xec03442018116 0xff457a822103e6)) (q (w 0x18b44a885010416 0x247c3988b6f071a 0x1bd437586f10cc2 0xfcc1fa820116da) (w 0x1fec2c88ad707d6 0x1fdc08c80350fe2 0x806002853f0116 0x82c23d8bd50555))))))) (w 0x1a1c44489510b82 0x1fdc100871b0e22 0x1429f81190116 0x8b806a))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1491011),(1,16913277052),(2,12080611380),(3,767558489697994957380697366534),(5,109961364529289),(7,119860593524869),(8,940872817863856756863458009134),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(16,1335320),(20,19864395781),(21,1396180759362314287),(22,7674638256168252850309),(23,1139534412930850964),(24,7342691439533838475398),(25,14905500694591557787701),(26,98963630637108),(27,56497869158019043935460539569312833556),(31,13208400238163494363143),(33,4169459615997574643780),(34,123709957972128),(36,126455515504783),(40,7342659925882862485639),(43,3992279858616742088599604671243554105139077124),(49,7416311779893550694533),(58,6003855705918639039780018345623560),(60,1008890439305035872),(62,1207024624592855044),(64,1040453570586132612),(68,56825896815999337094086789),(69,98966315081780),(70,572025879736934470),(72,11437661434118532382758),(73,62870046294216368882516103),(78,113260906021007),(79,515045321926098099812703469702),(82,4259615216634865396632448276750481455678177324),(84,123708481372212),(85,106389051190798420002734111),(86,59380540563501),(88,129660319644891343849947155),(90,492749102924242514252317917318),(92,103069449026869281069539381),(93,69826572509239),(94,35667111955637864740732950),(95,99516473909395),(102,1966243),(107,15717068780756244143063044),(114,508966136890073113),(115,98966516727957),(116,1148541614802854045),(117,180325276262425),(119,14647012049144898576388),(120,4899381273),(126,6003885428569135259988482760785924),(127,2941239),(128,8191345248066774179987),(130,5866771764703707332743),(139,51509978423464074632059062427569946628),(148,14899790003),(155,15975024496765919461384),(156,123708951306393),(158,80273342496881),(162,9408924967159402348703),(164,56826413324834500674486412),(166,566268242550400899593634997307741749919769),(167,1842008535035191302),(168,138548733771830),(170,14899962006),(171,999855745816379400),(172,995397782834733202),(174,21475074069),(177,139103322226907),(178,396337659607433233),(180,1144037465621373086),(181,4888607949871400943553112620277895),(182,1139537164662710374),(185,1932098672142090260),(190,139102919237789),(193,1022575346901097381969671741463),(194,563012082338611273),(195,38387453493361539205955616),(196,6247244621162274576883805788880900),(197,1396198905532047410),(200,68725986730009),(201,631422266007381370179618594973),(202,40134590537748),(203,72845418376549429549342860),(204,32039854985041848588976134),(208,69826371182647),(210,328793011918151702),(213,170431214968885),(216,292184982358160579810591817753),(220,10330613578821393350673),(227,725163654659670032),(235,140202833838240),(236,1085491215993135249),(237,1139543211641372845),(238,1139534414541717664),(239,9408771827179080376470),(240,1261056275853246481),(241,67102135271651103913255057),(242,68726724730905),(243,8302039216159544344606),(251,123708816752799),(252,12147499033),(253,462801633352444141041747759099189485838342),(254,841831266642875643820152881158),(255,12080947332),(258,122408425186410819356295234),(264,3456759802610970293228846808983953707041439748),(265,10847144912193109417990),(268,876598),(270,69825901027381),(274,572019281995685910),(275,56629546901512),(276,307041168527758110209454997532),(277,309519165886855282529203855380),(278,15101288583),(280,4612194985664594968644),(281,3246996289529277874196),(282,16107659441),(283,3137596),(284,123708346982553),(285,572025879736934460),(286,102266259734690),(288,107599010109147619405668358),(289,32039781175537657324970004),(292,15975366789580596740108),(293,119688342092277903713206338),(294,131954080358574),(295,38387564232377722944610329),(296,4612172457770585047113),(297,900805697582202901),(298,8302034746648602861719),(299,9335178522162974015650),(300,76473413518675958738165908),(304,262463237633895815540916764676),(305,9408924967160140628130),(307,21475860533),(309,1040453570586206340),(311,131957436235919),(315,10268672052),(322,9408979010355534913694),(323,563012080727433233),(324,1148557009308057772),(325,1144045712428351662),(327,1950087777857216520),(331,15643401961846073491485),(333,572025879736934432),(334,819740897712709653),(338,72845344589573134576918664),(339,1139543210634682525),(340,170427993604118),(344,819740900598718518),(347,14020088505352483176521),(353,9408965509455546138830),(354,30830486412040401749975046),(355,8855419053362740609158),(356,15385134029617613914138),(358,8855450585157538005193),(359,2150158270771006118226982751887364),(360,1616862088905768998),(361,999914579889930375),(362,139102986592444),(375,1531278305306280009),(376,851279847053607069),(377,9408920465212263964832),(383,48380659310597),(384,138551150149788),(385,61964864567030738534408327),(386,563009333223464985),(387,549700692145365843257385468049),(388,1148522920622260386),(389,1148522919883980959),(390,6752310067929776644246),(391,4686022494356817502246),(395,628940642055373859503874424974),(396,139650796011678),(397,9408920467961177399502),(398,572025880072560750),(402,563009333223718944),(405,2924865),(409,140204511707361),(410,59380204773381),(411,896305396087570564),(412,950348591616016516),(413,9371959419221404950654),(415,8389492795),(416,13208332681418425925656),(418,1842008533156143110),(419,12080898199),(423,1013430876397346961),(424,1878051628054552612),(428,1468216364308684806),(429,1468229558850871302),(436,1035941177416278150),(438,3246789104153330368520),(441,812187196989040204401221378116),(442,14899961991),(451,3247000785980670287879),(452,16846143623),(454,15053020595190753755202),(456,923326993851793540),(458,932334193106534532),(460,986377388634980484),(461,119860593524899),(465,9408875427566655750344),(468,911161349783844494285801537564),(469,202318529044590),(472,9261301476626448220365),(474,999914579286220959),(477,140203706147014),(481,202317723590735),(483,871608923153180823623779778592),(489,63174011819632395212128392),(493,16040714390),(494,29058932761),(495,1787965339506745350),(503,12986944725439058878496),(509,17114472655),(510,59380540563492),(512,9371927889075674161278),(522,1148541613527785617),(524,29059686432),(539,35667112149301994902044694),(540,14698143897),(556,124825944748215754623172658),(557,126035018123768025208995866),(559,8191340756007991541793),(560,175930249289745),(561,1135030266232430796),(562,123708548309127),(563,8302034745000006516893),(564,1148557009375469775),(567,1010196854899879905402200621122),(568,106390158035981287140098077),(576,106389051190796770332639261),(577,4612235510914550005789),(589,279808000370424889175011967020),(590,1008927827197288604),(594,1080995317645164735),(600,262472306053458110236139733022),(604,1860056472676524102),(608,127008694223055),(609,8892344075504718569632),(610,463908148571684884),(620,1603350193397932105),(624,1004423125506883614),(626,67401783894118327093166112),(631,792375321505881011157704294404),(636,20605326109423714648438051064108302364),(641,1004414879170551860),(649,15101288598),(653,548888),(661,1035941177416278159),(662,69827377897532),(664,262463237744594294381683556356),(665,1135039062525870133),(666,309517049934629563601376239641),(667,4026966066),(668,1884387),(669,4026982453),(674,13288808595),(676,208915598884909),(677,123709823770784),(682,12987016787981637361696),(692,519972560421519405021911862392804667146284),(693,21475090449),(694,311994441502579288907440308268),(696,56628540080136),(699,8892393607403165581487),(701,1148557008704356527),(703,42207857213995476494639027634643779719),(704,1080995317645164718),(705,140201222725767),(706,175925887229977),(709,905310946544746641),(727,9408979020254428274894),(733,314474553079791140336667385902),(747,77075699505508196780597405),(749,1148541612319998004),(752,1711436585125773371),(754,140204713058511),(763,7748752016770343659936946055667744),(766,210015244632158),(767,194072326029406),(774,5172633491494854327299237135769750),(775,21761550277852453192908804),(777,1769950938648330244),(778,1787965337157812228),(779,6912663605),(780,126033542186047456325828627),(781,1823994134176776196),(782,1842008532686258180),(784,15385147558010628374588),(785,2433056),(786,12986944727638820331537),(787,176479200444496),(788,1531277205123473481),(789,169328347856916),(790,3350793),(792,140202833838288),(793,3547409),(794,1751958533056086060),(795,1769972931565568044),(796,9408965504507206557855),(797,6896281736338437274176344891269126),(800,3449113),(802,3514649),(803,3547417),(804,1085491220019617937),(805,227805752716839498075793948684),(806,3514653),(807,631422264494694302494345109649),(808,56494339984085082981924333236598751238),(813,2550398984),(814,115464960131176044576833604),(816,3547433),(817,8302030215556687446044),(818,122603935899673),(819,1783483730447679532),(820,14499618272979467206722),(821,1819512527466643500),(822,1842030525603495980),(823,2515281263158786803703400460992540),(825,270245117116448776),(826,169328817643540),(829,3547445),(832,4686022485557503213606),(835,3547447),(836,14942340130748496445506),(837,572008833682432038),(838,7261974183562067068803485467795488),(839,508960090113024032),(840,886463599936557923091402571848),(846,3547457),(847,508967238280994884),(849,80273342496875),(853,34156176199688194714189870),(854,3481929),(855,479147483520413504350890377140665133277236),(857,900800198816596040),(858,1134987379439861884),(859,14610298737421724516418),(860,3506208),(861,131951194325124),(862,819735405523927094),(863,86871619936289),(864,1085491220153835665),(866,210015244501043),(867,8892402629995650343087),(869,13208400238163494838351),(872,1035908187637710950),(873,684627416702812184),(875,162730137034769),(876,62871485144765414771884167),(877,1008886589873487968),(878,1148557008100360354),(881,8302034753246813462673),(882,3514721),(883,810728206269186100),(886,1878060424416133188),(887,106389051190797869844267039),(888,3481957),(891,531485236081893414),(893,3449191),(894,3481959),(897,307042983687519092713074475052),(898,13023838213585336967197),(901,657604719426961424),(902,981896882443313314),(906,3481969),(910,6003855717101498032639014303055876),(911,54407417838835188703658039),(912,1878140147598794772),(913,8855337958878606925848),(914,195720318058549),(915,229252738285621),(917,9408979020254428250318),(918,138548934582325),(923,1878069771338547260),(927,572019282331623492),(933,17114554566),(937,981897982155882520),(938,27807987382033601137901576),(942,572019281996005431),(949,13245334269153927553118),(950,140204713033953),(953,229256563720269),(954,720660063086247957),(959,19864592392),(964,102770058275972433190494228),(965,77077322927078571567677574),(968,139103389311154),(969,1035913686403563541),(974,23891558405),(978,711654505246326809),(982,123709823770777),(983,711649014467035166),(992,126457260195987),(994,140204712763580),(996,9408979019151762096290),(997,508966138433634340),(999,1657393389932978193),(1000,69826371133471),(1002,1657386792662081609),(1004,1333175451066171430),(1005,572024230268166199),(1006,508967237542551583),(1008,12080840759),(1009,139102985756733),(1010,123709756670112),(1011,48380189507601),(1013,140204712927451),(1014,8117414155484079988869),(1017,1720444882952609847),(1022,8302034753246343700625),(1026,14899290247),(1027,139651399532613),(1032,86871082541081),(1037,98966516506685),(1039,1085491220154384591),(1042,1080983771162443888),(1043,172882219992887130619179078202590348107780),(1044,3984938101825159331860),(1046,21542256676),(1048,69520983161160032230490260),(1050,138551150108828),(1054,5977434210898224906294),(1060,14093884498193834369118),(1065,8302016732800453058632),(1074,13208422764408774385702),(1078,23689740296),(1079,2892057),(1080,1720444885033467998),(1081,1720444885033271351),(1082,109961431023668),(1083,1261056275853262853),(1084,3416421),(1086,1387141674538803225),(1087,10200997941),(1088,1013430876330262673),(1089,3383607),(1090,1076486768202145926),(1092,3416445),(1093,15053020599040051101762),(1095,140203706269907),(1097,544759509646406076895413289100),(1098,314474553264218049228617482272),(1099,1860056471401062422),(1101,140204713017564),(1102,1148541614937464992),(1103,3383679),(1104,3137917),(1105,123708951306390),(1106,1261023840260243464),(1110,1612353545167495238),(1111,1866130252360779871084523250941964),(1113,1720444884832100455),(1114,140204712886460),(1115,21475631121),(1116,2941237),(1117,123152148201544),(1118,3023157),(1119,169881459154997),(1120,631422266302677904593914085510),(1121,3416405),(1123,2892097),(1124,11843246596168339816480),(1126,32989040254996),(1127,270245118056103968),(1128,195719647010852),(1129,3449173),(1131,140204713017532),(1132,122059280867463),(1133,1720444884831944759),(1135,2629943),(1136,1445688469291827220),(1137,270245117116547092),(1138,67101249760377172994998414),(1140,572019282465767504),(1141,2547744),(1142,563017031214399520),(1143,196270409744464),(1144,262470492037476332793191841836),(1145,905332937381265540),(1146,15348127969073642995744),(1147,7047444454062500708488),(1148,7220817622970876512677189919391790),(1150,2891808),(1152,3416373),(1153,1139543211641512124),(1154,1139543210634739869),(1155,27917721608),(1158,3615958200298821156884),(1160,115462211100807),(1163,3514709),(1164,1134990675491397656),(1165,8892344075503711551645),(1167,3383655),(1168,123709152682185),(1170,1148541613326655641),(1171,1139534415682732237),(1172,123709018079325),(1174,9408965499557928034438),(1175,1139548159779184797),(1176,29140413841437),(1177,84122774044702),(1178,4685743240939793858592),(1179,37783433282875301464145940),(1180,563017029805178925),(1181,32988905865236),(1184,21476155452),(1185,1135017065582436441),(1186,900818888030887988),(1187,169328817643570),(1188,262470492037476332793191841829),(1189,572010483016966175),(1190,900803494868099096),(1191,38388006873147058443141158),(1192,3624304664),(1194,900819987542515766),(1195,19864657958),(1197,20872405024),(1198,3121473),(1199,25568968736),(1200,32988906012710),(1201,328795760563060753),(1203,202318529044560),(1205,21475631135),(1206,28253265958),(1207,3449161),(1208,21475090457),(1209,240188176162202194881391362056),(1210,140204713033950),(1211,109961364504585),(1212,15385733114479583625284),(1213,262474420603587145679784525828),(1214,1139514621721690274),(1215,3449129),(1216,56628875812917),(1217,114861087508182335874367524),(1218,27808540847432598708322312),(1219,139102919057565),(1221,99135717634039529469452356),(1222,1396185707164639270),(1223,1139514621251829917),(1224,195719646969909),(1225,314473646569853338256736452640),(1226,15348127970173423124512),(1227,123708951306400),(1228,1441275590582337596),(1229,1531278305037680660),(1232,1531274456747098185),(1233,12215058485),(1234,3579091739248066789408),(1235,1531274456746983475),(1236,1080963974516547638),(1237,572025878327296032),(1238,270245118056071188),(1239,1878057675368579149),(1241,563017030878855200),(1243,3514697),(1244,34155733468820477785178120),(1246,195719982514229),(1248,98966515687445),(1250,15348087403687419478024),(1251,1531274456746844180),(1253,1080973870121197640),(1254,21475631129),(1256,12101460469257547055129),(1257,109963242938420),(1258,923348437818286213),(1259,109963377156150),(1263,1144034165945630846),(1267,114861087508182335874629700),(1268,12581075815173995397145),(1270,3407904),(1271,34156213124710337094484000),(1273,2301984),(1274,9335065910730000933012),(1276,238051180077109),(1277,3615868112362147184660),(1278,1387137825643986969),(1279,1396185707164614694),(1280,4353701847613021880342),(1281,571987392601571360),(1283,484580037223537549774615604054156277825580),(1284,9335137989765656592546),(1288,29139205857300),(1289,195720318345289),(1290,76473413541193956875018388),(1291,314463368375831114154378469384),(1292,2793753),(1294,37387422310432),(1295,3481897),(1296,122059884126231),(1299,1603343595321532489),(1300,10330573028283274960903),(1301,3246955752732974325780),(1302,11843206029682604687380),(1304,127007687098503),(1305,62870636653085369849487502),(1306,72845455256526777146785932),(1309,436899747296051232),(1310,53332220182557),(1311,4169450597801525805073),(1313,1080949679992578101),(1314,1711436586065731644),(1316,563003283426680863),(1317,1711436586065731676),(1320,30239120162838),(1321,1013430876397371551),(1324,59380204879908),(1325,1008916274136948761),(1326,3137895),(1327,195720317919268),(1328,563012082338332704),(1329,162732620169241),(1330,819740904289386517),(1331,72845455265533977341075592),(1332,169328347684884),(1333,631419243840446821342454792354),(1335,15101288646),(1337,109960826658825),(1340,76170628670473785308709020),(1341,32644613087790338870378504),(1342,314470321470415540720478142508),(1344,35667481138247558564167718),(1346,508967238280994852),(1348,1139534414541824160),(1350,169328347815956),(1352,123709018079391),(1353,132506252337312),(1354,1013424279126278301),(1355,123709756276893),(1358,140202431004822),(1359,208915598770235),(1360,12101573067494769852433),(1361,13503584176538181550119),(1363,140202833658006),(1364,12101501009900731924497),(1365,10330573013989154013204),(1367,229255422582804),(1369,140202833756310),(1370,1657394489444892775),(1371,3911083585281550499844),(1372,1711437685778513980),(1374,1135007172124975158),(1376,1135033560404377661),(1377,1148557008704381135),(1379,12986944728738600517663),(1380,1531274455740031001),(1381,99136086609457797950636040),(1382,27808540784355812424450056),(1384,1711436586065559597),(1385,175925887180817),(1388,7220817622970876512676089870794788),(1389,140204712902846),(1390,7674638256168252833801),(1391,14647012062339038109700),(1392,48380189523985),(1393,1720444884563533915),(1394,123314603042287727034376258),(1396,1720444884228038750),(1397,12986944727089064181791),(1398,1126024166623297687),(1399,24698028139),(1400,127008694296777),(1401,34156213124709237582856224),(1402,1612345298024710199),(1403,62870636653085369849487496),(1404,7674764379501364387975),(1405,307042983687519092713074475045),(1407,4686004472810677403680),(1409,1531277205727543364),(1410,1396180759362084883),(1411,3547196),(1412,12987079838376621965344),(1415,1603350194404778052),(1416,131957301944492),(1417,463901000336662553),(1419,99136086568917154631196689),(1421,126039851738221666516893716),(1422,7261914762440181370545341903478852),(1423,1612353544697462839),(1424,9408979020800895238303),(1425,26598397344524330000916488),(1427,1531277205794529300),(1429,1612358493171146822),(1430,1013429776952729733),(1432,195720318345252),(1433,119996218169786276178550809),(1434,1080990362929848399),(1436,11437512780695877181465),(1439,1085491220154228896),(1440,270245118056071193),(1441,1711437685778686012),(1443,113812742332566),(1444,208915598639163),(1445,1008926177124515936),(1446,14093884496544902553647),(1447,19864428549),(1448,102762089264507195226267671),(1450,9335047910074916995096),(1451,1022632168554671294810721402902),(1452,23891632164),(1453,124833028388017547787034662),(1456,169328482099220),(1458,8389533749),(1459,103915929854108),(1460,169328347856925),(1461,1135029710100594718),(1462,195720318345284),(1463,1711436585126076507),(1464,1860056473481953374),(1465,9335043396581295685780),(1466,8486484173537817460935),(1467,1720444884563509307),(1468,1004402780917907486),(1470,12987070831177568550943),(1472,8276163990502839735544262309847106),(1473,18857902088),(1474,3246789104153330352136),(1475,563009333223489565),(1476,855784546461073567),(1477,10067107911),(1478,14898749463),(1479,19864657928),(1480,23892394091),(1483,20871168008),(1484,115462614073503),(1485,3579064686859748802568),(1486,436900847076180000),(1487,1396172513024925721),(1488,3375136),(1489,69827377897575),(1490,3407932),(1492,69826371108896),(1493,14610384314611744227394),(1494,519972560685230351204675234093909852651551),(1495,32989040254984),(1496,1085491220154384585),(1497,1785050137593037871027922682454024),(1498,196819964190775),(1499,162730271252497),(1500,217901628124150118095859662856),(1501,463908148705787912),(1502,1445725307562541150),(1503,26598397344524329598238728),(1504,31133086729749247499091976),(1505,196819494232119),(1506,1396146123605008409),(1507,572025876179583005),(1508,3246798111352585109512),(1509,9335047906772287815708),(1510,56628540080150),(1512,76473782548131927001776290),(1513,8191300224714951295122),(1515,162734633574436),(1517,628940642682585683704784609415),(1518,195719646912557),(1519,487303957775049238012145730433519987081220),(1520,123708950970513),(1521,1842030525804879918),(1522,262474420603564631530274086916),(1523,1148550410023714975),(1524,40134724812825),(1525,162732620152857),(1526,33550348145244432408559620),(1528,195719982555189),(1529,23891304501),(1530,1148541613930782880),(1531,59380540563509),(1532,208915598770267),(1533,4685896366076104802324),(1534,1607818055877165076),(1535,176487521984592),(1536,1035941177416278183),(1537,279808000370424893023302664236),(1540,59485346408087065186885385774189346820),(1541,572019281996029983),(1542,122604070223904),(1543,1720444884832018526),(1545,981897982156128310),(1546,37783433282890696573395004),(1548,1657386792527700041),(1551,1148557007965823133),(1552,1035947774888738918),(1554,981897982156111924),(1556,16980386011),(1557,810734804546076693),(1558,59243416400319521383055493),(1559,1819512527668027438),(1560,1008905282778824725),(1561,76472860120873842840371224),(1562,195719982514212),(1563,1080962876816883733),(1564,98966516727829),(1565,1603350194404491300),(1566,9408979012004332454045),(1567,626464157218677831915835392145),(1568,981897982155915292),(1569,169328347856941),(1570,1657394489444892719),(1571,262463237744585288282276012038),(1572,1144000077460652053),(1573,1008892088639291413),(1574,711654513232298005),(1577,1013431426018943123),(1578,3022880),(1579,140202833756358),(1580,202317723697231),(1581,1148555357825917087),(1584,1139534415682330781),(1587,8855450553817697746972),(1588,309517049787010571166598676524),(1589,106389641527147773028409361),(1591,68010231796101449700802584),(1594,508960090515767313),(1595,1396185707164639254),(1596,262472608211071987804453117958),(1597,126454105686070),(1599,1144000075715223573),(1600,100062403821622),(1601,140204712779966),(1602,187473980727316),(1603,139102986657980),(1604,21103786620225480697445307646606786604),(1605,172882219992887139989534888947869112811564),(1607,170980970782773),(1608,981897982156275784),(1609,9335137989765186732189),(1611,77078356138405333248000157),(1612,169881795092516),(1613,85772108308513),(1614,4685896366076239069216),(1615,1008892084880678937),(1616,549700692145365843807275499662),(1617,62569327476838052316414088),(1618,508967238280585236),(1619,9408979020254427988142),(1620,72543223797119520225722504),(1621,396336560095789073),(1622,64874877460527),(1623,1139548160786137297),(1624,1013430876397346969),(1625,860291444757594268),(1626,169328482099229),(1627,270245116646727700),(1629,572008833749524500),(1630,77078356093389130666623135),(1631,1531272257321115668),(1632,5172640912485112403328507330101272),(1633,626465669999464003016945041462),(1634,10330573038178409807889),(1635,30240126771220),(1636,1130507972356915350),(1637,5903647236803349586053),(1638,819754098697355285),(1639,1144013271868620821),(1640,1035913683047718933),(1642,1000293939306801620494789812256),(1643,1819512527667970077),(1644,4807475835576752512526777442271378),(1645,11437512780696078508057),(1646,77078356138414129341022365),(1647,14942191498762626605060),(1648,169328817659957),(1649,169337474687026),(1650,9335137999663073304749),(1651,819740898182479925),(1652,105015575683230),(1654,9335133486167707189360),(1655,21103746043025966528323443806664409118),(1656,1035942826683719814),(1657,9408979010350299406358),(1658,557140423041388963031086678150),(1659,77078356061860083910819936),(1660,1333175451066171428),(1662,6641516997552507002932),(1663,162732620152849),(1664,8892168410377017901201),(1665,169330361204789),(1666,175924880605213),(1668,53329871126557),(1670,1720444884227989583),(1671,140204712927422),(1673,441401146893312020),(1676,132506251944081),(1679,1531272256716972052)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751070 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x300c302839f09c9 0xf7438d42018aae 0x292c2e182010756 0x6ec53082e905be) (w 0x12100c53f16de 0xd4100836f88f6 0x1fc4045876f1006 0xf7439a4201800a)) (q (w 0x806045876f0402 0xdfe2ae82070a29 0x8041c0c5db0fed 0x2e8c01a42019006) (w 0x22c1608201000a 0xe0429f8b808403 0x200c3f887fb0cda 0x67c6544381800a))) (q (q (w 0xca403d874f00a6 0xba41248ad30efe 0x2a7c1c0823f03da 0x1c44398859107c6) (w 0x1bc42ae869d0cc2 0x1a7c39f86f510f2 0x14fc2c3820116da 0x22c160876f006a)) (q (w 0x23bc26c4035800a 0x14a203dc53f07e2 0xd43ff420186d6 0xb7c1408a00847f) (w 0xe061398d008493 0x2a21c1c1c51529 0x1382054c23f0a4e 0x264a1c9c45f035a)))) (q (q (q (w 0x1fda1cfc1ad0956 0x2b1a1b7c0a906de 0x1fdc0d6836f11fa 0x22c3ff43b38152) (w 0x112c3b7408b8a4e 0xecc045c9450116 0x2a43fb84d10f52 0x24c37343b38942)) (q (w 0x5a404389d50816 0x140c4b587a88127 0x15140e680770126 0x1c7c4a2844b0ede) (w 0x1a7445b874f06de 0x200c25088730e86 0x1405487f70766 0x30467e813a8127))) (q (q (w 0x41c221841b085e 0x1ea40dd876f0a8a 0x24c56384e30d5e 0x1b9445b8ab90e9e) (w 0x1d0434e88c31112 0x200c43987430e76 0x1405487f70766 0x2e72049c4a106de)) (q (w 0x1fdc15e876f0376 0x1fbc250836f0152 0x149c11f40938126 0x1fdc0458092879b) (w 0x1994002408b8152 0x24e3b780a90fee 0x5d21eec5bd1129 0x51c06c81790772))))) (q (q (q (q (w 0x206c0e080630dce 0x1ca20bcc00505b2 0xd840bc8ab916e2 0x1fdc2de83dd128a) (w 0x22c21e84a106de 0x5a404980051006 0x35a0b4c3b30152 0x7cc1bc841f00b2)) (q (w 0xd444b789a1164e 0x120c36f86e11186 0x1fd44a289d309c6 0x141b780a90fee) (w 0x22b42a38a7c81af 0x1bec5a48ad10bbe 0x21c439d873d1112 0x16f40b4870d08a6))) (q (q (w 0x1f0c06b835f0ff2 0xd4c250836f0fe2 0xecc40185c50116 0x35e0498119000a) (w 0x1de1b080770169 0x36431082d902e9 0xde437386a9028e 0x1f0c05a805300e2)) (q (w 0x274c36c8353000a 0x21c03b87f5128a 0x13543a7878d0822 0xe4c0de81b5184a) (w 0xd43ff80d7033e 0xdbc05487f70f86 0xecc045843d07aa 0x82c21b40358126)))) (q (q (q (w 0x294203bc5010b82 0x1fbc3d4820b035a 0x1fdc076810b020e 0x27a44d0408b8152) (w 0x1104222841b06a6 0x44c5e087ee8127 0x274c3d4809301da 0x1fec0dd80670a6a)) (q (w 0xd41b780050fe2 0x1fdc1e689450fea 0x8fc29187f90152 0x1b0c48f8340800b) (w 0x111420d83531342 0x143b7808b0882 0x8fc29187f90a02 0x25143fa803506de))) (q (q (w 0x1605487f7079a 0x118a01ac4dd064d 0x257c2a4408b871e 0x21451a40a985d2) (w 0x1a941e0835a816b 0x4741a2837906fa 0x4761f284e681af 0x145a0b4c0dd1995)) (q (w 0x106c2d482af1442 0xe5c18d41798b5a 0xabe1ec852a847f 0xab401480af01f9) (w 0x1a5c4418aaf12fe 0x9ec2df86930d2a 0x173414082c88053 0x3f60f4825a815f)))))) (q (q (q (q (q (w 0x8fa130c28304c1 0x22fc3154281898e 0x82c05e42c984f6 0x1aea05ec27b0b82) (w 0x1bc35d431b88ca 0xeea031c0630276 0x552037c70d07b6 0x43c35d4341898e)) (q (w 0x12f41314345822a 0xd7e25a8bb086b7 0x1e0a1b0cbd10009 0xb6c43e436f857e) (w 0x1e040c888668727 0xf36001884c8767 0x9421eaca2d1399 0xd8c1dd42518a7e))) (q (q (w 0xd4447a43bb8af2 0x287416c825908d6 0x6b405c8d1f199a 0x20540f883f512aa) (w 0x9664eb881316ca 0xf6616c8a1519cd 0x2cb404f80831825 0x2e3c032875117c2)) (q (w 0x30a41ec87270cb2 0x1eac09e82591016 0x40c0998131026a 0x320415f8109068e) (w 0x25444098b65102a 0x14944eb850f0232 0x27e20784fc8107 0x74c5f08c130926)))) (q (q (q (w 0x14f424b85f284b3 0x1c9c39282d919ce 0x194111865910f2 0x7c461482590ea2) (w 0x2aa414786b084b3 0x26e21ecc065037a 0x1d440e6813b00a6 0x347c0608ccd07b2)) (q (w 0x96440589550172 0x149464089d70106 0x20540f882bf0a1e 0x4644a8881316ca) (w 0x29940f489f48107 0x19846628beb0182 0x2c5c40a86b10c8e 0x3c4002844d050e))) (q (q (w 0xb6451542598ee2 0x6bc566846b16e6 0x19c017878f14ca 0x1dc40788005089a) (w 0x18fc2358b1a850f 0x330a1eec12f159a 0xa7c1ee819f17c2 0x7a40ca429f8182)) (q (w 0xa7c017828714ca 0x1422680671852 0x1dc407882590ea2 0x304c2078a94805f) (w 0x29940e88be1152e 0x401788150456 0x9643a8844d101e 0x3c400281f91016))))) (q (q (q (q (w 0xbe40489d70ee2 0xbdc449800b1951 0x125427a817f097e 0x2e0e8840f010e) (w 0x1494041802f1025 0x20e23d8250805f 0x19b20cacb650009 0x7943ca425985d2)) (q (w 0x8ae226822a83cb 0xba0f2c9cb03c9 0x13f20cac1950576 0x196467c81d110a6) (w 0x2f2c3ca87211852 0x241a143c1f109ae 0x3c4143429f8e42 0x149415e800501a2))) (q (q (w 0x13f42078752850f 0x14321fcc1d117c2 0x196443c87270fc6 0xd0c24b83f919f2) (w 0x1ddc3b38c2903e2 0xbc15e8005050e 0xaec0ca80030a4a 0x270465b4287805e)) (q (w 0x1d4a205c00502b6 0x1da43a281f717c2 0x24ec0cf81a30366 0x140ad840b1872) (w 0xaec0028c2905c6 0xc01782bd050e 0x3c441f4195832a 0x1415e85250f02)))) (q (q (q (w 0x32c0d78acc8367 0xaec0d942878912 0x65601781950367 0x11ec22482ef11a1) (w 0x19e448b86770de2 0x6ce0d9802e85df 0x1dda205c53d1949 0x10de1a184118a4a)) (q (w 0x92c5d4443d943a 0x150446b87850ac2 0x1432229c51b0a7a 0xb646178453086e) (w 0x146c30d8615087a 0x1e0c06a80c703e2 0x1644dc443d96ca 0x7c42928777129a))) (q (q (w 0x21e421e843708a7 0xaec002821913da 0x10f601782bd0366 0x253423583510e75) (w 0x149461f8b4d0eee 0x30bc46b825d0f0a 0x33430d853705b2 0x3040f8851b0432)) (q (w 0x2d943c180d5018e 0x326c15d80050366 0x10f40de87450d7e 0x16742d5802f057a) (w 0x1f54307445f8b46 0x255c111821304be 0x1bd443c86610e22 0x186c22f86550a16))))))) (q (q (q (q (q (q (w 0x146c287843708a6 0x6cc06a80c703e2 0x6f415e82bb000a 0x183a109c02f087a) (w 0x88c2c8803907ea 0x21e4330871112ae 0x14f421b850d0dea 0x35421e81bd0426)) (q (w 0x140d981f1018e 0xe601782bd0576 0x1ddc4a680b91a3d 0xaf40d980390a4a) (w 0xe601782bb000a 0x186c30a824b19a9 0x112c17f8b9b00aa 0x6ec49d81f11086))) (q (q (w 0x113c0338b9a8173 0x235c13f85250172 0x18ac5f9853d0a82 0x240443c8aaf05b2) (w 0x140f889ed1276 0x6cc10c802f0576 0x1406880390376 0x2e601c802f0576)) (q (w 0x84e16c853d11ad 0x2102125c0f10f29 0x6cc29280f116ca 0x2e401c82bb000a) (w 0x23244b54039805e 0x1205cc1ad0956 0xb6c29b41b383f2 0x16a4119443784fa)))) (q (q (q (w 0x22244c1443d9a26 0x32da227c53f10f2 0x22ea064c2e30192 0xaec3bc800501e2) (w 0xbc0ca8039057a 0x2384569402f8a1e 0x1eca0cac0d10073 0xd0c1bb44538226)) (q (w 0x123c00743778eee 0x5cc4c8445f892a 0xa5c14c86f10cf2 0x12240f882ed01a6) (w 0x210c078878482e7 0x2ae42358998852f 0x240433d86950e6a 0x2fea176c2e50826))) (q (q (w 0x31bc27e4463834e 0x16412044658fca 0xd0c35686f106fa 0xd0c0f8843c8483) (w 0xbe291802e86fb 0x21a221ec1910365 0x19dc3788c3b0a46 0xb944a344838686)) (q (w 0x9ec42181f10906 0x158c6174483805e 0x1f7429b8a511546 0x3b408387bf035a) (w 0x186c0e687090276 0x31c667876507be 0x19402f80590182 0x11244dc837d00a6))))) (q (q (q (q (w 0xa3443182a30002 0x2eba259c1f104f6 0x7743b282d900ca 0x1eb465889df0676) (w 0x13566148497039e 0x10cc0e9833b1251 0x16a403289170eca 0x2da44fd8baf0cf2)) (q (w 0x13543d18ccf05c6 0x21a4259884f1852 0x201c14b81f10a46 0x210c287848310d6) (w 0xcee017827b051a 0x7b42988adf0349 0x1bb461d8a9f1756 0xfc40a688791112))) (q (q (w 0x39406780c507ce 0x4403853f0456 0x210c22688630546 0xbc291886910d6) (w 0xd3e24b834e8457 0x218c62482430f45 0xd3a241c44d0232 0x28fc072876507c6)) (q (w 0xbec2f9853d089a 0x8ac4038483092e 0x142918869005e 0x1e12115c8430676) (w 0xcec002822b057e 0xfd42248a3c8457 0x12ce15f80048907 0xcec0d944d58676)))) (q (q (q (w 0x13543c2822b109e 0x1ac19c422b8a4a 0x1a2219dc13b02d2 0x22244f344d5873a) (w 0x9aa26cc53f10f2 0xf400344dd89a2 0x31dc4c68295000f 0x9ec2df86870cf6)) (q (w 0xab400382aa807b 0x42435d400784f6 0xd0c39b8ba489c3 0x1e0429f85250eee) (w 0x2adc494825089cb 0x88402f805906e2 0xbc287856d0406 0xfc41e283e30efa))) (q (q (w 0x194c25681be86e3 0x3114439863711e2 0xfc439181d106e2 0xa8c000836b0f9e) (w 0x1cec32c82eb0ece 0x14fc2c883c5064e 0xba416f87110756 0x1e0c017877d09ca)) (q (w 0x1de434a85230f02 0x158400841bf8822 0xa8c00085bf063a 0xaac10d83768023) (w 0x1c6c389868712de 0x1ddc1f383c90b22 0x7441f184fc86e3 0x287c38a87d90b22)))))) (q (q (q (q (q (w 0x15b410182ab0d06 0xb7c174850f06e2 0x30ec27282eb0ece 0x16742d584d908d6) (w 0x14943bb83430a0e 0xbc3be88890022 0x1e0c29187810a7e 0xdc60df88790ef2)) (q (w 0x14c407c80e90ed1 0x1c6c34382ad0556 0x16ac2ce83710756 0x30ec283846b03e6) (w 0x14943bb834309b2 0x21e444480110456 0xba416f8767037e 0x1e0429f84e505d6))) (q (q (w 0xa8c00087830a46 0x6fe3bc877d005e 0xdc65618c331979 0x415682610551) (w 0x57421942618546 0x19fc44188c30d26 0x141c195832082bb 0x9842d582e70a86)) (q (w 0x106c076815d055a 0x1d4c1b184c1088a 0x5763be846b0926 0x10fc4b7835306ed) (w 0xc9c4bb85b30d2e 0x67c0e583e3195e 0x16fc0ae84f709e6 0x1d9c00e83710456)))) (q (q (q (w 0xbc25f8c6104d6 0xd0c29187811852 0x23e2135c5250eee 0x168c2e585610abe) (w 0x446d85fd0fe6 0x21e4349889f0546 0x10143a942e78d2a 0x13dc27981d5081e)) (q (w 0x68c19382e70942 0x15aa195c7690ece 0x1d1439185f317fe 0x1e0419583f905f6) (w 0x12ec0ae432b8ed2 0x124c24b87530ece 0xb04614822b0656 0x148c3c0802f0546))) (q (q (w 0x9ac29287770686 0x15ec660415d8042 0xdc66148ac3097a 0x1d9c11181a30c45) (w 0x57424b805f03e6 0x30a413587690656 0x148c29287770686 0xb041b8822b0b7e)) (q (w 0x6fc01780210546 0x2d941e6415d8ef2 0x9ae0d18930837f 0xab40c180f90a61) (w 0x14342ce85a30a86 0x1a5418f834311a2 0x240402f88830de2 0x25845d786710cee))))) (q (q (q (q (w 0x211c1518001128e 0x33da02fc27b03e2 0x1f14144849119d2 0x1e5c02f82d90bde) (w 0x9ec151818104d6 0x2d941e685cf005e 0x24496405f9096 0x41c26884dd088a)) (q (w 0x149445d805f0f66 0x143c5b283cd0b9e 0xafc00285231096 0x12ca02fc15d0042) (w 0x8ac296815d05ca 0x148c425418380be 0x14c3ba41838306 0x31dc5c7862b01da))) (q (q (w 0xc9c0cf84b304f6 0x1a1c135c6610cf6 0xb0601787430d3a 0x8bc11a83d31951) (w 0x12640ba8b4b02b2 0x1d643f6807f0922 0x1e408187b30ad6 0x67c0988135068e)) (q (w 0x1aac60c4079864e 0x15842af8bdd11e2 0x17ec2fe85a30b96 0x16fc15180010fe6) (w 0x17bc1db85ec826b 0x11041b185b31696 0x1e20acc155088a 0x1ecc0d18797057e)))) (q (q (q (w 0x4d42508159020e 0x1a4c1938525106e 0x1a0c44188790e2a 0xb6401788470cfe) (w 0x8ac291884b0582 0x3b463b84b280f3 0x18ac1048c46845f 0xb6c1708957195a)) (q (w 0x8d6151800104f6 0x281a0acc2d902b1 0x1a74135431f97ba 0x157c355831f0dea) (w 0x17f42d185cb0ac2 0x56425087f30bf6 0xa8c0008525106e 0xbc11785bf108e))) (q (q (w 0x212c11582c100f2 0x338425940798a46 0x1e419086951202 0x17c0c183cd005e) (w 0x32bc279405f82ba 0xd8c2d9800f0926 0x1e604084450882 0x125c4808b690f3d)) (q (w 0x4cc63b84f70cfe 0x4ce13d807901da 0xb641718c6703b9 0x33b20c1c53702b3) (w 0x12ec099422f8a96 0x60c117848d104a 0x290c467413384f6 0x7c4099819f039e)))))))) (q (q (q (q (q (q (q (w 0x8d429b413384f6 0x25fc38a8aef04f6 0x1a5434b86991202 0x2c1a0c1c19f064e) (w 0x1d0c330867b046a 0x23a42e1852f11b6 0x13f425083e3195e 0xa2117c5bf09ee)) (q (w 0x198c2f6856b0a7a 0x2f8411c85b30e8e 0x1e6c62083630982 0x125c29b82d905c6) (w 0x4117848d0926 0x60c13d85d90546 0x148c11585bf0266 0xa601785d904ee))) (q (q (w 0x3c00a80190279 0x12f436e41338926 0x1fac0c1cac30266 0x13f434a8940845f) (w 0x5641488caf1202 0x8bc41281f10926 0xa456185cf0fd6 0x1764291827704f6)) (q (w 0xb9429d4029805e 0xbc0108029079a 0x202014c15d00be 0xa4259405f89c2) (w 0x9ec671402982ba 0x17c081808082b3 0x2aa41a886a880bf 0x5760838b468103)))) (q (q (q (w 0x1cc2117c0d306f9 0x8c415b83cb0482 0x14fc1a181850106 0x20e22483f508f6) (w 0x7c467082ef107d 0x1dda0c2c2e516ca 0x1494014877d0106 0xbc0c280048107)) (q (w 0x61615f85250052 0x20e0c280830f01 0x20a0c2c627064d 0xdd449640838a46) (w 0xdf2118c74b098e 0x8d642080c11286 0x14dc5288203185d 0x3b408387bd035a))) (q (q (w 0x186c3b181cd0276 0x3541ec805300b2 0xd0c1be89b9018e 0x34243d082351286) (w 0x9ec0f8852310ce 0xafc42f8841000a 0xbc01482a30002 0x126444d42358106)) (q (w 0x8c41dd853d001e 0x8ac2ce85cf0a0e 0xbc13d8c77055a 0x8ac25582e68483) (w 0x4f4120827684d7 0x20c07681090206 0x21e43498883046a 0x85c53542418d2a))))) (q (q (q (q (w 0x1f144c782fd05ea 0xd9c51880150b6e 0x5643e242178682 0x133410b813d0032) (w 0x1284173822b0682 0x148c017802100be 0xa4634a8901046a 0xc9c34a890102b1)) (q (w 0xeec0074159835a 0x9ac160c3410f8a 0xafc002829102b2 0xa40d683270482) (w 0xca0acc235005e 0x26e406380d519be 0x9ec0f8837d0a6e 0x16fc22482a30002))) (q (q (w 0x40c24c88928067 0xeec499800f010e 0x71c2e7813b0462 0xf6411580530e92) (w 0x7c41be80331372 0x1ec422482bf000a 0xbc01481590f6e 0x8aa0acc15b046a)) (q (w 0xa425084ab0dba 0x8244ab42418042 0x18b415f8069000a 0x42738c7515ca) (w 0x1b9434b897f0546 0x3242034c3270d36 0x8ac24884990776 0x90601484ab0482)))) (q (q (q (w 0x10a415f8b610009 0x7c4259426b89c6 0x11b421280690446 0xd0c1a5824104d6) (w 0x25fc38a86e515de 0x1a5c34c869b1202 0xa40d683270d2a 0x1a611a8523005e)) (q (w 0x56403483430f61 0x82407d8a5080d3 0xafc002837d07be 0xfbc3778aeb0d6e) (w 0x6b442d82a30002 0x6b401788fd0892 0x1a441f87bb0052 0xf643b040698a46))) (q (q (w 0xf4358837882b3 0x13742a2822b06a6 0x564038806b0d76 0x7c41a1844906fa) (w 0xbc0108029107e 0x1c602981810a46 0x34340158ae311e1 0x150446b822b0b7e)) (q (w 0x1c6c5ac85910a7a 0xb6c43c8883113e 0x195c33082d905c2 0x7c45c78baf0cb2) (w 0xfd401782a30002 0xb0426e41598052 0x35429889ff0456 0x2404441862b018e)))))) (q (q (q (q (q (w 0xb8416d86590cae 0x7c45d7822305b2 0x9ec03881591076 0xafc09d800500a6) (w 0x403481070382 0x8d401780210546 0x1124117827680d3 0x20c014883f0f3e)) (q (w 0x20c13b40718a46 0x1f1416c85368277 0x173c11883bb1882 0x1e6c1a180330456) (w 0xbc09d827b1a12 0x1a40388029046a 0x20c684827680e3 0x1c401480690f2a))) (q (q (w 0x1a413d827680d3 0x9da034c083005e 0xa441f844906fa 0x1a406085230106) (w 0x14241f9894880e3 0x1fcc35585a30b22 0x21e438a8ae311b6 0x14bc2b0855f113e)) (q (w 0x2ea434986950d32 0x16fc1518001064e 0xd0c01984b28277 0x4ec0da87950f36) (w 0x56601780710052 0x1e543cd83430065 0x384002827b1a12 0x840ac84a100be)))) (q (q (q (w 0x148c0148069005e 0x168c56c403380e2 0x1bc45718d0d11b6 0x12843388677113e) (w 0x7c421b8cad0c56 0x374002805f04f6 0x42df803301be 0x30401780210546)) (q (w 0x1c4291802900d2 0x37410b813c8067 0xeec098802101b2 0x1e54224837c80bf) (w 0x9dc13d8d0900be 0x20c01780330456 0x1c403480c1046a 0x1c442c840338052))) (q (q (w 0x17e46b89790a7a 0x2d542d983631731 0x1da429e85f30bda 0x253402f822b0172) (w 0x120c3b382fb07ea 0x1e0c3bb80290686 0x236a034c0830066 0xc9c28384db0b46)) (q (w 0x1a7443c86ed113e 0x164438d87110e1e 0xbec02f822b00d2 0xbc1fa84830ece) (w 0x1ddc1a18029129a 0x1404180330f06 0xa429187808053 0xbc15189a30066))))) (q (q (q (q (w 0x66a014c5250066 0x175a019c0950626 0x17e0198175010a 0x1a6343882704c1) (w 0x982038c87709dd 0x54163408390ee 0xf34226825081c3 0x27fa098c8371096)) (q (w 0x107c33f865900ea 0x409884d90b5a 0xd0c423802f0546 0xcfc014883700ce) (w 0x4c642583cd0a7e 0xc7409885610b75 0x7e4423884b079a 0x16fc15180290002))) (q (q (w 0xea45bb4131805e 0x2c1453181af00ea 0x1964388873b064e 0xa8c00086950cfe) (w 0x4d209ec0670b7e 0x227c38c83210752 0x1ac435389b70d3a 0x1a020acc2a30002)) (q (w 0x172c22a82090b56 0x162427c82c50a0e 0x32c0ac80eb13a2 0xd0c22682a30002) (w 0x5d62af813d10f2 0x90c20e8a270cdd 0x42af81750862 0x230c1a1844d0546)))) (q (q (q (w 0x45a0bac13d10f2 0x33c062811b0d0e 0x17e465f8ba90e86 0x42e5841d08aa) (w 0x19c22685bf0546 0x56427c80ea822f 0x4f443c82a30002 0x66e065824282b3)) (q (w 0x230c0ba811702b2 0x20dc425844d027a 0xa428781f9108e 0x45e09885d9005e) (w 0x230c1568b51064d 0x1aa42d6869d0d0e 0x16fc07589850d62 0x4c60338343089a))) (q (q (w 0x18ec08d82090349 0x24a08dc44d086a 0x4d413084a101da 0x1c54190877f169e) (w 0x1a1c330889f0de2 0x1b3436186c90d3a 0x19c1a1844d0b7e 0x18ec08d8386826b)) (q (w 0xfc41f381351342 0x212c22683430262 0x140fc8847106e 0x140178525022e) (w 0x150453d41178052 0x16a41a182c50c76 0x1eca08dc44d1342 0x3b407a844109a2))))))) (q (q (q (q (q (q (w 0xe1c08d83e71772 0xa8c00089a10836 0x11340338acd108e 0x35c096411b8686) (w 0x1b2432386ad1452 0x4566811b0d9a 0x19c1a1844d0546 0x8241f382c48237)) (q (w 0x4ac53180eb13a2 0x1b2432386610d5a 0x113415180010d9a 0xf32098c0670686) (w 0x147c53d89750a7e 0x106c2d4843f06a6 0x24c07681311342 0x46c0d387b309a2))) (q (q (w 0xd0c226802f0a1e 0x2a7a08dc02900ce 0x1d460f83cd0a7e 0x22240958a63018a) (w 0x1ac435486470cc2 0x113401782a30002 0xbc2095c02900ce 0x10fc0bf85b30c72)) (q (w 0x1374268807f01c6 0x4d60cf81a70f66 0x4d45e4820903f5 0xfc41f3875906a6) (w 0x4ac0758aa113a2 0xd0c15180010a1e 0x211c0cd879700ce 0x7e408d846b089a)))) (q (q (q (w 0x24b208dc029005e 0x2422284410b66 0x3d43d984dd09a2 0x4ae014802f01da) (w 0x212c09581310235 0x33428781f9106e 0x45c1158029005e 0x4b208bc0050a4a)) (q (w 0x98208dc9a11432 0x1a439a412b95be 0x4419f831d05d2 0xa8c00085bf0a5a) (w 0x2a5c42984fa80d3 0xf8c0c2413583a2 0x123c648413d907e 0x6dc09e84f3092a))) (q (q (w 0xeec25e81350eae 0x19845a741358052 0x440348735027b 0x7944e581350456) (w 0x20fc41d8029005e 0x1a4c07a889680d3 0x13cc19387b10942 0x7741d7819f038a)) (q (w 0x17cc2d984c11922 0xbc24b82fb125e 0x1ec209acc290052 0x128425f86c51672) (w 0x150c52f41598b7e 0x98445282ad0436 0x56403c80ed14a2 0x21e44bf8641169e))))) (q (q (q (q (w 0x1a5434b8883113e 0x1e540d783270d26 0xbc11585bf026a 0x20fc41d80cd0052) (w 0x4cc36e40799852 0x30a40c18078826b 0x33441f8069079a 0x30a409a406989ae)) (q (w 0xf241624079897a 0x1c541bd812f0b1e 0x1a64104896f0c82 0x4193865b0d2e) (w 0x4d622680670546 0xc9c34c871512cd 0x13cc27b83e3033e 0x167c33f818a82b3))) (q (q (w 0x94426c80930b5a 0x564235844d0686 0xa401780790006 0x38203cc4bd0776) (w 0x24e24a8c53091e 0xf8c0cf8bb30f75 0x24c27984f701d2 0x11341a1819b0f3e)) (q (w 0xeec25e807910b6 0xa403380cd005e 0xf8c0cf813480f3 0x382074c4f309ee) (w 0x13f420780e18032 0xb9c193819f1022 0x3a425084bf096a 0x22240a641358686)))) (q (q (q (w 0x14bc2af83f10022 0x429f831d01ca 0x461a185bf0546 0x39607484bb0269) (w 0x111421680ed0261 0x13041b184bb0836 0x30a4072846b0266 0xbc2878011079a)) (q (w 0xd0c014844d09ae 0xdb40f48b728023 0x1eec1ee80f50182 0x7741d78383033e) (w 0x17cc2d984c1104a 0x30a417d892f092e 0x27a072c029005e 0x25bc06b409f83a2))) (q (q (w 0x2b8419380f70d2e 0x43b081b70fce 0x38206bc44d0546 0x74404f8a9717c2) (w 0x1a1c323807081d3 0x3b41bc86b10d3a 0x12d4537815506a6 0x1c622685bf00ce)) (q (w 0x1d0c07a81a7026d 0x128425f88730f76 0x103c00584f50182 0x74408c8881104a) (w 0x1a1c32380828017 0x111421680ed0d9a 0x13041b184bb0836 0x2c23580931272)))))) (q (q (q (q (q (w 0xc2e280d700e2 0x216c0cd879f01ca 0x19c28783430022 0x1134017822b0b7e) (w 0x103c371400b8052 0x1e400580688023 0x45c002852500d2 0x16b44ff400b8a46)) (q (w 0x1c62ff84e280d3 0x1f142f7845d01c1 0x230c0fe40798b9e 0x124424c80e08107) (w 0x4643f0802e81af 0x2e005828d0052 0x20da014c2db1359 0x21bc635402f81e2))) (q (q (w 0x2fd404940e58372 0x9541ed409385e6 0x12f42d7876d07f6 0xe3c1e88a7881ef) (w 0x45e11f82c30c0a 0x4c642488a11685 0x16342c883a11805 0x13ec0e7849e826b)) (q (w 0x4de1cb838f09e6 0x536211810d0881 0x5562a181f51509 0xb204fc495013d) (w 0x12dc11f41598702 0xd740ae41758016 0x28c0238cf082bb 0x11e15780851466)))) (q (q (q (w 0x1e2a051c4bb103d 0x249a0c1c1d515f2 0x1b1c3034185881a 0x13440a2418b8aea) (w 0x37e06f8004828b 0x20c20d2c2bb0009 0x131c1d141b98676 0x230c31441dd872e)) (q (w 0x2dc0598ab283cb 0x2de17b80048167 0x120fac2a10009 0x36c00240e381c6) (w 0x7e614681fe81b7 0x120fdc28d0601 0xbe400241fd85f6 0x85e178800483ff))) (q (q (w 0x12115c97d0009 0x2c8400240bf817e 0x8c61538004845f 0x120c9c1930009) (w 0x24bc002423596e6 0x90e32780048483 0x39a0bec17d0009 0xa345b340e7851a)) (q (w 0x9561468c3084a3 0x12135c28d1855 0xa3461c4277850a 0xa462eb8004850b) (w 0x32ca150c28d186d 0x2824002428d851a 0xabe1b78004854f 0x27f2002c05f0009))))) (q (q (q (q (w 0x9401184310b5a 0x14042ac869080bf 0x21c41e584b08577 0x280a15fc5c50bf2) (w 0x2b743a2420f841e 0x88420483b9049a 0x1d9c24f883508c2 0x1cd4049869d0cc2)) (q (w 0xb6419285e7033e 0x1e0429f85d902ea 0x16d4199424d88d6 0x7a45b2824d03ea) (w 0x82c540855707fa 0x1dec2e0853f0a02 0x26ca126c7810016 0x16d42e181f505b2))) (q (q (w 0x934179819f0666 0xff454081e90aae 0x6943b8820b0b82 0x1dec280853f16ca) (w 0x1dc2126c7810016 0x228c07682b519e6 0xc68784bd0b5e 0x936005877b049a)) (q (w 0x265c1eb8c3d0305 0x1db4136838f07fe 0x33468785af01ee 0x16bc15a88a281ef) (w 0x3dc00581839a1e 0xd1207bc00b0006 0x9a405382b900e6 0x9bc252858104ca)))) (q (q (q (w 0x182c15a8440814f 0x45c2da85b3014e 0x10241dc838f0016 0x29e2ec8175093e) (w 0x2e22132c3ff0599 0xc44305858104d2 0x127c053838f03aa 0x45c2da84f309f6)) (q (w 0x5d4132800b0bb2 0x222452540a7897a 0x13cc23583270d2a 0x9a60ba8265097a) (w 0x9a442a80771025 0x2acc1a980ed0016 0x45c2d985c318ae 0x29c00585d9097a))) (q (q (w 0x12f427d407781ee 0x5d41328077033e 0x1d840f8803880ef 0xe606882e516ca) (w 0x126a053c0610cb5 0x26a458783ab17f2 0x18cc05042698002 0x9a41f6808f0e36)) (q (w 0x2fe41a481ed11e2 0x21e44448b0f1662 0x23e4d4880f0002 0x23a050c0c5024d) (w 0xc9c34a8889153e 0x82c10389a90f56 0x1d22047c061014e 0x23e04787511626))))))))) (q (q (q (q (q (q (q (q (w 0x190454f80a100e9 0x1a5434b888912fe 0x18407a832714a2 0x20343ad87b50a7e) (w 0x4005808f10a2 0x1845cb8bc480eb 0x1eec047c7610416 0x2c03a88551026)) (q (w 0x7440e28039034a 0x93403b8093033e 0xd2426c403981ee 0x22245fc8c6911e2) (w 0x2fc18d40758a7e 0x28646f8bc480ef 0x2cfc1328af1047d 0x2192062c4bd09f6))) (q (q (w 0xb7c12c40f78b36 0x140198216847f 0xce2e28bac800b 0x85e24684930e19) (w 0x246a126c47719dd 0x131c3024259838a 0x58c07042698baa 0x2272137c9971512)) (q (w 0x230c3c442b9897a 0x4fc05842c19202 0x37406c83908163 0x169c16880f681b3) (w 0x316c4c740dd861e 0x173c2f585ed01ae 0xb363788c34858f 0xa52027c04f00a1)))) (q (q (q (w 0x13ca028c21b17ca 0x34400342d184ca 0xb9e3508372800f 0x8b6537822d06d1) (w 0x10fc27983b116e9 0xe5c11642ef8b66 0x19a4173422d8016 0x5bc0ba82d085cf)) (q (w 0x1b72049c0390126 0x2c140872b093a 0x12f43f582d085e3 0x4ce246813285a3) (w 0x277a179c4931205 0xbd661489971512 0x308217bcb8d0a31 0x121c02b42f98016))) (q (q (w 0x4bc5648cbf00ba 0x191c48f89b7122e 0x140437a86eb0de6 0x17ba02bc0cb0686) (w 0x1762e78ca704a2 0x329a17dc76b1655 0x1f24184857d0af2 0xd0c16686c88603)) (q (w 0x2c442f742cd964e 0x85418643098bda 0x3dc4594115822a 0x3de2ac891f113e) (w 0x1e8210ac0650cb5 0x195a186c47b08fa 0x6ec47140f781ee 0x230c3208036861f))))) (q (q (q (q (w 0xfac19386950d2e 0xbea01bcaf307e6 0x1041bc42fb86b2 0xc4e23e87948083) (w 0x20207fc0ff15e9 0xa42040c4490686 0xa46533824315ee 0x1f02040c1f10101)) (q (w 0x2d2a081c00b0206 0x12218dc4cf0992 0x68c3b44049812a 0x1e943b34095835e) (w 0x69c3bc4095812a 0x44c18fc6bf0f66 0x327c3bc43258216 0x6ec3ac432b9936))) (q (q (w 0x6f43bc43338e8a 0x44c3b44345836e 0x131c26680e0868f 0x6740b388f686c7) (w 0x12c19d806b11ca 0x11040b4833717b6 0x41c0e686dd088a 0x37a025c7c70202)) (q (w 0xc0c40480c106fa 0xc0c4aa8105039a 0x12fc40581cd00d6 0x1ae4c384cf1826) (w 0x37e08381cd02d1 0x5dc06f81470d79 0x7343e3806b01b2 0x261c2678c13010e)))) (q (q (q (w 0x1244609404b8096 0x12ec1cd406b8932 0x90411882ef096a 0x1af40cd801b092e) (w 0x1b6c0058c29034a 0x1acc22680f10366 0x149c01086a30d76 0x324200dc6b50d76)) (q (w 0xe441cc86bb0a4e 0x24206fc01b072a 0x82c13d8c8f0b82 0xce419b883d0886) (w 0xe541c8839905f2 0x3c406f40918036 0x10fa048c0910da6 0x6940d986db19ea))) (q (q (w 0xce419b84b30da6 0x992048c0910036 0x5c00d40df8826 0x416225894c8037) (w 0xcca0a3c4bf0635 0x2c63d4167868a 0xae2df802a82d3 0x420bbc1c30605)) (q (w 0x2c1614011892a 0x56600681588337 0xb12120cb3f04dd 0x73419d4265865e) (w 0x160e1800484df 0x15fa066c0cd058d 0x6ec1ea409b8136 0x17e067805e8587)))))) (q (q (q (q (q (w 0x5e2127c559049d 0x16f401941798b3e 0xb944c0883c8067 0x2c01086d10966) (w 0x1aea010c0910232 0x1b4c07886b30a4e 0xb160d280918042 0x69c38581d90f5d)) (q (w 0x1b6c35d819f036e 0x24401086d30366 0x3d40f3844483b3 0xd0c0d8835301da) (w 0x149c35985c1089a 0x24435d81b30db6 0x1b4416286bd0416 0x2efc01086d30016))) (q (q (w 0x1acc033844d03b2 0xb1435e820b0a4e 0x1b4c35d800b0da2 0x2dc04440218042) (w 0x38c0c6830b031e 0x22bc2d6864a8113 0x7e0118025003e 0x222a012c00b10a1)) (q (w 0x2de27484e7094e 0x10bc2d685a91051 0x87a0c7c1f1190a 0x1aa432c80590082) (w 0x6ac46f896a8083 0x7662df82ac8357 0x6400a800f0041 0x2a4c59f822d001f)))) (q (q (q (w 0x12ec6104019808a 0x135c00583cd0926 0x9fc14a41e788ba 0x2c29440c38186) (w 0x66c1ed860484ff 0x12ca14ac4d1020e 0xab600588450c2e 0xab4162c2bd1015)) (q (w 0x2c05e8844855b 0xb1e0928bcc817b 0xaa43418a1f0442 0x2c422820b0ef2) (w 0x2b6a17cc2ad01da 0x212a181c5cf15da 0x21345b2831b8a4e 0x14e415a82b30606))) (q (q (w 0xbe4405800b034a 0xbf418080d68567 0x62217cc8d71136 0x19ec11180c30246) (w 0x1bd410682070cc2 0x14f419a8b3114b2 0x7c45b283cd05f2 0x211c3eb881d0a02)) (q (w 0x48e00588450b0e 0x268a0c4cb651099 0xc6c15687790246 0xbe60fe88d68247) (w 0xbf650f86990641 0x14f417c853f1099 0xbe609185271096 0x11143868bf909a9))))) (q (q (q (q (w 0x1ecc2ae84d10cd6 0xba45e2858d18b2 0x2224441871b05be 0x196432b866105fa) (w 0xd0442387d7103a 0x212c00588450416 0x88409082c685fb 0x694405820b05fa)) (q (w 0x48c293800b108a 0xbe415687790566 0x1f1403780d6858f 0xb1c1e681fd116a) (w 0xd043eb81230a4e 0xab43bc8a5b0566 0x34c16482c480df 0xd0c0b941238f2e))) (q (q (w 0x2114037812282e7 0x220c5ad41238016 0x12ca159c20b0b82 0x7b409a41238246) (w 0x113c18285e10b8e 0x1a54444853f148a 0x6bc19486990e2a 0x256c5e2413585d6)) (q (w 0x134426687b300f2 0x1e5c0d787d705e2 0xb1c09a884c858f 0x212c0d2880b0416) (w 0x1bc3cb881d0a4e 0x2c422844d106e 0x1e5a163c1230ef2 0x1de43cb81af1422)))) (q (q (q (w 0x48c16382f99896 0x43436d406f80de 0x12e2086c8d9088a 0xb1e44f8ae91716) (w 0xaf4405821d0965 0x2c422806f109e 0x7c45fe8bf085fb 0xc0e52d87788603)) (q (w 0x211429382251095 0xc0c0d2880b0016 0x896037884f05fa 0x47c00585711089) (w 0x69440582250242 0x1de2090c2fd0ef2 0x48413d82fd1682 0x110421188f2844b))) (q (q (w 0x1ecc076801d021a 0x336c63b8b050422 0x1de442387d7103a 0x1bc42785bf05fa) (w 0x2c422812104f6 0x83c3ae84a111d6 0xb8416d85271096 0x9ec037884f044a)) (q (w 0x43600588450242 0x1de4086811f0179 0x48205ec12105fa 0x1112086c5270a66) (w 0xe141e7824f08a6 0x1f5c40e870d1696 0xbf43bc806f109e 0x2c42280bd1016))))))) (q (q (q (q (q (q (w 0xf8c62a858e823f 0x212c037884f0ab2 0x83e00588450a4e 0x1e5c37c84990e41) (w 0xe141a980c91656 0x213c09080d1041e 0x1de4005884500de 0x434293884b05fa)) (q (w 0x18ac45c8b2a841f 0x163a108c38506a6 0x8441f1862b117a 0x83c08f879104f2) (w 0x156429c812101a2 0x2c422806f109e 0x1de408685271096 0x4f45f2410d85fa))) (q (q (w 0xcf44de84c50dea 0x15640aa86f7021a 0x34400588450b7a 0x1bc4278847103a) (w 0x212c17e87790242 0xb1c32b410d8a4e 0x47e42581f10446 0x494090806f109e)) (q (w 0x43419282fd0ef2 0x2c42280bd1016 0xbf43bc8a5b0a4e 0x2ea42ac831a817b) (w 0x2014250806f109e 0x1b40b3800b108a 0x2f43bc844d106e 0x149c41b410d85fa)))) (q (q (q (w 0xbf43bc844d0243 0x1b6c087811f024b 0x2f4029806f109e 0x6940058845021a) (w 0x196448080c2821b 0x1bdc0aa822312f6 0x212c2ac81f1086e 0x694086801d024a)) (q (w 0x2f40298847103a 0x213c00588450b7a 0x7617e877900de 0x82c18d80f70441) (w 0x2c422801d1016 0x1bc42780bd00a6 0xbf43bc844d106e 0x16c0f78672803b))) (q (q (w 0x8ac1d6818a80b7 0x173c2a687c50bd6 0x34009801a80df 0x2f633d8ce08037) (w 0x284c61a8b1d15f5 0xb2c18440f78a02 0x3a086c31519d2 0x1662087c493091a)) (q (w 0x47e1458ce504ea 0x9b42e789250219 0x85c553818d0eda 0x343c2ec801b05a2) (w 0x76c131401b818a 0x4f643c8a12824b 0x1e0a09bc403026d 0x100c007418b81e2))))) (q (q (q (q (w 0x10342a8859883b7 0x83e549800e83df 0x84626883110c19 0x18740cc80231595) (w 0x10fa0ccc46d1116 0x182c2d98389110a 0x115c22c42258c12 0x7ee0fd825a84eb)) (q (w 0x3a12dc185001d 0x11400742798a9a 0x12f40ee8137039e 0x4de08786dc808b) (w 0x98a055c3eb0155 0x3c2f984c70a9e 0x337464b85e516aa 0x492131c7710f06))) (q (q (w 0x325c00784c70922 0x294a092c5e519ba 0x131c00742c781be 0xbf6206800e8597) (w 0x17940378269001d 0x4de25e813684d3 0xc0e0c0831f064d 0x67466480490139)) (q (w 0x126089821103be 0x111404ec3530565 0x1261888048833b 0x16ba0efc0ed0339) (w 0x6b45bc42118572 0xae60e180488567 0xf6c09b430589a2 0x52c00241378eda)))) (q (q (q (w 0x1bc16540058996 0x96a0a5cadb0bca 0x58e25e846902c6 0x111a12dc11105a5) (w 0x82026cc01009a 0x3600b800d0026 0xed2009c3bf001d 0xf1c1734017808e)) (q (w 0xb4e203800e8597 0x12e40a804b0ea1 0xb9e4218bf110b1 0x25c05a84cf1941) (w 0x340e18113080e 0xc260f88350816b 0x16602c820d043d 0xa210fc499001d))) (q (q (w 0x42c1a3402984fa 0x190402f812e8217 0x1a5c07789011186 0x1adc19382c30d2a) (w 0x17e06881bb0896 0x23c2161cbe31359 0xb6417089050026 0x97416c82db190e)) (q (w 0x2ea2009c00d1926 0x15940c3425d8ace 0x1a320c3c4a707ca 0x1ba438087430bee) (w 0xb0c44543158b7a 0x134436e42c384f6 0x131c13c431b801a 0x342f2889b0dba)))))) (q (q (q (q (q (w 0x1742a9828c84f3 0x226c36e88b506c6 0x17613c800d0016 0x26f2146c39d001d) (w 0x3322190c1f117fa 0x182446085b3009a 0x2c188811317ce 0xc461fa80b8809b)) (q (w 0x17a192c4a900bd 0x300c4f7805f87d6 0x6ec49d82e105b6 0x128463a432f81a2) (w 0xcd60d689ec8667 0xb8416d86610e39 0xcde4de8a1d0dea 0xb6c2f88c030815))) (q (q (w 0xce649d82d905c2 0x1b742638cd906c5 0x60418888591136 0xc46006800b10aa) (w 0xc443da81070371 0xf64081875b039a 0x304068842b0ef6 0x1e6441c844908d6)) (q (w 0xdf4006800b08fa 0x11ec42b88390892 0x6b450e41b98016 0x22d418d82d90f6a) (w 0x322a188c00b10ae 0x2e43e882e105b6 0xccc08040b99296 0x41c2c580630eb6)))) (q (q (q (w 0x216405c87b50382 0x344215877b0622 0x208442880c1084e 0x11e4236846b10aa) (w 0x18e005847d0f32 0xb643da81ad1275 0x2e600588b50636 0xb8416d8b351911)) (q (w 0x2084428894b0fa2 0x1b9405b410190aa 0x30c30e86b915ca 0xbfc5cd890100aa) (w 0x112c0dd81f113da 0x2c236882110a2 0xac68682c280ab 0xc9c3498883113e))) (q (q (w 0x162c0bb80d88057 0x203401581bd0eb6 0x1dec0ae82bd001e 0x4043da898700aa) (w 0x1e6403180b910b2 0x6e4236847d08f2 0x215c428846b10aa 0x34005882108f6)) (q (w 0x9bc1ec875a8057 0x40c0e081071062 0x304068842b0ef6 0x1ed429388390892) (w 0x11f43cc80131296 0x214423c882108da 0x2c235827910b2 0x20e4224837d001a))))) (q (q (q (q (w 0x11ec42b802b0a4e 0x25ec37b402b8016 0x15642de843702aa 0x1adc2ad858e80ab) (w 0x83419b83df09be 0x1984388895715de 0x11b44de86f510f2 0x10ac06a80c708f2)) (q (w 0x204a031c0d10a36 0x1e0405bc617057a 0xcba031c06301a2 0xae205cc44b064a) (w 0x1d8c05c87bd16d6 0x8640f8844b1956 0xb2440a886b105e 0x36415e878281b3))) (q (q (w 0x11e4236800b102a 0x5ea06cc0630592 0x21c0bf83bd0062 0x2444200853d0e1a) (w 0x329408981c30886 0x300c3df85b30ba2 0x210c3b280b90672 0xb8416d88b51066)) (q (w 0x6ec655893b05b2 0xdf4164821903e2 0xc7c19c4031801a 0x146c3c285cf0636) (w 0x112c01889a2810f 0xce2018c4d7010e 0x205c2e786dd0566 0xc408c851b057a)))) (q (q (q (w 0x11b423582c901b2 0xc6006806308f2 0xb640f88c990531 0x21e44d88b50a7a) (w 0x11ac018886710d2 0x2b94474403180c6 0x112c48640b9840a 0x2e428d8331065a)) (q (w 0x1bdc103866b0cda 0x7c4280843702aa 0x86405cc5590b7a 0x18c23c846d043a) (w 0xc5447840d98062 0x1bdc02882070cf6 0x7c42de82ff170a 0xb8416d8a7d0896))) (q (q (w 0x1460f881bb061e 0x204c02882bd0f01 0x18c23c846d0592 0x36442d882b0062) (w 0x3660dd89f28063 0x1e7c02e80b90f45 0x18c018830d0f36 0x11ac236847d08f2)) (q (w 0x4ba018c02b08f6 0x112c0dd806701b2 0x136268804c80c7 0xdf43bb881900a1) (w 0x2c7463c40d9820a 0x21e448f89b70082 0x1ddc4de86eb0de6 0x364068842b0a36)))))))) (q (q (q (q (q (w 0x11b42de86170432 0x41428081f108f2 0x11ac2938279052e 0x13142d6823281b3) (w 0x149c420410183e2 0x1eaa06cc0d90316 0xdf41ec894b0096 0x255440489d70026)) (q (w 0x46428d86170432 0x4c05e86f48097 0x12c43182e7102e 0x11ac2938279057a) (w 0x146c23c846d0016 0x542009c0d90232 0x4e06c80130c2e 0x11f414280630ecd))) (q (q (w 0xaf430b82b08097 0x4c29383130096 0x4e23d802b0062 0x8b2015c16d1089) (w 0x12e17e803186be 0x1eea031c0a31962 0x1ed205ec78108c6 0x2f4098877b08c6)) (q (w 0x66a05ec4a105ca 0x13cc06f83fb05de 0xba06cc175097a 0x185c40541318a4e) (w 0x4c43bc8151857a 0xc82098c00b0056 0x7c44b1417581a2 0xcf40ba87770e8a)))) (q (q (q (w 0x13f40cf8171077a 0x103404f82d91962 0x30a4007854d120a 0xac29381310146) (w 0x9d424541318016 0x18d431586d50ce2 0xe941a5820717ca 0x40421b81550dee)) (q (w 0x56c2de85590a02 0x74005802b0bb2 0x212c12a881d108e 0x213a0b8c46b0262) (w 0x2c0158171010e 0xb12043c25508d6 0xab40434171843a 0x18414f40878026))) (q (q (w 0x3a43b082a10f02 0x1c6c20c85ee82eb 0xf8c06f858f05de 0x5de27b84f3033e) (w 0x14a4544819f1751 0x5dc25084bb001e 0x5d4614800b0ab2 0x1b5c390865882f7)) (q (w 0xb443c2876501a2 0x2c0bd81f10a52 0x37c13f417b81d2 0x5ee614817b1962) (w 0x11ac0158131010e 0x482043c00b0026 0x21141e682e50602 0x78a090c2550016))))) (q (q (q (q (w 0x70c21084c9002e 0x4844254017801a 0x12626880488243 0x4c04381890241) (w 0x2c0a888448243 0xc8a090c0130242 0x233c2d08131977a 0x128417285c503e2)) (q (w 0xc842128caa82a3 0x1d943c281f101a2 0x13f40cf815110b2 0x103404f863109e6) (w 0x11ac0518031001e 0x3a0a8c2e50016 0x1d820bfc405081e 0xc040ca883f0ffa))) (q (q (w 0x2d9442a82a10f02 0x12fc0c4c2e503e2 0x8ec3c041958016 0x34405e81888337) (w 0x215205ec2e50336 0x2c05e819b96ca 0x168460440bd832a 0xe4c54682931806)) (q (w 0x1a4c34a891f1202 0x218c0d3832900b6 0x3443df88691066 0x12f40c4405b8f0a) (w 0x654172800b00b6 0x11ac0a880bd0336 0xf3424284730016 0x16e0908013010e)))) (q (q (q (w 0xb9411d86171025 0x18c15e800b0336 0x185c40b406388d6 0x18c0eb80bd90b2) (w 0x11ac02d81cf057a 0x4c04383cd0016 0x2c06c405b8242 0x128444f8ae880c7)) (q (w 0x21e19481770d26 0x8f4145838103dd 0x17ac128811f0ba6 0x3c2a6840d05e6) (w 0x30a402e800b0146 0x45412b40d9801a 0x16cc2dc8cf1009e 0x13cc220844501be))) (q (q (w 0x30a400584bf0226 0x28443cf404f801a 0x13c04a80d9050a 0x5da08ac46b1346) (w 0x2c2358559181a 0x227c052411f9852 0x12bc0f585a10b4e 0x238c01489ad0d26)) (w 0x11d424382e31976 0x20843da879912e2 0x14c00b023e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1491011),(1,16913277052),(2,631415614701629079690111230004),(3,11437512780696078499861),(5,231),(6,163),(7,14631420108),(8,1013431975707648145),(9,6510321717),(10,119860593524871),(11,569518614139420712384236593297),(12,132506252460192),(13,9408979020254092533913),(14,15033172057),(15,227799103071303192964608630789),(16,9798992004),(18,876646),(20,2821350547999769959142569593092342163173482516),(21,1139537160098857056),(22,7674638256168252850309),(23,1008916274136653849),(24,132506252443867),(25,7748194943147648823083879702560799),(26,175928370782289),(27,2292184664061394844084036362772500),(28,9408920465210988494996),(30,130870905694005449367732248),(31,13208400238163494363143),(32,15348087426230293659655),(33,4169459615997574643780),(34,631425591254546256987340120217),(35,569512871704852527901645709457),(36,9408920467958559670431),(37,1085491220020076750),(38,1148550409553895583),(39,1139534415548309663),(40,21103644623548494424083110004133142548),(42,314470926044064353774047739908),(43,7241082702925061652800180282695705),(44,1333122119449739271),(45,10536853557),(46,1148557007965618229),(47,18777495616067495222851165422025433113),(49,140203840512220),(52,1396185709043703846),(53,9335047910076594757686),(55,9408979020802505850932),(56,38387453493361539474456608),(58,8458074323888633377028687889023020),(59,72543851117021866593648692),(60,9408979020253958357180),(61,563012082405580873),(62,1207024624592855044),(64,436899746289197073),(65,1032474032692824206154618011654),(67,344403975192955461686335650842269836607520),(68,631407152220891777286089515060),(69,138553499295951),(70,572025879736934470),(71,72540862343630765638803481),(72,80273342496821),(73,77077876451019965911507096),(74,86871888822305),(77,5152326320067807189286990678057095),(78,227062506643511),(79,123708816728209),(80,1445685719506083865),(81,132506252443855),(83,20892868616209),(84,68727664386080),(85,106389641527145573401231391),(86,59380540563501),(87,15385156547615750807578),(88,1062177338530972410665328869395),(89,140202833256595),(90,8892262989266855108753),(91,1080948030725480501),(92,2576145826152975325748932391641108),(93,69826572509239),(94,1144040761404145717),(95,87421711704116),(97,1387137824704372755),(98,140202833682592),(100,3557007385),(102,9408979020254830387357),(107,1139542661952815261),(108,9335137992517052760117),(109,86321663205428),(110,572017632728244262),(111,123709689569481),(112,131956026753228),(113,86321663090740),(114,34155733486843119746056209),(115,85772108734517),(116,1080987620392280209),(117,180325276262425),(119,14647012049144898576388),(120,4899381273),(123,32705069114395362073534234682714558508939367448642),(126,8707709976289488240677),(127,1400676115538296887),(128,463919144694620180),(129,13423026323),(130,109961364119641),(133,100615447625752),(134,76473782543631076220584094),(135,139103322218702),(138,76472859828103576868855861),(139,631425591586632689060843077788),(141,227807566622136300878310850568),(142,106389051217824415813804064),(145,1148541060550230105),(146,9408979020801029456029),(148,14899790003),(149,8052884171141292779720498225553412),(152,4686022498754260074528),(153,1139534415615606897),(154,4612194981814559023129),(155,1148557008301211798),(156,123708951306393),(157,4685981954812741607456),(158,229255422992457),(162,1148550407674675359),(163,122609238007904),(164,56826413324834500674486412),(165,9408979020801499217972),(166,14899470483),(167,1842008535035191302),(170,508967237945040941),(171,999855745816379400),(172,72845455315073572302602373),(174,113812943659161),(177,140204713058529),(178,396337659607433233),(179,123155504037921),(180,10268491830),(181,4888607949871400943553112620277895),(182,1139537164662710374),(184,8264830465590768173109),(185,68724376117277),(186,626470203729605008258623209525),(187,626467181415065013523986653294),(188,108210298836690758753771558),(189,76473413541211548859293749),(190,139102919041076),(191,123709689569425),(193,77078356133924276427890871),(194,1139543211977195725),(195,38387195238941208133312544),(197,1134990677303173173),(199,486439343196905492),(200,68725986730009),(201,631422266007381359734056788020),(203,72845418376549429549342860),(204,3657476037803109027562479323176584409237307398),(206,1860108701961871415),(208,69826371182647),(210,1499188),(213,463924091624529951),(216,292184982358160579810591817753),(217,6509985817),(223,138546049187893),(227,725163654659670032),(236,1396185707164614678),(237,1085491219885859020),(238,140203169374408),(239,1860108698807361559),(240,1261056275853246481),(242,1878054376431001673),(243,1013432526536933478),(250,846774597487591476),(251,123708816752799),(252,11074043957),(253,623993112917222048522187145269),(254,139100905775156),(255,139100905906228),(256,16108011593),(258,122408425186410819356295234),(263,1085491219885818016),(264,9408979020254428274848),(265,140204711977021),(266,40134724812817),(267,9335065932722716860578),(268,876598),(270,69825901027381),(271,1139532216391024797),(274,1148544363716477118),(275,56629546901512),(276,307041168527758110209454997532),(277,1139514621251829812),(278,15101288648),(279,9408979020799620145204),(280,1139543210634485812),(282,9335043396580154703924),(283,3137596),(284,123708346982553),(285,572025879736934460),(287,1842040974185308206),(288,1139534415682674848),(289,631422264347052794260856381492),(292,4612217475622701891606),(293,900805690938064921),(294,1416267479735343670697610428981486495205670941),(295,4685981958109397245977),(297,900805697582202901),(300,8892344075503711543453),(301,999914579890004103),(302,572013783833501728),(304,93696104929146956517916676),(305,631422263793627950200926945304),(306,3763487110842024108038),(307,21475860533),(308,9408979020804720443444),(309,711652307565264917),(311,522459663867091640850098307217),(315,9408979010355400523828),(316,140204713058524),(319,1966280),(320,140203840553179),(322,85772107948053),(323,4612082372579938213896),(324,1148557009308057772),(326,14631419981),(327,1950087777857216520),(328,42374030941390697243467870422810296372),(330,1148555360040378521),(333,572025879736934432),(334,819740897712709653),(336,1080947480969256981),(338,72845344589573134576918664),(339,9335137989765186732084),(340,170427993604118),(343,138546787024920),(347,14020088505352483176521),(349,886463600268635350713087148104),(351,63473212974270073737466467388511240222),(352,15384998937022022721556),(354,123155570753590),(355,8302025744947577356447),(356,56628540252180),(357,32156693487789096421717031724008550314514800197664),(358,3800466178930456690708),(359,2150158270771006118226982751887364),(361,1085487370991141009),(362,139102986592444),(371,13135225821243812855861),(374,93398411909294057350733877),(376,77078356133920977691361436),(378,9372085523858725273726),(379,108207051741363274258890775),(380,1008892088639291445),(381,6612380004436829971125920384745478),(385,175936894074911),(386,77077876473516520753045649),(387,549700692145365843257385468049),(388,1878051628054552629),(389,1148522919883980959),(395,628940642055373859503874424974),(396,139650796011678),(398,572025880072560750),(399,123155906756641),(400,463908149041471508),(405,123155772538913),(410,27918082079),(415,8389492795),(423,1139534414742790289),(424,1878051628054552612),(428,1468216364308684806),(429,9408924968809408069794),(432,76473782548131926531915828),(446,48383411003412),(447,13208400243661388660783),(454,15053020595190753755202),(463,38387896309796549945917471),(469,202318529044590),(473,9298239960630583631925),(481,202317723590735),(486,16912449632),(493,16040714390),(494,626454482638857526011574255624),(495,1787965339506745350),(510,59380540563492),(522,1148541613527785617),(539,483381),(540,14698143897),(542,8389402649),(557,126035018123768025208995866),(559,1013431426018943109),(560,175930249289745),(562,68009752126687048956575768),(563,8302034745000006516893),(567,1010196854899879905402200621122),(568,106390158035981287140098077),(576,106389051190796770332639261),(600,262472306053458110236139733022),(601,1253428),(609,8892344075504718569632),(649,15101288598),(653,548888),(662,69827377897532),(664,262463237744594294381683556356),(667,4026966066),(668,1884387),(682,12987016787981637361696),(692,519972560421519405021911862392804667146284),(693,21475090449),(696,56628540080136),(699,8892393607403165581487),(705,140201222725767),(706,175925887229977),(754,140204713058511),(777,1769950938648330244),(779,6912663605),(780,126033542186047456325828627),(786,12986944727638820331537),(789,169328347856916),(795,1769972931565568044),(797,6896281736338437274176344891269126),(800,3449113),(802,3514649),(804,1085491220019617937),(806,3514653),(808,56494339984085082981924333236598751238),(813,2550398984),(814,115464960131176044576833604),(816,3547433),(819,1783483730447679532),(821,1819512527466643500),(826,169328817643540),(829,3547445),(832,4686022485557503213606),(835,3547447),(836,14942340130748496445506),(837,572008833682432038),(839,508960090113024032),(846,3547457),(854,3481929),(859,14610298737421724516418),(863,86871619936289),(864,1085491220153835665),(869,13208400238163494838351),(873,684627416702812184),(875,162730137034769),(882,3514721),(888,3481957),(891,531485236081893414),(894,3481959),(897,307042983687519092713074475052),(898,13023838213585336967197),(906,3481969),(912,1878140147598794772),(917,9408979020254428250318),(918,138548934582325),(937,981897982155882520),(938,27807987382033601137901576),(950,140204713033953),(953,229256563720269),(968,139103389311154),(969,1035913686403563541),(974,23891558405),(994,140204712763580),(997,508966138433634340),(1005,572024230268166199),(1006,508967237542551583),(1011,48380189507601),(1027,139651399532613),(1032,86871082541081),(1039,1085491220154384591),(1046,21542256676),(1048,69520983161160032230490260),(1078,23689740296),(1081,1720444885033271351),(1082,109961431023668),(1084,3416421),(1087,10200997941),(1089,3383607),(1092,3416445),(1095,140203706269907),(1097,544759509646406076895413289100),(1099,1860056471401062422),(1101,140204713017564),(1103,3383679),(1105,123708951306390),(1106,1261023840260243464),(1114,140204712886460),(1117,123152148201544),(1119,169881459154997),(1121,3416405),(1123,2892097),(1126,32989040254996),(1127,270245118056103968),(1129,3449173),(1135,2629943),(1137,270245117116547092),(1142,563017031214399520),(1144,262470492037476332793191841836),(1152,3416373),(1163,3514709),(1164,1134990675491397656),(1167,3383655),(1168,123709152682185),(1174,9408965499557928034438),(1178,4685743240939793858592),(1179,37783433282875301464145940),(1180,563017029805178925),(1181,32988905865236),(1189,572010483016966175),(1191,38388006873147058443141158),(1192,3624304664),(1194,900819987542515766),(1195,19864657958),(1198,3121473),(1200,32988906012710),(1201,328795760563060753),(1203,202318529044560),(1205,21475631135),(1206,28253265958),(1207,3449161),(1208,21475090457),(1209,240188176162202194881391362056),(1210,140204713033950),(1211,109961364504585),(1215,3449129),(1216,56628875812917),(1219,139102919057565),(1221,99135717634039529469452356),(1225,314473646569853338256736452640),(1226,15348127970173423124512),(1227,123708951306400),(1229,1531278305037680660),(1232,1531274456747098185),(1233,12215058485),(1234,3579091739248066789408),(1235,1531274456746983475),(1237,572025878327296032),(1239,1878057675368579149),(1241,563017030878855200),(1243,3514697),(1246,195719982514229),(1250,15348087403687419478024),(1251,1531274456746844180),(1259,109963377156150),(1270,3407904),(1276,238051180077109),(1279,1396185707164614694),(1288,29139205857300),(1289,195720318345289),(1291,314463368375831114154378469384),(1294,37387422310432),(1295,3481897),(1309,436899747296051232),(1316,563003283426680863),(1326,3137895),(1330,819740904289386517),(1332,169328347684884),(1337,109960826658825),(1342,314470321470415540720478142508),(1344,35667481138247558564167718),(1346,508967238280994852),(1352,123709018079391),(1353,132506252337312),(1358,140202431004822),(1359,208915598770235),(1363,140202833658006),(1365,10330573013989154013204),(1369,140202833756310),(1370,1657394489444892775),(1372,1711437685778513980),(1374,1135007172124975158),(1376,1135033560404377661),(1382,27808540784355812424450056),(1385,175925887180817),(1388,7220817622970876512676089870794788),(1389,140204712902846),(1392,48380189523985),(1393,1720444884563533915),(1397,12986944727089064181791),(1407,4686004472810677403680),(1409,1531277205727543364),(1412,12987079838376621965344),(1423,1612353544697462839),(1425,26598397344524330000916488),(1432,195720318345252),(1433,119996218169786276178550809),(1436,11437512780695877181465),(1444,208915598639163),(1446,14093884496544902553647),(1447,19864428549),(1451,1022632168554671294810721402902),(1456,169328482099220),(1458,8389533749),(1463,1711436585126076507),(1466,8486484173537817460935),(1470,12987070831177568550943),(1473,18857902088),(1475,563009333223489565),(1478,14898749463),(1480,23892394091),(1487,1396172513024925721),(1488,3375136),(1492,69826371108896),(1498,196819964190775),(1499,162730271252497),(1500,217901628124150118095859662856),(1501,463908148705787912),(1503,26598397344524329598238728),(1505,196819494232119),(1507,572025876179583005),(1509,9335047906772287815708),(1510,56628540080150),(1513,8191300224714951295122),(1515,162734633574436),(1519,487303957775049238012145730433519987081220),(1520,123708950970513),(1521,1842030525804879918),(1524,40134724812825),(1526,33550348145244432408559620),(1528,195719982555189),(1529,23891304501),(1531,59380540563509),(1541,572019281996029983),(1543,1720444884832018526),(1546,37783433282890696573395004),(1556,16980386011),(1558,59243416400319521383055493),(1569,169328347856941),(1573,1008892088639291413),(1574,711654513232298005),(1579,140202833756358),(1599,1144000075715223573),(1601,140204712779966),(1613,85772108308513),(1614,4685896366076239069216),(1617,62569327476838052316414088),(1622,64874877460527),(1626,169328482099229),(1629,572008833749524500),(1631,1531272257321115668),(1635,30240126771220),(1640,1035913683047718933),(1643,1819512527667970077),(1648,169328817659957),(1651,819740898182479925),(1652,105015575683230),(1663,162732620152849),(1665,169330361204789),(1666,175924880605213),(1670,1720444884227989583),(1671,140204712927422),(1676,132506251944081)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2751070 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1d9c2ac82e3010d 0x2c08a80290ef6 0xa8c10c8c29050a 0x11ac4d1804f012a) (w 0xa450887a28053 0x1744d1804f012a 0xbe4142846b079a 0x92c17686748053)) (q (w 0x2d943cf408785ca 0x12a043c489010e 0x12f403184f3103e 0x1d9c04387a28097) (w 0x12c14280290912 0x16c009846b05f2 0x18e10e878e8053 0x2c4228171109d))) (q (q (w 0x12241e6805d010f 0x4c202ec46b0f2e 0x1e64250819f0b7a 0x12242e284f309fa) (w 0x3c1e6872d081a 0x11ac051803101b2 0x32d2018c05d0016 0x128465d40a5917e)) (q (w 0x294409855902ee 0xaf403180d305c6 0x1e7a031c00b1852 0xf3439684890476) (w 0xc402e846b00c6 0xb8c46681688063 0x2c018879919a2 0xaf416488168063)))) (q (q (q (w 0x2c0188c7f10b2 0xa4235805d0096 0x3a009c01300b6 0x12fc0e282590986) (w 0xc6051800e8053 0x17a02dc1851852 0x6ec2aa84e915d6 0x230c4e3862a80bb)) (q (w 0x14f40c7405f9202 0x1ba434e8302814b 0x144c007405d80ba 0x3411541159146) (w 0x486006822e823f 0x64a0a8c00d06c1 0x341214171801a 0x616006830682ef))) (q (q (w 0xc2a0c4c00d054d 0x341374193801a 0x66e006835a832b 0x85a0a2c00d0289) (w 0x3417841b9801a 0x73e00682908383 0x492037c00d00dd 0x341314125801a)) (q (w 0x226006808883af 0x4da0f1c00d04d1 0x340024137801a 0x36006814a800b) (w 0x16f453e802717bd 0x13a2013c9bd0a02 0xd20a5c4490e0a 0xb040a584e30d2a))))) (q (q (q (q (w 0x34c0da82e30e0a 0xf944c540358892 0x50409f80268297 0x57c0b082470286) (w 0x247c378864d1662 0x19c433b86790692 0x7c406982990642 0x20c42118194804f)) (q (w 0x159c0f288f082bf 0xb6c0c385a50dbe 0x2bfc271807105c2 0x6b4255894b073e) (w 0xa3c04140718b7a 0x1ba436f835706aa 0xfdc0de862512e6 0x19fc003408380ca))) (q (q (w 0x2ae44ae8266800f 0x14c44b6419585ca 0x3384621869705b6 0xda0f2c27b12d6) (w 0x210a01bc0d10376 0x12435f41eb81e2 0x6340864049833e 0x343c3b6813704da)) (q (w 0x2712086c5cf0422 0x34417181af0582 0x7be15e8816826f 0x8e454881f716e9) (w 0x1e646688cc683ef 0x21640ca885702da 0x7240fb42118016 0x5ee24b817a8393)))) (q (q (q (w 0x13442c1814d0da5 0x1564225803683ef 0x344225805e806f 0x1dec10bc1bb13da) (w 0x172c17d421d8016 0xf7c10280b90716 0x18dc333866b0d42 0x150405cc207041a)) (q (w 0x10dc54281550dee 0x156401b851b03e2 0x8641b5821d0b7a 0x2c24028403790fe) (w 0x40402f83a70dbe 0xa842258051831e 0x1e0442a882b0376 0x8640058013006e))) (q (q (w 0x1e1201bc27f10fe 0xde0098037042e 0x21140b680c90f31 0xaec365858e8203) (w 0x15642de86f90e22 0x1e7402a416d8a02 0x240443c80c317e6 0x81c31b86a102da)) (q (w 0x140421b81550dee 0x4042de855903e2 0x21fc10c836b0016 0xdc0df827f006e) (w 0x5b4228805e80ab 0x199c35086cf07be 0x1bdc103820d0c6e 0x16f42ac843702aa)))))) (q (q (q (q (q (w 0x4c02a851b0ef6 0x21fc10c836b0016 0x111202ac03704fe 0x12fc02781130372) (w 0x9e1718026809f 0x9c3cf849702e9 0x1e0402787bb034e 0x13e415800b10aa)) (q (w 0xf3417285c5126d 0x204c15081f1009e 0x86400980551096 0x13e01b827f10fe) (w 0x5ec3d182e311c5 0x2d941e682f5033e 0x21a442780d103e2 0xdc027878510b2))) (q (q (w 0x39a01bc27f0016 0xe402580c502de 0xc1402e87bc809f 0x32407287a10ec6) (w 0x135c41780d10896 0x84c0c740558766 0x6ec068844b1276 0x320c15a844480bb)) (q (w 0x15202fc35d099a 0x86402e83b316ca 0x15600589a30546 0x35c06880a51135) (w 0x60c02f801d05f2 0x6fc02a89a30016 0x13c425405d80aa 0x24ea02ac05500ba)))) (q (q (q (w 0xb644d28a1d0852 0x12439587c50942 0xa044d1805f001e 0x1e040058b650f06) (w 0x13c3bc404980aa 0x4c01b80550092 0x2b8c1c6403784fe 0x3c3a1839d1a1a)) (q (w 0x6040ae8439007a 0xf62df81190a36 0x1ed425581ad0275 0x211429b8be3007a) (w 0x9ec10885bf195a 0x21540f8885910a2 0x1bda01ec1690016 0x15640aa84370172))) (q (q (w 0x146c1b588170b7a 0xe7430b82190232 0x57421c800f057a 0x302c3d54049807a) (w 0x185c02482bd102e 0x4cc0314049807a 0x2d94001817b0272 0xf430b88171016)) (q (w 0x4c13f80370092 0xf405b8037057a 0xf6009827f006e 0x2d8406380d503c9) (w 0x20343da83351202 0x6c15e82951176 0x21545b288570b9e 0x146c1b5800b10a2))))) (q (q (q (q (w 0x195c4ab40498232 0x82c08384d1033a 0x84c3de404f8092 0x13c5b28bf712c2) (w 0x12413d820b0356 0x2bac1bf8ad8809f 0x247c43c86e50156 0x1a6c21485a104fa)) (q (w 0x24ec46786930d2a 0x14040f88329143a 0x33a46414055835a 0x339c45a828900d6) (w 0xa543d5805505b2 0x146c5b288150b9e 0xaf402780490232 0x258410983cc809f))) (q (q (w 0x82c13d8b6517ee 0x6c16240558092 0x13c02a8b65079a 0xdc01e8049016e) (w 0x9cc0c2401b84fe 0x23c200bc4c9002e 0x64442040378946 0x20e40688050807b)) (q (w 0x2c07888191076 0x7ac08281bb0026 0x2a4c0e587b08093 0x92c08781af004e) (w 0x206420b834f01b2 0x9e00588391076 0x24043908a691795 0x9c4bb82230cb2)))) (q (q (q (w 0x3c441b81f101a2 0x1d5c68c87b0804f 0x2b4c2c280f1106e 0xb9455c87350d3a) (w 0x1240f58027079a 0x1ada013c0130036 0x42c05a8017051a 0x2c0c142826b07be)) (q (w 0xb3408280710296 0xd0c3bd877d0a36 0x29a43b340178eee 0x7441074049850a) (w 0x1de41168049013e 0x33fc02c8745002e 0x198433d89b7122e 0x2fc43b886f50de6))) (q (q (w 0x1ddc3c281f10c2e 0x2c00980270ef6 0x1f40b040178036 0x2ccc33c862f0c9a) (w 0x20643d8818f14d2 0xb0403080670c7e 0x92c1718137003e 0x268c0268125050a)) (q (w 0x6c00b81050376 0x10f40c5401f8026 0x7ea00fc01f007a 0x540fc84950772) (w 0x164c2b985970012 0x2a9c2d9888f125a 0x268c0cd82b51566 0x12c25e822502c6))))))) (q (q (q (q (q (q (w 0x2c00f802f045a 0x340a004c01b002e 0x245c0eb89a105ca 0x1bd4379867b13f2) (w 0x4141be8bf1050a 0x563bb800b0ef6 0x258c3b381d10e89 0x67c0f882e502e6)) (q (w 0x12f40b180190f06 0x243bb80150ef2 0x149c00d8013002e 0x1c1be40098036) (w 0x20e40f8844906a2 0x57a003c5bf0c2e 0x30414e8751038e 0x25541be8083006a))) (q (q (w 0x1c10c8809101a 0x27e437a40078016 0x1c42c881705ce 0xaf408381810016) (w 0x6b41848994800f 0x20e43da84490956 0x255403887aa802b 0x5430b82191012)) (q (w 0x146c00582bd017a 0x722003c0070232 0xf3200ac4390016 0x540434017832a) (w 0x1b043ad4015800e 0xb8c0d181e712c6 0x1ed43cc80d903e2 0x2c41c88450056)))) (q (q (q (w 0x2f84087401f8bb2 0x33fc3a8864903a6 0x7c45f886f50cc2 0x7c30b880b1012) (w 0x1c00a8017057a 0x1bd44fc81ee800f 0x2c003885905ce 0x215c52487b4800f)) (q (w 0x87c13c4015901a 0x57c08380150bca 0x30466881cd057a 0x1124040837d0eb6) (w 0x1c00581dd1072 0x22a00bc617002b 0x1fc00788930bca 0x4241c68091073a))) (q (q (w 0x57c0a58b03020e 0x7343548917029e 0x1d4418486f30082 0x2fc40f880c1053a) (w 0x20241be808113ae 0x40c08c851b12aa 0x1c26b800b03ba 0x5600b8219002a)) (q (w 0x1141e681730f31 0x2c41c884502c6 0xdf40698796802f 0x3c09188370932) (w 0x7742f2827902c6 0x1143c7401f8016 0x2604405880902e6 0x5c00f83cd05ca))))) (q (q (q (q (w 0x2c00382bd002a 0x4c00d80090a4e 0x26267825a800f 0x76a009c9870051) (w 0x4743444015881a 0x6d42408471040a 0x215c0158798802f 0x7e16784b08037)) (q (w 0x9e0e28987058d 0x452014c47f08dd 0x12ca015c11308ce 0x20b44b5402f800e) (w 0xf62558130806b 0xf4014825d047d 0x16f42e284ab073e 0xf64418b568053))) (q (q (w 0x16b4141803f0ca1 0x27fc1548ae30b56 0x1a1c48f889f11a6 0x16fc39a87290e5e) (w 0x6f410a403f8892 0x19443686248083 0x145c5f68514808b 0xaac5eb85ab0046)) (q (w 0x3e4441891f12fe 0x196c349869701f6 0x17040d6896b179a 0x70c0e740238416) (w 0x6642744049800e 0x3ec07c896f0dca 0x2f342ad86970d36 0x11243ee896b006a)))) (q (q (q (w 0x8201ac20b07ea 0x7d2026c06d00e6 0x1c0fe404f800e 0x15600381fe80a3) (w 0x254202cc0070349 0x1c08f405d800e 0x18e00380be80bf 0x542032c0070241)) (q (w 0x1c118406b800e 0x1c6003822880db 0x8d2039c00702e1 0x1c0d9407d800e) (w 0x20e00381768103 0x9da043c00702f9 0x1c0c4408b800e 0x29600388748123))) (q (q (w 0x36a055c007055d 0x1c07140b5800e 0x1de0038076816f 0x222037c00700dd) (w 0x1c0064089800e 0x2e600381e2801b 0x852002c0070009 0x68c4d540078352)) (q (w 0x2e7a05ec48905d6 0xafa05fc58511be 0xe3411f80bf046e 0x11cc2e085670aca) (w 0x69c5e640c3890a 0xc7c59140c781ea 0x32600e81190f66 0x9a05bc0b70041)))))) (q (q (q (q (q (w 0x16fc59c4027892e 0x296052877681a3 0x27fa057c141015d 0x16fc1018b4d0b4e) (w 0x2ba069c89f1106 0x50c22d40af85ba 0x172c2568475083a 0x247c17b803c81ab)) (q (w 0x2860508970807b 0xc9c5e681df0d25 0x366225801c81af 0x36e0308b8303c1) (w 0x1a2c03882450159 0x61c2b38c9d0052 0xa625581a10416 0x169436f89af0d11))) (q (q (w 0x32744c984e319ae 0x1a2038c47d15fe 0x1ba436f89af0d0e 0x5e2248017040a) (w 0x1a5449a88c3134d 0x1c400b832719ae 0x68410581870ace 0x5e23e83430892)) (q (w 0x16b420f85310d01 0xd442168b4903e6 0x21cc39d88c31112 0x32fa034c5c50686) (w 0x2d405b407184ca 0xd2c4cd879c815b 0x247c35680f6816b 0x1cec2ee813c816f)))) (q (q (q (w 0x3fc15440e38262 0x110421f80ed06a6 0x149c3c040e58416 0x292073c02f0102) (w 0xda073c0e70102 0xadc5a480690a8e 0x2ac01f85c51272 0x1df41b581051232)) (q (w 0x3742b285670686 0xa43b440378416 0x562014c77d063e 0x2b4010807f0292) (w 0xf841b2803f8386 0xa403184cf012e 0x1b40438753080e 0x3742ab815b00a2))) (q (q (w 0x1dec10580410e8a 0x5a014c0810016 0xdc01487671936 0x1e043be877b0b7e) (w 0x2040008771020a 0xdac0058059005e 0x59c053401781ce 0x13a014c7790eb2)) (q (w 0x11140948111015a 0x253c2d68c14806f 0xb6401b40418b8a 0x1a41a984a10082) (w 0x2eec49c81b103d2 0x149c41b80670686 0x37406180c70f66 0x211c40e801d0b8a))))) (q (q (q (q (w 0xbc3bc85bd1096 0x211402c880b0416 0x2b2020c00b002e 0x14416a807d0012) (w 0x111c2dc804e8013 0x5941ee80ed0182 0x1de400e875902ce 0x44418b816a809f)) (q (w 0x70c2038097007e 0x51c1a98009009e 0x3240d881e900c6 0x3c03383431776) (w 0x149c043806d106e 0x82c020884d00a2 0x742fa80591016 0x2c42285bd1096))) (q (q (w 0x2600b802f0ef2 0x37464e85470499 0xbac4d989ab017e 0x1c0a01fc20b0b8a) (w 0x7b423a848706aa 0x2eec56681b11426 0x74625834300ae 0x82c3cb8847103a)) (q (w 0x149c41b877900ce 0x212c423881d007e 0x1e5c00588450b7a 0xbc3bc80090656) (w 0x121c05b4009802e 0x2b3431e864308ea 0x10602c880a803b 0x285a004c0170012)))) (q (q (q (w 0x2ec3bd40178416 0x174005802f009f 0x102028c0810012 0x14442280090176) (w 0x125c00940098016 0x17a420185768027 0xc2020c05f021e 0x149c116849700da)) (q (w 0x180452e8bb48063 0x170c13885990aae 0x153427e85eb03aa 0x2442508753081a) (w 0x149c116805b0146 0x1dec2de80590ee2 0x14600480310016 0x264375809d07c1))) (q (q (w 0xb5c29e806b1426 0x9c402040638bda 0x164c031404180be 0x108c0a980410bda) (w 0x3940ea85b30b72 0x43c20184bb1526 0x8b42fa831900a2 0x140402c87710a4e)) (q (w 0x24018800b0ef6 0x72c4bb81568083 0x82c29384bf0032 0x1643b8800b0ef6) (w 0x744549846480a3 0x2f43b3405f882e 0xc003874500be 0x82c02887690082)))))))) (q (q (q (q (q (q (q (w 0x164052877b0ee2 0xbc3c085270016 0x107c05840418012 0xd6435086130506) (w 0x2f0c58f81270076 0x21e437e86450f3a 0x2e7c33f86830d0a 0x1e5412988390a02)) (q (w 0x408c844d0016 0x6a028c0f50546 0x1e540058067002e 0x98202fc00909ae) (w 0x1a6c05a8b911a0a 0x191446188791106 0x32c555863f0c7a 0x3d4293805100be))) (q (q (w 0xf342df8031034e 0x72028c00909ae 0x313400ec12f00ae 0x19c22683430f6a) (w 0x2543db87b10016 0x55a02bc1190f0e 0x20e40e5820b14e6 0x12fc226800b0032)) (q (w 0x1d5c10580da80bf 0x18e08c82531072 0x82c5df8b8d0361 0x18c1a18acd0f26) (w 0x67c0e5846b14e6 0x17c005801900b6 0x1442938057097e 0x16fc02081190062)))) (q (q (q (w 0x400484d7079a 0x113400e40518546 0x29942de806713ae 0x203400088090f1e) (w 0xc404a800b00b2 0x46429384d7079a 0x275c3aa401d8012 0x29940cf846b00ce)) (q (w 0x16400c805b1012 0x149c00e84bf0026 0x2426b83cd0232 0x4e02080510432) (w 0x1d0c2ef85470065 0x19fc34380c31112 0x2426b8b9f0fb6 0x7615180010b8a))) (q (q (w 0xde42d683c100e1 0x230c44186ad01a2 0x82431f863d0c86 0x285c09680171772) (w 0x5e1a180f500ce 0xc646187730c75 0x7607a82490039 0x1ec441d88390152)) (q (w 0x2c2df85c50082 0x1ed41058be88067 0x104019844d002e 0x27c00740178016) (w 0x5c0cf88111526 0x149c11680130082 0x5c00940338012 0x46401980950a4e))))) (q (q (q (q (w 0xfc41c40178082 0x2426b883b0f2a 0xce00582a30002 0xd0c14385710f31) (w 0x72c0198a73089a 0x12fc00c819f038a 0x240058527002e 0x3aa00bc0130082)) (q (w 0x25bc018803387d2 0x2b8434a869701e6 0x15a2018c3430ad6 0x97c44f896f0066) (w 0x15ac5d486930d2e 0x38c6074007800e 0x7a019c5c50b7a 0x1f9c00380cf095e))) (q (q (w 0x10400484d715c2 0x196c12f8ba8800f 0x197200fc0ef0cce 0x18fc31e88c3113e) (w 0x2b34067801f025a 0x12840088750803f 0x28c0198007001e 0x8642358473090a)) (q (w 0x2c4068001045a 0x1eac0d385c50152 0x164404844d0026 0x10400b80090a4e) (w 0x7442508018800f 0xc416f8751003e 0x11341a180071356 0x171405480010432)))) (q (q (q (w 0x19c00987ab034e 0x5c29380591012 0x1e3a003c0090082 0x69c0038abd178e) (w 0x176402080590f56 0xaa003c0170026 0x178a00fc1c5097e 0x118434a88890912)) (q (w 0x72c55e878f0ea2 0x12fc00c8059038a 0x17640048017000e 0x204a003c0130b8a) (w 0x125c02c80e9011e 0x72009c00b10aa 0x69c2e280a90b7a 0x7602c8812802f))) (q (q (w 0x216c0098003002e 0x24020800b10aa 0x1862009c0070f76 0x184c141841f027e) (w 0x229401d83590d42 0x19143ce8bc3163e 0x1a1406588790dfa 0x3d45cf867f0d06)) (q (w 0x164294881306d6 0x2c42a85011056 0x1043dd80130f3e 0x1c00588550b7a) (w 0x71406f8a908027 0x2fa441f40178842 0x204c1058009002e 0xc5a00bc00b10aa)))))) (q (q (q (q (q (w 0x841f0802d0876 0x44070809b012e 0x5c0db876102fe 0x68407285570842) (w 0x140402085f51026 0x7140a6800b10aa 0x1c0048013097e 0x4400f85288023)) (q (w 0x4c00480070016 0x3b45c188a48023 0x43c3b088a300c2 0x90410584f30396) (w 0x164294881301be 0x12fc00588551852 0xc01f801c802f 0x443cf81af002e))) (q (q (w 0x20ac02084d70026 0x24005885510b6 0x4605d8007800e 0x1c017804f0ee1) (w 0x2b62009c0590016 0x225c10d85ab0786 0x190438a88a503b2 0x2bc06a888310f2)) (q (w 0x1a6406980f50142 0x6c34986950d2e 0x135c1278971101a 0x5e00080070012) (w 0x190400ec0ed1149 0x1d6c34b88a300c2 0x13cc0e58327021e 0x6c25f8a91035e)))) (q (q (q (w 0x2426b80110f6a 0x1b5c2828ab48037 0x230c50f87150866 0x3b4452863f0c86) (w 0x248445180610836 0x72c235810f0ea2 0x2a44279878f14ca 0x20343d584bf004e)) (q (w 0x14a406f80170036 0x161c0018c2900b2 0x240058119000e 0x2a45a78260802f) (w 0x220c4bf85bf01ea 0x1a4c34b880d004a 0x17140d389710536 0x2d3c095401b800e))) (q (q (w 0x199c03a867f0cb2 0x9417485610abe 0x16fc008852d063a 0x46003853f067e) (w 0xd4c16c81e9006d 0x8ec25f8a850f1e 0x1eac2ac8135011a 0x6c29f8011101a)) (q (w 0x2400580070002 0x1e02c8013002e 0x180c007808b0f21 0x2e400685e500de) (w 0xa94169400980ca 0x360e180830092 0x134c0c9805500f1 0x462e789750c0e))))) (q (q (q (q (w 0x4e00081351019 0x157454f8b6f11e1 0x2a040f688890ab6 0x17043e5871100f6) (w 0x14fc4b385010416 0x146c3be87710ef6 0x117c27b401787ea 0x1b94165401b932e)) (q (w 0x1a5c34d846d12de 0x25ac01a868f1476 0xfd42248343035a 0x2040178784803f) (w 0x46a015c007004f 0x67c235841b01da 0x64279843f088a 0x1134293822d002a))) (q (q (w 0x69c591401580ce 0xd4c00a84bf0f7e 0x205c2e0820b0362 0x1e1402c844d00ce) (w 0x149c0178843100e 0x2c42c802b109e 0x9c4274015800e 0x6c03b4027800e)) (q (w 0x2843df401b838a 0x1e1400a801b0057 0x216440b820b005e 0x7200dc0070016) (w 0x6e432f84450c8a 0x1d942798061176e 0x30a417a81cb01be 0x4d405083cd0f7e)))) (q (q (q (w 0x135c00a88691066 0x2164105802f0f0a 0x6c3d180070016 0x210c0038817004e) (w 0x12fc015401b800e 0x7600388170416 0x216400e82010035 0xbc3c280150016)) (q (w 0x1e02c8007004e 0x5641b80810eed 0x247c46181791341 0x82c34986951106) (w 0x154407e8bba8037 0x65c006800f00a6 0x360e18083010a 0x1454e81110159))) (q (q (w 0x70c0418047001a 0x326c006c14500e6 0x6c4b58769064e 0xd0c10580450e8a) (w 0x1dec3b881051232 0xa200dc0150ef2 0xa1c0648797001a 0x202c1e683430416)) (q (w 0x20406c8067108a 0xbc00a800b0036 0x231c5be400d8a4e 0x2ac3b4810512d6) (w 0x82c064401b8ef2 0x20403388451016 0x3425084d10036 0x149c01780150016))))))) (q (q (q (q (q (w 0x2c29c800900b2 0x2241ed400d800e 0x2b6c0e089750e56 0x223c072401b8016) (w 0x328c1a6800e803b 0x13403f8005185a 0x2b406b819f02ce 0x2e1a002c14d0b06)) (q (w 0x7a400287670656 0x2ac48c853f07fa 0x8c3b481f70036 0x2c04087810ef6) (w 0x1e5c0f48004801f 0xf3429f813507fa 0x160c0a680210036 0x211410580a10f66))) (q (q (w 0x2c007884b0ef2 0x202c0408770800b 0x1dec0118768801f 0x31c3d9401b8102) (w 0x134400d8779108a 0x1c00a800b000a 0xbc0078001001a 0x33429e8042800b)) (q (w 0x2ac00881c10aae 0xfd400b85010ed2 0x1e043bd8343003e 0x400580810efa) (w 0x16240754011801e 0x247c4db8a13176a 0x196432b865f10f2 0x2114033820b0442)))) (q (q (q (w 0x1da200ac84b0ef2 0x400884d1003e 0x5404087810efa 0xbc002800b001e) (w 0x602c800d000e 0x742ab803d1741 0x12f428085c10416 0x1d6c01887b4800b)) (q (w 0xa1c3cc81d1038a 0x20e4226834300ce 0x3600580250ef6 0x7143a880310f55) (w 0x19c143878f03a2 0x17440489d7089a 0xbc0068005101e 0x640cf805908d6))) (q (q (w 0xc25e85270096 0x400585390012 0x1843b04005800e 0xf438783ab0f02) (w 0x262e0820b044e 0x3642a8ac111d9 0x17440980130f1d 0x182c2ab800d0012)) (q (w 0x2f4c1a98415031a 0x16cc2e18c570882 0x31408b80b3033e 0x14a400180930072) (w 0xbc0058005021a 0x1c0008059097a 0x0 0x0))))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h20 h24 h28 h31 h32 h42 h50 h52 h64 h96 h106 h107 h108 h114 h122 h124 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u57 (R u50 (R u42 Z2954 42) 50) 57)
  have u123 := (R u124 (R u121 (R u107 Z3028 107) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u116 := (R (R u124 (R (R (R Z3099 u108 108) u122 122) u123 123) 124) u128 128)
  have u92 := (R (R u124 (R (R (R Z3101 u108 108) u122 122) u123 123) 124) u128 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2751070 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z4048,(R u1 Z7 1),(R u1 Z7 1)⟩,Z936,Z2044,(R Z3237 u31 31)⟩,⟨Z285,(R u57 Z1248 57),Z2344,Z3575⟩,⟨Z539,(R Z1549 u96 96),(R u57 (R u50 Z2490 50) 57),Z3792⟩,⟨Z724,(R u116 Z1850 116),Z2855,Z3936⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4089,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R (R (R u20 Z1014 20) u24 24) u28 28) u52 52),(R u121 (R u107 Z2102 107) 121),Z3331⟩,⟨(R Z378 u24 24),(R Z1339 u122 122),Z2382,Z3644⟩,⟨Z574,(R (R u32 (R (R (R Z1628 u24 24) u28 28) u31 31) 32) u64 64),(R Z2646 u123 123),Z3854⟩,⟨Z778,(R u37 Z1907 37),(R u57 Z2922 57),Z3959⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4112,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1081 21),(R (R (R u107 Z2219 107) u108 108) u123 123),Z3434⟩,⟨Z459,(R (R u92 (R Z1441 u84 84) 92) u96 96),Z2416,Z3696⟩,⟨Z621,(R u50 Z1724 50),(R u50 Z2765 50),Z3885⟩,⟨Z804,(R u37 Z1959 37),(R u57 Z3014 57),Z3983⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4159,(R u20 Z158 20),(R u20 Z158 20)⟩,(R u85 Z1157 85),(R u101 Z2311 101),Z3515⟩,⟨Z499,(R u32 Z1511 32),(R Z2456 u64 64),Z3760⟩,⟨Z697,(R u107 Z1800 107),Z2815,Z3914⟩,⟨(R u85 (R u65 Z862 65) 85),Z2009,(R (R Z3180 u58 58) u64 64),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4053,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u20 Z944 20),Z2048,(R (R Z3260 u123 123) u128 128)⟩,⟨Z290,(R u121 Z1271 121),(R u42 Z2348 42),Z3589⟩,⟨(R u107 Z547 107),Z1592,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3821⟩,⟨Z751,(R u37 Z1878 37),Z2862,Z3941⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4093,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u42 Z2132 42),Z3341⟩,⟨Z403,(R (R Z1362 u28 28) u31 31),Z2391,Z3653⟩,⟨(R Z588 u28 28),(R (R u32 (R (R Z1632 u24 24) u28 28) 32) u64 64),(R u116 (R (R Z2696 u84 84) u114 114) 116),Z3873⟩,⟨(R u32 Z785 32),(R u37 Z1913 37),(R u57 Z2926 57),Z3964⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4136,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1102 u24 24),(R u42 Z2234 42),Z3447⟩,⟨Z471,(R Z1470 u31 31),(R u107 Z2421 107),Z3712⟩,⟨Z647,(R u50 (R u42 Z1729 42) 50),(R u50 Z2771 50),Z3897⟩,⟨Z810,(R u37 Z1970 37),(R u57 Z3112 57),Z3989⟩⟩,⟨⟨⟨Z163,Z4164,Z163,Z163⟩,(R u85 Z1168 85),Z2325,Z3522⟩,⟨(R Z510 u106 106),(R u32 Z1515 32),(R Z2461 u64 64),Z3764⟩,⟨Z704,Z1814,Z2829,Z3919⟩,⟨Z883,Z2018,Z3204,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4060,(R u65 Z25 65),(R u65 Z25 65)⟩,Z956,Z2053,Z3318⟩,⟨(R Z323 u5 5),(R (R Z1310 u28 28) u58 58),Z2365,Z3613⟩,⟨(R u107 Z556 107),Z1598,Z2613,Z3827⟩,⟨Z763,(R u101 Z1890 101),(R (R (R Z2885 u24 24) u52 52) u64 64),Z3947⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4100,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1064 85),(R (R u42 Z2141 42) u58 58),Z3384⟩,⟨Z429,(R (R Z1366 u28 28) u31 31),(R Z2404 u43 43),Z3660⟩,⟨(R u92 Z594 92),(R u37 (R u1 Z1677 1) 37),(R u37 (R u21 Z2719 21) 37),Z3877⟩,⟨Z790,(R u101 Z1935 101),(R u121 Z2939 121),Z3969⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4148,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1108 85),(R (R Z2248 u43 43) u60 60),Z3467⟩,⟨(R u42 Z475 42),(R u85 Z1487 85),(R u107 Z2427 107),Z3733⟩,⟨(R Z665 u69 69),(R (R Z1763 u106 106) u114 114),Z2795,Z3902⟩,⟨Z818,(R u101 Z1987 101),(R u121 Z3137 121),Z3993⟩⟩,⟨⟨Z178,Z1218,Z2333,Z3563⟩,⟨Z515,Z1532,Z2476,Z3780⟩,⟨Z711,Z1836,Z2838,Z3924⟩,⟨(R u50 (R u20 Z898 20) 50),Z2023,(R Z3209 u122 122),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4079,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z985 u84 84),Z2060,Z3323⟩,⟨Z336,(R (R Z1314 u28 28) u58 58),Z2375,Z3617⟩,⟨Z565,(R Z1602 u96 96),(R Z2619 u52 52),Z3831⟩,⟨Z773,(R u101 Z1898 101),(R Z2909 u128 128),Z3954⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4107,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1069 85),(R u107 Z2209 107),Z3412⟩,⟨(R u65 Z443 65),(R Z1393 u123 123),Z2412,Z3666⟩,⟨(R u92 Z608 92),(R u101 (R u65 Z1703 65) 101),(R u101 (R u85 Z2745 85) 101),Z3881⟩,⟨Z795,(R u101 Z1940 101),(R u121 Z2944 121),Z3976⟩⟩,⟨⟨⟨(R u20 Z151 20),Z4153,(R u20 Z151 20),(R u20 Z151 20)⟩,(R u85 Z1112 85),(R u37 Z2284 37),Z3509⟩,⟨Z486,Z1500,Z2437,Z3752⟩,⟨(R Z670 u69 69),(R Z1787 u43 43),Z2811,Z3909⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1997 101),Z3158,Z4003⟩⟩,⟨⟨(R Z191 u84 84),Z1235,(R u42 Z2340 42),Z3569⟩,⟨Z524,Z1544,(R Z2485 u128 128),Z3786⟩,⟨Z720,(R Z1842 u52 52),Z2849,Z3931⟩,⟨Z926,Z2030,(R (R Z3233 u31 31) u64 64),Z4043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4049,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u20 Z941 20),Z2045,Z3257⟩,⟨Z286,(R u57 Z1251 57),Z2345,Z3577⟩,⟨(R u107 Z542 107),(R Z1550 u96 96),(R Z2537 u114 114),Z3810⟩,⟨Z725,(R u116 Z1854 116),Z2856,Z3938⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4090,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R (R (R u20 Z1015 20) u24 24) u28 28) u52 52),(R u121 (R u107 Z2106 107) 121),Z3333⟩,⟨Z400,Z1341,Z2385,Z3645⟩,⟨Z580,(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),(R u124 (R u116 Z2678 116) 124),Z3861⟩,⟨(R u32 Z780 32),(R u37 Z1908 37),(R u57 Z2923 57),Z3960⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4113,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1083 21),(R (R (R u107 Z2220 107) u108 108) u123 123),Z3436⟩,⟨Z462,Z1447,Z2417,Z3707⟩,⟨Z622,(R u50 (R u42 Z1726 42) 50),(R u50 Z2766 50),Z3886⟩,⟨Z805,(R u37 Z1960 37),Z3105,Z3984⟩⟩,⟨⟨⟨Z159,Z4160,Z159,Z159⟩,(R u85 Z1158 85),(R u101 Z2317 101),Z3517⟩,⟨Z502,(R u32 Z1512 32),(R Z2458 u64 64),Z3761⟩,⟨Z700,(R u107 Z1808 107),Z2816,Z3916⟩,⟨(R u85 (R u65 Z868 65) 85),Z2011,(R (R Z3181 u58 58) u64 64),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4056,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u20 Z945 20),Z2050,(R (R Z3262 u123 123) u128 128)⟩,⟨Z291,Z1282,Z2353,Z3591⟩,⟨(R u107 Z548 107),Z1595,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3823⟩,⟨Z754,(R u37 Z1879 37),(R (R Z2880 u52 52) u64 64),Z3942⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4095,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1060 85),(R u42 Z2135 42),Z3351⟩,⟨Z404,(R (R Z1363 u28 28) u31 31),Z2392,Z3654⟩,⟨(R Z589 u28 28),Z1659,Z2700,Z3874⟩,⟨Z786,(R u37 Z1915 37),(R u57 Z2927 57),Z3965⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4137,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1103 85),(R u42 Z2236 42),Z3454⟩,⟨(R u42 Z472 42),(R u85 Z1475 85),Z2424,Z3713⟩,⟨Z648,(R u50 (R u42 Z1732 42) 50),Z2777,Z3898⟩,⟨Z812,(R u37 Z1972 37),(R u57 Z3117 57),Z3990⟩⟩,⟨⟨⟨Z172,Z4167,Z172,Z172⟩,(R u85 Z1169 85),Z2329,Z3524⟩,⟨(R Z511 u106 106),(R u32 Z1516 32),Z2463,Z3775⟩,⟨Z706,Z1818,Z2830,Z3920⟩,⟨(R u20 Z894 20),Z2019,(R (R Z3205 u122 122) u128 128),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4061,(R u65 Z26 65),(R u65 Z26 65)⟩,Z962,Z2054,Z3319⟩,⟨Z331,(R (R Z1311 u28 28) u58 58),Z2369,Z3614⟩,⟨(R u107 Z557 107),Z1599,(R Z2615 u52 52),Z3828⟩,⟨Z764,(R u101 Z1891 101),(R u116 Z2886 116),Z3948⟩⟩,⟨⟨⟨Z87,Z4101,Z87,Z87⟩,(R u85 Z1065 85),(R (R u42 Z2142 42) u58 58),Z3399⟩,⟨(R u65 Z434 65),(R u92 Z1370 92),(R Z2408 u43 43),Z3661⟩,⟨(R u92 Z597 92),(R u37 (R u1 Z1678 1) 37),(R u37 (R u21 Z2720 21) 37),Z3878⟩,⟨(R u32 Z791 32),(R u101 Z1936 101),(R u121 Z2940 121),Z3972⟩⟩,⟨⟨⟨Z141,Z4149,Z141,Z141⟩,(R u85 Z1109 85),Z2276,Z3470⟩,⟨(R u42 Z478 42),(R u85 Z1490 85),Z2428,Z3735⟩,⟨(R Z666 u69 69),Z1765,Z2799,Z3904⟩,⟨Z821,(R u101 Z1988 101),(R u121 Z3138 121),Z3994⟩⟩,⟨⟨Z180,Z1224,(R u42 Z2335 42),Z3564⟩,⟨Z517,Z1533,(R (R Z2482 u108 108) u128 128),Z3782⟩,⟨Z713,(R Z1839 u52 52),Z2840,Z3926⟩,⟨(R u50 (R u20 Z899 20) 50),Z2025,(R (R Z3210 u122 122) u128 128),Z4037⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4080,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u20 Z992 20),Z2064,Z3325⟩,⟨Z344,(R u92 Z1315 92),(R Z2376 u106 106),Z3618⟩,⟨Z566,(R Z1603 u96 96),Z2620,Z3832⟩,⟨Z774,(R u101 (R Z1904 u69 69) 101),(R u57 Z2919 57),Z3955⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4108,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1073 85),(R u107 Z2211 107),Z3427⟩,⟨(R u65 Z446 65),(R u124 (R u92 Z1424 92) 124),(R u107 Z2413 107),Z3668⟩,⟨(R Z613 u108 108),(R u101 (R u65 Z1704 65) 101),(R u101 (R u85 Z2746 85) 101),Z3882⟩,⟨(R u32 Z796 32),(R u101 Z1941 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3977⟩⟩,⟨⟨⟨(R u20 Z155 20),Z4154,(R u20 Z155 20),(R u20 Z155 20)⟩,Z1128,Z2299,Z3510⟩,⟨Z491,(R u32 Z1501 32),Z2439,Z3756⟩,⟨Z671,(R Z1791 u43 43),Z2812,Z3911⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1998 101),Z3167,Z4004⟩⟩,⟨⟨Z247,(R u57 Z1239 57),(R u42 Z2341 42),Z3570⟩,⟨Z529,Z1545,(R (R Z2486 u108 108) u128 128),Z3787⟩,⟨Z721,(R Z1843 u52 52),Z2850,Z3933⟩,⟨(R (R Z931 u84 84) u114 114),Z2031,(R (R Z3234 u31 31) u64 64),Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4051,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u20 Z942 20),Z2046,(R (R Z3258 u123 123) u128 128)⟩,⟨Z287,(R u121 Z1265 121),(R u42 Z2346 42),Z3578⟩,⟨Z543,(R Z1552 u96 96),(R u50 Z2560 50),Z3816⟩,⟨(R Z747 u31 31),(R Z1866 u108 108),Z2858,Z3939⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4091,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1046 21),(R u42 Z2128 42),Z3337⟩,⟨Z401,Z1355,Z2386,Z3651⟩,⟨Z583,(R (R u32 (R (R Z1630 u24 24) u31 31) 32) u64 64),(R u124 (R u116 Z2681 116) 124),Z3866⟩,⟨Z782,(R u37 Z1910 37),(R u57 Z2924 57),Z3961⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4134,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1085 21),(R (R (R u107 Z2221 107) u108 108) u123 123),Z3437⟩,⟨(R u42 Z463 42),(R u21 Z1452 21),Z2418,Z3708⟩,⟨(R Z639 u5 5),(R u42 Z1727 42),Z2767,Z3895⟩,⟨Z807,(R u37 Z1961 37),(R u57 Z3106 57),Z3985⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4161,(R u20 Z160 20),(R u20 Z160 20)⟩,(R u85 Z1159 85),(R u101 Z2320 101),Z3519⟩,⟨(R Z507 u106 106),(R u32 Z1513 32),(R Z2459 u64 64),Z3762⟩,⟨Z701,(R u107 Z1809 107),Z2823,Z3917⟩,⟨(R u85 (R u65 Z873 65) 85),Z2016,(R Z3183 u58 58),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4058,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u20 Z946 20),Z2051,(R Z3263 u123 123)⟩,⟨(R Z294 u69 69),Z1288,Z2358,Z3601⟩,⟨(R u107 Z551 107),Z1596,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3825⟩,⟨Z756,(R u37 (R Z1888 u5 5) 37),(R (R (R Z2881 u24 24) u52 52) u64 64),Z3944⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4096,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1061 85),(R (R u42 Z2138 42) u58 58),Z3359⟩,⟨Z405,(R (R Z1364 u28 28) u31 31),Z2398,Z3656⟩,⟨(R Z590 u28 28),(R u37 (R u1 Z1666 1) 37),(R u37 (R u21 Z2710 21) 37),Z3875⟩,⟨(R u32 Z787 32),(R u101 Z1933 101),(R u57 Z2928 57),Z3967⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4139,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1104 85),(R u42 Z2238 42),Z3456⟩,⟨Z473,(R u85 Z1478 85),(R u107 Z2425 107),Z3715⟩,⟨Z650,Z1751,Z2793,Z3899⟩,⟨Z814,(R u101 Z1985 101),(R u57 Z3118 57),Z3991⟩⟩,⟨⟨Z174,(R u85 Z1170 85),(R u42 Z2330 42),Z3525⟩,⟨Z512,Z1519,Z2465,Z3776⟩,⟨Z709,Z1820,Z2832,Z3921⟩,⟨(R u50 (R u20 Z896 20) 50),Z2021,(R (R Z3206 u122 122) u128 128),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4063,(R u65 Z27 65),(R u65 Z27 65)⟩,Z979,Z2055,Z3321⟩,⟨Z334,(R (R Z1312 u28 28) u58 58),Z2370,Z3615⟩,⟨(R u107 Z558 107),(R Z1600 u96 96),(R Z2616 u52 52),Z3829⟩,⟨Z767,(R u101 Z1894 101),(R u116 Z2891 116),Z3949⟩⟩,⟨⟨⟨Z88,Z4102,Z88,Z88⟩,(R u85 Z1066 85),(R (R u42 Z2143 42) u58 58),Z3403⟩,⟨(R u65 Z437 65),(R u92 Z1373 92),(R u107 Z2409 107),Z3663⟩,⟨(R u92 Z599 92),(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2736 85) 101),Z3879⟩,⟨(R u32 Z793 32),(R u101 Z1937 101),(R u121 Z2941 121),Z3974⟩⟩,⟨⟨⟨(R u20 Z149 20),Z4150,(R u20 Z149 20),(R u20 Z149 20)⟩,(R u85 Z1110 85),(R u37 Z2278 37),Z3505⟩,⟨(R u42 Z479 42),(R u85 Z1493 85),Z2432,Z3742⟩,⟨(R Z668 u69 69),Z1771,(R Z2802 u114 114),Z3905⟩,⟨(R Z824 u96 96),(R u101 Z1995 101),(R u121 Z3143 121),Z3999⟩⟩,⟨⟨Z182,(R (R Z1229 u84 84) u96 96),(R u42 Z2336 42),Z3566⟩,⟨Z518,Z1536,(R Z2483 u108 108),Z3783⟩,⟨Z718,Z1840,Z2841,Z3927⟩,⟨(R u50 Z901 50),Z2028,Z3211,Z4038⟩⟩⟩,⟨⟨⟨⟨Z35,Z4085,Z35,Z35⟩,(R (R (R (R u20 Z1011 20) u24 24) u28 28) u52 52),(R u57 (R u42 Z2070 42) 57),Z3327⟩,⟨(R Z349 u69 69),(R u92 Z1325 92),(R Z2377 u106 106),Z3619⟩,⟨Z567,(R Z1604 u96 96),(R u116 Z2623 116),Z3833⟩,⟨Z775,Z1905,(R u57 Z2920 57),Z3956⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4109,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u107 Z2214 107),Z3432⟩,⟨(R u65 Z450 65),(R u124 (R u92 Z1430 92) 124),(R u107 Z2414 107),Z3670⟩,⟨Z618,Z1712,Z2753,Z3883⟩,⟨(R u32 Z797 32),Z1957,(R u57 Z3010 57),Z3979⟩⟩,⟨⟨⟨Z156,Z4155,Z156,Z156⟩,Z1129,(R u101 Z2304 101),Z3512⟩,⟨Z496,(R u32 Z1503 32),Z2444,Z3758⟩,⟨Z683,(R u107 Z1796 107),Z2813,Z3912⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1999 101),Z3178,Z4006⟩⟩,⟨⟨(R Z270 u5 5),(R u57 Z1242 57),(R u42 Z2342 42),Z3572⟩,⟨(R Z534 u43 43),Z1546,(R (R Z2487 u108 108) u128 128),Z3789⟩,⟨Z722,(R Z1844 u52 52),Z2852,Z3934⟩,⟨(R (R Z932 u84 84) u114 114),Z2034,(R (R Z3235 u31 31) u64 64),Z4045⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4052,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u20 Z943 20),Z2047,(R (R Z3259 u123 123) u128 128)⟩,⟨Z288,(R u121 Z1268 121),(R u42 Z2347 42),Z3579⟩,⟨(R u107 Z545 107),Z1591,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3820⟩,⟨(R Z748 u31 31),(R u37 Z1875 37),Z2859,Z3940⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4092,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u21 Z1050 21),(R u42 Z2130 42),Z3339⟩,⟨Z402,Z1361,Z2390,Z3652⟩,⟨(R Z586 u28 28),(R (R u32 (R (R (R Z1631 u24 24) u28 28) u31 31) 32) u64 64),(R u124 (R u116 Z2690 116) 124),Z3868⟩,⟨(R u32 Z783 32),(R u37 Z1911 37),(R u57 Z2925 57),Z3962⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4135,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1086 21),(R (R u107 Z2222 107) u123 123),Z3439⟩,⟨(R u42 Z469 42),(R u21 Z1456 21),(R u107 Z2420 107),Z3710⟩,⟨Z645,(R u50 Z1728 50),(R u50 Z2770 50),Z3896⟩,⟨Z808,(R u37 Z1969 37),(R u57 Z3111 57),Z3986⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4163,(R u20 Z161 20),(R u20 Z161 20)⟩,(R u85 Z1167 85),(R u101 Z2322 101),Z3521⟩,⟨(R Z508 u106 106),(R u32 Z1514 32),(R Z2460 u64 64),Z3763⟩,⟨Z702,(R u107 Z1811 107),Z2824,Z3918⟩,⟨(R u85 (R u65 Z875 65) 85),Z2017,(R (R Z3184 u58 58) u64 64),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4059,(R u65 Z23 65),(R u65 Z23 65)⟩,Z954,Z2052,Z3317⟩,⟨Z309,Z1305,Z2359,Z3602⟩,⟨(R u107 Z554 107),Z1597,Z2594,Z3826⟩,⟨Z762,(R u101 Z1889 101),(R (R (R Z2884 u24 24) u52 52) u64 64),Z3945⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4099,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1062 85),(R (R u42 Z2140 42) u58 58),Z3375⟩,⟨(R u1 Z408 1),(R Z1365 u28 28),Z2402,Z3658⟩,⟨(R Z591 u28 28),(R u37 (R u1 Z1672 1) 37),(R u37 (R u21 Z2716 21) 37),Z3876⟩,⟨(R u32 Z789 32),(R u101 Z1934 101),(R (R u57 Z2929 57) u58 58),Z3968⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4140,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1107 85),Z2241,Z3465⟩,⟨(R u42 Z474 42),(R u85 Z1481 85),(R u107 Z2426 107),Z3726⟩,⟨Z656,(R (R Z1762 u106 106) u114 114),Z2794,Z3901⟩,⟨Z816,(R u101 Z1986 101),(R u121 Z3132 121),Z3992⟩⟩,⟨⟨Z176,(R u85 Z1171 85),Z2332,Z3534⟩,⟨Z513,Z1525,Z2470,Z3778⟩,⟨Z710,Z1825,Z2837,Z3923⟩,⟨(R u20 Z897 20),Z2022,(R (R Z3207 u122 122) u128 128),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4064,(R u65 Z31 65),(R u65 Z31 65)⟩,Z981,Z2057,Z3322⟩,⟨Z335,(R Z1313 u58 58),Z2371,Z3616⟩,⟨Z559,(R Z1601 u96 96),(R Z2618 u52 52),Z3830⟩,⟨Z772,(R u101 Z1895 101),(R u116 Z2892 116),Z3952⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4105,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1068 85),(R u107 Z2207 107),Z3408⟩,⟨(R u65 Z441 65),(R u92 Z1375 92),Z2411,Z3665⟩,⟨(R u92 Z603 92),(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2742 85) 101),Z3880⟩,⟨(R u32 Z794 32),(R u101 Z1939 101),(R u121 Z2942 121),Z3975⟩⟩,⟨⟨⟨Z150,Z4152,Z150,Z150⟩,(R u85 Z1111 85),(R u37 Z2281 37),Z3508⟩,⟨Z480,Z1496,Z2435,Z3746⟩,⟨(R Z669 u69 69),Z1775,Z2806,Z3906⟩,⟨Z830,(R u101 Z1996 101),(R u121 Z3144 121),Z4000⟩⟩,⟨⟨Z185,(R (R Z1230 u84 84) u96 96),Z2339,Z3568⟩,⟨Z520,Z1543,(R (R Z2484 u108 108) u128 128),Z3784⟩,⟨Z719,(R Z1841 u52 52),Z2842,Z3928⟩,⟨(R u50 Z903 50),Z2029,(R Z3232 u64 64),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4086,(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R (R u20 Z1013 20) u28 28) u52 52),(R u57 (R u42 Z2074 42) 57),Z3328⟩,⟨(R Z352 u69 69),(R u92 Z1326 92),(R Z2380 u106 106),Z3620⟩,⟨Z572,(R u32 (R (R (R Z1627 u24 24) u28 28) u31 31) 32),(R u116 Z2626 116),Z3835⟩,⟨Z777,(R u37 Z1906 37),(R u57 Z2921 57),Z3957⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4110,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1076,(R (R (R u107 Z2217 107) u108 108) u123 123),Z3433⟩,⟨Z455,(R u124 (R u92 Z1436 92) 124),(R u107 Z2415 107),Z3689⟩,⟨Z619,(R u42 Z1723 42),(R u50 Z2764 50),Z3884⟩,⟨Z799,Z1958,(R u57 Z3012 57),Z3980⟩⟩,⟨⟨⟨(R u20 Z157 20),Z4158,(R u20 Z157 20),(R u20 Z157 20)⟩,(R u21 Z1142 21),(R u101 Z2307 101),Z3514⟩,⟨Z497,(R u32 Z1504 32),Z2450,Z3759⟩,⟨Z694,(R u107 Z1799 107),Z2814,Z3913⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z2000 101),(R (R Z3179 u58 58) u64 64),Z4007⟩⟩,⟨⟨Z284,(R u57 Z1245 57),Z2343,Z3574⟩,⟨(R Z538 u43 43),(R Z1547 u96 96),Z2488,Z3791⟩,⟨Z723,(R u116 Z1847 116),Z2854,Z3935⟩,⟨(R (R Z933 u84 84) u114 114),Z2042,(R (R Z3236 u31 31) u64 64),Z4046⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
