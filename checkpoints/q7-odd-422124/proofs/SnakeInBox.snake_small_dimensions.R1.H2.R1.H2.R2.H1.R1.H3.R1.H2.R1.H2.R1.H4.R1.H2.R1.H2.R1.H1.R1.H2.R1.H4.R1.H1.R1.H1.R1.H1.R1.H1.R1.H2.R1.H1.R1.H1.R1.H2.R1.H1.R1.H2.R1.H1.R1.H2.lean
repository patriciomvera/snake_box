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
private def s2751070 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 83572547584016) (lf 286725) (lf 286725)) (lf 53328528744465) (lf 1044945627757707400) (lf 1957999)) (node (node (lf 79791760533807327459983364) (lf 12214255651) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 876591) (lf 53331750363153) (lf 68727732019261)) (node (node (lf 86321931657363) (lf 138551887888456) (lf 86321931657363) (lf 86321931657363)) (lf 1387141674136010772) (lf 14832853147) (lf 3490073)) (node (lf 87421711769747) (lf 105015642808479) (lf 53332555735073) (lf 3375445))) (node (node (node (lf 1089541) (lf 139647641436176) (lf 1089541) (lf 1089541)) (lf 303139) (lf 1053962173398220994) (lf 9372026984762366017742)) (node (node (lf 95117487743109) (lf 16107044899) (lf 95117487743109) (lf 95117487743109)) (lf 7315365933) (lf 123709085556881) (lf 17114816735)) (node (node (lf 10256524826167014998022) (lf 16913358972) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 105015777091751) (lf 6510321693) (lf 3522857)) (node (lf 88521223397525) (lf 581699) (lf 6644342821) (lf 3473761))) (node (node (node (lf 13221666949) (lf 139648178307096) (lf 13221666949) (lf 13221666949)) (lf 810742502000967812) (lf 15906480269) (lf 1007715)) (node (node (lf 1187857) (lf 139650057355316) (lf 1187857) (lf 1187857)) (lf 11879702671) (lf 6241804357) (lf 3195139)) (node (lf 12282224791) (lf 8254890043) (lf 1135030266232520860) (lf 3424567)) (node (lf 1302559) (lf 109964384813188) (lf 127008828350631) (lf 3211631))) (node (node (node (lf 13356032135) (lf 10603487262) (lf 13356032135) (lf 13356032135)) (lf 127005338427527) (lf 13893165199) (lf 7986798647)) (node (node (lf 12013723795) (lf 15436636262) (lf 12013723795) (lf 12013723795)) (lf 3959857203) (lf 14899888278) (lf 3326217)) (node (lf 88520954929289) (lf 8389107741) (lf 140202833862863) (lf 3342663)) (node (lf 8191210140627843072142) (lf 1646665) (lf 1007723) (lf 3187075)))) (node (node (node (node (lf 548883) (lf 10939924496) (lf 548883) (lf 548883)) (lf 88521357631641) (lf 647235) (lf 69826572574799)) (node (node (lf 84122371432581) (lf 1335363) (lf 84122371432581) (lf 84122371432581)) (lf 1532077) (lf 101553901283135817486237712) (lf 14020088513050138345532)) (node (node (lf 99516339658901) (lf 15772418144) (lf 99516339658901) (lf 99516339658901)) (lf 846777897163571348) (lf 14698569883) (lf 3440925)) (node (lf 120407060603027) (lf 1144019321196298414) (lf 12986944728738600452128) (lf 3490133))) (node (node (node (lf 4630585349) (lf 10939990040) (lf 4630585349) (lf 4630585349)) (lf 1351843) (lf 7315529805) (lf 1974385)) (node (node (lf 112711552868493) (lf 17046683683) (lf 112711552868493) (lf 112711552868493)) (lf 11611185293) (lf 132505178546321) (lf 1148555359906676926)) (node (node (lf 10268893331) (lf 139654083887216) (lf 10268893331) (lf 10268893331)) (lf 855785096552530086) (lf 8389369933) (lf 3260715)) (node (lf 121506572230805) (lf 1630403) (lf 195719646969892) (lf 3375461))) (node (node (node (lf 1543577607) (lf 98966515908636) (lf 1543577607) (lf 1543577607)) (lf 1368103) (lf 7449747535) (lf 811059)) (node (node (lf 6493974569610265067656) (lf 123157516910646) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16040452263) (lf 5973254165) (lf 3260675)) (node (lf 18143619768341) (lf 12550824091) (lf 69825498701903) (lf 3277117)) (node (lf 10551960966121102950414) (lf 56629748359175) (lf 1044962122311188646) (lf 3375473))) (node (node (node (lf 40133315338247) (lf 10603749406) (lf 40133315338247) (lf 40133315338247)) (lf 1035923583015338118) (lf 8781650092566125265038) (lf 8523849851)) (node (node (lf 1220629) (lf 1925315) (lf 1220629) (lf 1220629)) (lf 12282405043) (lf 6510288969) (lf 3440913)) (node (lf 6789122479188201341064) (lf 139100906021045) (lf 14967070879) (lf 3457353)) (node (lf 18144022437905) (lf 12101424440460528091144) (lf 2056427) (lf 3416479)))) (node (node (node (node (lf 1335429) (lf 13087408144) (lf 1335429) (lf 1335429)) (lf 123705863954585) (lf 1695949) (lf 69826438291503)) (node (node (lf 684626317392527492) (lf 15033172003) (lf 684626317392527492) (lf 684626317392527492)) (lf 1925295) (lf 114912858284177) (lf 16980598973)) (node (node (lf 1237015) (lf 15435915366) (lf 1237015) (lf 1237015)) (lf 1499191) (lf 6510321755) (lf 3522847)) (node (lf 981871590655615122) (lf 21475328032) (lf 15101321425) (lf 3391835))) (node (node (node (lf 4630814725) (lf 13087473688) (lf 4630814725) (lf 4630814725)) (lf 1351717) (lf 7315628109) (lf 202317723713616)) (node (node (lf 87420906365063) (lf 13087703092) (lf 87420906365063) (lf 87420906365063)) (lf 15906218125) (lf 8855446076609906966672) (lf 2089185)) (node (lf 100615582834823) (lf 855784546461073558) (lf 123709890977949) (lf 3375413)) (node (lf 103914654638221) (lf 5167980613) (lf 13208400242012121219142) (lf 3506533))) (node (node (node (lf 4765048839) (lf 109961632350236) (lf 4765048839) (lf 4765048839)) (lf 3691307015) (lf 7449862223) (lf 2056403)) (node (node (lf 7674638256168252850312) (lf 131953610063926) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 8781505959783715618958) (lf 1531272257321074708) (lf 3416479)) (node (lf 48930482233353) (lf 4094124085) (lf 69825364353055) (lf 3440961)) (node (lf 105014032031895) (lf 127007486189767) (lf 132506789404873) (lf 3482023))) (node (node (node (lf 40133315338245) (lf 126454441230366) (lf 40133315338245) (lf 40133315338245)) (lf 19864535076) (lf 62128917192783) (lf 8523833403)) (node (node (lf 29139004497941) (lf 16913031292) (lf 29139004497941) (lf 29139004497941)) (lf 12282388627) (lf 1549291054346862616) (lf 3227925)) (node (lf 828750302635278472) (lf 139100905971869) (lf 17114587295) (lf 3195211)) (node (lf 53328528793617) (lf 128106595147973) (lf 7584194605) (lf 3539325)))) (node (node (node (node (lf 1597575) (lf 9664552976) (lf 1597575) (lf 1597575)) (lf 123705863938193) (lf 1794255) (lf 140203907735783)) (node (node (lf 1155085) (lf 876579) (lf 1155085) (lf 1155085)) (lf 1417261) (lf 123709085556937) (lf 1720444884832141422)) (node (node (lf 30238650343447) (lf 139653412798566) (lf 30238650343447) (lf 30238650343447)) (lf 11437512780695877238806) (lf 6241869853) (lf 3408169)) (node (lf 1286173) (lf 2621472) (lf 1013431976714698912) (lf 3318163))) (node (node (node (lf 13221568645) (lf 10201423896) (lf 13221568645) (lf 13221568645)) (lf 303109) (lf 15906513101) (lf 1007735)) (node (node (lf 113810124955783) (lf 12080472116) (lf 113810124955783) (lf 113810124955783)) (lf 7449468967) (lf 679955) (lf 1974497)) (node (lf 10671546515) (lf 12416622745) (lf 139103322218653) (lf 3506485)) (node (lf 8117288054694580748428) (lf 4899512325) (lf 13208400242012120989734) (lf 3424615))) (node (node (node (lf 11208351879) (lf 15771861020) (lf 11208351879) (lf 11208351879)) (lf 56628540137479) (lf 16040730831) (lf 1728691)) (node (node (lf 10134659219) (lf 13423370312) (lf 10134659219) (lf 10134659219)) (lf 131953275027600) (lf 14967005335) (lf 3547567)) (node (lf 10330573015638421454856) (lf 4094074909) (lf 140202833862875) (lf 3547567)) (node (lf 7010483411371519295630) (lf 15503843527) (lf 1925227) (lf 3391859))) (node (node (node (lf 1677860873) (lf 138549069316126) (lf 1677860873) (lf 1677860873)) (lf 19864518664) (lf 62128917192781) (lf 17114816731)) (node (node (lf 3556974613) (lf 126457259802696) (lf 3556974613) (lf 3556974613)) (lf 1387141674136125476) (lf 8255152219) (lf 3375385)) (node (lf 50029859676187) (lf 1135011022429847708) (lf 53332690051153) (lf 3342667)) (node (lf 2214830097) (lf 128106595147913) (lf 8389500973) (lf 3441023))))) (node (node (node (node (node (lf 548869) (lf 85771570872336) (lf 548869) (lf 548869)) (lf 6509830169) (lf 1044949476249747592) (lf 69826572574823)) (node (node (lf 84122371432583) (lf 12215148598) (lf 84122371432583) (lf 84122371432583)) (lf 10994736881380318609442) (lf 62127843385361) (lf 1711436586065690716)) (node (node (lf 99516071190675) (lf 139651399532616) (lf 99516071190675) (lf 99516071190675)) (lf 101716973740197) (lf 14967070931) (lf 3522841)) (node (lf 102815008792731) (lf 140200551833775) (lf 12986944728738600517712) (lf 3391829))) (node (node (node (lf 872488965) (lf 85772107743256) (lf 872488965) (lf 872488965)) (lf 319523) (lf 1679437) (lf 9372026984762366017710)) (node (node (lf 112709673787525) (lf 16107462768) (lf 112709673787525) (lf 112709673787525)) (lf 11068532865973856010252) (lf 132505178579089) (lf 17114816703)) (node (node (lf 10256632915856606773254) (lf 17046683755) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 101717107859607) (lf 68725987057741) (lf 3162411)) (node (lf 88521223397517) (lf 680003) (lf 7315431461) (lf 3490145))) (node (node (node (lf 13221798021) (lf 86871887822876) (lf 13221798021) (lf 13221798021)) (lf 98967590576290) (lf 8707854109071898083468) (lf 1007699)) (node (node (lf 10035389081661512712200) (lf 12214362166) (lf 10035389081661512712200) (lf 10035389081661512712200)) (lf 16040468655) (lf 5570600981) (lf 3219847)) (node (lf 12282159239) (lf 12819341499) (lf 1826911) (lf 3473719)) (node (lf 10551681742394114621454) (lf 112163408068740) (lf 131407143297191) (lf 3244399))) (node (node (node (lf 7305658333200028598407) (lf 10940039198) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 127005875298439) (lf 16040845519) (lf 1908921)) (node (node (lf 12013756563) (lf 876611) (lf 12013756563) (lf 12013756563)) (lf 3557187603) (lf 14094483606) (lf 3178765)) (node (lf 101715631349911) (lf 68723570810909) (lf 123710025097375) (lf 3375433)) (node (lf 8191210140077751713934) (lf 48933703852041) (lf 1941739) (lf 3219847)))) (node (node (node (node (lf 9518817198302440767492) (lf 98965710602256) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 88521357631633) (lf 745551) (lf 69826572574767)) (node (node (lf 110510650499205) (lf 1597603) (lf 110510650499205) (lf 110510650499205)) (lf 1925293) (lf 101553901350691461298487312) (lf 1711436585126035516)) (node (node (lf 99516071190661) (lf 131956428636256) (lf 99516071190661) (lf 99516071190661)) (lf 828761849185206420) (lf 16846119067) (lf 3522845)) (node (lf 120409073885339) (lf 1144019321196298398) (lf 12986944728738332016672) (lf 3539285))) (node (node (node (lf 2483134469) (lf 98966247473176) (lf 2483134469) (lf 2483134469)) (lf 1368227) (lf 6241755205) (lf 62129856946257)) (node (node (lf 112710479093893) (lf 17046986878) (lf 112710479093893) (lf 112710479093893)) (lf 15906218149) (lf 132506252353681) (lf 2089213)) (node (node (lf 87421443301511) (lf 139654889193596) (lf 87421443301511) (lf 87421443301511)) (lf 855785096552530070) (lf 6241755165) (lf 3309867)) (node (lf 88521223348365) (lf 1728707) (lf 195720318058532) (lf 3391845))) (node (node (node (lf 4764803079) (lf 100066027552796) (lf 4764803079) (lf 4764803079)) (lf 3691372583) (lf 5436465167) (lf 679987)) (node (node (lf 7674566190327676371080) (lf 126456051843126) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12819226767) (lf 6241689621) (lf 3293443)) (node (lf 13745439023113) (lf 16845856923) (lf 53332689936415) (lf 3350935)) (node (lf 122606352326811) (lf 12027628456416746422278) (lf 1071984270166769830) (lf 3408241))) (node (node (node (lf 1677795335) (lf 13087522846) (lf 1677795335) (lf 1677795335)) (lf 1035927981061849222) (lf 1712209) (lf 8389615707)) (node (node (lf 29138736029715) (lf 16107044931) (lf 29138736029715) (lf 29138736029715)) (lf 12550840499) (lf 6510288921) (lf 3457297)) (node (lf 720660063086346376) (lf 139100906021021) (lf 140202699612319) (lf 3490121)) (node (lf 2214846489) (lf 12101460469257547055112) (lf 1941613) (lf 3441021)))) (node (node (node (node (lf 1597573) (lf 109960827043856) (lf 1597573) (lf 1597573)) (lf 123705863954577) (lf 1679555) (lf 69826438094895)) (node (node (lf 900799099506311300) (lf 15033720928) (lf 900799099506311300) (lf 900799099506311300)) (lf 1532067) (lf 132506252353743) (lf 1139548160517701820)) (node (node (lf 17044108140563) (lf 15772467302) (lf 17044108140563) (lf 17044108140563)) (lf 1396146124410372118) (lf 68725987057755) (lf 3211553)) (node (lf 981886983952629915) (lf 2621500) (lf 15101321377) (lf 3178845))) (node (node (node (lf 9463472261) (lf 109961363914776) (lf 9463472261) (lf 9463472261)) (lf 368677) (lf 7315496973) (lf 202317723697232)) (node (node (lf 96217938927759) (lf 109963242962996) (lf 96217938927759) (lf 96217938927759)) (lf 8707709976289488437388) (lf 8855446076609906933904) (lf 17114734817)) (node (lf 10268893319) (lf 101717107974297) (lf 139103053766813) (lf 3391797)) (node (lf 121506840682637) (lf 5167980613) (lf 13208400242012121219110) (lf 3539301))) (node (node (node (lf 10134560903) (lf 123155772080156) (lf 10134560903) (lf 10134560903)) (lf 6912663591) (lf 7449731087) (lf 2056371)) (node (node (lf 7674638256168252833928) (lf 138550679928886) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030849681) (lf 1531274456344330260) (lf 3449251)) (node (lf 10330320810210796666888) (lf 4094124061) (lf 12913153249393756454942) (lf 3473729)) (node (lf 122606218076311) (lf 15503794375) (lf 15638257865) (lf 3506545))) (node (node (node (lf 1677795333) (lf 10604077086) (lf 1677795333) (lf 1677795333)) (lf 162730271342600) (lf 53331750412305) (lf 17114833147)) (node (node (lf 1946361877) (lf 17046683715) (lf 1946361877) (lf 1946361877)) (lf 6863008549520194945170) (lf 1794139) (lf 3227927)) (node (lf 828750302635262088) (lf 139100905906333) (lf 140202699514015) (lf 3244363)) (node (lf 6509830175) (lf 110514274869385) (lf 68727060930637) (lf 3359103)))) (node (node (node (node (lf 1335443) (lf 15771762704) (lf 1335443) (lf 1335443)) (lf 123705863905425) (lf 1925327) (lf 132507192058063)) (node (node (lf 9887797121270329483268) (lf 1925155) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 4094009381) (lf 132505178579145) (lf 1720444884832141406)) (node (node (lf 30238247673863) (lf 16107044971) (lf 30238247673863) (lf 30238247673863)) (lf 1396180759362191382) (lf 68725718605853) (lf 3424553)) (node (lf 51131384602653) (lf 21475328032) (lf 1859683) (lf 3375457))) (node (node (node (lf 11074117765) (lf 15771828248) (lf 11074117765) (lf 11074117765)) (lf 3557138469) (lf 14027432077) (lf 974947)) (node (node (lf 927828394321764486) (lf 15772057652) (lf 927828394321764486) (lf 927828394321764486)) (lf 7449468943) (lf 1794259) (lf 139654890127584)) (node (lf 12282159251) (lf 101717040857240) (lf 139103053652125) (lf 3522869)) (node (lf 8117414157133615939732) (lf 630853) (lf 108203214782563297027211302) (lf 3457383))) (node (node (node (lf 13355835527) (lf 131951865233436) (lf 13355835527) (lf 13355835527)) (lf 88859811120685952352403462) (lf 14027448463) (lf 137454121795762)) (node (node (lf 10403094675) (lf 15033172035) (lf 10403094675) (lf 10403094675)) (lf 131953275011216) (lf 14161600663) (lf 3383707)) (node (lf 10330573015638421438472) (lf 8389107765) (lf 15101321423) (lf 3211591)) (node (lf 8191075032088930599054) (lf 13893165191) (lf 893035) (lf 3424627))) (node (node (node (lf 40133852274697) (lf 139648580960286) (lf 40133852274697) (lf 40133852274697)) (lf 368675) (lf 53331750395921) (lf 17114816699)) (node (node (lf 3557007381) (lf 13422649416) (lf 3557007381) (lf 3557007381)) (lf 1387141674136125460) (lf 8255168603) (lf 3408153)) (node (lf 10404224882845128286226) (lf 105015911309471) (lf 53332690051105) (lf 3178833)) (node (lf 53328528777233) (lf 128107132035269) (lf 139104127393965) (lf 3473791))))) (node (node (node (node (node (lf 548871) (lf 86871082516496) (lf 548871) (lf 548871)) (lf 6509830161) (lf 1044949476249731208) (lf 62129856897103)) (node (node (lf 110510650499207) (lf 548899) (lf 110510650499207) (lf 110510650499207)) (lf 1433773) (lf 62128917192721) (lf 1711436586065690684)) (node (node (lf 99516339626131) (lf 126458870415456) (lf 99516339626131) (lf 99516339626131)) (lf 103916265447589) (lf 16846151899) (lf 3277083)) (node (lf 120407194837147) (lf 140200551833759) (lf 106389051217826615441096736) (lf 3424597))) (node (node (node (lf 1409359877) (lf 86871619387416) (lf 1409359877) (lf 1409359877)) (lf 417827) (lf 5436448837) (lf 8855513644349823500462)) (node (node (lf 95118293082253) (lf 16912449571) (lf 95118293082253) (lf 95118293082253)) (lf 11879686309) (lf 132506252353737) (lf 17114718431)) (node (node (lf 87421443301523) (lf 17047576702) (lf 87421443301523) (lf 87421443301523)) (lf 105015642841255) (lf 53332555702301) (lf 3195179)) (node (lf 103914654638235) (lf 811075) (lf 195720318304324) (lf 3514795))) (node (node (node (lf 7231862348606289805445) (lf 10469269532) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 94569074278532) (lf 5436465223) (lf 1007667)) (node (node (lf 114909770817679) (lf 13087719478) (lf 114909770817679) (lf 114909770817679)) (lf 12819226791) (lf 6241853509) (lf 3227907)) (node (lf 6715326495144419672198) (lf 12685107355) (lf 69825498701915) (lf 3506487)) (node (lf 10551960966121102983190) (lf 1630279) (lf 1071984270166999238) (lf 3285391))) (node (node (node (lf 1122313) (lf 98966650126366) (lf 1122313) (lf 1122313)) (lf 819750800901554310) (lf 14966972559) (lf 1900728)) (node (node (lf 14161240211) (lf 1925187) (lf 14161240211) (lf 14161240211)) (lf 3959873587) (lf 14899789974) (lf 3244301)) (node (lf 101715094462601) (lf 95509714816837451367415836) (lf 140202833862815) (lf 3408201)) (node (lf 1318945) (lf 12101460473106039095364) (lf 1958123) (lf 3375485)))) (node (node (node (node (lf 1106053) (lf 100065222246416) (lf 1106053) (lf 1106053)) (lf 123705863954589) (lf 745539) (lf 62129856700463)) (node (node (lf 110511187370117) (lf 13422362659) (lf 110511187370117) (lf 110511187370117)) (lf 1433763) (lf 123709085573321) (lf 16980599021)) (node (node (lf 99516339626117) (lf 138553498501216) (lf 99516339626117) (lf 99516339626117)) (lf 846776247694688404) (lf 9224371956933029675162) (lf 3359007)) (node (lf 102815008776339) (lf 1144019321196232862) (lf 12986944727638820388896) (lf 3211609))) (node (node (node (lf 2483200005) (lf 100065759117336) (lf 2483200005) (lf 2483200005)) (lf 1466531) (lf 7315497029) (lf 1657386792662171728)) (node (node (lf 112711552835717) (lf 100067638165556) (lf 112711552835717) (lf 112711552835717)) (lf 12684992653) (lf 8855446076609906966728) (lf 17114833137)) (node (lf 100615985504407) (lf 828762948696850582) (lf 8389369885) (lf 3326251)) (node (lf 103914654638229) (lf 1859779) (lf 1892455) (lf 3424613))) (node (node (node (lf 2617434119) (lf 10469531676) (lf 2617434119) (lf 2617434119)) (lf 3154436103) (lf 6375989319) (lf 13651140118577370775602)) (node (node (lf 7674638247921714299016) (lf 12214689846) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16040583343) (lf 1531274456747098180) (lf 3326211)) (node (lf 48930482233367) (lf 9224227824150620029082) (lf 69825498701855) (lf 3375425)) (node (lf 122606352326807) (lf 12027736546106338197510) (lf 1071983720075411622) (lf 3441009))) (node (node (node (lf 40133852209159) (lf 109961766567966) (lf 40133852209159) (lf 40133852209159)) (lf 2617548809) (lf 53331750412361) (lf 8389615675)) (node (node (lf 1677893651) (lf 16107724912) (lf 1677893651) (lf 1677893651)) (lf 12148170899) (lf 5973286937) (lf 3490065)) (node (lf 828750302635278484) (lf 103915996946589) (lf 17114587343) (lf 3539273)) (node (lf 53328528793625) (lf 12101460473106039095304) (lf 8389533805) (lf 3473789)))) (node (node (node (node (lf 1204359) (lf 123154966773776) (lf 1204359) (lf 1204359)) (lf 88521223381137) (lf 1794253) (lf 110620845065368920025317422)) (node (node (lf 900803497552822404) (lf 15435874339) (lf 900803497552822404) (lf 900803497552822404)) (lf 1925307) (lf 123709085573265) (lf 2089087)) (node (node (lf 30238247673875) (lf 131956831289446) (lf 30238247673875) (lf 30238247673875)) (lf 1396180759362289702) (lf 53332555816989) (lf 3309863)) (node (lf 981886983818403986) (lf 21475328032) (lf 15101305041) (lf 3277149))) (node (node (node (lf 10000343173) (lf 123155503644696) (lf 10000343173) (lf 10000343173)) (lf 3557072901) (lf 14027432133) (lf 16175194321)) (node (node (lf 113810124972175) (lf 123157382692916) (lf 113810124972175) (lf 113810124972175)) (lf 1433647) (lf 1728595) (lf 2072817)) (node (lf 12282175639) (lf 12416639157) (lf 139103322218701) (lf 3424565)) (node (lf 103914386137229) (lf 598085) (lf 13208364209366475784230) (lf 3359079))) (node (node (node (lf 11208302727) (lf 126454307012636) (lf 11208302727) (lf 11208302727)) (lf 6912532487) (lf 14027448519) (lf 1859795)) (node (node (lf 1543675923) (lf 139650191573046) (lf 1543675923) (lf 1543675923)) (lf 132503030833297) (lf 1531274456746983444) (lf 3482023)) (node (lf 10330573015638421454868) (lf 8389107771) (lf 12913288357382577569822) (lf 3506497)) (node (lf 122606218043535) (lf 13490512007) (lf 16175145161) (lf 3539313))) (node (node (node (lf 40133852209157) (lf 15771877406) (lf 40133852209157) (lf 40133852209157)) (lf 162730271342600) (lf 53331750395977) (lf 16980599003)) (node (node (lf 29138736029701) (lf 17047249022) (lf 29138736029701) (lf 29138736029701)) (lf 1482805) (lf 6376104027) (lf 3277079)) (node (lf 1269787) (lf 851282596235411612) (lf 9371954918371161129118) (lf 3260747)) (node (lf 2214830105) (lf 128107132035271) (lf 68727060930605) (lf 3383707)))) (node (node (node (node (lf 1597587) (lf 131951059927056) (lf 1597587) (lf 1597587)) (lf 1008894837821505680) (lf 1794243) (lf 140203773452495)) (node (node (lf 9887797121271134789636) (lf 1335403) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 3020201997) (lf 114912724066449) (lf 1720444884832075870)) (node (node (lf 30238650327059) (lf 16108052592) (lf 30238650327059) (lf 30238650327059)) (lf 11437512780695877238806) (lf 6510321741) (lf 3457321)) (node (lf 85837127663781805736280084) (lf 1597507) (lf 843875) (lf 3408225))) (node (node (node (lf 13221601413) (lf 131951596797976) (lf 13221601413) (lf 13221601413)) (lf 3557072901) (lf 13758931085) (lf 974931)) (node (node (lf 927837190414786694) (lf 131953475846196) (lf 927837190414786694) (lf 927837190414786694)) (lf 11879702695) (lf 1728659) (lf 3162371)) (node (lf 100615985488007) (lf 1531963) (lf 1135030266232520908) (lf 3359031)) (node (lf 8117414157133615939724) (lf 565253) (lf 128108608643239) (lf 3506535))) (node (node (node (lf 11208417415) (lf 138548935098396) (lf 11208417415) (lf 11208417415)) (lf 100617059360903) (lf 14966972615) (lf 8523800679)) (node (node (lf 12013707411) (lf 15033983072) (lf 12013707411) (lf 12013707411)) (lf 1466419) (lf 14966907031) (lf 3178761)) (node (lf 88520954929301) (lf 4094009373) (lf 17114603743) (lf 3227975)) (node (lf 8191210140627843104918) (lf 15503777927) (lf 909419) (lf 3252619))) (node (node (node (lf 4899086345) (lf 12080021539) (lf 4899086345) (lf 4899086345)) (lf 483373) (lf 62127843418129) (lf 9372081034554964132026)) (node (node (lf 3556941829) (lf 15772221512) (lf 3556941829) (lf 3556941829)) (lf 1387137825643986964) (lf 104576584825608357357961242) (lf 3424537)) (node (lf 10404369013426366930962) (lf 140200551866551) (lf 53332690018337) (lf 3293521)) (node (lf 6509830173) (lf 1044949476249747652) (lf 1080994218401956012) (lf 3506559))))) (node (node (node (node (node (lf 286739) (lf 9663963152) (lf 286739) (lf 286739)) (lf 87046200935750735069642768) (lf 745549) (lf 62129856897071)) (node (node (lf 110511187370119) (lf 1597475) (lf 110511187370119) (lf 110511187370119)) (lf 1417379) (lf 101553310987325458780586000) (lf 1711436586065559612)) (node (node (lf 86321931657349) (lf 15033262176) (lf 86321931657349) (lf 86321931657349)) (lf 846777897163571364) (lf 14967070875) (lf 3293467)) (node (lf 102814874558611) (lf 140200551768223) (lf 12986944728738600517664) (lf 3473749))) (node (node (node (lf 2483101701) (lf 10200834072) (lf 2483101701) (lf 2483101701)) (lf 811043) (lf 6241787981) (lf 9372026984762365821102)) (node (node (lf 112710479126669) (lf 16912769148) (lf 112710479126669) (lf 112710479126669)) (lf 12684992677) (lf 123709085524113) (lf 17114587327)) (node (node (lf 100615582834835) (lf 138554572243056) (lf 100615582834835) (lf 100615582834835)) (lf 100617327796375) (lf 68725987057693) (lf 3244331)) (node (lf 121506840682651) (lf 1614019) (lf 195720318304292) (lf 3539297))) (node (node (node (lf 1105927) (lf 10940022812) (lf 1105927) (lf 1105927)) (lf 98967120789636) (lf 6376005711) (lf 811091)) (node (node (lf 114910844559503) (lf 109963377180726) (lf 114910844559503) (lf 114910844559503)) (lf 11745419407) (lf 6241853461) (lf 3252619)) (node (lf 1253401) (lf 12819325083) (lf 53332690034719) (lf 3522871)) (node (lf 10551960966121102983182) (lf 56630151028807) (lf 1071984270166999206) (lf 3342703))) (node (node (node (lf 1140924423) (lf 100066161770526) (lf 1140924423) (lf 1140924423)) (lf 1035927981531652258) (lf 16040714383) (lf 2056315)) (node (node (lf 7748434236364146507923) (lf 1597547) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3691405331) (lf 122059885166742) (lf 3211535)) (node (lf 88520954912905) (lf 103916399665309) (lf 17114587355) (lf 3424585)) (node (lf 2214846493) (lf 99135164195684672269221896) (lf 1925347) (lf 3391869)))) (node (node (node (node (lf 1204357) (lf 9664225296) (lf 1204357) (lf 1204357)) (lf 88521357598865) (lf 12175328519692063703106) (lf 69826438291535)) (node (node (lf 110511187435657) (lf 13423108168) (lf 110511187435657) (lf 110511187435657)) (lf 1532079) (lf 132505178595529) (lf 16980599005)) (node (node (lf 702645114753925252) (lf 139653010145376) (lf 702645114753925252) (lf 702645114753925252)) (lf 846777897163456660) (lf 1810525) (lf 3490079)) (node (lf 120407194820755) (lf 1144019320927797406) (lf 15101321437) (lf 3359067))) (node (node (node (lf 4630683653) (lf 10201096216) (lf 4630683653) (lf 4630683653)) (lf 1859747) (lf 5167947789) (lf 202317723713644)) (node (node (lf 9961593105863934074886) (lf 12080144436) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 15906349229) (lf 8855378520966094717072) (lf 2089201)) (node (lf 10671562903) (lf 855785096552431766) (lf 105181121531399715726917660) (lf 3522861)) (node (lf 121506840682645) (lf 1613893) (lf 61029808136231) (lf 3457381))) (node (node (node (lf 4764917767) (lf 13087506460) (lf 4764917767) (lf 4764917767)) (lf 6912598055) (lf 7449731143) (lf 2056419)) (node (node (lf 7674638256168252850316) (lf 15772074038) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16040452239) (lf 1531274456747098132) (lf 3350935)) (node (lf 48929945346057) (lf 1548349) (lf 69825364451359) (lf 3408193)) (node (lf 122608365609119) (lf 13893181639) (lf 16175145191) (lf 3457393))) (node (node (node (lf 4899020807) (lf 123155906297886) (lf 4899020807) (lf 4899020807)) (lf 162730271342600) (lf 62127843434569) (lf 8523833435)) (node (node (lf 3556941843) (lf 16912449603) (lf 3556941843) (lf 3556941843)) (lf 12550856883) (lf 53332287234073) (lf 3178773)) (node (lf 828746454143238280) (lf 139100905971885) (lf 14966972575) (lf 3162443)) (node (lf 2214846481) (lf 12101460473106039078920) (lf 7584194637) (lf 3506557)))) (node (node (node (node (lf 1335431) (lf 126453501706256) (lf 1335431) (lf 1335431)) (lf 123705863938201) (lf 1695939) (lf 110621361574202983892762670)) (node (node (lf 900803498022609030) (lf 15436374118) (lf 900803498022609030) (lf 900803498022609030)) (lf 1053944579064430754) (lf 132505178595473) (lf 14093884496544902529118)) (node (node (lf 17044108140551) (lf 138553901154406) (lf 17044108140551) (lf 17044108140551)) (lf 1396180759362289686) (lf 8389369947) (lf 3375401)) (node (lf 981886983952621714) (lf 21475328032) (lf 15101206689) (lf 3211615))) (node (node (node (lf 11074084997) (lf 126454038577176) (lf 11074084997) (lf 11074084997)) (lf 434213) (lf 14832771277) (lf 8892402629997261095088)) (node (node (lf 113811198713999) (lf 126455917625396) (lf 113811198713999) (lf 113811198713999)) (lf 3154436111) (lf 745555) (lf 2072801)) (node (lf 100615985488019) (lf 12416639129) (lf 123709890863261) (lf 3473717)) (node (lf 6936696433977169445004) (lf 4899512325) (lf 13208400238163494748198) (lf 3408231))) (node (node (node (lf 13355786375) (lf 10469859356) (lf 13355786375) (lf 13355786375)) (lf 56628540203047) (lf 14966989007) (lf 1859763)) (node (node (lf 1812127763) (lf 13422362691) (lf 1812127763) (lf 1812127763)) (lf 131953275027628) (lf 14967005383) (lf 3514795)) (node (lf 10330573011789929414664) (lf 4094074925) (lf 15101321435) (lf 3522881)) (node (lf 122608365592719) (lf 127007083520135) (lf 131957033582792) (lf 3359091))) (node (node (node (lf 4899020805) (lf 131951999451166) (lf 4899020805) (lf 4899020805)) (lf 19864535048) (lf 62127843418185) (lf 16980598971)) (node (node (lf 1677893637) (lf 123158724870216) (lf 1677893637) (lf 1677893637)) (lf 33538661720085) (lf 6241869907) (lf 3326231)) (node (lf 32437673631771) (lf 1135011022429913260) (lf 1843297) (lf 3293515)) (node (lf 53328528777241) (lf 114912455614601) (lf 8389501005) (lf 3408255)))) (node (node (node (node (lf 873787397950718084) (lf 138548129792016) (lf 873787397950718084) (lf 873787397950718084)) (lf 1335331) (lf 1925339) (lf 140203773255855)) (node (node (lf 86321394720901) (lf 1925283) (lf 86321394720901) (lf 86321394720901)) (lf 7315234853) (lf 132506252353741) (lf 1720444884563640414)) (node (node (lf 30238650327047) (lf 16912449643) (lf 30238650327047) (lf 30238650327047)) (lf 101717107957927) (lf 8389402717) (lf 3506473)) (node (lf 85837127663781805736230924) (lf 565315) (lf 1053968771877191842) (lf 3440993))) (node (node (node (lf 11074183301) (lf 138548666662936) (lf 11074183301) (lf 11074183301)) (lf 99517413499013) (lf 14832738445) (lf 974899)) (node (node (lf 927837191354310790) (lf 138550545711156) (lf 927837191354310790) (lf 927837191354310790)) (lf 12819243183) (lf 14698569875) (lf 3187075)) (node (lf 10671546503) (lf 4094124083) (lf 1008927827197264028) (lf 3408183)) (node (lf 8117414157133615890572) (lf 112713432342661) (lf 128108608413863) (lf 3539303))) (node (node (node (lf 13355901063) (lf 139648446742556) (lf 13355901063) (lf 13355901063)) (lf 127005875364007) (lf 16040714439) (lf 8523800631)) (node (node (lf 10403111059) (lf 15435874371) (lf 10403111059) (lf 10403111059)) (lf 3691421747) (lf 14899888326) (lf 3227913)) (node (lf 101715094462613) (lf 8389107757) (lf 15101321375) (lf 3293511)) (node (lf 8191210140627843104910) (lf 8486430125394151096454) (lf 876643) (lf 3449251))) (node (node (node (lf 4899151881) (lf 12080930868) (lf 4899151881) (lf 4899151881)) (lf 876589) (lf 62128917192777) (lf 2072701)) (node (node (lf 83417800140907063963435012) (lf 131954818023496) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11363464594523139899412) (lf 14967087323) (lf 3473689)) (node (lf 10404369013426501148690) (lf 140200551866527) (lf 53332689952801) (lf 3342673)) (node (lf 2214797329) (lf 936859236700815496) (lf 9298240007368015970476) (lf 3539327))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24b60418089003d 0x1bf4497c7df0f3d 0x8fc1b6830e9263 0xba41954933821a) (w 0x24de334869a926b 0x42412049398cbe 0x190c2664241820e 0x1fac3c3893b8d06)) (q (w 0x1eb43d786d30daa 0x24f62f683b50b56 0x24fe31e86430d35 0x1f2c4a0c7e90f55) (w 0x251607c82fa9287 0x15b426f494785be 0x252e3fa873c9293 0x55418b894d8df2))) (q (q (w 0x254607c894f85be 0x1f9a4a9c54d1271 0x255e3ce89558fd2 0x256603580730015) (w 0x10824adc24b0629 0x6dc0dd843f09fe 0x257e301869892bb 0x6fc4b0c345032d)) (q (w 0x191418b49638372 0x4bc27049658d36 0x25a63fa87f292cf 0x1a1c34d896b8fca) (w 0x60408281b692db 0x156c1e784e492df 0x7d4079815292e3 0x25d64aa87ca92e7)))) (q (q (q (w 0x16c24bbc62d0d06 0x1fd43c049798b3a 0x1cd43ef870892f7 0x25fe3f4874e92fb) (w 0x1e6a4c0c7e30ee1 0x26163f989838fea 0x1f5c32649878b16 0x1aac48647d78db6)) (q (w 0x1f7c39a4989921e 0x26364a587309317 0xcaa4c7c6470b51 0x1fa43c14991870a) (w 0xbfa4cac79d1327 0x1e8a17fc19f12fa 0x26663aa89978f4a 0x25fc399499b8b16))) (q (q (w 0x16224cfc391133b 0x138a4d0c7fd132e 0x1f7c3c249a387a6 0x67c2698709134b) (w 0x26a62af84e0934f 0x15c44d5c3d509c9 0x26be3fa874c935b 0x1d324d8c7f50fc9)) (q (w 0x8240ec49b39296 0x1d444c58300936b 0x21921c8c391136f 0x76a4dcc2090212) (w 0x1cf418a49bb8412 0x26fe2f58692937b 0x24044e0c6ab1205 0x27163fa87c89387))))) (q (q (q (q (w 0x272631889c78f6a 0x1f2a4e5c9b30731 0x250c31949cd8fd2 0x1cac3cc8776939f) (w 0xc224e8c283081e 0xf5400f49d385da 0xa0c367872c93ab 0x275e32485a88e5b)) (q (w 0x24e24b3c57112cd 0x1bca4ecc589130a 0x26641cc46f38fba 0x100a4eec58b13b7) (w 0x1bda21ac401086a 0xa9414b46f78d9e 0x27863f4873293bf 0xbf43c487a50e71))) (q (q (w 0x279616f89e389a2 0x279e3d787d10f0d 0x16324f4c5a909a2 0xf5427149eb932a) (w 0x27be1b8830893db 0x1fca1bec37d052d 0x27c61cc89af935e 0x1e224f9c9eb09a9)) (q (w 0x147c41f49f58f4a 0x27561d489d493ef 0x27e610b820910dd 0x1ed24fdc55f09c9) (w 0x27fe3d489fd8fea 0xcb2500c66f0d35 0xb741964a038cb2 0x281e2998420940b)))) (q (q (q (w 0xa0a504c64b09a1 0x27143f9472b8e56 0x1432505c699138b 0x257a0c4c4bf0312) (w 0x7a25fc65d135e 0x4a4435c86310d6 0x220a506c12f0266 0x283e115822d065a)) (q (w 0xe524f7c2e913dd 0x1aac4804a119366 0x28564c587ea9427 0x1a1a50bc7df0fd5) (w 0x286e1808a19942a 0xbea50ec2370721 0x23c0b54a1f933a 0x7ee0fd85889443))) (q (q (w 0x22ca511c4e91201 0x1a8433e4a2589d2 0x289e148828f0a0a 0x1ccc514c23705f1) (w 0xe64515c74f0da2 0x24b60c0892c945b 0x21b4068812f03b2 0x20ca517c81310a2)) (q (w 0x252c3f24a3189d2 0x259c32886a89467 0x28cc18a4a358ae2 0x28ce334865f0d0e) (w 0x21b451bc1f31459 0xd6c5198903146a 0x20cc28f8339144a 0x20ca51cc4e91446)))))) (q (q (q (q (q (w 0x28ee2748a250672 0x28f642086af1079 0xb1451c82df1475 0x924115831104ca) (w 0xcd44164a3980c2 0xce44564a3b9056 0x231a51dca3b066e 0x28e42748833066e)) (q (w 0x28fe27488c69473 0x199c29d84390d25 0x2144517869b095a 0x7f40f9857d069e) (w 0xe641c981e5040a 0x1b6c369874d0ff2 0x197c18a873d0e82 0x92411585771206))) (q (q (w 0x28be11b82708afb 0x28fc16f84e90af9 0xb1c16282bd144a 0x8ac19b833904ca) (w 0x1a6a2bec6b50d56 0x19142708a418a86 0x1fcc18d83150222 0xe643a686db0e7a)) (q (w 0x15f45184a438cbe 0x199403083a91472 0x41c080801e8afb 0xf4c1ec857c9473) (w 0x15f62df85c309d6 0x291632f8a110629 0xe54523c97f0fcd 0x292e1ad8a329493)))) (q (q (q (w 0x1ccc526c7e90e31 0x8dc17c8271149f 0x294e083817294a3 0x295638d87df0ea1) (w 0x291250cca1905f1 0xbea52bc35903fa 0x7844124a598c96 0x18ca52dc11103ca)) (q (w 0x297e23f8a5d8bda 0x1f02530c1f31049 0x298e30a840f1302 0x297a532c23104e1) (w 0x297e3a986d50f9e 0x79441183590735 0xe62533c1e10416 0x299c4128a6983e6))) (q (q (w 0x1b4c38d8a2e94cf 0x1f7c3b34a6b8ea2 0xfb4537c79f14db 0x1f4539c58b14e3) (w 0x1f7c3a04a75840a 0xc5453cc7f914ef 0x1f44004a7b8d36 0x29fe3ee86c494fb)) (q (w 0xa5a540c00b0e4e 0x1f7c38d4a8386de 0xda61b48a82950b 0x103c0058a7f0ee5) (w 0x39c1a5867c94ff 0x1a1a541c2ed0cb6 0x260c39e495792ae 0x2a1e16f82f89307))))) (q (q (q (q (w 0xc2a544c6410b4d 0x17b451e4a8b85d2 0x28f6343868b0cd2 0x2a363c187e90ec9) (w 0x299a547c2bd05b1 0xc9c174882b14d6 0x2a3c1328327864a 0x184124822b057a)) (q (w 0x12ec33a865b0d6a 0x9241934a678b82 0x1940f280d0864f 0x1c5c3a682770732) (w 0x197c18a873d0db6 0xb741248327105a 0x14340c28822864f 0x1e7c2c6850f0a42))) (q (q (w 0x15343b388250da6 0x81403e8a7507da 0xf1453383271002 0x11fc35588410afa) (w 0x19d432d86b5107a 0x20ec1ec84210976 0x1432193c5c10752 0xf92533c1850a66)) (q (w 0x1b4c3b38a6b876a 0xb7c18a4a8f8f3e 0x208c05380ca9523 0x8140fe80651002) (w 0x1c7c1cc827703ca 0x1dac36986d70ea2 0xc9c1da83e50ece 0x11fc2be8249078a)))) (q (q (q (w 0x2092193c6b5107a 0x794105858b0a9a 0x2a5632f8a909527 0x20ac14b825f105a) (w 0x6fc1b8836b06e6 0x3a429088231526 0x1e0c3cf84d1099a 0x1b6c36886d30e7a)) (q (w 0xf943b187650ece 0x12b421b843b076a 0x15dc1e283270966 0x20ec2be82490456) (w 0x1aac42083d907c2 0xc9e35a883d08fe 0xdae1b58373052d 0x3a42908823037e))) (q (q (w 0x1b443c184d1099a 0x3141da83e50eca 0x15dc25684370876 0x20f423f83e11076) (w 0xdce29d8a06818b 0x7c2fd80410885 0x60c06d8421052e 0xdac0df81bd030a)) (q (w 0x19d40c444b386e6 0x29c04f8421003e 0x16320c4c3730966 0x14840fe8a07951e) (w 0x20f423f83c5151f 0x208c10581889527 0x2f405f80c51526 0xf141d48327058e))))))) (q (q (q (q (q (q (w 0x20ec2be80610456 0xaca062c6b507b2 0x36c14b801f007e 0x1a4c0df81bd0cee) (w 0x12b421c843b018e 0x2f405f836b0312 0x31e1b9822b058e 0x1eac193c2370b51)) (q (w 0x4343b2882b0da2 0x6f406d801f07ca 0x12b421d83b5037e 0xea41b983e1078a) (w 0x1a6a21dc83b06d6 0x15342c58a93930a 0x209454cc1f3152f 0x30a0c4c83b0312))) (q (q (w 0x1e8436a86eb00fa 0x76c1a383888dd7 0xc740888a9b83c2 0x2b400f431d905a) (w 0x6140c082970842 0x5040f081db06f6 0x1c4034800a815b 0xc744a5876280d3)) (q (w 0x1b14056806907ce 0x152420787730d8e 0x16342c5851d0982 0x209425980990dd6) (w 0x6244008205152e 0x92411583c50876 0x21044178839104e 0x190c31e883d08fe)))) (q (q (q (w 0x12e425b864b0c8e 0x20ec1f083d9018e 0x1c61d4857700c2 0x1cf436d876314d5) (w 0x1c412f882d062a 0x20f423f8249078a 0x1b32038c64b0c7a 0x1de403480ad8d9e)) (q (w 0x13042a4840f07ce 0x1e6c2c6858b0a3a 0x1a625c84b70ec6 0x103c37187e10edd) (w 0xac14e8433013a 0x1c7c061863304e6 0x1b4c36b86e90f9a 0x1f41f687670ed6))) (q (q (w 0x9241e286990c12 0xae0cc882f1072 0xaa0c4c14109c1 0x200403486db0fe6) (w 0x79454b88250416 0x209c2be83c500e2 0x1aac420882f1072 0x18f435a883d08fe)) (q (w 0xae06284b70c86 0x11fc0158a8f1045 0x15f41e286b5107a 0x1abc52588408057) (w 0x191c2d2406985be 0x1e0c3d584cd00e3 0xa9c14b40c58da2 0x24d4185830906f6))))) (q (q (q (q (w 0x624412429d85d2 0x12d431e89370a9a 0x1abc420851f099a 0x41400f41898fee) (w 0x208c1748309021a 0xd6c1b0882b1476 0x62218ec311069e 0x1b4c3c287e70da2)) (q (w 0x19a418e86870fd6 0xed428f86af1082 0x18411583a904ca 0x626015883f0afa) (w 0xc6c2c6895314b5 0x197c39f879d0fee 0x1fe430a869887cf 0xc542a487410da6))) (q (q (w 0x3fa260c65f14f6 0xb9c26684cf076e 0x1bbc3e084c10c96 0x1c8c39286bf0d86) (w 0xa841aa83610506 0x1e0c3f386830d0e 0x298a260c6690a3e 0x1a6423a846d0a8a)) (q (w 0x1b443fb83e7126e 0x20b4034865f0982 0xad416382c504be 0x1abc42086690312) (w 0x15f412485ad0c52 0x147c4178839104e 0x6fa034c02b107e 0x33c00f8437006a)))) (q (q (q (w 0x2094053896f0192 0x7cc41588231002 0xd6c1b081e5040a 0x10841c98399069e) (w 0x1aec52f86a90cf2 0x20fc41d85770752 0xb1c16282bd107a 0xf642e180610456)) (q (w 0x29aa0c4c02b00d2 0x1f9c51e43e78eca 0x99418e83e70da2 0x1a441e847f0312) (w 0x18411583c50752 0xac41f851f0afa 0xc0c18f833a8057 0x62608289d280d3))) (q (q (w 0xa5a181c5090cb5 0x4344f746c385de 0x1b3e1e988328d9b 0xc74132402b8056) (w 0x11ac2f58637057a 0x1f942c186870d06 0x1a1a374c22b0f36 0x150c49b46eb863a)) (q (w 0x1b4c3f586ea8e83 0x20b41da84cd0f0a 0x1fcc3a0863d0cbe 0xf4c41986e90db6) (w 0x210441f86690a3e 0x8ac1d486af0d6a 0x15f42e185bf00c2 0x29aa374c02b0a86)))))) (q (q (q (q (q (w 0x1b4c3b386eb878a 0x20f423f85830f3e 0x15f401585430dd2 0x20ac51d89348e83) (w 0x1d04367496f905a 0x7c08681be8d9f 0x7642108181014e 0x7940f988250ad2)) (q (w 0xb1453a8a431002 0xdc419a8265058e 0xf141d4882b1476 0x20ec03082490456) (w 0x135c26e845d0a86 0xcea3a0c83308fe 0x13424e9c2f50622 0x12cc074843b0c8e))) (q (q (w 0xed4053820b037e 0x10842ba88010f06 0xf9c33a8a750da2 0x97c18f836b0cb6) (w 0x11fc3a089d3105a 0xf4c26b88330cca 0x18411583c50752 0x20f422e85431076)) (q (w 0x1484411850f0dd2 0x147c41f86ab1082 0x17042be802b0d9e 0x133a015c5770b7e) (w 0x133221dc52101f6 0x1f9434346cf876a 0x161c4cc83948dd3 0x274e32584cc8e83)))) (q (q (q (w 0x1a1a51ec5ed11a1 0x267c17d4a5b9492 0x298e23f858c94bf 0x9924abc9570b0d) (w 0x19ec14b4a75857a 0x2a5e5238684951f 0x2a7e1ad8a9d8736 0x1daa550c5f50d09)) (q (w 0x2a9638f8aa38f4a 0x2a9e23f827707da 0x2a7a381c6d90e05 0x4440ac4a9f8bda) (w 0xed41e988c69553 0x3cc4244aab89aa 0x2abe235858c955b 0x133a558c9a50fd5))) (q (q (w 0x1fac3c486870c86 0x1cd439c86d30dae 0x1b1c362800a8e6b 0x26f636d89bc8f13) (w 0xd6c39a82370601 0x1b4c3c284ce9567 0x1a1c17d87eb0c96 0x29343c14ab58e6a)) (q (w 0x29361da84d504ea 0x2a9a55bc64b099d 0x60c0ee4ab980fe 0x2af62f688fe9577) (w 0x240a55fc2030731 0x274c18a4ac187a6 0x1b6c369873d0f0a 0x1382561c7e50fd6))))) (q (q (q (q (w 0x444562c543096a 0x2b1e0ac8587099a 0x1b4c37d879d0f0a 0x2b263f387eb0da2) (w 0x22cc565c07f07d5 0x1d943f5868706b6 0x1e0c3c286d10da6 0xed44594acd899a)) (q (w 0x3e41ad8ab4959f 0x150c3cf8586956b 0x12d43b384e10da6 0xc8c03f8acd07d6) (w 0xf1419d88b3159e 0x2b3628f8ab50406 0x1b4c31b879f155d 0xfac34187670bd6))) (q (q (w 0x147c1e2807f1592 0xd5439687c6955f 0x19a45574ac986be 0x17ac31b4ad18406) (w 0x18de2c6868308d6 0x1b44369879d0fd6 0x2b4e28f87830f0a 0x2b4456aca43118d)) (q (w 0x2b4c28f84cd096a 0x552568c6690406 0x1b6c27086f90222 0xc5453d873d0a86) (w 0x18f432584c31556 0x1f9431b44c3896a 0x1b02555c51f0f36 0x185400587c10fc6)))) (q (q (q (w 0x89408d85490bba 0xc5418d869b0d32 0xed44634ad78cbe 0x1cf43f98ad715b3) (w 0x3b407b8aab0db6 0x2b441cf84c3099e 0x99415a82bd15a6 0x8ac2d68acd066a)) (q (w 0x170c2df80610492 0x147c1e986690afa 0x1aec314802b0406 0x130e2bb86950cfe) (w 0x1b5c3f387a30c6d 0x147c3a787550da2 0x2aae03f88508c6f 0xfc0ad801f020a))) (q (q (w 0xba4184830701d2 0x97c361832a959b 0x16fc33246c38456 0x2b4e02183c095a3) (w 0x1c6a56dc2e9060d 0x1b64390492f925e 0x1d1e36c87468e43 0x130c5684add862a)) (q (w 0x2b7e23f83ec8987 0xb7c17e4ae180fe 0x60c14b4ae381f2 0x1cee36c873a95cb) (w 0xa0a573c7eb0d05 0xcd45454a819502 0x2ba6537858c9517 0x191439ac73505f5)))))))) (q (q (q (q (q (q (q (w 0x2ad607c8ab506b6 0x2ad2575c47f07c9 0x2bb628f802b0afa 0x1abc4f9847f1179) (w 0x2bbe45988c1159e 0xc52393c7270505 0x1fc0ad4af18c92 0x13543c186d10df6)) (q (w 0x80c28f8af3876a 0x2bde322831495eb 0x1cf43f586830c72 0x1e043c286db0da6) (w 0x1a0c55884ce95f3 0x231c19a8acc95f7 0x1a2c1a7836115f2 0x1b4436986fb0fd6))) (q (q (w 0x92411587830f0a 0x11c453f47858406 0x56c0aa858d0092 0x1f9c36886fb0f3a) (w 0x190c25b84b90d06 0x135426783bd0776 0x235c101851f0f0a 0x23fc2f6888d11f6)) (q (w 0x15f403083a915ea 0x19042d2478587a6 0x1abc5798902959b 0x15f41018aef0f0a) (w 0x2b2a3c2c51f07a6 0x2bbe3c186d10eca 0x1e12579c773081d 0x1e16576802b0986)))) (q (q (q (w 0x2bd61b68367052d 0x199257cca470d15 0x190c3434afd866a 0x1e0c3f384cd15ff) (w 0x1d3c1cc4b018da2 0x1a0c3f386d11607 0x11c423c840f0cd6 0x2c1636286c70ee6)) (q (w 0x1e843e7c7d10f9d 0x2c262c68633160f 0xe62585c5430d51 0x1c6c3698b0d8ea2) (w 0x2564588c277161f 0x2af41018b09160a 0x235c47d888d11fe 0x1e7c37f8ac6960b))) (q (q (w 0x1b4436986d50f06 0x2b2c3b287670ed2 0xf92563c07f076a 0x281a589c58d14de) (w 0x80c5634a0788fe 0x147c12486af160a 0x80c15e8aae958f 0x8c44948a8b04ca)) (q (w 0x191c34185a90bda 0x1eac3f384cd0c86 0xfac3b286d10f06 0x2b1c48183b500fe) (w 0x16fc030822b078a 0x147c1e9857d0b86 0x2c4a3d5c0ed01d2 0x1abc45e820308fe))))) (q (q (q (q (w 0x1eac45988c1159e 0x147c57687850986 0xf4c015857d078a 0x1aac35789268987) (w 0x24ac35a89288f0b 0x11fc53547ab8f0a 0x2b1e03f8158955f 0x2ae2576c06502b5)) (q (w 0x2c162be8249078a 0x270e1e989c30f56 0x1bea589c52113e5 0x1d9258ac7330fd2) (w 0x2c662d58b179282 0xc1618282a70485 0x2b2a58dca2f1165 0x1d9c58d8b1d876a))) (q (q (w 0x162c3cf86d30e36 0x1c8413a4b1f8406 0x2c7a590cacb0eda 0xea4569844308d6) (w 0x282417e4ad3878a 0x2b4a591c7330f06 0xa5c27082a90a86 0x8ac12f83350646)) (q (w 0xac124857d07a6 0x2b4e1d483d90842 0x2b5455c8a4311a1 0x19dc56983c50406) (w 0x196c2f4868f0cea 0x1a426189c30b82 0x9242be83d30d6a 0x3cc4284a438056)))) (q (q (q (w 0x23f43c18373099e 0x2ae413887190fd2 0x2ae628783c50752 0xdcc52680f310b5) (w 0x2ae447f891d00fe 0x194418286930a1e 0x8ac1d48a43096a 0xf4c11886b507b2)) (q (w 0xc16124857d0056 0x16ac1b9c9410e31 0x23fc03f83b504ea 0xed458c8a6a9487) (w 0x1b643ea4ad388fe 0x121436cc7570c66 0x290c5698813157e 0x99416382bd019a))) (q (q (w 0xec21c8243066a 0x12ec00f8421006e 0x1a34155865b097a 0x1a418285e30bd6) (w 0x92411583c50752 0xf4c2be85c100c2 0x1ad4118802b07b2 0x1d4453b831480d3)) (q (w 0xc164638abf0cbe 0x1992521c03f0611 0xc22034c5bf00d2 0xed45904a77854e) (w 0x3e417e4ad380fe 0x2c8632f83149633 0x2c9632f811912a1 0x196a593c54309c1)))))) (q (q (q (q (q (w 0xc52594c3070d22 0x1da2595c65f1396 0x2cbe37f8b2d8fa2 0xbca556c0f91559) (w 0x2cbc0ad4b3181c6 0x2cce322869a965f 0x2cd639e87f3062a 0x162c3cd8b378db6)) (q (w 0x204a59cc65f0406 0x6fa59dc47f090a 0xcd456d4b3d813e 0x2d06582802a967f) (w 0x2cbe03f8b2f15bd 0x9dc36386c512b1 0x15142a4840f0ee6 0x1c6c210869b0846))) (q (q (w 0x1b6c36986750fe6 0xb9c3a687510cb6 0x2afc32f82dd0c8a 0x23ec46b88c7060a) (w 0x24d2182c88d11fa 0x11400f46c5866a 0x6040d083af012e 0x2144591820b0346)) (q (w 0x287438c83590da2 0x22cc07c8b1b046e 0x92411583050d8a 0x25e0f181e10406) (w 0x1a4c42885fb15c9 0x287455c834f06b2 0x1b1445980f9046e 0x184124822b04ca)))) (q (q (q (w 0xc320d1c20311fa 0x65419d83710342 0x19940d1828f04be 0x196425e84bb0842) (w 0x78c04b84b50ca2 0x170403083a903c2 0x270c47e806907b2 0x16fc2be802b0986)) (q (w 0x31a04bcb4107a6 0x31e16380bd0416 0x21440d0c3591439 0x1b1445980f9018e) (w 0xea404b82c704ca 0xf64030822b0aee 0xac10188fd0c52 0x2b5204bc3d31682))) (q (q (w 0x31e12484db0282 0xb1413283210cc9 0x12ca0d1c0610456 0x204c05488510416) (w 0x11ac242829706b2 0x2c7c33b80f9143a 0x97c362865b1166 0x199456a8421063e)) (q (w 0x25c2a184d70ad2 0xf141d480c70346 0x170403082490456 0x270c10188fd07b2) (w 0x16fc2be802b0986 0xc6a04bc3d31682 0x231a054c65f0232 0x2c6c1b880a9167e))))) (q (q (q (q (w 0x1e8c2c3852110a2 0x1b4c36b873d0e36 0x1d343a887550db6 0x25c436854d0732) (w 0x15f41248b410406 0xac26189c307a6 0x1ad447f406980d2 0x8dc569409787a6)) (q (w 0x199435a8335117a 0x15f42df83c50492 0x68e32f8b34818f 0x3dc08d851114fd) (w 0x56c0ac858701da 0x68c36d86f90f36 0x80c59c847508da 0xc6c4a68158860b))) (q (q (w 0xc142a184e10222 0x2344101865f00fe 0x1ad4475891b1142 0x25c063857d0492) (w 0xac03484c31386 0x19141738ad6860b 0x1b6c39e87f3062a 0xed432f8acb0ec6)) (q (w 0x8435a88eb11a2 0xad418284bd003e 0x1a404b80c704ca 0x8ac2d683c50752) (w 0x270c2be80610492 0x2a0a034c02b0986 0x7c25e818f01b6 0xb1456b81e30042)))) (q (q (q (w 0x1a5411582b5058e 0x44418a82e70c8a 0x25e124865f0636 0x1332063c9930df5) (w 0x25c132418f8a3a 0x2a442a18879117e 0x1cf43f981a30152 0x2484124822b0b5a)) (q (w 0x25e469865f11de 0x68e35f86bd0015 0x2b2a182c3b51201 0x1d8c1828901078a) (w 0x1841d480970db6 0x270c1e9857d0b82 0x8c454588be812f 0x56c13a80e901f2))) (q (q (w 0x1b5436b86ff0e3e 0xed456587690ed6 0xf14101809700fe 0xf4c480857d0492) (w 0x1a41e98901160a 0x133a015c02b0986 0xe6a034c6d10f06 0x1f4438e40978e9e)) (q (w 0x2c62190c6ff063f 0x17a454744b38e76 0x161c3338b0a8987 0x1b5c3f387a30d0e) (w 0xe6c3a787550da2 0x8841128b188bf7 0x1af608d81588cef 0x1d4435fc7df0df9))))))) (q (q (q (q (q (q (w 0xe64369c1550d8f 0x1b5e1158a748dab 0xc4a37ec97f0f05 0x212a189c31b0c7e) (w 0x11ac202431b8a42 0x1da636381588e37 0x56a3b9c66914b5 0x8dc13a40f581ea)) (q (w 0xc624acc6d10e32 0x2a4236dc6db0e7a 0x294067497f9422 0x29d632286869387) (w 0x1b4439987e705f6 0x2a0e16a80ce8da3 0x12b2547c07f10d9 0x85406480d1014e))) (q (q (w 0x26664cc858c895b 0x7f42908ab98732 0x202c256884915a7 0x11fc553806500fa) (w 0x22f41e983d91166 0x22fc13286b5058e 0x92419b83390dae 0x15dc03083c50456)) (q (w 0x16fc332802b0afa 0x2b5e19b866495ab 0x2b46015833715a1 0x2a9a572c0890195) (w 0x2a945174b0580fa 0x25643994b0b94d6 0x17f4349834f05f2 0x15d4032841509fe)))) (q (q (q (w 0x2cc406e81d902d6 0x92432d82dd05e6 0x37611b82f50456 0xb7c399c65f14f5) (w 0x29ee23f8b0a92b3 0x2c2e4ac88c711a2 0x15dc12480dd0cce 0xf1426b84dd0a86)) (q (w 0xb1c148828f050a 0x1841158265058a 0x138407082f281bb 0x38633a84bb0cb6) (w 0x210c16f835914a1 0x2c2c0dd854d10ce 0x196c333868f0d22 0x4bc094819705e6))) (q (q (w 0x38412484e102be 0x231a070c22b05ea 0x1d0c3b58a95155e 0x1c7438f87d10f4a) (w 0x1ea419342f3945e 0x1cf44ac87f50c82 0x21dc54a83b50a9a 0x2abe17988d111fe)) (q (w 0x37407084db03c2 0x994163828f058a 0x9241e280610456 0x1eac53d890281bb) (w 0xf1412480dd01c3 0x37633286ab0d6a 0xb7c522835910b5 0xbcc55788d10412))))) (q (q (q (q (w 0x92406e80e103ca 0x37635586b5078a 0x1cf4070c7f50e2d 0x16fc1ec80dc85e7) (w 0x2b54015857d0b82 0x5aa06ec3d315a2 0x207c09781d9125a 0xe640f9820510f2)) (q (w 0x1841d4822b1472 0x2a5439e87f50e9a 0xb7c52b492d8492 0x295e0f283989473) (w 0xb1451c885d125a 0x1fd43a68265058e 0x8ac1248a950e7a 0x207a39ec8d300c2))) (q (q (w 0x2a9c032807d095a 0x240436b8265058e 0x8ac12483d307b2 0x1eac2bb8061078a) (w 0xac39e892b0d5e 0x2b5456880dd0afa 0xe6c07d8a1e8e7b 0xd6446982df125b)) (q (w 0x37439e885d03fa 0x196a06ecad515a2 0x5b239ec19501ca 0x3ec39a4a1f81d2) (w 0x267c17c4a3986c6 0x2abe1ad81f314f7 0x65256ac5ed0d05 0x82427084bb097a)))) (q (q (q (w 0xb1c16281e103c6 0x1841158265051e 0x219c16f8a4a9617 0x150c5688b0b1497) (w 0x37428f802b0492 0x2c7e4ac88669637 0x28e44da89591095 0x289c32d82dd1662)) (q (w 0xb1458f8b0b09ae 0x924132828f058e 0xbd433f80610456 0x2c6c568851f0cd2) (w 0x374015857d0b82 0x19f633e873c92b3 0x82433e850b0605 0x19f628786828607))) (q (q (w 0x92419b812f1495 0xac2df851f0cca 0xe5239ec95901ba 0x1aec1ad81f30c6e) (w 0x1cf433283370dae 0x170c2df80610cd2 0x19fc015857d0aee 0x8dc557463781ba)) (q (w 0x149c51c473d85be 0x196a4acc20910be 0x78459884d7144e 0x766147812f03b2) (w 0xb1c17a85c10456 0x1cf443d8959058a 0xcdc46a826505be 0xac2be80610456)))))) (q (q (q (q (q (w 0x199431b80dd0cfe 0x26043cb46378b7e 0x15562aa873d881e 0xdda3cbc09f15c9) (w 0xb1c05e4959868a 0x1a143e887ec9303 0x294451786450e3a 0x284238ec5ed06b6)) (q (w 0x7cc43349b583e6 0x9941628a350bf6 0x147c1158665066e 0x1fa439f83129423) (w 0x138434381110fce 0xb1435486510cce 0x2844115824904ca 0x284628f835b15ae))) (q (q (w 0xd6c4ab86391521 0x7cc4ae8842944f 0x260c513495d83ca 0x2cc41bb895d0b0e) (w 0x196c142828f0522 0x1cd451c80e904ca 0x8ac124831105be 0x147c1ad82f50cfe)) (q (w 0x21da1bbc6a10a86 0x161c0f9886d08fe 0x2b5c56c47358b06 0x1e0c3438643099a) (w 0x1e743d287e90fde 0x135c1bb87350f46 0x147c50885430ae2 0xd6c35780610752)))) (q (q (q (w 0x16fc31b83d307b2 0xac2be85c30b82 0xce4332437781ba 0x7cc1b085fa89af) (w 0x28d425688651092 0xb1c162880b00ca 0x1b5c1328b05154e 0x1abc45e8665066e)) (q (w 0x22cc2bb822b0492 0x7622fdc51f09ae 0x21942a181e30606 0x254c34d82dd0222) (w 0x1cfc3fb83150626 0xb1c16284c10fd2 0x197c132828f056a 0x8ac12483371476))) (q (q (w 0x21f445d814700c2 0x18a446086691172 0x19942bb867f0d76 0xf142fd84d71166) (w 0x16b41e983d900c2 0x15f42e185c10b7e 0xae1bb80dd0056 0x99206ec2a706f1)) (q (w 0x271431741d98456 0xc0e30582658d2e 0xc4a1bbc6fd0731 0x15f61cc84c19366) (w 0x1c722e0c55f0b31 0x24ac35c89290492 0x170e015890f0d6e 0x13b413b8aa507d5))))) (q (q (q (q (w 0x2b042fdc07f076a 0x135c4208249078a 0x170e2e188c10b7e 0x22d231bc5bf09ad) (w 0x243412486370e3a 0xac357890b0d56 0x9c231bc5c30d62 0x1b4c1cd471d8e42)) (q (w 0xf4c2fd88f68e6b 0x92431b8835078a 0x170e01585c30d62 0x17ee1b081f50735) (w 0x28e231bc4ed11ed 0x4b419547838a5a 0x19242d347a3866e 0x9da4c1c2fd12bb))) (q (q (w 0x282c3174a1180fe 0x289e079884a9417 0x1a5a51ac0b301a1 0x14b42674a398c06) (w 0x5dc0bc89d09497 0x29464e2863082ef 0xe32553c7df0ff1 0xfba557c2850512)) (q (w 0x285c3d64a8d951a 0x2b062d58685142f 0x137a568c34306f1 0x290c59f4ae58ab6) (w 0x155c26f4a4385d2 0x12f42714b058976 0x134258dc13b1617 0x204a58fc3b5131e)))) (q (q (q (w 0x1ef2591c07f00f2 0x26c43da4b358f4a 0x16742f685b30d0a 0x1dae59a876a9363) (w 0xa241758245060d 0x17c030832c966b 0x2d06118830e9673 0xfaa5a1c45f0c4d)) (q (w 0x18444e84b45962e 0x174c3324b478c1e 0x2d2e3ef87cc9693 0x9a25a6c7b90c5e) (w 0x280c1958b4f858a 0x2d342d94b518cb2 0x2d4e09784e4969b 0x2d3a5aac05502e1))) (q (q (w 0x138c196832b1672 0x180c4d84b4f826a 0x17b45a649b18cd2 0xc2a5abc59d0c06) (w 0x2d660858173006e 0x16c25adc9430c5d 0x2ac43444b5d8c82 0x1f7c3d64b5f89a6)) (q (w 0x23f42ea891c8f5b 0x279e4f385a496c3 0x1fca553caa70f71 0x1f443dd47f392f6) (w 0x283a4bdc5b70f77 0x2d3e5a78b63826a 0x9a2070c0e10f69 0xcac11582bd0262))))))))) (q (q (q (q (q (q (q (q (w 0x23452947b58652 0x2d962f6868494a7 0x18045b3c3c50b99 0x2b025b5c24916d3) (w 0x1a22560c3b50bda 0xcb25b6c5ab142e 0x4d45b7c4e30b7e 0x1ebe3e887ae96e3)) (q (w 0x1f460b8803502d9 0xc2c184834301b9 0x2dce084830e81bb 0x18cc3b3cb4b0ecd) (w 0x2dd612f83289697 0x16a25bbc1830699 0x2dee2ce8b79875e 0x2df601a8037061d))) (q (q (w 0x17224efc2bf13bd 0x25d43194b7f80ae 0x2ac43414b818d06 0x2b40054b83899a) (w 0x2e163348b80815b 0xfba5c3c55d09c9 0x98c1964b8980fa 0x2e3605981e09717)) (q (w 0xdf25c7c3430719 0xb14196437d8706 0x1a7a5c8c2e9126a 0x2e4e3018397135e) (w 0x2e3a5cac59d0b65 0xc2a5c7c9351722 0x180c3174a7794ee 0x2d061a78b40972f)))) (q (q (q (w 0x1f9e3f389cd0c5d 0x1d5a4e6c5ed152d 0x2e661cb87578eb2 0x24d25cdc4830c65) (w 0xa9416b4b9d86fa 0x2e4414e8b8e973f 0x1a1a5d0c2e90612 0x1640644ba38cd2)) (q (w 0x340874ba580aa 0x1741944ba7802a 0x1ee63ef87b89753 0xe5a5b1c31116c5) (w 0x2eb62f68bab95f2 0x1c42560c6691581 0x4b40b647118eb2 0x2ec63348698975f))) (q (q (w 0x2ece46983611095 0x2ed648b836110a9 0x2ede480836110a1 0x2ee6174812d1321) (w 0x2eee42d8a4b124d 0xee01d82a90489 0xea4c0c0591301 0x8ac135403b8452)) (q (w 0x99e115826684d7 0x1892310c5e50c41 0x179431146258bca 0xf7e1d483de8c47) (w 0xf0a2cfc3ad0b3d 0xe9c1e043c3874e 0x9a611582688783 0x17f2313c5e50c4d))))) (q (q (q (q (w 0x178c2ff45fd8bc6 0x91611482448bff 0x90a123c229048d 0xd2459842438452) (w 0x2ee61998bb89663 0x2d0a4efc22913bd 0x88c12d4b438bca 0x906114824084b7)) (q (w 0xf321e5c3a10795 0x177430b43cd8742 0x18562ee86148c2f 0x290a4d6c13f1359) (w 0x8543cb4a43866a 0x2ef632e895e8f2f 0x2b825dfc65f0d35 0xa4c59a4ae189de))) (q (q (w 0x281e2748a06966b 0x2d1a5c9c65d1725 0x2e4414e4b478bba 0xc76418831c853b) (w 0x2a5a7c311169d 0x1b0400546cb8d96 0x2e364800a8d83 0xa0a364c7230505)) (q (w 0x1ca414147238e4a 0xa8e39782a28507 0x103a392c76f081d 0x1dd420747298ee2) (w 0x1dbe3bb840e8e5f 0x13f2207c779081d 0x1e4427e47718f1e 0x1dd63ec864c89fb)))) (q (q (q (w 0x1c32326c7db0c99 0x1fd43b8470d8fea 0x13f63f484fc8ee3 0x19323bac7e90ee9) (w 0x1e94376464d8fbe 0x1c063d287008ddb 0x1c2a387c7a50e1d 0x1d64151470b8eb2)) (q (w 0x1b263f086c88547 0x1b02392c7e10e49 0x1f8c39146c18fc6 0x1ca63f187288e47) (w 0x1bc236fc7dd0dbd 0x1f743ae46f18fba 0x2e3e2800a8eb3 0x1cba141c7c50505))) (q (q (w 0x1e64383472f8f8a 0x1d763cc875e8e0f 0x1b2a3afc7990ef9 0x1e643b746cb8f32) (w 0x1b863a586e08edf 0x7a3a5c8e9003d 0xeac00f4417882e 0xe9e1d3801e8757)) (q (w 0x7a3bbc887003d 0xe7400f477991ce 0xea61d4801e873b 0x7a1d6c3ad003d) (w 0x107400f44138826 0x1df646c801e883b 0x7a3c7c8f1003d 0x23b400f479191ea)))))) (q (q (q (q (q (w 0x1e96462801e8f33 0x7a3e2c8e1003d 0x237400f47d99062 0x1f76458801e8fb7) (w 0x7a3efc811003d 0x74210401f909e 0x1f864458420803b 0x1082009c0130841)) (q (w 0x227c3f040198032 0x1d2e44f874a8843 0x2cc22cfc22f0b3d 0x87c3bb47e1845a) (w 0x1de644e87788eef 0xeb21cec8890739 0x223c3be43ad845e 0x1e3e453878e8efb))) (q (q (w 0x1e623c8c8ab0f21 0x220c3d247999146 0x1f1644b87c48f4b 0x1f6a3ecc8290fb1) (w 0x21fc3ee47db9126 0x1f7e40487de8fbb 0xcba00fc847003d 0x19745ab46c38d86)) (q (w 0x1fa632e89b08fc7 0x260a18ec8290639 0x275c17c47f5846e 0xd6c42e4809846e) (w 0xdc122481186b2 0x2022418c30b14ee 0x169a404c9e11282 0xe6c320874f1282)))) (q (q (q (w 0x211e11b85ed153e 0x1b461cd86d10e9d 0x213e07d83590a5a 0x1cec3d6895d05f1) (w 0x17b434287f10fd6 0x158400c4887846e 0xdf419545618ab2 0x22c62f68b9a9117)) (q (w 0x231645e8603116d 0x212246cc3b51205 0x1f7246ec35b06c2 0x169a470c131024e) (w 0x1904473c7370f5e 0x17b411b888705f2 0x211e1ad884691d3 0x191447448ed8406))) (q (q (w 0x2e941964887910e 0x9c2478c14311d3 0x13bc53148f594aa 0xafc16580c892bb) (w 0xfe01f83069307 0x1a2a4d8cb3505d6 0xe6c3a789550a3e 0xec0df49d78bda)) (q (w 0x1f9c3414a63861e 0x169c3208682953f 0x29fa598c94112aa 0xe625abc4b9096e) (w 0x11fc1f74b9b8eae 0x148407989f29783 0x2aac1da8bc09787 0x31c26a4aab90a2))))) (q (q (q (q (w 0x3cc5e2c15b018f 0x2ba41f74bc78a42 0x17bc23c8b0895d3 0x2f2e35f8b0c9793) (w 0x8c42d44bcd82b6 0x13340748647061e 0x2f3e4c9894109aa 0x2d5a5e8c20313ad)) (q (w 0xddc2674bd380d6 0x1cc0358b5717ab 0x9545404bd7979a 0x26c41844a81849e) (w 0x4543c44bd985d6 0x180c12985b297b7 0x15145004bdd8b3a 0x11c423c840e97bf))) (q (q (w 0x2f8e329869297c3 0x294053830d0bfa 0x138a5f2c1bf0076 0x94c5ca4be78ca2) (w 0x2fae2a3858697d3 0x18ba5bbc2eb16ed 0x9c25f6c5db0bba 0x299a5f7c2230442)) (q (w 0x299e33a85690976 0xbb425e813901cd 0x133a073c1050302 0x1bd25f8c52101e6) (w 0x134091c1230016 0x56413b80f701da 0x1c845f7870302b6 0x133c0398bd297e7)))) (q (q (q (w 0x1484079815b17a7 0x2d5c2664bf589d6 0x9dc11c85a304a2 0x46c0564bf784f2) (w 0x56c0ac80f701da 0x454076815497f3 0x1cc03580ac97f7 0x2fee5fd8bf917fb)) (q (w 0x162c28e8549081d 0x13ac5fd8be10b1a 0x30064c2858697ff 0x300e288854517be) (w 0x18c42f78609081d 0x2f843d087cf0c66 0x30162758bfb17fe 0x2b41728115062d))) (q (q (w 0x8cc128824b0e5a 0x301e13c82770472 0x302608a82e7062d 0x2ff66048bfd180d) (w 0x161a603c5110999 0x30362888c0b8a8a 0x5525f5c51117d5 0x133a607c0ed0226)) (q (w 0x1e6c4c98969127e 0xc32608c5870f3a 0x30560748c138462 0x230c26885a905d2) (w 0x305e1d1839f074a 0x300c3a886bf1809 0x3cc5e98bcc980b 0x2f4e10184eb0a42))))))) (q (q (q (q (q (q (w 0xd961b282830e91 0x9e23a4c51d1791 0x2a1435f815b182a 0x145628a8c0a982b) (w 0x137a605c2a50489 0x94c2db4c198ae2 0x103a60ec59d1837 0x1c845fe4c1f97fa)) (q (w 0x197c5ee4c218e8e 0x308e1e7894897bb 0x2f723b3c76707dd 0x16c2612c6031392) (w 0x16743018c278cba 0x30ae238858c9853 0x2fd63a4852117ea 0x30b613c85a30c65))) (q (q (w 0x30be03f83b507dd 0x249400980190f21 0x27c04580d29863 0x30d630185b09867) (w 0x11e42c64c378b3a 0x1ac08b81589873 0x88411385a69877 0x2f6e08d8bda987b)) (q (w 0x30fe42883d310a9 0x26aa620c119062d 0x1c440e249ab827e 0x25a44b24c438ffe) (w 0x1e9c3cd874712cb 0x311e2f685a4988b 0x31261cf83a511de 0x247a625c51f0b19)))) (q (q (q (w 0x31362ed85e10d0a 0x2f82627c66916c9 0x163433583410e5a 0x2cc21a0c68b0d06) (w 0x2294628c5ed0a3e 0x11442c54c538442 0x2fb45f0840f0c62 0x315e2f0868298ab)) (q (w 0x4fc4f643418682 0x31662b784e493db 0x133262dc66d0d0d 0x103a62ec3a3073e) (w 0x317e48d88d117f6 0x9d2630c14909a9 0xbc2d54c638462 0x319e392877a98cb))) (q (q (w 0xe7c5654c698912 0x177c2d34c6b8742 0x31be32485b698db 0x9d262bc5db18ad) (w 0x312638c2230442 0x316a639c5f70776 0x2b343414c5b86aa 0x16da63ac5f7084a)) (q (w 0x3dc0ad404f809e 0xeec5ab4c7780e6 0x31e662e84cf09aa 0x31ee22684510b61) (w 0x21e2027c04d009d 0x169263ec92b0ae2 0x8e46324c7f8b3a 0x56408986c098cb))))) (q (q (q (q (w 0x101c2444c819876 0x177434b44078816 0x10c42d24c838bc2 0x321e2b88866990b) (w 0x1a5a644c07f07d9 0x322e2a4858b0892 0x1a12636c5db18d9 0x321c46a4c8d959a)) (q (w 0x323e02183a6990f 0x1af2648c3550729 0x1cc13c46bd80d6 0xc7c13b4c938472) (w 0xc8413c4c958dfe 0x19046454c9782b6 0x326e23683cc9933 0xcc2647c229191d))) (q (q (w 0x150c2724c9d8282 0x312650c111193f 0x327a651c4250852 0x152434d4c9f878a) (w 0x1c8c12588c2994b 0x177c2d246c18d82 0x19c434c4ca78bb6 0x32ae08c83189953)) (q (w 0x11a2656c2dd0611 0x2d424b861b07b2 0x741d4461b8ade 0x1094214893a995f) (w 0x30ec6078a7e9963 0x185253fcc7717d6 0x1d645794cb38f8e 0x32de4ed8586996b)))) (q (q (q (w 0x24c40ac4cb98a3e 0x138c2a181110b0e 0x29bc1f74cbb89be 0x291c6484a6f8b16) (w 0x32fe4e88cbd98b6 0x33062aa8bcb14fd 0x2c42661ca5504ed 0x1e241af89d1049a)) (q (w 0x1fc407680f71746 0x31a403c8bf3179a 0x2e8a662ccbd15e6 0x1d444aa8c15069e) (w 0x92c6554cc78e9e 0x19ac2fc8cbf0aaa 0x1a1c34586450c72 0x252c4a0895518ea))) (q (q (w 0x111c1cd874d0e9e 0x33046398b0298eb 0x2c42655c58d088e 0x17dc2074cbf8496) (w 0x2554542868317fa 0x1d343a787511296 0x19a42a485450732 0x1d1c1894bfd8cbe)) (q (w 0xf540a184e29993 0x29c6538858c9997 0x307a666c4b70999 0x56a60fc94b150a) (w 0x18e434e46c78d8e 0x1a7e4b4869d8d3e 0x333e1cc89af0d39 0x2fa4668caa70d39)))))) (q (q (q (q (q (w 0x252c4b24cd38cbe 0x33561cc874d12cb 0x9da66bc66117d1 0x2cb41f74cd981c2) (w 0xdcc13a4cdb8dfe 0x33762ce82530b52 0x169266fc9690d35 0x10943418ce1942e)) (q (w 0x252c1894ce38bee 0x94c672c1590df2 0x2fa422785b699cf 0x2fa612986610b3a) (w 0x1332674c1190625 0x1d841e54ceb896a 0x27f45fd8be90b6e 0x16743d3879b0e06))) (q (q (w 0x1edc2db4be984a6 0x167463483cb1946 0x31a63bf84070ec2 0x3b437d899318f1) (w 0x31a663480ad17f6 0x1af2651c3c509c9 0x2fa63d38be90e06 0x33b62e883d30805)) (q (w 0x2a60548a7912a5 0x110a677c54d1971 0x2842f586350a82 0x171408680410026) (w 0x12f425d83ab15f6 0xa5c27384b50caa 0xdec074802b04c6 0x1b145c8829d065a)))) (q (q (q (w 0x33bc54781410c36 0x240448186690a3e 0x15dc2e786b50d5e 0x1fc47e888f1646) (w 0x31e2050c33505d2 0x223418480e906ee 0x150619a82e911f6 0x33bc30dc6af1205)) (q (w 0x1ad44804afb80fe 0x1fc5478afb19e3 0x82c05288f095f7 0x5400682d5021e) (w 0xcb41bd8269052e 0x5043628b91053a 0x2c8c0a380a115f6 0xba403f88fd111e))) (q (q (w 0x32e467840a1866a 0x28603f80a10a86 0x24da478c20b0195 0x197c5fe8afb9802) (w 0x19846344c018a3e 0x300430d4c6984a6 0x1fc46b88fb111a 0x2fec4a68c088c37)) (q (w 0x2536579840f0f12 0x1fc463861b19e1 0x197c4f889368c37 0x13ac050861a99e7) (w 0x240c6778cf08143 0x2b6a30dc86d0d5e 0x1d441ca834f18c6 0x56c37f86bf063e))))) (q (q (q (q (w 0xa7419680e90492 0xba447e888f0282 0x186e463861b066a 0xa34149838d0651) (w 0x2c043a74c638456 0x3a4184834f072a 0x24aa678c51f178a 0x2b6a67ac8790a9a)) (q (w 0x33de3668371048a 0x4441248c9502b1 0xcd417489350652 0x2b6c5218244992b) (w 0x4443b44cf9866a 0x33e41a78b8f072a 0xcd43578c95155e 0xc86190827499f7))) (q (q (w 0x2b6c074823102b6 0x21744908af5053a 0xba419682491722 0x2f1c67886b519fb) (w 0x5041748335076a 0xcd467d8141141e 0x234c67788d499e3 0x330267dc6b50d5e)) (q (w 0x11d43aa8cff932e 0x2ba41cc85470a96 0x219a680c51f1972 0xfaa681ccf119f6) (w 0x1d6c3cf83cd14da 0x30ec63b8c8114fe 0x11d423685ad1796 0x1e22640c54d14de)))) (q (q (q (w 0x30ee61d8c0f18ee 0x19746018af31796 0x11b423a8c811196 0x340c30d4c8194de) (w 0x17e45b64d038142 0x1e6a5b6c23306be 0x12dc606817b0ee2 0x1cac4e887070a8a)) (q (w 0x2db4076846d08ea 0x147c3348bc515d2 0xf1426f4771978e 0x1db466383eb0cb2) (w 0x234c28f8bf30732 0x9da682c8c30d6a 0x2a145ab824d849a 0xe643c58751099a))) (q (q (w 0x1dc4236847517e6 0x2f1465e8ae901ee 0x341446a47718a3e 0x340c0e08ad90d5e) (w 0x340e050861b19e2 0x1b145c78aaf19f1 0x33c6678861a971f 0x234c3568c8111a9)) (q (w 0x230c44085431972 0x1dc446946ad919a 0x233446188810d6a 0x33c456c86ad190e) (w 0x186e050861b1a06 0x296a356c7470f7d 0x1dba52dc52706c2 0x2bca640c5490a8a)))))))) (q (q (q (q (q (q (q (w 0x1db2643c5490a8a 0x1d641e68acb1842 0x152432f8c87081e 0x94c5884c218a8a) (w 0x2ff628f8bfc99e3 0x340e1de83bb1299 0x30425fecbfd19e5 0x562682c52101e6)) (q (w 0x342608c8d079796 0x240c35a8bfd1201 0x223447d88d70d5e 0x103c3358b6c9a17) (w 0x3dc36580ad0e56 0x2f14236847501da 0x34361da851f15d2 0x3432603c4b7180d))) (q (q (w 0x343665f851f197a 0x23ba4dec9bd0e2d 0x16a2687c51f0d6a 0x8841138c7106e6) (w 0x34361da8d0d18e3 0x11b423a80f71299 0x197c6018ae9178a 0x1d442368c1e929b)) (q (w 0x30841cc8a6f0e9a 0x197c601894d0a3a 0x30c24a6c3b518e2 0x1eaa60fc925003a) (w 0x94c3148d0d129a 0x1db24a6cb1104a2 0x25346358c219736 0x31c632f8698929b)))) (q (q (q (w 0x1ea435789691246 0x25342f085dd194e 0x1e6a4a6cd0b076a 0x2844a6469f8d3e) (w 0x197c59b40a18c36 0x25363348a5a8c37 0x21a259bc969126d 0x9d2685c8f30ae2)) (q (w 0x33642db4d0d863e 0x33662ce866104a6 0x2642050c4eb0141 0x275c50949918282) (w 0x152c2a04d11869e 0x1aac480851f1972 0x1cc4c88a8f1a22 0x1fc19a82e900d6))) (q (q (w 0x8c41b68b3e8a83 0x265c5fa82711556 0x264c35f8a8514da 0xa5c3a787510eaa) (w 0xcb41bd82490732 0xba40a086c51722 0x265c53f4aab866a 0x18243a887550d7e)) (q (w 0x153453fcccf0732 0x15044818aab151e 0x23f446b88c70e92 0x23fc44688fb111e) (w 0x2aa4196454180fe 0x2c443a882490d7e 0x231c17483350732 0xba419a8990951f))))) (q (q (q (q (w 0x2aa6468892910ee 0x25041cd834f182d 0x1d943ab8bf31326 0x2aae23f8c2f0eda) (w 0x8c46864aa99552 0x9240ad8adb0dfe 0x2e4419680e906d2 0xa745e3877119fa)) (q (w 0xed417483350282 0x247445188d110ee 0x2aa4475891b1142 0x2aa61248b108ee3) (w 0x1eaa3b8caab0ee1 0x246c45083b51a02 0x30846174aab91d6 0x2aae5558c1788fe))) (q (q (w 0x216c67b8aaf1929 0x33bc19a8bc7124e 0x1a540e088d1076a 0x325423f89dc992b) (w 0x2a3c3b88aab0a9a 0x284a2a0c0a10a82 0x52c189826d18a2 0x3154205851118f2)) (q (w 0x1afc3e7899717f6 0x1d4c3aa894b1326 0xe643a6874f0ea2 0x223403580731206) (w 0x1d2403f88d711f6 0x197c6028abe8ee3 0x23fc46b88fb111a 0x1fc47f87711427)))) (q (q (q (w 0x2fdc30b862e8ee3 0x1f1c62a840b0a22 0x2a143e7899717f2 0x1d5412989930d7e) (w 0x2c443a787510ea6 0x22343a48a130732 0x23fc65f88d711f6 0x1d8464d47c78ee2)) (q (w 0x29b45fc8c2f07d6 0x1d4412982510d7e 0x228447583991622 0x1f1c3b88c17076a) (w 0x28627580a10a82 0x2fa22a0c51f0b0d 0x149c2c347718cc2 0x8b411483068f8f))) (q (q (w 0x4441e284e69427 0x2aae087830a951f 0x138a5f4c51f11a5 0x17b40624bf787ba) (w 0x80c0504bf98a3e 0x30164a085a48143 0x305e1e783d5195d 0x1abc43c8bfd10f5)) (q (w 0x218443988690d6a 0x326e3308c1a992b 0x21c43db8caf8b3a 0xebc1e283d3018a) (w 0x2b9a67bc4050806 0x2744176866b182a 0x2140458cbf10d6 0x11ac2388cf700ca)))))) (q (q (q (q (q (w 0x13ac28f87491612 0x2f441a7835506be 0x21a435588790bda 0x2ffa573c86110e6) (w 0x25a435f899717be 0xe643a687510eaa 0x32fe43d8bff8cbe 0x21a464a887715ce)) (q (w 0x2f42573c86110e6 0x2b9c4334c9586c2 0x2b9e3318335100a 0x33de186803b036d) (w 0xe643aa89971955 0x13ac28f8cb90a8e 0x23cc49188a91957 0x33f635786290f56))) (q (q (w 0x112c244875f0e55 0x162417285f70bf2 0xc5c0e48c570d06 0x1d1c3888955132e) (w 0x92c3ff87f70ffa 0x19a405489390446 0x2a632f81190a9a 0x112e46984eb19dd)) (q (w 0x2a61f0851f0151 0x1efc48b83c51839 0x1945cd8ced0806 0x18a405484eb1a12) (w 0x13ac65c40a98cbe 0x2a4254881f0ebf 0x1ad467e854d0896 0x2845738663066a)))) (q (q (q (w 0x7400c87988153 0x1c0c61d444b923a 0x152c6608af30f4e 0x147c5e48cb90a8e) (w 0x230c466888109d6 0x185a5e4c8d311a2 0x92c4eb84711592 0x2fb4319862f04a6)) (q (w 0x25043e78313187a 0x1d343a787531296 0x32aa564c5ed0732 0x2b24475891b1142) (w 0x2fac62a4c1d8232 0x1f3c4cb8bfb1957 0x1d443a987550d7e 0x330627583990e92))) (q (q (w 0x30743d588a511de 0x307634a86ab1792 0x235447988a91981 0x1d2453f4cc19252) (w 0x230c466888109d6 0x29fe660854d11a2 0x197c08c854d19a9 0x307453fccc114fe)) (q (w 0x28457383350152 0x2b9e4a583168153 0x197c4b24cc18e9a 0x234c64a88d092cb) (w 0x18cc5838588992b 0x311632f8c4499ab 0x1274677c3bf0809 0x6fc0c2853d19fb))))) (q (q (q (q (w 0x22c086809f036e 0xd3c10580e70f4a 0x203464a89d71096 0x34062bb88d311a2) (w 0x111c38186bd18d1 0x16dc2c3858d0f7e 0x16743b8866104a6 0xf841e283d3122a)) (q (w 0x13ac450891b11d6 0x12ec248801298d3 0x31a426f8403086a 0x39c3cc80210116) (w 0x216c40e87850a3e 0x26b42b886af123a 0x1a545644d0d8142 0x2e6c3df4d118222))) (q (q (w 0x198412985b71a27 0xf4c68889170b3a 0x15c427084df078a 0x147c33586829a2b) (w 0x2b468ccbe11a2f 0x312461e8c930c66 0x25044aa8a850f9e 0x46c3a787510ea6)) (q (w 0x1a545648399022a 0x265c1a04ac98bda 0x1f4c275851f12aa 0xa044718bed0f96) (w 0x17b4564889904fe 0x16341d7871a84ff 0x2fec62a8511099a 0x264c35f87cf132e)))) (q (q (q (w 0x1d3c3a887530eaa 0x13ac3a4808b0732 0x229440f88ef0f1e 0x345425a84bd04fe) (w 0x17d45d5427f935a 0x198c13f428186be 0x198c6808d0d0d56 0x1abc4d686ab066a)) (q (w 0x2eea13fc0a10152 0x1d3c2708993096a 0xd8439a839b0222 0x1abc3c284eb01e6) (w 0x2eaa38dc1990d56 0x17b4293889986c2 0x1e9c6158bd29593 0x14843a48b9b0f16))) (q (q (w 0x247c45288ef09d6 0xf4c2724bbb9592 0x9fc5dd871a97a7 0x9fe05485710d56) (w 0x1c6e1e7856f09bd 0xa5c57a82eb0619 0x101416a82d3191e 0x1e94045810d1866)) (q (w 0x2eee2548883119e 0xf545fdc0850805 0x2eee2548bbb1857 0x4c1e784910805) (w 0x22c0868be50a76 0xf0c2004be586e2 0xf540428c55886a 0x1aec5338be50f4a))))))) (q (q (q (q (q (w 0x233c10580e71776 0x56c0358c789777 0x152438189a518ee 0x2e8c4ab87f10fd6) (w 0x23344698bb30cd2 0x3cc29084eb1102 0xebc5e14d019096 0x13ac201840108d6)) (q (w 0x264c4cb8bf49787 0x1efc3db87bd0e06 0x1e9c2c64d0d89d6 0x34762758bcc9a37) (w 0xf141e98c291195 0x343468e80651786 0x3cc68086b511a2 0x20344408bbb1096))) (q (q (w 0x15dc46a88c3119a 0x2a433183350142 0x1d341cc4bbb84fe 0x1e4468ec9651a03) (w 0x138c2a181110272 0x25343c74d1f89be 0x2ff43c74d218f22 0x1e443bb839d0ef2)) (q (w 0x12a404584029a47 0x171416481d89a4b 0x20645fe4d278b92 0x201c410881f101e) (w 0x34966918d251a53 0x6141698af5036d 0x30c4619c20b1866 0x12a4008885f124a)))) (q (q (q (w 0x239460089209a57 0x1e2a696c5d91136 0x237c62e82531992 0x315c1298ac29993) (w 0x8945954ac39222 0x2b0c6004c578446 0x2b0e32f851f1992 0x4445618c3310b9)) (q (w 0x34b4009856909c2 0x1041df83af0022 0x315c0458405007a 0xf469584eb0952) (w 0x22c20283bf0082 0x34b2561cd290952 0x30060098c1f09d6 0x12a40458405077e))) (q (q (w 0x348c56184bb1a52 0x2b0e69283d3079e 0x211442e8bfd10bd 0x2b0c0738857109a) (w 0x1e62561c5770d76 0x1ddc1ce877917fe 0x299c5f24bfd8f22 0x217c41089250416)) (q (w 0x203c40c8bfe9867 0x315e403881d1033 0x216a664c08b19f9 0x215c426884517fe) (w 0x23945ff891c99fb 0x299c5f285d91136 0x30cc62b8cfd0416 0x33f442f4be597fa))))) (q (q (q (q (w 0x2b0c35a8be501ce 0x21421a4ac38cc6 0x2f9600a88211862 0x30ce04284a90805) (w 0x1ad46198cf3103d 0x31540428c5699e7 0x150c2b78be519e6 0x4fc4f684e50976)) (q (w 0x347a5f2c00d07aa 0x34940078c57897a 0x72679c6b517ca 0x1014254849b1036) (w 0x56c26a8065075e 0x1e9c3ce87031326 0x13842a185690b0e 0x347e27584bd0272))) (q (q (w 0x1384600c4bb1801 0x5542c381110a86 0x1e2c4c987030f3a 0x332420283af09aa) (w 0x348e27584a90116 0x348c410894d103d 0x14840798d1f1a42 0x2f9435a8cf3079e)) (q (w 0x315e62b8bfc929b 0x2f0a679c99509a9 0x20644104bc38116 0x315a40cc807103a) (w 0x180c6694bc39786 0x320c44d8bfe98af 0x307c00e844b0cbe 0xebc1cf8405093a)))) (q (q (q (w 0x25a40ad84d500ca 0x1e743cd87031326 0x148407985870f4e 0x13842a1856909d6) (w 0x320e5fe84bd0272 0x16da68fcd1317b9 0x167433082531a1a 0x23cc49188a91232)) (q (w 0x2fb45fa4d0d9252 0x1f3c4cb8c5d17de 0x1d544c986bf150a 0xe643a787510ea6) (w 0x8429084eb18d2 0x20645e183cf1906 0x2eec5f28ac3129a 0x198c05080a904fe))) (w 0x153 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(5,14794586003383372529668),(9,1053962173398220933),(12,1053962173398220935),(14,1053962173398220947),(15,702641815212294172),(21,127006949040225),(29,1351821),(31,6936804533563976491141),(39,13208400238163494363143),(52,1878051628054626324),(56,195720318181444),(75,27917778976),(80,109963310276633),(84,6826110512133549793296),(86,15089733908562725355524),(98,1878060424416133188),(99,1265562078732124180),(110,76169374120719644240347284),(112,2941225),(115,99516473909395),(122,84628054238689389224984581),(145,163424406938748711427205283844),(187,17613853160286055090968586459025743899),(196,846777897163399315),(199,12544222867670365216836),(208,29139205857300),(209,14351864145614343290884),(236,100067236438150),(253,106389051217826614903808017),(288,774709856154362005),(289,12081004709),(290,11544076420),(291,12080947332),(294,162730875092999),(301,10847144912193109417990),(306,38387896309805347247063134),(307,126456052433063),(308,126455515504774),(309,126456052375686),(320,563012082002665504),(321,14794766160564486242338),(334,579411555725583813176189960340),(337,15975366789580596740108),(377,2548009),(383,1866130252360779871084523250941964),(385,38387896309805347112730671),(386,138551887888453),(393,170427993604118),(397,819740900598718518),(398,6752192951796724375576),(399,3481897),(400,154483934134280),(403,195719646969909),(416,34714588987923846693660544102362322735008611319840),(434,2515281252579394438835855339831324),(436,9335106447525834768546),(437,9335106447525364908189),(441,2924841),(443,2793504),(446,9408893424920318804130),(456,270245117116547092),(462,80273342496835),(467,887298196832829572),(468,896305396087570564),(469,950348591616016516),(470,124804368744580),(480,13423386756),(481,13691822212),(485,1468216364308684806),(486,1468229558850871302),(495,1035941177416278150),(499,1873545828867055686),(515,12396716470724299653136),(519,15053020595190753755202),(521,923326993851793540),(523,932334193106534532),(526,986377388634980484),(528,119860593524899),(538,1044947826982305928),(541,12544222867670365020189),(549,8855419053362740494448),(598,39881383643390443131807643919503704200),(601,1950087779065298969),(607,1445725307562500199),(608,176475307556886),(609,1148555905367113890),(619,15570739353),(638,126035018123768025208995866),(650,106390158035981287140098077),(672,12987070831177568550944),(682,311992929939422357805041467422),(688,9408893443614701092999),(702,30239120162838),(719,15705358563),(736,1013430876397371551),(737,127006949040254),(765,175930249289753),(766,131957301805228),(767,1135039063399170220),(778,13503521126143398363182),(779,13503584176538181550126),(781,1860056471401062438),(784,1144046262788341966),(785,1144046262788341934),(786,1080995317645164718),(787,1144046262788145326),(795,1008916274136948761),(806,15532708014095745040434),(827,169328347734041),(830,1711489362825265260),(846,210015244632158),(847,194072326029406),(854,2941239),(862,10330573028283274960903),(863,3449113),(864,65302016953942676236790848202467229700),(865,70730683699002957085638806),(866,104465887043734),(867,11843206029682604670984),(868,14352044302795457003554),(869,14942159955973048942596),(870,9334881264245931221125),(871,1531274456747098185),(872,4612100382582011854868),(873,11843206029682604687380),(874,396334361072549908),(875,100067437764742),(876,176479200444496),(877,15237542059880044871702),(879,3252489),(880,3350793),(884,1855551774141415484),(885,1477290085090721865),(886,3514641),(888,3252501),(889,3252503),(891,3350807),(894,2793793),(896,3514649),(897,3547417),(899,3318043),(901,3547421),(902,3383583),(903,3514655),(904,3547423),(909,115462614098079),(910,29058449444),(912,3547433),(913,14499618255385133416482),(914,14352044320389790793794),(915,14610298719827390726178),(916,14499618272979467206722),(917,14905446625006743552034),(918,15089914065743839068194),(919,14794766178158820032578),(921,4686022485557503213606),(922,3246897190544387260436),(925,3547445),(926,12950091770787864870978),(928,3579091739248066789408),(931,3547447),(932,508960090113024032),(933,129202415255684),(939,3547457),(940,3252551),(942,3318087),(943,563003286043754521),(947,13614093487150222311432),(948,11843206029682604687368),(949,2941257),(951,14942340130748496445506),(952,7159945632336157107926279200702489),(953,572025878327296032),(954,15385134061506068627506),(955,80273342496803),(956,80273342496875),(958,900800198816596040),(961,562998335490113565),(962,17113776240),(964,14647012050793696116740),(967,1134987379439861884),(968,1143994578694602878),(971,7674552683927042113669),(972,1080944183911415920),(977,855784546461016217),(978,819735405523927094),(981,8456732784),(982,3449189),(983,3481957),(986,69520245219352135872159897),(988,3449191),(989,3481959),(994,1035908187637710950),(995,106390084249006641569333277),(999,3481969),(1000,828750302635278469),(1003,15237560108916392214578),(1004,684627416702812184),(1005,1008886589873487968),(1006,810728206269186100),(1007,657604719426961424),(1008,100067639189659),(1009,572025879736934438),(1011,209464549294188),(1012,4686036006804967096358),(1017,3137877),(1018,1603450799382765588),(1028,229252738285621),(1032,138548934582325),(1036,628946080819249230030160732176),(1048,828761849185075337),(1059,68727060471840),(1063,68723033767965),(1077,711649014467035166),(1091,68727060529205),(1093,631420148985217471730276384918),(1100,563009333223489565),(1112,1657393389932978193),(1122,8855473082259450224692),(1132,139651399532613),(1134,98966516506685),(1136,6752319063033396625460),(1139,169881795051556),(1140,3732416506929978754610264835981447),(1142,563012082338275353),(1144,62870009391721022342922376),(1146,21542256676),(1174,270245118056071197),(1175,2892073),(1176,2892057),(1177,828761848849604741),(1178,855785096552554646),(1179,1720444885033467998),(1180,1720444885033271351),(1181,114860497212369227316133956),(1182,4612194975768721825828),(1183,210015244501075),(1184,3416421),(1185,3023205),(1186,1387141674136125465),(1187,1387141674270367769),(1188,140201827098822),(1189,3383607),(1191,292180447668761823200202113044),(1192,35666558553315652246118422),(1193,14093884498192760234015),(1194,3416445),(1195,309521885637935054162676383776),(1196,1135011022027194523),(1197,1396180759362289711),(1198,106389641527147772021833753),(1199,14093884496544902553703),(1200,981888633220063378),(1201,544759509646406076895413289100),(1202,1860056471401062422),(1203,140201826705561),(1204,3383679),(1205,3137917),(1206,38388007008286935719051324),(1207,7010447377619986317336),(1208,123708951306390),(1209,1261023840260243464),(1210,3121521),(1211,37783433377478385121067088),(1212,1612353545167495238),(1213,15680263944040574664742),(1214,2531613),(1215,4353701847613223256096),(1216,113260906021007),(1217,7047444454062500708488),(1218,3137889),(1219,14130642861308324216864),(1220,123153759043680),(1221,3449141),(1222,2548021),(1223,195718640336932),(1224,1148519072331612319),(1225,3416405),(1226,2892117),(1227,3514721),(1228,11843246595068828188704),(1229,11843246596168339816480),(1230,2629941),(1231,20737130528),(1232,14130642861308592652320),(1233,127007687516310),(1234,3449173),(1235,227805752716839498075793948684),(1236,123709152288918),(1237,122059280867463),(1238,140201222725767),(1239,3137857),(1240,846779546632364181),(1241,2629943),(1242,170980568170527),(1243,1445688469291827220),(1244,5940558740998611959838),(1245,67101249760377172994998414),(1246,1337633964206473254),(1247,1139548159443697773),(1248,139101643718728),(1249,62870636653085369849487502),(1250,3137905),(1251,3023207),(1252,197369921388624),(1253,2547744),(1254,1445724208050872380),(1255,196270409744464),(1256,2150158270771006118241827568320546),(1257,1531274456746983475),(1258,905332937381265540),(1259,563012082338332704),(1260,314474552489441286233616998432),(1261,2891808),(1262,436900846807679008),(1263,1053947328648847525),(1264,3416373),(1265,26599393603823845285068820),(1266,26599393603824944998023188),(1267,187473981096004),(1268,3615958200298821156884),(1269,12581116358017210253344),(1270,115462211100807),(1271,9334881264245931221140),(1272,3137568),(1273,29319845722925072281501716),(1274,3514709),(1275,1134990675491397656),(1276,725165861937872926),(1277,123708346982550),(1278,3383655),(1279,2941285),(1280,1720444884563509339),(1281,950360688727212182),(1282,828762947891413043),(1283,4169401060404648001568),(1284,1531272256381411348),(1285,4686022498755535552620),(1286,84122774044702),(1287,101166009729078),(1288,162732620169241),(1289,103366442524835),(1290,3121461),(1291,3121509),(1292,37783433282875301464260644),(1293,37783433282875301464145940),(1294,32988905865236),(1295,828750302635278357),(1296,7416311777694326096017),(1297,1135017065582436441),(1298,900818888030887988),(1299,819740897712480277),(1300,169328817643570),(1301,176475643224114),(1302,32988906012704),(1303,19864657958),(1304,900803494868099096),(1305,38388006873147058443141158),(1306,62870636662092569238446216),(1307,436882152760950815),(1308,115457101795695841719935070),(1309,101708449873944),(1310,1080963974516547638),(1311,900819987542515766),(1312,1720497661725851766),(1313,103366375415941),(1314,4685743240939793858592),(1315,3121473),(1316,25568968736),(1317,12544348968459931197460),(1318,27808540806877109834383368),(1319,2531625),(1320,210564060921936),(1321,7416419867934143488133),(1322,2629929),(1323,2621601),(1324,1387154318989631508),(1325,563017030140428317),(1326,202318529044560),(1327,270245118056071188),(1328,711652310518079512),(1329,66497856883338167377436820),(1330,19865575462),(1331,139102919057565),(1332,21475631135),(1333,1477229061658452038),(1334,3449161),(1335,240188780625112002195844497416),(1336,240188176162202194881391362056),(1337,240188780625112002195978715144),(1338,1711436584052031539),(1339,828761849185280148),(1340,3137847),(1341,270245118056103968),(1342,684626313096658953),(1343,76775644802392793821732889),(1344,2150190453584585897408795909439492),(1345,72845455256526777146785932),(1346,3449129),(1347,1387141674270367780),(1348,195721325019172),(1349,100617461989524),(1350,12581075819022487420936),(1351,122059884126231),(1352,1396180759362314278),(1353,1589840495638397022),(1354,1396185707164639270),(1355,1445724208050831420),(1356,38387896309796549677416479),(1357,628940642055360348704992313486),(1358,563017030878855200),(1359,4612235519711716933724),(1360,14020088513050473627693),(1361,3514697),(1362,2695465),(1363,3137895),(1364,11207442440),(1365,455616644918137069484631015556),(1366,98966515687445),(1367,139650795937950),(1368,3121493),(1369,563000536862203924),(1370,563000536862203929),(1371,1531274456746844180),(1372,436899747296051232),(1373,67102393593621030745907350),(1374,1080973870121197640),(1375,21475631129),(1376,4686036006802953830436),(1378,10067107923),(1379,10330573038178879610902),(1380,563012082338103325),(1381,12101460469257547055129),(1382,195721325019204),(1383,109963242938420),(1384,1135012122142802076),(1385,53332220182557),(1386,1711436586065731676),(1387,15570755737),(1388,109963377156150),(1389,846777897297813668),(1390,1950123513528860710),(1391,99136086609457797950652424),(1392,12101573072442572193817),(1393,1387138925356941337),(1394,123709152682182),(1395,1860051520981450774),(1396,240188176162202194881257144328),(1397,99136086609457797950652484),(1398,10330793722806957973524),(1399,12581075815173995397145),(1400,1396180762315120678),(1401,14610298737421724516418),(1402,8633927506343123763357),(1403,1396183512369258534),(1404,1445724207111176252),(1405,314474553264218049228617482272),(1406,15570755765),(1407,1711436584052219964),(1408,15385147558010628374588),(1409,3407904),(1410,15101288646),(1411,3023201),(1412,34156139337732942744649760),(1413,13288784019),(1414,3440672),(1415,2433056),(1416,2550398984),(1417,29319698112937086100414484),(1418,2531609),(1419,2924873),(1420,1387137825643986969),(1421,13289054355),(1422,1477229061188665369),(1423,13135613052737917583380),(1424,1396185707164614694),(1425,109960826658825),(1426,38386641647448567889256473),(1427,14094090335),(1428,76472896964803700983218340),(1429,571987392601571360),(1430,3481929),(1431,279803768576577355115422490644),(1432,1878069771338743844),(1433,1720444884563509299),(1434,846779546632364164),(1435,1860056473481953374),(1436,896317493198864519),(1437,900799097895395409),(1438,66497856775238581375606917),(1439,103366375415972),(1440,828761847171096613),(1441,1144046262788087982),(1442,13171371625532701048840),(1443,2576140873485644109582156943425570),(1444,15503794360),(1445,180877246955600),(1446,35667481138247558564167718),(1447,8486448130995493683353),(1448,69521019982603230599364742),(1449,122059079540889),(1450,6789154008234084974727),(1451,262468376417292007190525165572),(1452,6789217068524942598277),(1453,196270409760876),(1454,13208422764408774385734),(1455,309521886043754411086131462164),(1456,129208253546568),(1457,101167352012953),(1458,1711436586065731644),(1459,1071983720075149383),(1460,1040455769877504071),(1461,1040455766186188839),(1462,563017029805178925),(1463,70428452334171292339421334),(1464,70428452334171292339421337),(1465,6936804533563037032601),(1466,8523251547150365376687),(1467,75564874335441879479607453),(1468,195726290993188),(1469,195726291034148),(1470,846777897163235461),(1471,8560329705971109666951),(1472,4612235519711582584912),(1473,37783433354950490037305412),(1474,4686036006805302902864),(1475,140202833658006),(1476,12101460473106039078929),(1477,8523224525002509566087),(1478,67102393539577835217404049),(1479,9371774752393350332566),(1480,828762948898250902),(1481,4685981958111276531744),(1482,1612353545167495206),(1483,1657394489444892775),(1484,29058629664),(1485,3547168),(1486,631420148985217473379543826582),(1487,131953275027621),(1488,628944268906646712829074391188),(1489,1711437685778513980),(1490,6494006103054195196039),(1491,85772108734599),(1492,7010591510958326341767),(1493,563009333223718944),(1494,563012082002788384),(1495,6789226065828525580436),(1496,1720444885033468014),(1497,1135007172124975158),(1498,1135033560404377661),(1499,1135017067729715261),(1500,1148518522441425049),(1502,1720444884832100455),(1503,1720444884831944759),(1504,99136086609457797950636040),(1506,27808540784355812424450056),(1507,29319698058874099161309192),(1508,5111761486349851738217713976467481),(1509,2301984),(1510,396334361072533512),(1511,126037453499358649667747908),(1512,563012082338332697),(1513,127008492822678),(1514,414379549732896788),(1515,17614137143734695041566215820089171988),(1516,103366643876021),(1517,119988322814686348131360772),(1518,1612358493171146807),(1519,1720444884563533915),(1520,123314603042287727034376258),(1521,1139540462862303411),(1523,16845947030),(1524,1135007168165814326),(1525,12986944727089064181791),(1526,24696987755),(1527,2424867),(1528,12544222867670364823577),(1529,1072082672824384269608223449096),(1531,127007687098503),(1532,15385147569556104609860),(1533,8560226109437932347527),(1534,5152326294677118008088753260986393),(1535,2576145826152753825189215156305945),(1536,42208100555864162970653952435095339033),(1537,4686004472810677403680),(1538,229255422951492),(1539,1531277205727543364),(1540,1396180759362084883),(1541,11879620740),(1542,12987079838376621965344),(1543,10330573015638824132627),(1544,38386973864503724363481108),(1545,846776247694557221),(1546,1042402339270335122833462730760),(1547,70730204146716782342979716),(1548,140201827025055),(1549,13208400238163494748215),(1550,77077876257296451115409433),(1551,1144034165945630846),(1552,2695200),(1553,140201827098825),(1554,572019281995890743),(1555,13208440774408767553606),(1556,1612358493171146822),(1557,1044949476249313415),(1558,13578136765867707899912),(1559,1477229061658451993),(1560,9371927887426608054398),(1561,8892375589155761168519),(1562,108203546859990918712016966),(1563,13208440778807485194310),(1564,106389641527147773028835360),(1565,983009019246889175554267013145),(1566,23891640355),(1567,896302094599389212),(1568,11437512780695877181465),(1569,14130629316420755996694),(1570,1589840493758832662),(1571,1603350194404737092),(1572,195729982103619),(1573,12987070831177165832224),(1574,208924121587772),(1575,1711437685778686012),(1576,1878069771674329124),(1577,1878139590662692899),(1578,1044945627757215876),(1579,572019281996005431),(1580,113812742332566),(1581,208915598639163),(1582,186923151458371),(1583,3122431029108740097578176810877354502063915033),(1584,102762089264507195226267671),(1585,9371774752393149046942),(1586,195720317673477),(1587,12433582936723997425730),(1588,326704473133971859951474245113860849795076),(1589,1477229061188640793),(1590,23891632164),(1591,13208400238161615544358),(1592,1720444884832075831),(1593,1878069770264969293),(1594,1405117106305087728016414574743911964950659097),(1595,1261056276323049477),(1596,6896281736338437274153251925704708),(1597,13208400238163494953039),(1598,1135029710100594718),(1599,195720318345284),(1600,122408425186410819356295234),(1602,1603335349655412804),(1603,119688342092277903713206338),(1604,12101460473106039095321),(1605,7748752016770491319457928652120096),(1606,14021128846213328175164),(1607,108312969494662),(1608,175930249535520),(1609,19864428549),(1610,76171181892585480710758425),(1611,3246789104153330352136),(1612,7748752016770343659936946055667744),(1613,1612345298024710199),(1614,855784546461073567),(1615,10067107911),(1616,13288333335),(1617,14899396679),(1618,14093884496544902422607),(1619,23891632196),(1620,1720444884563640379),(1621,67798092583308796723186708318672650271),(1622,846777897163325491),(1623,196819494158391),(1624,114860497212360430954618957),(1625,15053047628335000698926),(1626,12064648055249806393410),(1627,436900847076180000),(1628,563003286044213280),(1629,519994661907013369447810539528),(1630,68725651234848),(1631,345753139336764988787132053453595547516953),(1632,1445720355263365142),(1633,21542256648),(1634,52251047483321007848601606622814134302553700126095283760983687193),(1635,53338944887753052345080533060382040072),(1636,1044947826981871749),(1637,115462211297415),(1638,1531274456948473924),(1639,69826371108896),(1640,197370860912734),(1641,572017632728563767),(1642,34156139337734042524712992),(1643,196819964190775),(1644,56629546901512),(1645,10367466530177341227016),(1646,463908148705787912),(1647,1860056473280626782),(1648,209464213651524),(1649,4612235511464171544653),(1650,26598397344524329598238728),(1651,31133086729749247499091976),(1652,1396146123605008409),(1653,1531339877957435460),(1654,1085494517749588104),(1655,8560226111637156855941),(1656,56628540080136),(1657,1589821251902799892),(1658,9372080983420290474079),(1659,56826192044970959208398996),(1660,103366375415980),(1661,72844495683521784043536415),(1662,594258371649857376614191693849),(1663,39187917742178184314572785094112432154644282867737),(1664,3375136),(1665,1315888261392481241024043300210550825380159494),(1666,38386973864501521582104601),(1667,396334361072549896),(1668,3246874672546653085704),(1669,122604002762782),(1670,42207857213966458179174041289096405017),(1671,132497661468739),(1672,77074592480154952510398496),(1673,2940960),(1674,5172638434186997626785230817255456),(1675,1711436585126076507),(1676,8276163990502839735544262309847106),(1677,15938423779432348647456),(1678,572008833413808150),(1679,572019281995685920),(1683,8560329705973257519238)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751070,get4 s2751070 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751070 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a5435786ab1791 0x29fc2758cfa84ff 0x253619a886704fe 0x2b0e20184350961) (w 0x2b0e56184570805 0x31525ddc5e70b3d 0xe41fe4bc38122 0x15d42478bc98806)) (q (w 0x51427184e50976 0x34225f2cbc3001e 0x1e466c887109d6 0xff25fac3c507a6) (w 0x10442478c838786 0x138c27284bb0aea 0x2f940068c5500a6 0x15dc0a386af17ea))) (q (q (w 0x147c5844be58182 0x12142f684eb17eb 0x307443b887919f7 0x32fc43b4d098d56) (w 0x21a44398861197f 0x25345f28d0914fe 0x2a433183350142 0x13ac6638398929b)) (q (w 0x13ac65d86590a3e 0x11ec6624be58a3e 0x1ffc606858d1916 0x232c32e8bf30f4e) (w 0x147c3348be507a6 0x1ad435788d311aa 0x1e405083e10c52 0x13ac44088cd1186)))) (q (q (q (w 0x2c343298c1497cb 0x212c46983710d26 0x143c290851f0bd6 0x1e9c3ea858d0c66) (w 0x2f94468848517e6 0x2a403c88c309d6 0x2c3619a894d0382 0x24ac28f84eb1975)) (q (w 0x138c2a181111a3a 0x126c03c8c0109be 0x51c5e18bc9091e 0x1dc42c34be58182) (w 0x22a449589190a3e 0x245a5f9c4eb11e6 0x25a430d893704a6 0x2fcc32f83990e9a))) (q (q (w 0x1542a185c917e7 0x27b462a84e50caa 0xf845f2800d027e 0x300666c891897cb) (w 0x225428f8d030999 0x336448b88df1222 0x44427084b509d6 0x264c35f81590d7a)) (q (w 0x15141cc874f0ea2 0x13ac600865f0a92 0xf4c03c8bf30a86 0x1ad43578be5078a) (w 0x13ac6834be587c2 0x2fce03c84e50222 0x336448a8cfb122d 0xf141e98c1580f2))))) (q (q (q (q (w 0x2fce2b886ab17e6 0x265c0ac8ca10b15 0xe643a887550d7e 0x2f0c5e4846b09d6) (w 0x12144ee4bc3828e 0x322c67889149917 0x1542a185c909d6 0x27b462a84e50caa)) (q (w 0x3045e1800d027e 0x22545ff4bc380f2 0x336448a88df1222 0x2f0c1e283d31802) (w 0x25345868be517e6 0x28433180a900f2 0x2536350865a8153 0x2c3658d84df075a))) (q (q (w 0x333a13fc27f10cd 0x94c2be4bc38a9a 0x25364a684de97cb 0x1d3c3aa8c7319fd) (w 0x1e64521834f0736 0x151c2a584e50286 0x13ac28f8cb90a86 0x246c45088770f0a)) (q (w 0x151e58d869511d6 0x1e3c509834f13ad 0x2b46554bf38756 0x5644eb806b10f2) (w 0x1afc3e789971892 0x1d54076894118a6 0x1cd43a787510ea6 0x84521834f0736)))) (q (q (q (w 0x50c275874917e6 0x1a9c3624ca18222 0x32842a34cab89ca 0x2c6c4c886ab0baa) (w 0x174c5dd82e9129a 0x2a40508cab0cca 0x2a2c5428a648a8f 0xde41cd810d0ea2)) (q (w 0xea41428a43069e 0x4ec124822b04d2 0x19ec35184e10652 0x1aac174865b0d42) (w 0x136c5078b508cf7 0x2eec33d46a38622 0x174c2a383d50d46 0x151e05080a90cca))) (q (q (w 0x1a442ba8a43082d 0x332c26f865b0a0a 0x3412282cb1b05d2 0x24a442d84eb0a9a) (w 0x15345c9467b90ee 0x3cc42f884310aa 0xd3c33d84eb0e6a 0x2d443668a430222)) (q (w 0x2eec58d85050756 0x17542bb86bb0ba6 0x50c1748c630cca 0x1a445214505971e) (w 0x4ec26d83a90cb6 0x318c5c781430a0a 0x1aec17485d31776 0x141633285d50aee)))))) (q (q (q (q (q (w 0x2a2c56d8371021d 0x43c29d86928cf7 0xa9c53b82ab0032 0x15bc33d82450516) (w 0x332c27286510976 0x9a40308015001a 0x14140a08b91065a 0x51c17485470d76)) (q (w 0x19942e985d50aee 0x9fc153c0a10152 0x1fac656864c84ff 0xd0425b866b01d2) (w 0x181c2c3855517ae 0x2d343b887490c0a 0x17b414084eb069e 0x94c2ce851f13ae))) (q (q (w 0x21dc43888790cc2 0x3074434887310c2 0x174c2ea83e104fe 0xa9c05080a90cca) (w 0x1e6213fc6ab0d2a 0xfc184434197e6 0x161c63a858c807f 0x2454275851f0ee2)) (q (w 0x246c45088d10f0a 0x141634a83e111d6 0x9c22a3c9d711a5 0x245c118864d84a6) (w 0x1cd407489d70616 0x1d44542854709d6 0xfc1a785050736 0x196425e81110682)))) (q (q (q (w 0x174c2ea84df09ca 0x26b42b886ab0cca 0x34443d245058142 0x19ee35587990f1e) (w 0x1e1428f8c1518d1 0x1d261e286ab11a2 0x203401d80b311e1 0x24cc242830f052e)) (q (w 0x147c4258b09021a 0x234c64a84eb147a 0x3452478c011119e 0x2f6447849338d56) (w 0x24cc46989d7069e 0x138409c867b0d56 0x19942ea8571135a 0x4e433d80210e92))) (q (q (w 0x15c42e985d509c2 0x14141fa83f9135a 0x2a433282a704fe 0x32bc48b467b8142) (w 0x1d344fe854713ae 0xfc3a4834f0736 0x196425e83410042 0x175428283c50cf6)) (q (w 0xa9c05486650ba6 0x28413f89ad0d56 0x218465f886684ff 0xd0653f886910e6) (w 0x138467e85431a09 0x13ac25e813901ce 0x112437c8c5e8a0b 0x162c30d8cd30846))))) (q (q (q (q (w 0x12ec2a1856f0896 0xf5409f89ed09ca 0x2284475834117fa 0x197c2758c0304a6) (w 0x34722a3c8d11252 0x137c27185430222 0xd3c16e803e8cf7 0x1d5c3a383951642)) (q (w 0xdc45f88cfc8e93 0x19ec32c84b5007e 0x1e2c3df85b7078a 0x1dc428285470e92) (w 0x13ac32f82530b3a 0x22844688929122a 0x1aec2e983e111d6 0xa9c13f83410aee))) (q (q (w 0x28405486650baa 0xfd42218c168a0b 0x19d4346803b07e2 0x196c59484e30d1e) (w 0x27b43d282ed0272 0x1a4a2a3c883119e 0x43c122853b0556 0x2aaa155c309060e)) (q (w 0xaac1b78371048a 0x13942b780190557 0x12ec1d583d5027e 0x151c3288659097a) (w 0x1a4a1b7c883119e 0xffc3298439086e 0x10de1df8b7d007e 0xd3c1b88a270e69)))) (q (q (q (w 0x15a40888013086e 0x1c6c46784df09c6 0x14840798068886f 0xe6c42580698e9e) (w 0x12d401f834f06e2 0x16c41e284370cb2 0x167432e836f1a26 0x232c46a84eb0c06)) (q (w 0x721b7cbbb028e 0xec1f883f50886 0x17a434786750d1a 0x4e432d8b2909c6) (w 0x1c6c4f68bfd05da 0x2ffa21bc5770d76 0x30c42ec889b11ca 0x4fc272856f0032))) (q (q (w 0x12ec1558bfd07aa 0x10dc3288659097a 0x15dc35d8bbb028e 0x22c05180ca8557) (w 0x322c2c5881908d6 0x22a448c8c310ee2 0x75468e84eb11e6 0x150c2b48111039a)) (q (w 0x3c1f084df09c6 0x14ec0df40a38e36 0x434105809f0026 0x217c40c8a6706e2) (w 0x24946008d0d00f2 0x2fb446f8bfe839b 0x2a143e78bdd17de 0x1d343a8875313fa))))))) (q (q (q (q (q (q (w 0xf140e641d58732 0xaac0ea871b0146 0x15dc35d834106de 0x1414153827f0baa) (w 0x28405486650ba6 0xe6c034885e8147 0x12d401f834f06e2 0x13ac0ea80a30cb2)) (q (w 0x1aec2e9836f0556 0xa9c13f83410aee 0x28405486650baa 0x4645f240698a0a) (w 0xefc24e83fe8143 0x12fc1cc40a38116 0x1ab418940a98cd2 0x13920eac5b7039b))) (q (q (w 0xeaa13fc3d50286 0x261434b42a7897a 0xf0c1ff42ab8b0e 0x1a5a1a0c3ab00aa) (w 0x80c034436f8cd2 0xb4c05980ce886f 0x12fe1c08b748873 0xc32282c5d50d75)) (q (w 0xf1420145478cb2 0x1a363b083cc8cf7 0x11b41f2844d0b15 0xecc2fb85a48d1f) (w 0x1d261e683e48e6b 0xf2a3b8cc7b0b15 0x4640e4481980a2 0x23c612c83189107)))) (q (q (q (w 0x1cac39386cb17b6 0x112422285b09267 0x235a3b8c771129b 0x26161d0839f07ca) (w 0x29960688033019d 0x137a53fc54b0b15 0x3dc26a4aab8ace 0x19844994b29877a)) (q (w 0x17142e185c69267 0xd6c34245c38d2a 0x2f6606f819697af 0x2f223dc47b0b11) (w 0x2f60ee81db0596 0x9925f8c7750fed 0x99632e86030cd2 0xe2e1c5828f071d))) (q (q (w 0xe3e2f686691415 0x282e046810b02e5 0x134a5f9c83102e5 0x1fac4d287ad00e2) (w 0x120c3b388b097fb 0x19043238b5e8ecf 0x134c321868896bf 0x1ec43d789f50fda)) (q (w 0x134a344cb5f0b4a 0x15c1ef4bff93ea 0x19f633e85989803 0x5ba5bfc05516fd) (w 0x138260ac32d00aa 0x2240b94c1d826a 0x4d450184e29863 0x318e242863298bf))))) (q (q (q (q (w 0xf7a634c0870755 0x138c2708c7588ba 0x4ac0b84c7b897a 0x1a72645c083041e) (w 0x32862a68c958c06 0x32ae3188b070b19 0x32b6032811102dd 0x5c2657c08902dd)) (q (w 0x1a2a65cc0830266 0x14c0b94cbb942e 0x4bc0b64cbf82da 0xc2c53b8244998b) (w 0x171401585c6998f 0x33ee1c087a299a7 0x33f605982bd0191 0x37267fc4eb0a81))) (q (q (w 0x340e0068015021e 0x2ea61748ba90d89 0x28e2549ca930b0d 0x16746234a398cba) (w 0x34161e983fc988f 0x25b24e2c9c50c59 0x25b6334852d06c6 0x2e3a684caa70d31)) (q (w 0x2ce40a184e50abe 0xed426a4d0d85d2 0x16742d34d1189d2 0x1cac383817c9a27) (w 0xc9c5cd87b29a2b 0x2e6e0f983a5073e 0xc5c3a187bb1835 0x1cc43308ae69a43)))) (q (q (q (w 0xb7c1e9894711be 0x138408884df1186 0x552573c5090a0e 0xbec39c870109da) (w 0x3c40fa8ae711ae 0x5140c2884d06b2 0x44446182df105e 0x2b9e284850709c2)) (q (w 0x23ac691c35b110d 0x236c35b86b911de 0x138409788691736 0x37c283850915ce) (w 0x2b9e283850909c2 0x141c28480df09c1 0x167e1e9859e9737 0x1bfc635cb2d18d5))) (q (q (w 0x235c03f84ed12e6 0x20bc472865b0b3e 0x34822cfc84d0672 0x25ce1d283a10cc2) (w 0x236c690c6b711dd 0x13b45e28bc70a5a 0x2f1e079839f00fe 0x235c1e9897311bd)) (q (w 0x7d42cf82dd178e 0x4440a28185109a 0x142c46184e109be 0x20bc5cd85070a12) (w 0x167e57388af0672 0x13ac063c0c702a9 0x25ce07981f70a42 0xd8429681f50ee5)))))) (q (q (q (q (q (w 0x1adc35888ef11e6 0x614426897311b6 0x4441cf8147028a 0x142428384e101be) (w 0x1ac43b988f292e7 0x21a429681e706c2 0x22435c84ae95cf 0x85c0b98a530b32)) (q (w 0x23bc573884d020e 0x141c20a84190d6e 0xf4c46b44af8a02 0x133412984e911be) (w 0x1d3c4a589930626 0xe8c28f83990e9a 0x153468e4ae7873e 0x2e6e0f986ab11e6))) (q (q (w 0x7cc5cd8ae711dd 0x254c2a68c4295cf 0x12bc57388da9737 0x25cc417812f10d2) (w 0x137c08880df073a 0x141c28488c309c2 0xb745ac44af8b3e 0x25ce28f8c5c8b3f)) (q (w 0xc3c18482ed191d 0x3cc29084d495cf 0x173c60d88de978f 0xe841f2847f11d6) (w 0x1eec59683a5073e 0x34963a783929887 0x1dca694c52d18b9 0x34b61b08d2b8a5a)))) (q (q (q (w 0xb7c1ad87d70dd1 0x258a374c3a50746 0x8440c84d2f8156 0x4c1ce4d31842e) (w 0x34d62498d33803a 0x213269bc0fb05f5 0xe8460d4d398302 0x127c69a4c1b874a)) (q (w 0x34ee1e984009a6b 0x21a2641cbc91905 0x1bf41ca4d399a72 0xe8c07d835909a6) (w 0x10dc41746fd873e 0xfc69fc3391a7b 0xd1437e88af1a83 0x21340ca852103fa))) (q (q (w 0x35161b88d409a87 0xe7c1d183770999 0x351e4e5831686ef 0x1ad44754d498cbe) (w 0x1d544cb8589090a 0x203c434854d0732 0x4440b582150412 0x20bc083808d1a92)) (q (w 0xddc27484eb11ae 0x4bc0b5437785be 0x20bc40781070112 0x7cc101820510d2) (w 0x3514457837703ca 0x174c46f43779a86 0xe941cf83269a93 0x13343c387af1a97))))) (q (q (q (q (w 0x1eca6a6c39f0746 0xce401f471d8e3a 0xddc35588f29a9f 0x354621b88ae86ef) (w 0x1aac479826d1529 0x1e2c3a3870302b6 0x13ac07c84d113ca 0x27961cf83a30406)) (q (w 0x41c0df803302d5 0x17ac3e786329aa7 0xd2c1cc86930ea6 0x8244078197090a) (w 0xe742578d53042a 0x1ad447589e5105e 0x1c3c0e24d559186 0xc5c43487450a9a))) (q (q (w 0x5d46aa8111025e 0x197c4f2882f05be 0x355646186ab11e6 0x8140df809f101d) (w 0x20bc0838d5503ca 0x35561ce88c313ca 0x13a41f588090ec9 0x5ac032808d11ae)) (q (w 0x41c1cf83a1025e 0x6940cb89e5105e 0x22bc6aa834f068a 0x350c1bb850f1a8a) (w 0xdde46184af073a 0xdde1bb86b711b5 0x279619c8b7d02e5 0x4341b881a71a7a)))) (q (q (q (w 0x236a0d3c6b711b6 0x351635b8d43886e 0x20bc19c820914c5 0xdc408681a71a8a) (w 0x1f841a48197032a 0x69e1ce84af06ee 0xbf41bbc73b0f65 0x235c1e784e28fc3)) (q (w 0x138422e84e29a8b 0x311662285869aab 0x3944728d550039 0x7f45034d5781be) (w 0x268c42688d70a42 0x15d44758bbb0302 0x1adc35a86ab11b6 0x1044071865b0742))) (q (q (w 0x355c06f80e509c2 0x2eee1078a20940f 0x34e26abc3390611 0x15d269cc1f303fa) (w 0x356627084e308ba 0x22bc6ab8069105d 0x1ffc3ab839506b2 0x197c27085430d36)) (q (w 0x34e46ac8181109a 0x39406d86b711b6 0x19cc47980e301be 0x9e2071ca070cce) (w 0xe7c40482370e32 0x694457816b00ca 0x37c06d834f06e2 0xce437e88ae834b)))))))) (q (q (q (q (q (q (q (w 0x236c0b68d390a42 0x21340c989a90396 0x37c07284e101b6 0x38c1a281a50ce7) (w 0x1bf62758bc6834b 0x236c1ca874f1326 0x21340c981f51352 0x1c3c39c4193873e)) (q (w 0x4640f58947038a 0x6041b88869115e 0x5d427085430326 0xd141a780df01ca) (w 0x69c07181a5105e 0x23aa071c4af1186 0x306a0c9c6af12ba 0x80c0c941a58cc2))) (q (q (w 0x69e4fe81a48327 0x237a503c56d09c1 0x139c1ec8bc7834a 0x25a44a988690ade) (w 0x13a44b9878113fa 0x281e6a28a0711e6 0x2e6c3cb81f1101d 0x514479846508ae)) (q (w 0x308c26f88690322 0x5d446183cf0e36 0x44407188ef095e 0x21a2232c0df073a) (w 0x137c47981d312a6 0x80c56347979292 0x64e0c9882e9293 0x65c1a583470d51)))) (q (q (q (w 0x147c257819312ce 0x25cc4c9879d01be 0x38c47788db09d2 0x21a4097882e8327) (w 0x64c47989531292 0x25a43cb84dd08be 0x25cc3c587810e06 0x44423288d709d2)) (q (w 0x23bc46d88c3140e 0xb7c457419381c6 0x1fdc0f289e50eea 0x254c5cd8107068a) (w 0x4bc4348191032e 0xeac0ba83a50746 0x197c0888889097a 0x1d5c55f445f8cd2))) (q (q (w 0x119627589730f16 0x16c222fc45f105e 0x18744fe88df0cc2 0x25cc35487810c02) (w 0x20bc0a284eb03a2 0x23bc46183a50742 0xe520e8c8db01c6 0xd6c33087979982)) (q (w 0x187416f88df03e6 0xd1c6ab86a9115e 0x6440cb8107068a 0x23cc0e8812f10d2) (w 0x230c08884d908be 0x236c07188ef095e 0x12f41d586590ca2 0x26120e8c8890326))))) (q (q (q (q (w 0x25cc23f8787165a 0x235c35784e911d6 0x117e2b684e5079e 0x3a44578d57105d) (w 0x25cc26982df09d6 0xd143fb89930eea 0xe8c434819712a6 0x197c28f83a5073e)) (q (w 0xf3c46b44d98cd2 0x350230ec4e909ca 0x1a1c4578949869e 0x27d43eb87ef05be) (w 0x15bc30e89730f02 0x23cc32f866909b2 0x12f41d581d108be 0xe8c44481930cb2))) (q (q (w 0x147c25788c3074a 0x64e07188ef11b6 0xe740c083611099 0xb7416f88af1292) (w 0x197c33487d70d0e 0x1e0447783a50746 0x13820e8c9f50fde 0x1ebc624445f81ca)) (q (w 0x136647789730f0e 0x236c26c86af11d5 0x25cc28f81d111e6 0xa9a26cc8ef11b6) (w 0xf4c2e984df1792 0x1634235847f11ae 0x1abc475862503e6 0xa3c1a583470d52)))) (q (q (q (w 0x2f6422f461d9112 0x254c479861d032e 0x25a428f84d910d2 0x25cc4c9879d0f02) (w 0x161a22fc8ef11b6 0x147c43484d983e6 0x236c4b989930f3a 0x342a30ec54311de)) (q (w 0x117c30e81c103a2 0x23bc46d851f12e6 0x6040c6867288bf 0x3a40b5808d073a) (w 0x72c68581d109a6 0x23bc28f839f0746 0x22ba0c6c12f0382 0x82419c884d01f6))) (q (q (w 0x746074816b02de 0x18763c089fd1835 0x237c33081d109a6 0x12f41d583d3011a) (w 0x4bc0c684e109ca 0x147c1cf83a31112 0x295c0b5418d91de 0x3c0468191020e)) (q (w 0x19ce1298a9083a3 0x25263308339115e 0xe7407289a3178d 0x27f43c5875703a2) (w 0x174c21a41d18f02 0x1abc31289e587a6 0x7cc0e285430d52 0xd2c1a38013011a)))))) (q (q (q (q (q (w 0x37c5ec839d051e 0x254c47981d10222 0x1e2c3c0871112d2 0x21a4477817511ca) (w 0x1146ab824283a3 0x4c04680ab077e 0x6441448349068a 0x239406f8bd9073a)) (q (w 0x174c32a8d268323 0x252446f89a307a6 0xd6c1ca874d1296 0x5bc0f28339115e) (w 0x25fa1a5c8c302d6 0x94c457897f86b6 0xfe446f84d70cc2 0x39469c84e31346))) (q (q (w 0x6441a5808d073a 0x6340e884d301d2 0x13ac274882f11ae 0xe7c1d1819308be) (w 0x236c28f84af1186 0x34d2072c0e311de 0x2fc449c418d91ca 0x1574479865f0cd2)) (q (w 0xb7c1d283a30a86 0x64e35888f28323 0x180c5de8aa70b61 0x31220e8c3a50742) (w 0x117e3fb834b9282 0x24e2257c55f10d1 0x197c60d87bb0ff6 0xd843b944d38a86)))) (q (q (q (w 0x11ac2878598940f 0xe64319868303ca 0x1ebc3ab87cb0fda 0x17b462487b31282) (w 0x1ae44758b9b91de 0x23bc33480e5178f 0x7ac2574bd981c6 0x24e43ff87570732)) (q (w 0x24e2257c54311de 0x150c22fc8ef08be 0x1ae44758bd917e3 0x38e07188c301ca) (w 0x2f6662489ff1835 0x1f866a582370fc1 0x38e07280e30325 0x39626f805f09c1))) (q (q (w 0x23ac22f85431735 0x1ac447986690d72 0x1e1a0c9c8c311de 0x119446d445f9886) (w 0x31720c9c8ef0326 0x117e28f84e908be 0x236c698866302e1 0xf5402b88d708be)) (q (w 0x5407284e50976 0x134c47944658266 0x2f6447544d38aba 0x117c46b8bd98baa) (w 0x23bc23284d311b6 0x157449c88f289a7 0x117c3d488db12d2 0x174c47588d71892))))) (q (q (q (q (w 0x150c26988df0b9e 0x64c41788ef08ca 0x22ba0c9c0e31186 0x55c6a580e9061a) (w 0x1db43b287031282 0x13b403f846587d6 0xe840888133105e 0x46423244d3873e)) (q (w 0xe7c1d084ed00fe 0x34c619c8b3488cb 0x2bc0b581e5038d 0x92c373806500fa) (w 0xd5c54886c104f2 0xc47188850812 0xbe44618009000a 0x1d1c39087110e76))) (q (q (w 0x8dc3f087b301d2 0x34c445782df064e 0x9142698465105e 0xa2419e8349068a) (w 0xe941cf8869032e 0x3400a81751186 0xe2e988d701c6 0x22bc1b8866314c5)) (q (w 0x143c2908d4b109a 0x1344367894101d2 0x310c53587870eca 0x72c46d84e908fe) (w 0xe842a180030abe 0x64c461839f0746 0x174c46b85cf11d6 0x65c14482448007)))) (q (q (q (w 0x139432c813f09a6 0x71e006801501ca 0x13940e3813f12c1 0x38c1ee80150006) (w 0x392001c5d311ae 0x38c00185090a0e 0xd143318b348007 0xc340d48692838f)) (q (w 0x12ec0e3819506e2 0x8c42f586510cb2 0x16a42d280e5115e 0x541d2839f1a96) (w 0x13a457541a9801a 0x13920e3c39f0742 0xcf609f81cb87b6 0x342c35a8c9511d5))) (q (q (w 0x1adc46d854314d2 0x1d5c4a087fb0352 0x306c3df87b70f76 0x230c0c9800311be) (w 0x26ac434400381c6 0x23ac0e38ca111ae 0x2a8c35b86b511b6 0x16ec3dd87fb0f7a)) (q (w 0x1aac47588f30c06 0x94c1d283a10d6a 0x1cec1ad89468327 0x69c3c041a98f16) (w 0x236c28f84eb18ba 0x19a40e888eb0d72 0x13ac30e8c5c834f 0x23cc35888db0a3e))))))) (q (q (q (q (q (q (w 0x64e0c988ef034e 0x6943df87471291 0x64e3328193105e 0x28cc68589b51291) (w 0x6441ad88db0a3e 0x135c33288af05be 0x1c3c3a2419184a6 0x46467481eb038a)) (q (w 0x186c3cd8cfe834f 0x342c2af88db0406 0x69e2a181a710d2 0x94c0d38191105d) (w 0x16920c8c19302ea 0x33442d841a78d02 0x1aac47588f30c06 0x23bc1d283a10d6a))) (q (q (w 0x230c0c985430322 0x189a0c8c00301c6 0x17242e2826108c6 0x115c25d80188327) (w 0x100c21a84e309ca 0x25ca130c05500ba 0x118c2ba434589d2 0x17428385cb0d4a)) (q (w 0xf7427180e5027e 0x12bc41743498caa 0x1adc358813311e6 0x19541a484e301ca) (w 0x1ae40c9434987ba 0x172402e8b8709ca 0x1fcc49c443587ba 0x150c35a88ef068a)))) (q (q (q (w 0x171430c88f309ca 0x13943528192868b 0x235c21a88db068a 0x17242e2805d04c2) (w 0x64446f83dd0692 0x38c46188e50006 0x17435284e48007 0xf741a485c90b8a)) (q (w 0x25043558c488323 0x23ac46b81c70eca 0x23cc0c885cf0ba6 0x64435888da8323) (w 0x198432f88df11e6 0xe07188c30006 0x38e2d289430c59 0x64626b8d23115d))) (q (q (w 0xe7c1d180f909a1 0x71c58b8326868b 0xe941cf85cf11d6 0x1efc3a38b208693) (w 0x16ec257c64508cb 0xe941d0860303a2 0x157c4d544d384a6 0x142624c85988a0f)) (q (w 0x6322ddc1eb0729 0x64699418d8032 0x124c472818c8c3b 0x124e472861c831b) (w 0x5aa0e5c1330395 0xac42ff461d81d2 0x155c2ad84928bff 0x1b0633486e88d03))))) (q (q (q (q (w 0xd841cb834b0e9d 0x85c47788eb109a 0x166435b86b903ca 0x1fac3d68c48872f) (w 0x1ae447583611746 0x143c35888f311de 0x14d429b884d072e 0x2fc44754397872e)) (q (w 0x1ac447983970d72 0xd6449643978d6e 0xd7c15b8d148a6b 0x33a444181c506c2) (w 0x4640f585bb1922 0x1d1c388855f10d2 0x23bc49c87ff0eae 0x150c35886b711e6))) (q (q (w 0x103400488e3110a 0xe6215bc397105e 0x34b40be470f83d6 0x1b9c38280af0386) (w 0x221420487230506 0x1034004800511c6 0xd7c550400583d6 0x5642638ad48013)) (q (w 0x24002807902a6 0x33a434c82e50572 0x25a44aa86bf1882 0x1d3c3a8870d1296) (w 0x4640f5870f0e9a 0x19a432f86b911d6 0x1ac447986b711de 0x8342cc40059186)))) (q (q (q (w 0x27341ca40098a6e 0x21341b081f5015f 0x19a400288690012 0x1ae447988ef11d6) (w 0xe5c41786b10d6e 0x2e6a002c8c3056e 0x23bc47586690d02 0x1ac435b86b911e6)) (q (w 0xd3c1c94005800a 0x39625d80e482fb 0xc2868667178d 0x142ca84bb0cfe) (w 0xa0e5ec8d488387 0x69412485cd11bd 0x1d8c39089fd04ee 0x203c03e83e90eda))) (q (q (w 0x125422c845511ae 0xe840e18493091a 0x1423588c3073e 0x70e1a58764834b) (w 0x235c407807d07d2 0x634246849511d6 0x11ac1cf83a10926 0x1654286418d8cfe)) (q (w 0xc0d2864f0caa 0x137a001c005031a 0xc690418d8caa 0x29b43a840038d02) (w 0x23bc3348b9a834b 0x1ac435b859111e6 0x14001849f11d6 0xc69f88da8007)))))) (q (q (q (q (q (w 0xade1ad82f8800b 0x70e33f81c31309 0xd6c1a5c74d0725 0x230c0d48972872f) (w 0x644417800311b6 0x6a403488ae8353 0x236c0c8882f0406 0x198446f40698006)) (q (w 0x1a40d4c2830ba6 0x1a633f88c30386 0x6a40e1c4d71a79 0x236c034847f11ae) (w 0xa0e46180030cfe 0xe5c204c9fd0b6d 0x198414188af04a6 0x230c1d283a111be))) (q (q (w 0xe5e21b833a8507 0xf4c201808f105e 0x235c0d486650506 0x11ac242847f101e) (w 0x236c461867f00d2 0xc6a140698006 0xa0e5a481470676 0x1722206c4bd1345)) (q (w 0x174c1e98d2704c2 0x25943d48d4a84c3 0x268c26f81110a86 0x22bc249c2610caa) (w 0x174c141882f09ae 0x23cc46188e507a6 0xa0e03488ef0d56 0x237c24fc65f09a5)))) (q (q (q (w 0x23bc35588f30506 0x5b2141c8c300d2 0x14417884d0212 0x22bc0f2820303fa) (w 0xe941cf83270732 0x1d944a0876d0eae 0x236c46b847f130a 0xd92002c2830006)) (q (w 0xe641c982e503fa 0x238c4428327062e 0x236c46183a5073e 0x17c400281110006) (w 0x1f4c318860b0c66 0x2a8c3ab87471282 0x11fc4c2876d0eca 0xa0c00188db11ae))) (q (q (w 0x1aac47988c30cbe 0x1a72002c06911de 0x6444174069930e 0x230c33f81a909d6) (w 0x236c00284e911ae 0xf4c24941918006 0x23cc32f84d311be 0x23940c888ef0d56)) (q (w 0x236c27488d71186 0x23ca0c8c0050006 0x174c35588df093e 0x20ba0d4c4d70352) (w 0x236c46181a909d6 0x64445780050006 0x6a627488d68323 0x1400188db0322))))) (q (q (q (q (w 0xc0e188da800b 0x64600288eb0baa 0x197c334851f0dd1 0x1abc35a88f311de) (w 0x23ac00188db1186 0x197c36041c3800a 0x2ad2141c6af11e6 0x70c457449389d6)) (q (w 0x117c47741918322 0x173c46f86610d6a 0x23ac00188db1186 0x70e0c888d7000a) (w 0x135c457851f0505 0x70c00188db1186 0x1447586b511de 0xd146358786800b))) (q (q (w 0xc46d84ef1aa2 0x64446b8005105e 0x161e884028007 0xffa0c8c1fd0729) (w 0x4cc272808708ae 0xa0e25d84e08387 0x4c41a2c08702e1 0x127e0988c1488bf)) (q (w 0x2132269c3370005 0x23bc2f5869306d6 0x25cc2d2850f0a42 0x22244c9894118ba) (w 0x14361d2839f11ca 0x353408385211099 0xf7c1ce83f902de 0x138c22e85bf00c2)))) (q (q (q (w 0xbc4457866509c2 0xcbc19586c50cb2 0x15d2333c003026a 0xffc0e786a708ae) (w 0x21c22f827f07aa 0x174c5a782690976 0x1a0633282c5064a 0xd242eb8d0f1a99)) (q (w 0x1994340834991ae 0x134c33380030aee 0x13940e781708d83 0x1abc59c8055171e) (w 0xc9409a85d704d2 0x14343b246e7858a 0x2dc44758651038e 0x235c45786e70b9e))) (q (q (w 0xb1433286810d82 0x199c0018577064a 0x27fc61b41c789a6 0x237c475865d1a96) (w 0x23cc1a485d30baa 0x138433288af0d4e 0x71c1968a0305d2 0xc09a83a10cce)) (q (w 0x14845ff41c789a6 0x41c6a5884d0f62 0x5bc457839d01d2 0x2d3c1fc82e905e2) (w 0xe7c1d184e31996 0xc962698003026a 0x196450186810655 0x15dc3328b49064a))))))))) (q (q (q (q (q (q (q (q (w 0x235c2698003026a 0x2e820e3c1c709d2 0xd84457884d0212 0x1ebc3f68b6506b6) (w 0x23cc47586691892 0x222409a86b10d72 0x236c35b88ef11ca 0x71e0018337038e)) (q (w 0xc960b682171099 0xe601c804102dd 0xd2602a805718bd 0x1a9c269c4150ae9) (w 0xf3c0b881cf0786 0x2c6c19584e107e6 0x4d401c82f1097a 0x73c2ba43f3866e))) (q (q (w 0xd0419584110d4e 0xfec32c84bb1406 0x332c1ea827f08be 0xe41f9839d0cca) (w 0x71c1a0c889026a 0x236c0d48003066e 0x138c1f883c08353 0x7421f8c6650072)) (q (w 0xe7413188df0cba 0x19a41f884bd1406 0x1ac435c88f311d6 0xe40d486b711de) (w 0x71c0018337026a 0x4d401c83c08353 0xa0e8c003038e 0xc920e3c1c70682)))) (q (q (q (w 0x27d42688d2901d2 0x23bc4758c490f62 0x4d40e386b70d72 0x6a4001839f0746) (w 0x20c40b741a983a2 0xe941d08c34838f 0xc19b81a883a3 0xc961bf8b768353)) (q (w 0x139427083dd054d 0x14dc05381b8854f 0x28cc2bd87328683 0x189a1bfc669148a) (w 0x13d4207439d8586 0x80c53043a18862 0x3bc07e80ac874b 0xfce28f8b0087e3))) (q (q (w 0x4c00c801d0fb1 0xd1c0ca43fb9076 0x123424c8018868f 0x199e1a182968a1b) (w 0x112e48e80130895 0x1a1401680ad0741 0x1a0617c868705f6 0x76a360c4bb1555)) (q (w 0x7c42c54347868e 0x42c53b41f18902 0x1c3609a84e48dd3 0x1f8616784670c49) (w 0x1fce59082f317dd 0x89411186b11152 0x203c21b8890901f 0xcd44408339104e))))) (q (q (q (q (w 0x88411282b690d3 0x21f41ad899f056f 0x1940f2816a9107 0xc7c3a6826f0732) (w 0x220459087431296 0x8841128223066e 0x7941118b10910b 0x22140b7806502da)) (q (w 0x10cc04e48c381d2 0x1bb43ea80c30c66 0x9ec000871f0e42 0x1bc41ad80fe813b) (w 0x2743a986e50736 0x201c242826f063e 0x7945648845042a 0x1c000822302da))) (q (q (w 0x22940a380e90442 0x293c15b400180ca 0x88c19c887d04de 0x228403280010442) (w 0x22a435588a50d5e 0xce444140019186 0x40b5816f03ca 0x230c45486ab114a)) (q (w 0xd84057400181d2 0x5b40f28217108a 0x22944548669110a 0x1ae435b86b11142) (w 0x607480011122 0x203c003c1351101 0x22440f98b10813b 0x21840328223013a)))) (q (q (q (w 0x7cc68e409d825e 0x1adc45488910a9a 0x278415b88a50d56 0xcdc44083130e7e) (w 0x88c2be40c38446 0x29545f7426f83ca 0x9bc003427b8732 0x2184061809d02e6)) (q (w 0x2202003c111025e 0x44411181350afa 0x21f419c817303ca 0x3a4000809d000e) (w 0x1e3e086148003 0x276293836112ad 0x224421b8135104d 0xcd45c880c38d6e))) (q (q (w 0xade0a1877684df 0x209c21b86b71121 0xc243bb81030867 0x226c13783691486) (w 0x185619a82e9043e 0xba41848a43021d 0x27245ca46e5866a 0x22844038603090a)) (q (w 0x1adc44886b51916 0x225432e82230dca 0x185400a838d04c6 0x22a4061832d1362) (w 0x226c13783690612 0x1aac19a82e9043e 0x185408484328c2b 0x226c13783690612)))))) (q (q (q (q (q (w 0x9be19a82e9043e 0x1b12219c6031129 0x1dda061c26f0186 0x2184422813d021a) (w 0x9be06c81eb03ea 0xade06c810d056d 0x264c4aa8aff1495 0x14b41b081550df6)) (q (w 0x22843f488948c2b 0x1ac435c8b491152 0x13ac2768891111a 0x21141b086150dcb) (w 0x88c074826f056e 0x44406188a5066a 0xade11186e484df 0x17b45b28a171879))) (q (q (w 0x1ae445488a10cd2 0xd3c06188a50d62 0x185619a82e90612 0x1b962ea8bd11141) (w 0x88c03f832102b1 0x185444882030442 0xba4184834f056e 0x9bc19a80c3114a)) (q (w 0x1b9433243218222 0x18544488321111a 0xba41378309069e 0x9be06188a5066a) (w 0x2d24446807f1499 0xadc2968d0304d2 0x51c45282210446 0x3a4422834f065a)))) (q (q (q (w 0x1b141748af501ba 0x9bc5c8889b0186 0x2e9215bc21f066a 0xa5c4ef87770552) (w 0x2114403837b020a 0x7ac0fa81ff10c2 0xaa644d821f03ca 0x9ea190c0791799)) (q (w 0x290c183832d0552 0x2e4417482b70612 0x9be13786c5066a 0x13841538b390d45) (w 0x2e7435386e909ca 0x226c10f81350d8a 0x9bc413833505d2 0x2fbc1b98c3c843f))) (q (q (w 0x1ae413dc8a10bda 0x16ca154c0c3114a 0x89c11186031a12 0xed42d442b78cba) (w 0x88430ac94106e7 0x1b9c36246a3844e 0x16dc1e2813518be 0x175444686a30f6e)) (q (w 0x89c11182b71142 0x19a41378827066a 0x225432e80c3114a 0xcd4332821f1152) (w 0x2bf42e786ba844f 0x30c10f82a9044e 0x30f450b86828187 0x4d4271421f8bda))))) (q (q (q (q (w 0x9be5b88b4e844f 0x56a154c55d0e19 0x196418542b780f2 0x1b9e18f8bee8dcb) (w 0x220411282230fe5 0x1bb635588a90186 0x16ca378c47f0c61 0x147c10f477799a2)) (q (w 0x1ac435788911142 0x22a431c86ed114a 0x87e06188810cbe 0x1a6213dc5cf04f5) (w 0x88c3348b2114f2 0x22940618881044a 0x1c645f747c18dda 0x1bb435788a118a6))) (q (q (w 0x1aa432884e68fd3 0x1ac43f488908fe7 0x1754351888c8fd3 0x1bb443486650d76) (w 0x22a4590873f0aee 0x89406188810fd2 0x10cc45040c38446 0x224433286b904f6)) (q (w 0x1fa445487c10186 0x21a410f86ed114a 0x87e2a18a388187 0x170a111c4810b19) (w 0x147461c427b8c32 0xbf400088268867 0x21f411082250cee 0x173c13d40018186)))) (q (q (q (w 0x8863a38a908187 0x600086e70e6d 0x25ea112c1290819 0x16da13dc743078a) (w 0x2a9c51c440d9946 0x6a60d4882e8b87 0x2ea2220c4410bfd 0x8641a045ff866a)) (q (w 0x74632e81d08683 0x31ca1d0c5db0741 0x5463d46778a52 0x1b9e0fe8a5a8d47) (w 0x2f0a376c42719c5 0x7fc19047c183e6 0x1fa619a8b8e8643 0xb6616c828505b5))) (q (q (w 0x32c216dc4ed185d 0xcd468648078a52 0x10040208c54901f 0x20be06c8b0a904f) (w 0x103a3bbc65d0eed 0xc9a422c5110a3a 0x29f441948618b3a 0x198411048699646)) (q (w 0x26f4138422184a6 0x8dc16f82530cc2 0x220611e82fc90fb 0x2e0a441ca8d0999) (w 0x168632086470b42 0x221617e83770b51 0x192c3438ab11495 0x2bc42d9488d8c8a))))))) (q (q (q (q (q (q (w 0x4cc09487909123 0x226e2f785a4912b 0x139a450c6470766 0x8240ca48a58976) (w 0x185a0cac1e103c6 0x1bbc07f41e38572 0x30c230bc0010346 0x40c0b648a98216)) (q (w 0x2a245b248c38252 0x252665d8d1291c7 0xdfe16f835b06fd 0x1a1a4b0c9410fe9) (w 0x7fc1cd497386be 0xb7c660839292f7 0xab433349858cbe 0x26ec0dc81bb0596))) (q (q (w 0x13409041dd83ba 0x1392156c317062a 0x1392165c05d00c2 0x1a72333c05300ae) (w 0x17c44e8498794a2 0x42d485a7085a 0x26c61e98b04933f 0x1fc44dac7570725)) (q (w 0x251617089449377 0x26f625084950025 0x2d1a0bbc00102ed 0x454049c98002) (w 0x68e00081a2939b 0x2d5a005c0010015 0x405649ff8002 0x1e260008788815b)))) (q (q (q (w 0x1caa365c0010d95 0x4396472b8002 0x1c9e00087268e5b 0x1c8a364c0010d91) (w 0x463c47238002 0x48e00081229497 0xd924e8c00113a1 0x461d43658002)) (q (w 0x29460008bda949b 0x1a02499c0011265 0x41f846818002 0xfc631f8b328003) (w 0xece4e883b30b49 0x296e304860f1229 0x28da530c6cb0e55 0x297a51bc54d07e2))) (q (q (w 0x120440f4a7d81f2 0x2e643ff4a819202 0x1dda51bc1f3146e 0x1b72544c59d0c06) (w 0x8dc17e46dd8346 0x2a8623f8986951b 0x7400980190fb5 0x2b42074aab9212)) (q (w 0x14ec29983fa9593 0x1f1e0fe87c695d7 0x1382578c6490b65 0x2a3257fc4bd0276) (w 0xabc0df4b0b85be 0x2d142d242af8562 0x2c5e1998b908563 0x2c8e099866702d5))))) (q (q (q (q (w 0x2cce15383df09c9 0x191433482fb1181 0xa3c1ba4b358d0e 0xdf43544375850a) (w 0x2d1e1ac8d36968b 0x2d9a564c3b11591 0x9242e64b578492 0x32245ab8a1096cf)) (q (w 0x9e25abc5e70bca 0x1842e24b71846e 0x2dde2f385e50b8e 0x5ca5c1c1091075) (w 0x33a25c3c17101b2 0x19a44af4b8f84a6 0x2e66301838e92bf 0x1a6449b854f1391))) (q (q (w 0x16e665185b89737 0x19ca2fac5f513a1 0x2ea638b894b0cba 0x9c238ec71d0b4d) (w 0x29b45ab4ba99752 0x18cc3ea87cd0e42 0x9e452782f896af 0x22ea5e1c23705be)) (q (w 0x1dec2434bc7886e 0x17c02d8194890f 0x1740ec405f802a 0x1dee02e8b54832b) (w 0x10602080db0751 0x5ac08381010751 0x2e0c42c40db842a 0x7f410188bb061e)))) (q (q (q (w 0x2e0e50184e096ab 0xa8614d82a10b4d 0x2f461a883570e59 0xe825ecc99d0725) (w 0x2e8c12c860f0002 0x1a645df82fb0d0a 0x25a44f089551522 0xe4c3a6874f1296)) (q (w 0xd6c334865d05be 0xc2c08483788003 0xa541458259860e 0x2f6e21b89088743) (w 0x2ea612982371751 0x27325f7c08f0805 0x2c425f8c2e105c6 0x2b43b04bff80fe))) (q (q (w 0x113e22783cb182b 0x20260dc3b510c1 0x4043a546dd8dba 0x19ac28b8682985f) (w 0x27f463783149863 0x30de03f8278986b 0x30e62718c0102d5 0xe6a61dc60713a1)) (q (w 0x147c24942f785ee 0x28bc0708b948927 0x171c5bb81d881c3 0x7662f382910bca) (w 0x22ea5bbc87d1175 0xcdc19c88cf1752 0x244c35589250cca 0x179435b890919a6)))))) (q (q (q (q (q (w 0x1adc5ed4c3d8bce 0x2f52621cc3d1076 0x30442a184e1096a 0x4441a786930a1e) (w 0x3e416f895114be 0x178c2f48c431176 0x179466989130cba 0x80c35589250bce)) (q (w 0x242461e883b09d6 0x19142594bd58d6e 0x13ac2c382ab0f4e 0x2f842f78b088557) (w 0x143c15585451902 0x93c349872b0e5a 0x8dc1a7835106ae 0x22ec07c8a1d01c2))) (q (q (w 0x13ac5ea88cf066a 0x30f441d82030cca 0x334c489865d0c06 0x1ad44848925123a) (w 0x17942f486b70d56 0x23942f385e30bb2 0xce45bb88ce8557 0x334c4898665066e)) (q (w 0x19ca2f1c5e70bca 0x17964af87ff0e8e 0xd6c35c88871239 0x178c48484d71176) (w 0x22ea2f1c2ab1242 0x1ac45ed48878926 0x22ea5bbc5e31076 0xaac4908b7711da)))) (q (q (q (w 0x1ac448486af123a 0x20ea5bbc5e31076 0x248444385e3086e 0x178e15585e31076) (w 0x76432f8b991225 0xaac4908335119e 0x24745bb89250cca 0x7662f189090d72)) (q (w 0x24840ec8d231175 0x242435c891d0556 0x320439941d98bc6 0x1eec3fd8bbc8557) (w 0x33e445d45e38cd2 0x2dde145834f06b6 0x1ae44848437110d 0x221e48e86b51242))) (q (q (w 0xd6c3ce8bcf1175 0x147c4ab8587069e 0x2ce41c4805e92af 0x1384272865907be) (w 0x150c2a68875025e 0x107c20d82950522 0x1f443a5405f924a 0x21d4645812f0d46)) (q (w 0x79410281f31036 0x24240ec85d50b9e 0x221c41d891d0d72 0x2d841da89568523) (w 0x1ad449089250cd2 0x2424443883b00be 0x173c2ea86af0d72 0x13a414881d9123a))))) (q (q (q (q (w 0x24745b086b91212 0x2e1c3a5405f83b2 0x21640478c8b14a6 0x7cc0fe881b10ea) (w 0x2f1a148c1e5040a 0x150c667438991da 0x9240a0841b9706 0x21d45d480e1119e)) (q (w 0x80c21b87c11176 0x1aac49286030cba 0x244c02f83891242 0x21621c4c1d90ba6) (w 0xd3c1b0823116e6 0x16741298bad0e3a 0x107e42388bb0bda 0xde41d08241038d))) (q (q (w 0x233c09a8cf905d2 0x147c42388bb083e 0x244c14a828b1242 0xa440ec805f0ba6) (w 0xb2a120c3891076 0xcb45c98b510a86 0x33e4174834f0cb6 0x179c44f85e90516)) (q (w 0x106a14ac91300be 0xa5445d80e10492 0x180c68f88cf026a 0x90435589250cba) (w 0x244c1c4883b0522 0x90602f81d90ba6 0x18a42eb85ed16ad 0x8dc5e3429191fa)))) (q (q (q (w 0x1fc1018b0f04f2 0x2fd214ac24111fa 0x11fc35589210bda 0xde602f824111fa) (w 0xd3c1ad823116a9 0x255428f868b1662 0x24842f686330f96 0x90447e847f0d56)) (q (w 0x13a41bc438980be 0xde612088fd0712 0x29b409786eb09c9 0x150c2a6875110ea) (w 0xa5441d89dd0732 0x23f423f8379124a 0x27421bcc05f0482 0xde21c4c5f10bde))) (q (q (w 0x90612088fd09d2 0x322c0b687d1185d 0x79414a883b025e 0x7cc43a82051036) (w 0x90612081fd10b2 0xa5612086b11211 0x302464986bd0d95 0x252c54286bf0e56)) (q (w 0xe3c3a687510c16 0x33e4467865f0732 0x2bc1a7835506be 0x248442386691176) (w 0xa2c14a89250d6e 0x242402f88e50bb2 0x1b1c1cd428b8482 0xe864dd8b6486f3)))))))) (q (q (q (q (q (q (w 0x19f220dc05f16ee 0x24e43fb89550abe 0xa44235841b119e 0x76413289130ba6) (w 0x19a402f85ed03ca 0x1ac449286b71242 0x242414581eb10ea 0x16842d2441f8482)) (q (w 0x1fac1da893d0f5a 0x11ac2cc850f0d06 0xa462f688fd0522 0x1664301850f153d) (w 0xa442e984a71226 0x17b4334841f0a86 0x17c0ec86b71242 0x24940ff881b03ca))) (q (q (w 0x904484828b0d62 0xa4655886ce8517 0x13b447e441f8d06 0xa2e14581d90ba6) (w 0x244c2d0c65d1731 0x1adc490828b0bcf 0x2494120890900be 0x424531428b852a)) (q (w 0xd6c28788591176 0x1a0c0f2819b069e 0x1d5c4aa83990726 0x19a449c87ff0fee) (w 0x2494334841a8337 0x1f44153441b852a 0x18ca2f4c211025e 0x1f3c4e8867d88ee)))) (q (q (q (w 0x2bc3a9835506be 0x17b447285d90732 0x22a4591874a815f 0x230c42c881b0212) (w 0x2bc0f281e703de 0x18242f488750a9e 0x66c1c785430c16 0x23f420d88cf0cbe)) (q (w 0x20ec0ec889f0ba6 0x249433485ed0516 0x242469188bb052a 0x24842f3805f0482) (w 0x904484805f0d6e 0x9e202fc295124a 0x1792057c39b14aa 0x26bc1c9419b8cba))) (q (q (w 0xa2e32e895f0483 0xe4a02dc05b07bd 0x106e16f82959456 0x17e0ec866300bd) (w 0xf320ecc11502a9 0xb9418a45d98eb2 0x152430786968bcb 0xed428b8ccc8bcf)) (q (w 0x1b1e4e685b68d2f 0x122a375c23304f1 0xef42d4448b98ce 0x1fc1f7474b8472) (w 0x20ee25385989037 0x211e39382510f11 0x216633584f50d05 0x21d6528860b0e4d))))) (q (q (q (q (w 0x1632443c6691471 0x109c319489f8a3a 0x233e5ae8bbc9177 0x16ca472c2490625) (w 0x2c37a48ed8c82 0xedc26a46f5855a 0x24261da8bce91fb 0xe62489c3b5131d)) (q (w 0x3f43c4491d840a 0x1dbc119872a9243 0x11442238630924b 0x1641638268927b) (w 0x3214266495783c2 0x13e43eb498f8776 0x1cbc3ca852e89f3 0x1e562fc86848e5f))) (q (q (w 0x246a4eec66d0d09 0x27345174a2b8c5a 0x8dc1ac830094ab 0xd5c11d8300953f) (w 0x1e561af87949563 0xff2587cbb910dd 0x1e3a591c5d1094a 0xccc4f74b31810e)) (q (w 0x2c3c4644b558212 0x2d5e199832c961f 0x9e25b0c35513b9 0x2d5a5bbc025005a) (w 0x19c434d4b5785d2 0x2f1e305869c9733 0x2bca031c0b100c5 0x1a0a5eac5290a2e)))) (q (q (q (w 0x1641344bdb8c8a 0x30be108884297eb 0x22ea61ec42d0c65 0x24f427a872f0862) (w 0x2f8461e840e8863 0xb844e685b29177 0x20d261ec64905c6 0x17c14b4b0f961e)) (q (w 0x1b0e02f86c2852f 0xdaa14ec05f0539 0x17c57a436b80be 0x277e02f89de95eb) (w 0xda21bec05f06f9 0x17c5d0436980be 0x2e7602f8b9c9743 0x4a445c05f1115))) (q (q (w 0x17c00c401380be 0x7602f801c8033 0x305a2b0c05f0ac1 0x17c1304c1780be) (w 0x143602f850c84c3 0x7724dec05f1379 0x17c5a241dd80be 0x19b417287d680bf)) (q (w 0x22d4587890e8faf 0x2d1600987dc961f 0x212c4218bb910bd 0x4c00e87a49887) (w 0x314e00e878e9893 0x1264246850d0026 0x7400c87c498bb 0x14c41fd4c678026)))))) (q (q (q (q (q (w 0x31be4c986ce98d7 0x2d1600e80191689 0x4ac05c834703c1 0x209407c88648257) (w 0x31ce04f8044868f 0xbe263cc35b0d15 0x646294c7b8c8a 0xd5c3954c538026)) (q (w 0x3e445a4c8586a2 0x31ec3434c89906a 0x8b4114830a98f7 0x328e2ce85a89923) (w 0x32c641e80f91179 0x2ab441180fb1055 0x29405385fc9977 0x214a660c1bf0d26))) (q (q (w 0x200a4fcc9f9185e 0x2012617c209041e 0x33366178843042a 0x17b42d54cd1890a) (w 0x40408387da99c7 0x2940c182969a07 0x60e1b581bf0376 0xdae1c0837b052d)) (q (w 0x4c00e8019003d 0x289e513882c9a17 0x1f620eec18103b9 0x34364118105021a) (w 0x3122687c66b09f9 0x148442f4c498032 0x77609281dc9a2b 0x1f6a564c3b71591)))) (q (q (q (w 0x2b268fc137027a 0x1a62690c0ed01ee 0x6c0ee4d298c16 0x264c2ce898e83bb) (w 0x2aec14b498f9282 0x182c3174abb86d6 0x3bc07e8a609a63 0x4b4108816c94c3)) (q (w 0x34d65a185c69a67 0x18c269cc21702d9 0x1adc3c74b07960e 0x34fe09881271a7b) (w 0x350642980f31069 0x1d9e1da807b0ecd 0x3640068131021d 0x25d64ba8b649a87))) (q (q (w 0xc9614b84c30649 0x88a0c3c187052d 0x11fc4f54223840a 0xdc45b949eb8d9e) (w 0xafe15f81e096e7 0x2b52148c2910d0d 0x2bd41874acd959a 0x7f44f54d458212)) (q (w 0x1d5c3ea49eb8a42 0x35364ca86ce9a93 0x722fac5f30be9 0x13326a8c5310a6e) (w 0x35241cc49e793ce 0x3576320899e9ab7 0x2e1e5298b870fb9 0x11243174d5f842e))))) (q (q (q (q (w 0x336c0ac4d618c66 0x358e27f853e99b7 0x359648586b11251 0x18ca4f3c3b513cd) (w 0x1f843544d6788d6 0x34245ca47e183c2 0x35ae59c83a89ad3 0x27426b6c3571391)) (q (w 0x16326b7c5290a2e 0xde26b8c201090a 0xcc203dc1ff00f6 0x26542c143818702) (w 0x1b641c94995899e 0x8144cd891c8db3 0xb7c18b4d73890a 0x35de1a781be9aeb))) (q (q (w 0x1cba6bcc6b71209 0x3ec42f4d7b88ee 0x21445a488549afb 0x24be49782789aff) (w 0x2e226a6cd4d0b05 0x252c2f24d818902 0x80610082b68bcb 0x1fd215bc39f1591)) (q (w 0x1e2c3c3873b0f5e 0x2b263008cd28feb 0x11c46c1c60b13a1 0x182c3048d5c9b0b) (w 0x35765cc869d0d36 0x160a02ec05d0b91 0xc7c3264d878f3a 0x17226c4c2370e86)))) (q (q (q (w 0x643be4d359a6a 0x28d26c5c01d0026 0x26bc1f84a3585a6 0x363e52283951b1b) (w 0x1a4a6c8c1f510a5 0x1b1a6c9c6750a66 0x2efa363c2e305c2 0xdac0f04d9592d2)) (q (w 0x366624880ca9b2f 0x344a6cdc7cb0c5d 0xb0416b4b5b96b6 0x1b0a160c0d30196) (w 0x4043e246c386d6 0xcdc0b687d108be 0xcdc09681709b3b 0x1e40ff8c969b3f))) (w 0x1b43 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,4686036001304925888565),(1,1491011),(2,8560329696078257004680),(3,14462751817976295047214),(4,8302034746649542385821),(5,1805979735667294212),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(21,127006949040225),(28,887310291930628229),(29,1351821),(31,846777897163571333),(32,7342691439533838475398),(39,13208400238163494363143),(45,1035941177416278159),(46,8560329705973257265287),(47,77078245444448234050519202),(49,59847953106111429574983815),(52,38387453493361539205955616),(56,195720318181444),(61,3246955752732705849361),(75,27917778976),(78,37783433305411993647448093),(80,463901000336662553),(81,923348437818286213),(84,572025879736934432),(86,1842008532686258180),(87,32987765014536),(94,549707643026093256057979797638),(97,140203907670242),(98,1878060424416133188),(99,27808540784355812424466452),(109,492749102924242514252317917318),(110,76169374120719644240347284),(112,531485236081893414),(113,4169459615997574643780),(114,14899961991),(115,99516473909395),(122,84628054238689389224984581),(145,19949268407121976427069444),(149,4503234736435614099234905578946695),(187,2150128559605231334346751075393563),(190,2621629),(193,5131994375935408803559223275454609),(195,6420241645857810899091),(196,846777897163399315),(198,15235530950),(199,12544222867670365216836),(200,175928370495517),(201,628946084066479763374172848263),(202,100067236438167),(205,4686036006804967055413),(208,29139205857300),(209,1751936540138848260),(210,2695489),(211,13134644798061164396605),(212,548888),(225,7637857378905661579399),(227,6789217068524472811668),(229,122059683471495),(230,197366028484630),(232,1612358493171146819),(234,35667112149301994902044694),(236,84628054247696588479823891),(238,549711874266461908909560070291),(241,13503584176538181550119),(248,106389051217824415410806801),(253,106389051217826614903808017),(256,10330613578821393350673),(271,14094316844858177626215),(272,238051180077109),(273,12986944727638820331537),(274,127007083143315),(275,115462009970841),(288,3137596),(289,12081004709),(290,11544076420),(291,12080947332),(294,162730875092999),(300,623978001639660807331530440857),(301,10847144912193109417990),(304,127008761258166),(306,4686036006805302992990),(307,126456052433063),(308,126455515504774),(309,126456052375686),(311,8597128595437750993049),(317,11474771095051286888486),(319,122059281064071),(320,563012082002665504),(321,14899962006),(325,572025879736934460),(328,37783433282890696573395004),(330,4026966066),(331,102266259734690),(334,55617340025844523399823508),(336,195719646912557),(337,15975366789580596740108),(339,1040453570586132612),(340,1148541613326655641),(341,67294743454720439526762308635030077478),(342,767606849055078314029862813714),(343,8744747577974843482260),(344,32644613087790338870378504),(347,32039854985041848588976134),(351,67101913924231918769062030),(352,72543223797119520225722504),(357,14899536007),(364,16107577488),(365,180325276262425),(377,2548009),(379,1441181020299984917),(383,1866130252360779871084523250941964),(385,38387896309805347112730671),(386,138551887888453),(393,170427993604118),(397,819740900598718518),(398,6752192951796724375576),(399,3481897),(400,48380189507601),(402,631406246227570903356657623197),(403,195719646969909),(414,122059683520647),(416,8301958157414907936913),(418,7416419867933875028103),(419,810734804546076693),(420,828762947018891399),(421,3375164),(434,307041168527758110209454997532),(436,1139514621721690274),(437,860288145685758111),(439,14093884498194169970782),(441,195719647010852),(442,103915929854108),(443,2924853),(444,3246897190544387244040),(446,1148522920622260386),(447,4686035998005652791334),(448,6752310067929776644246),(452,279807396018195551250484248622),(453,139650796011678),(455,572025880072560750),(456,270245117116547092),(459,833265996823011353),(462,1144046262788145329),(464,68727664943164),(466,86871619936289),(467,887298196832829572),(468,896305396087570564),(469,950348591616016516),(470,124804368744580),(473,484580037223537549774615604054156277825580),(480,13423386756),(481,13691822212),(485,1468216364308684806),(486,1468229558850871302),(495,1035941177416278150),(499,1873545828867055686),(504,210015244501043),(505,15385147560759407444028),(509,981897982155882520),(515,12396716470724299653136),(516,15237542086271545425958),(518,108207051885482860381749286),(519,15053020595190753755202),(521,923326993851793540),(523,932334193106534532),(525,4026982453),(526,986377388634980484),(527,37783433354950490037305417),(528,119860593524899),(536,7464233777429623036575461338005532),(537,12987016787981637361696),(538,1044962122311409799),(539,12147499033),(540,72845455265533977341075596),(541,12544222867670365020189),(544,138554573168781),(549,1080983771162443888),(551,33550348145244432408559620),(559,7416419880578728534151),(562,1616862088905768998),(573,106389051217826614702506001),(579,117269346642315638051766288),(581,2271892347914856037619194541916176),(585,68725986730009),(591,6789226075723727536263),(598,39881383643390443131807643919503704200),(599,1616862093469212710),(601,1950087779065298969),(607,8523224525002509770911),(608,176475307556886),(609,1148555905367113890),(617,9371954918370355814558),(619,15570739353),(620,12986944728738600517663),(636,124825944748215754623172658),(638,126035018123768025208995866),(642,1144052859455406281),(643,123708548309127),(644,8302034753246612496544),(646,1013429776953188487),(650,106390158035981287140098077),(666,29140413841437),(672,12987070831177568550944),(675,950362887616233620),(682,311992929939422357805041467422),(688,1148541615004549255),(702,30239120162838),(719,6789217058628868022323),(720,69827377897575),(732,108207051885482860851552294),(733,175925887229977),(736,1013430876397371551),(737,13245334269153927553118),(748,1787985132394176518),(753,1616862093603905639),(754,1860051521249927206),(755,115457101795695841048797263),(756,69823768117478287356453017),(762,2535581007852476998544656895000622),(765,175930249289753),(766,131957301805228),(767,104465887043719),(778,229254751658020),(779,163423802254450952530827460612),(781,1860056471401062438),(782,720660063086247957),(784,1144046262788341966),(785,1144046262788341934),(786,1080995317645164718),(787,1144046262788145326),(795,1008916274136948761),(806,162734633574436),(819,14899290247),(825,1396180762583556149),(827,229256563720269),(829,1044949476249239623),(830,1657386792527700041),(832,34714098371530974360876913147404806476809793323014),(836,4612172457769242689556),(838,1837524728295251974),(839,871608923153180823623779778592),(843,1531292598890332233),(846,210015244632158),(847,194072326029406),(849,126457260195987),(854,2941239),(862,10330573028283274960903),(863,3449113),(864,17114554566),(865,69822255308817260636004502),(866,104465887043734),(867,487303957693912170445113044266919074824196),(868,1751958533056086060),(869,1823994134176776196),(870,9334881264245931221125),(871,1531274456747098185),(872,4612100382582011854868),(873,11843206029682604687380),(874,396334361072549908),(875,100067437764742),(876,62129655382076),(877,15237542059880044871702),(878,178283313818643190094904737796),(879,3252489),(880,3350793),(882,950360688592978068),(883,68727664812061),(884,6789217068525815013509),(885,19864592392),(886,563017030207938637),(888,1657386792662081609),(889,3252503),(890,51509978324423430732631975354475528196),(891,3350807),(894,1531277204183556121),(896,3514649),(897,3547417),(899,3318043),(901,3547421),(902,122059079737497),(903,21475090457),(904,3547423),(909,115462614098079),(910,59380204879908),(912,3547433),(913,1769972931565568044),(914,14352044320389790793794),(915,1783483730447679532),(916,14499618272979467206722),(917,1819512527466643500),(918,1842030525603495980),(919,2515281263158786803703400460992540),(921,4686022485557503213606),(922,1603350193397932105),(925,3547445),(926,12950091770787864870978),(928,3579091739248066789408),(931,3547447),(932,6653437517734217354454805529526278),(933,23891558405),(939,3547457),(940,3252551),(942,3318087),(943,563003286043754521),(947,4612194973568691544081),(948,11843206029682604687368),(949,2941257),(951,14942340130748496445506),(952,7261974183562067068803485467795488),(953,572025878327296032),(954,15385134061506068627506),(955,4685968447312663134246),(956,80273342496875),(957,828754151395762311),(958,900800198816596040),(961,562998335490113565),(962,17113776240),(964,1787965337157812228),(967,1134987379439861884),(968,1143994578694602878),(970,208915598884909),(971,4353701847613021880342),(972,1080944183911415920),(977,855784546461016217),(978,819735405523927094),(981,8456732784),(982,3449189),(983,3481957),(986,69520245219352135872159897),(988,3449191),(989,3481959),(992,69826371133471),(994,1035908187637710950),(995,12987070831177568550941),(999,3481969),(1000,828750302635278469),(1003,124826203092707527279206455),(1004,684627416702812184),(1005,1008886589873487968),(1006,810728206269186100),(1007,657604719426961424),(1008,5172633491494854327299237135769750),(1009,572025879736934438),(1011,209464549294188),(1012,1144014922814046358),(1017,9408911456362265297046),(1018,187473980727316),(1027,14021056788617948176461),(1028,229252738285621),(1031,1144038012692635783),(1032,138548934582325),(1036,1468216364308684839),(1037,12101460473106039078937),(1043,1044945627757322376),(1047,13288775827),(1048,828761849185075337),(1053,8302034753246343725201),(1058,15053020599040051101762),(1059,2150098843603716468584701136879620),(1063,68723033767965),(1068,1711436585126060123),(1072,195719982514229),(1076,109961364504585),(1077,711649014467035166),(1082,172882219992887130619179078202590348107780),(1086,6912663605),(1088,1387137825643855877),(1089,27808540847432598708322312),(1090,3615868112362147184660),(1091,14093884498193834369118),(1093,77075810226508334890238102),(1094,37782326460216480247291924),(1096,108210298368320247140114470),(1098,1143998428126150782),(1100,563009333223489565),(1101,1603343596328165444),(1103,12986944725439260237856),(1104,1603343595321532489),(1106,122060489146518),(1108,6789217058628868120709),(1112,1657393389932978193),(1117,8276134276314861123608352003760194),(1121,828761847977156755),(1122,8855473082259450224692),(1127,945894393560890520942112727110),(1132,139651399532613),(1134,98966516506685),(1136,6752319063033396625460),(1137,114861087508182335874367524),(1138,170435509936150),(1139,169881795051556),(1140,3732416506929978754610264835981447),(1142,13208422764408774385702),(1144,93696104915636158038458375),(1146,21542256676),(1150,12544200349671623917573),(1156,126037453499358649667747913),(1161,195718640377892),(1166,21475631121),(1168,14647012061239258005510),(1170,262470492037476332793191841829),(1174,270245118056071197),(1175,23689723912),(1176,2892057),(1177,3456759802610970293228846808983953707041439748),(1178,855785096552554646),(1179,1720444885033467998),(1180,1720444885033271351),(1181,114860497212369227316133956),(1182,202317723590735),(1183,210015244501075),(1184,3416421),(1185,3023205),(1186,1387141674538803225),(1187,1387141674270367769),(1188,4612172463818167255076),(1189,3383607),(1190,13208400238163494838351),(1191,292180447668761823200202113044),(1192,35666558553315652246118422),(1193,14093884498192760234015),(1194,3416445),(1195,69521425837985653746557078),(1196,1135011022027194523),(1197,1396180759362289711),(1198,106389641527147772021833753),(1199,14093884498194169995367),(1200,1878170376652365844),(1201,544759509646406076895413289100),(1202,1860056471401062422),(1203,140201826705561),(1204,3383679),(1205,3137917),(1206,4686036009553142128669),(1207,7010447377619986317336),(1208,123708951306390),(1209,1711436586065559597),(1210,1661896990164656188),(1211,37783433377478385121067088),(1212,1612353545167495238),(1213,175925887180817),(1214,2531613),(1215,4612217473423544467488),(1216,113260906021007),(1217,7047444454062500708488),(1218,571990141716307990),(1219,572019282465767504),(1220,123153759043680),(1221,3449141),(1222,2548021),(1223,1878057675368579149),(1224,1148519072331612319),(1225,3416405),(1226,29319919527920164615618580),(1227,3514721),(1228,11843246595068828188704),(1229,11843246596168339816480),(1230,2629941),(1231,59152937987186879314823747241695887396),(1232,14130642861308592652320),(1233,127007687516310),(1234,3449173),(1235,227805752716839498075793948684),(1236,123709152288918),(1237,122059280867463),(1238,140201222725767),(1239,3137857),(1240,127008694296777),(1241,2629943),(1242,3547196),(1243,1445688469291827220),(1244,5940558740998611959838),(1245,3121212),(1246,1013429776952729733),(1247,1139548159443697773),(1248,139101643718728),(1249,62870636653085369849487502),(1250,1724940787072729168),(1251,3023207),(1252,314470321470415540720478142508),(1253,2547744),(1254,262474420603587145679784525828),(1255,196270409744464),(1256,262470492037476332793191841836),(1257,1531274456746983475),(1258,905332937381265540),(1259,563012082338332704),(1260,314474552489441286233616998432),(1261,2891808),(1262,1711436585125773371),(1263,105015844151461),(1264,3416373),(1265,26599393603823845285068820),(1266,127007351971976),(1267,3984938123268186587209),(1268,3615958200298821156884),(1269,4169401058206228750365),(1270,115462211100807),(1271,9334881264245931221140),(1272,3137568),(1273,29319845722925072281501716),(1274,3514709),(1275,1134990675491397656),(1276,725163659088871452),(1277,123708346982550),(1278,3383655),(1279,32039596730626465721270276),(1280,1720444884563509339),(1281,950360688727212182),(1282,828762947891413043),(1283,572025878327066653),(1284,1531272256381411348),(1285,7416419879479216906373),(1286,84122774044702),(1287,101166009729078),(1288,162732620169241),(1289,103366442524835),(1290,3121461),(1291,3121509),(1292,37783433282875301464260644),(1293,37783433282875301464145940),(1294,32988905865236),(1295,828750302635278357),(1296,7416311777694326096017),(1297,1135017065582436441),(1298,900818888030887988),(1299,819740904289386517),(1300,169328817643570),(1301,13577884562641187070032),(1302,32988906012704),(1303,19864657958),(1304,900803494868099096),(1305,38388006873147058443141158),(1306,72845455265533977341075592),(1307,572010483016966175),(1308,14093884496544566927454),(1309,101708449873944),(1310,1080963974516547638),(1311,900819987542515766),(1312,1720497661725851766),(1313,103366375415941),(1314,4685743240939793858592),(1315,3121473),(1316,25568968736),(1317,841831266642875643816595996676),(1318,119996218169786276178550809),(1319,2531625),(1320,14647012062339038109700),(1321,7416419867934143488133),(1322,6003855717101498032639014303055876),(1323,2621601),(1324,1387154318989631508),(1325,1080990362929848399),(1326,202318529044560),(1327,270245118056071188),(1328,262463237744585288282276012038),(1329,66497856883338167377436820),(1330,7674638256168252850309),(1331,139102919057565),(1332,21475631135),(1333,1477229061658452038),(1334,3449161),(1335,240188780625112002195844497416),(1336,240188176162202194881391362056),(1337,240188780625112002195978715144),(1338,1711436584052031539),(1339,828761849185280148),(1340,3137847),(1341,270245118056103968),(1342,270245118056071193),(1343,106389051190798420002734111),(1344,9298059812248247607377),(1345,72845455256526777146785932),(1346,3449129),(1347,1387141674270367780),(1348,572019281996005414),(1349,100617461989524),(1350,169328347856916),(1351,122059884126231),(1352,1396180759362314278),(1353,314473646569853338256736452640),(1354,1396185707164639270),(1355,1445724208050831420),(1356,38387896309796549677416479),(1357,628940642055360348704992313486),(1358,563017030878855200),(1359,169328347684884),(1360,4685981961959768834121),(1361,3514697),(1362,2695465),(1363,3137895),(1364,11207442440),(1365,1008926177124515936),(1366,98966515687445),(1367,139650795937950),(1368,169328347815956),(1369,563000536862203924),(1370,563000536862203929),(1371,1531274456746844180),(1372,436899747296051232),(1373,4503148070659668846165739286274198),(1374,1080973870121197640),(1375,21475631129),(1376,4686036006802953830436),(1377,594281344819665938696702656648),(1378,10067107923),(1379,10330573038178879610902),(1380,1044962122310475873),(1381,12101460469257547055129),(1382,114861087508182335874629700),(1383,109963242938420),(1384,1135012122142802076),(1385,53332220182557),(1386,1711436586065731676),(1387,15570755737),(1388,109963377156150),(1389,846777897297813668),(1390,1950123513528860710),(1391,99136086609457797950652424),(1392,12101573072442572193817),(1393,1387138925356941337),(1394,123709152682182),(1395,7268863942938726662278),(1396,240188176162202194881257144328),(1397,9335047910074916995096),(1398,10330793722806957973524),(1399,12581075815173995397145),(1400,13208400242012120834086),(1401,14610298737421724516418),(1402,851279847053607069),(1403,1396183512369258534),(1404,1445724207111176252),(1405,314474553264218049228617482272),(1406,15570755765),(1407,14899667091),(1408,15385147558010628374588),(1409,3407904),(1410,15101288646),(1411,194071386505296),(1412,34156139337732942744649760),(1413,169328482099220),(1414,77076769524756911378972804),(1415,67704494910301063121977368),(1416,2550398984),(1417,29319698112937086100414484),(1418,2531609),(1419,824258249356419222),(1420,1387137825643986969),(1421,13289054355),(1422,1477229061188665369),(1423,13135613052737917583380),(1424,1396185707164614694),(1425,8892371098750475092164),(1426,38386641647448567889256473),(1427,14094090335),(1428,1531274456746631173),(1429,571987392601571360),(1430,3481929),(1431,279803768576577355115422490644),(1432,76169742915970285777748092),(1433,67102983947979283514835076),(1434,940927526516756041472816939028),(1435,1860056473481953374),(1436,896317493198864519),(1437,900799097895395409),(1438,66497856775238581375606917),(1439,103366375415972),(1440,828761847171096613),(1441,1144046262788087982),(1442,981897982156111924),(1443,169328347856925),(1444,15503794360),(1445,180877246955600),(1446,35667481138247558564167718),(1447,8486448130995493683353),(1448,69521019982603230599364742),(1449,122059079540889),(1450,1139511323186667673),(1451,824258248752439446),(1452,6789217068524942598277),(1453,508967238280994852),(1454,13208422764408774385734),(1455,37782916805584028181168148),(1456,208915598770235),(1457,101167352012953),(1458,1711436586065731644),(1459,1071983720075411495),(1460,1040455769877504071),(1461,1040455766186188839),(1462,563017029805178925),(1463,70428452334171292339421334),(1464,19864657928),(1465,9334881263145278742681),(1466,8523251547150365376687),(1467,19864395781),(1468,195726290993188),(1469,195726291034148),(1470,846777897163235461),(1471,1044962122310688903),(1472,4612235519711582584912),(1473,999900284628287638),(1474,4686036006805302902864),(1475,4077219946676008323065723569094708),(1476,12101460473106039078929),(1477,8523224525002509566087),(1478,67102393539577835217404049),(1479,1396172513024925721),(1480,828762948898250902),(1481,4685981958111276531744),(1482,1612353545167495206),(1483,1657394489444892775),(1484,1720444884563509307),(1485,519972560685230351204675234093909852651551),(1486,77075810226509984157679766),(1487,131953275027621),(1488,76773578771606326192816276),(1489,1711437685778513980),(1490,6494006103054195196039),(1491,85772108734599),(1492,69825901027381),(1493,563009333223718944),(1494,563012082002788384),(1495,6789226065828525580436),(1496,1720444885033468014),(1497,1135007172124975158),(1498,1135033560404377661),(1499,1135017067729715261),(1500,1148518522441425049),(1501,7416307274094698725521),(1502,1720444884832100455),(1503,1720444884831944759),(1504,99136086609457797950636040),(1505,32989040254984),(1506,27808540784355812424450056),(1507,1720444884227964975),(1508,1044949476249747589),(1509,2301984),(1510,396334361072533512),(1511,126037453499358649667747908),(1512,1842030525804879918),(1513,127008492822678),(1514,14610384314611744227394),(1515,1711436586065690677),(1516,2531388),(1517,1711436585126035507),(1518,1612358493171146807),(1519,1720444884563533915),(1520,123314603042287727034376258),(1521,1139540462862303411),(1522,56628540080150),(1523,16845947030),(1524,1135007168165814326),(1525,12986944727089064181791),(1526,24696987755),(1527,8560226109437932413073),(1528,262474420603564631530274086916),(1529,6789217068524942598292),(1530,126455515504783),(1531,127007687098503),(1532,15385147569556104609860),(1533,8560226109437932347527),(1534,1715930837830631444),(1535,40134724812825),(1536,1035941177416278153),(1537,4686004472810677403680),(1538,229255422951492),(1539,1531277205727543364),(1540,1396180759362084883),(1541,11879620740),(1542,12987079838376621965344),(1543,10330573015638824132627),(1544,38386973864503724363481108),(1545,846776247694557221),(1546,1472713363241877508),(1547,8043699260975622668420),(1548,140201827025055),(1549,195719982555189),(1550,122059885043865),(1551,1144034165945630846),(1552,2695200),(1553,140201827098825),(1554,572019281995890743),(1555,13208440774408767553606),(1556,1612358493171146822),(1557,1044949476249313415),(1558,13578136765867707899912),(1559,725166961448943632),(1560,208915598770267),(1561,8892375589155761168519),(1562,124833028388017547787034662),(1563,162732620152857),(1564,569515894277764060750277689492),(1565,18777597050402363529304283675741339692),(1566,59485346408087065186885385774189346820),(1567,896302094599389212),(1568,11437512780695877181465),(1569,54709649410832983379918876),(1570,314466089898014509987180838934),(1571,1603350194404778052),(1572,981897982156128310),(1573,12987070831177165832224),(1574,208924121587772),(1575,1711437685778686012),(1576,1878069771674329124),(1577,1135026966690889852),(1578,1044945627757215876),(1579,572019281996005431),(1580,113812742332566),(1581,208915598639163),(1582,9298172442926567202940),(1583,891813893571395737),(1584,102762089264507195226267671),(1585,1657386792527863825),(1586,195720317673477),(1587,1035947774888738918),(1588,63778253305456582278062212),(1589,68010231742057154660728856),(1590,23891632164),(1591,1878051628054626377),(1592,1720444884832075831),(1593,59243416400319521383055493),(1594,1035950523265114246),(1595,1261056276323049477),(1596,1711436585126035509),(1597,114859316620739711664037924),(1598,1135029710100594718),(1599,195720318345284),(1600,122408425186410819356295234),(1601,1044949476451098822),(1602,1819512527668027438),(1603,119688342092277903713206338),(1604,1008905282778824725),(1605,828749752879423623),(1606,14021128846213328175164),(1607,108312969494662),(1608,101167217795220),(1609,19864428549),(1610,1720444884228038750),(1611,3246789104153330352136),(1612,7748752016770343659936946055667744),(1613,1612345298024710199),(1614,855784546461073567),(1615,10067107911),(1616,14093884491596093464607),(1617,195719982514212),(1618,14093884496544902422607),(1619,23891632196),(1620,1720444884563640379),(1621,34156213124709237582856224),(1622,828746454007996425),(1623,6789090952341408063621),(1624,1080962876816883733),(1625,15053047628335000698926),(1626,12064648055249806393410),(1627,436900847076180000),(1628,828750302635237511),(1629,98966516727829),(1630,68725651234848),(1631,828750302635262087),(1632,5132068672287181898430988235735185),(1633,21542256648),(1634,828750303037956244),(1635,828761849185075332),(1636,1044947826981871749),(1637,115462211297415),(1638,725163654659670032),(1639,69826371108896),(1640,48664909452135469047595036),(1641,1071984270166999137),(1642,34156139337734042524712992),(1643,196819964190775),(1644,56629546901512),(1645,217901628124150118095859662856),(1646,463908148705787912),(1647,1860056473280626782),(1648,209464213651524),(1649,1603350194404491300),(1650,26598397344524329598238728),(1651,31133086729749247499091976),(1652,1396146123605008409),(1653,1531339877957435460),(1654,1085494517749588104),(1655,8560226111637156855941),(1656,56628540080136),(1657,1589821251902799892),(1658,9372080983420290474079),(1659,56826192044970959208398996),(1660,103366375415980),(1661,824256600089026713),(1662,52896666541324006669254792),(1663,12987070831177568092185),(1664,3375136),(1665,8264848494286016135264),(1666,1044962121103253700),(1667,396334361072549896),(1668,1616862093402620014),(1669,981897982155915292),(1670,6678405983748827086872),(1671,126035128804232467466305562),(1672,1531277205794529300),(1673,195720318345252),(1674,1144000075715584093),(1675,1711436585126076507),(1676,8276163990502839735544262309847106),(1677,15938423779432348647456),(1678,572008833413808150),(1679,8264965591174996852832),(1680,1842008533156143110),(1681,8389533749),(1682,3407932),(1683,8560329705973257519238),(1684,14093884496544902553647),(1685,572025876179583005),(1686,69827377233949),(1687,4462669916623847844076646281920645),(1688,1657394489444892719),(1689,8301863596116719902868),(1690,76775645027646455489609894),(1691,1387141674136125469),(1692,8301863581822666064020),(1693,1044962120633450632),(1694,1013390189500858492),(1695,8301859076023881072764),(1696,1008892088639291413),(1697,824244503850426503),(1698,55617266207344130883035289),(1699,531454995955187734),(1700,3023169),(1701,23891304501),(1702,29319919527920164615618633),(1703,846776247694598277),(1704,1013431426018943123),(1705,66497856775238581711192197),(1706,14094557334),(1707,846776247694598292),(1708,9371954915621844795542),(1709,3022880),(1710,63477857651021070385434527636822442020),(1711,4564039868334647805547381726953524),(1712,202317723697231),(1713,1008928926910218396),(1714,131949851967584),(1715,202324166189164),(1716,4686022498755334168614),(1717,60150848751903525773131908),(1718,2576140873485644109582157144866869),(1719,309517049787010571166598676524),(1720,106389641527147773028409361),(1721,508960090515767313),(1722,1396180759362314262),(1723,8117288054694178029629),(1724,139103656788064),(1725,168798831488399070400004514319924462108700),(1726,1144000075715223573),(1727,828748100188831772),(1728,12101501009900731924497),(1729,21103786620225480697445307646606786604),(1730,172882219992887139989534888947869112811564),(1731,15348127970173423124560),(1732,170980970782773),(1733,981897982156275784),(1734,176480139853875),(1735,4685896366076239069216),(1736,1008892084880678937),(1737,1139540462795194525),(1738,1860056473280430135),(1739,549700692145365843807275499662),(1740,62569327476830355533693064),(1741,228706002780268),(1742,569513173345939554809632964710),(1743,824246703410585736),(1744,396336560095789073)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751070 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a426d1c6cb1909 0x36961258a2f05e6 0x32525d7c337175d 0x1f0253cc67314f2) (w 0x23840b84da78c02 0x2cba6d4c21514a6 0x8640684b2f8406 0xe0612f83809b57)) (q (w 0x36b603f81f506f1 0x2f0256fc06f15bd 0x945bb8daf954a 0x30ee3028c3a804b) (w 0x2cf26d8c1f51439 0x363452f4b3d820e 0x27841f882fa9b1b 0xe4c3a6874f12d2))) (q (q (w 0xb7c5ec82fa9b67 0x35d632f8d7497b3 0x185a4ffc3a313fd 0x19744af46178352) (w 0x19ce330867292bf 0x179a36ec1a90db9 0x2bd419245e78cba 0xa76648829c864b)) (q (w 0x17a2446c52d1119 0x5409545e98abe 0x1d9e27687668257 0xe222fac5db0be9) (w 0x177461d43898bb6 0x2e866488ba09877 0x22ea53cc65f14f1 0x2fb421848bb873e)))) (q (q (q (w 0x267e636899e8863 0x4aa6dac3710311 0x4040ee412b8832 0x22ee5f688ba83bb) (w 0x13426dbc3391691 0x192456e4db9876a 0x180c64a87770ffe 0x36f64c98db89b77)) (q (w 0xcc26dfc98d0ce5 0x2e3455d4dc18ca6 0x12340094abb86d6 0x7d40aa4b8d8932) (w 0x1b6e36d86f89b87 0x208a37ccd8d0729 0x10126c6c1fd0406 0x2f72021c0370086))) (q (q (w 0x341a0e6c253039a 0x9e2683c07903fe 0x266448e4daf9b5e 0x5aa6e2c205090a) (w 0x2d46cc4dc78112 0x372607d884a9b33 0x35f44604dcb915a 0x373e07d88549b9b)) (q (w 0x2a6a6e8c60b199d 0xe242d242bf857e 0x94c4768bbc9537 0x368e07e8da29ba7) (w 0x27be4118d0d13dd 0x1caa6eac1111ae9 0x37461a883571ba2 0x366c4b0c9e112c1))))) (q (q (q (q (w 0x2c1e583858a9b37 0x375e116822b0659 0x92450246c38d86 0xd4c1ae872a940b) (w 0x376e1248a109bb3 0x310217bc2f704f1 0x1c8417b4c4185be 0x82c0c142f78eae)) (q (w 0x9601780248307 0x1b2a017c24b1521 0x2c40654ddd80de 0x32ce3968cb29bbf) (w 0x293e13c8a4f0601 0x28a26f0c2df1451 0x1ab466b4de38e76 0xdde1bb83009bcb))) (q (q (w 0x9e26f3c48f0805 0x10841d5486990d2 0x378e6f187be9bd3 0x37ae23a846d081d) (w 0x149623a85250b19 0x37b604480830fb9 0xa5a6f7c07d04f1 0x3a418042d385a6)) (q (w 0x284e509887e9be3 0xee603b83b91781 0x37ce24e8491183d 0x28aa6fac2151019) (w 0x12515c5db0bba 0x126c00940058922 0x86441d4491891e 0xd640fe8a7a9077)))) (q (q (q (w 0x37e64e78d129bef 0x120403e892f0b15 0x30b45e0492f840a 0x1f3c596831f08fe) (w 0x7f41028802985b 0x14d60fe85349bf7 0x1bc2500ca011ab9 0x1f2c51783e516d6)) (q (w 0x2dae23f87190eca 0x2fe26aec809012d 0x157426f4dfd876a 0x246c23f8a2a9bff) (w 0x4d421b88389457 0xba444e8a77173a 0x380619a86b1120e 0x1aac48d8d23123d))) (q (q (w 0x3a470088b90d5e 0x366a700c923119a 0x246a701c5dd0bb6 0x27a2701ce030d5e) (w 0x8dc1da88850c96 0x380e70189229c0b 0x17842ed851f12ed 0x1aac48f4e078bba)) (q (w 0x1abc48d847f1c0e 0x2d244838e0791f6 0x380c45c83350d62 0x244449188cd1c02) (w 0x1ebc3f68bd69c03 0x17842ed823718da 0x9a4353827e9c07 0x2d5c58b86c51c13)))))) (q (q (q (q (q (w 0x4d42d68e031172 0x247a705c6ab123e 0x383649186ab0926 0x241c70684371171) (w 0x383641c89230d62 0x1ac44838e0b1c0d 0x23344918e011c1a 0x381e5eb88b89c03)) (q (w 0x382e2f085db17ad 0x1a725f6cbed1235 0x1392706cb830a86 0x2ef42a189110b7e) (w 0x38342ee85e10d3a 0x246c5f687c912d2 0x4d42ee86b515ae 0xed46534e0f866e))) (q (q (w 0x24445a488fb194f 0x1fdc4a085df0eee 0x92419b85dd0d3a 0x197468485b48eef) (w 0xf1456b85bf1222 0x17843bb854309ca 0x92409a85df0bba 0x1fdc4aa8e0a8b6b)) (q (w 0xcb417488b91c1a 0xcdc707891f0b6a 0x16d646681350bba 0xd3c5218e031171) (w 0x29b42768b1c8eef 0xf4c6138910963b 0x177c2ee8b1d11f6 0x27f43f583c50bbf)))) (q (q (q (w 0x27f42ef4b1d8fca 0x1ddc62687e50fd6 0x2a722efc91f078a 0x17842ed877703d6) (w 0x13940a08873123e 0x2c7470345df8bbe 0xb2c2728b83066a 0x176c2ef87790286)) (q (w 0x20e448f8aff0bc2 0x1adc4668e010b6a 0x17740f58cce8bbf 0x150c2af88731072) (w 0x177e70085b50bbe 0x1dde41c8437120d 0x5523bcca59099d 0x246a58ec4eb01f2))) (q (q (w 0x124c48f86b51b36 0x241c3bb88b901f2 0x38042da88390bbe 0x17122dac5db0bba) (w 0x204451b45df8ba6 0xe6a3bbc7ab10f2 0x152c2c44c2783e6 0x2f8449e85889c03)) (q (w 0x51c0d4872d0bea 0x18e4335895b1172 0x1a1c3458c5b0c8a 0x252c4aa87cf132e) (w 0x1d343a787530eaa 0x1abc45e82810736 0x7f429387731182 0xce40a38a3b06c2))))) (q (q (q (q (w 0x256e33483a0927b 0x1ac435c88c1117a 0x22fc1b0893d116a 0x211a49ec3391092) (w 0x19b454888478496 0x204414a4e038c72 0x28b2703c93d05be 0x249a516c2df03ce)) (q (w 0x383e4868e0b8d72 0x38464868d231215 0x232435c8d2311a1 0x24f419b8e0711a6) (w 0x1abc4eb88d09c0f 0x219c0fe8a3711aa 0x384e408884b11a6 0x204443b8a2d10b5))) (q (q (w 0x213e0fe884e9c2b 0x252c4aa8e030d0d 0x1d343a780ef01fa 0x309c28f8a5f0502) (w 0x213c42b884303e6 0x384c16f88111c2a 0x24f40a381a9066e 0x7f4496484f9c0e)) (q (w 0xb7c408884f10ba 0x24f419b8e071c26 0x1dcc516887a909f 0x217a516c1fd0a4e) (w 0x1ddc5168843146e 0x384c42786290d5e 0x381c49e8811066e 0x24e42bd8ba28eef)))) (q (q (q (w 0x1cc439d89690fe2 0x28b609a8330909f 0x35a2613c5ed0c5d 0x2b26b4c65f04ae) (w 0x380e2078113022e 0x384e116822f0cb5 0x38560ff81eb1009 0x31fa70bc3cf09bd)) (q (w 0xed463f4e199282 0x239e4738a8c9c37 0xeaa70bc55b1c2d 0x385c13f8aff1792) (w 0x385e2ad848d079e 0x319c1d38c171645 0x6400e80130896 0x319e32a85cc9647))) (q (q (w 0x139427185030ae9 0x1524304869c8a07 0x50c09d83a69c3b 0x12a416a80d2874f) (w 0x56c0248a4a81a7 0x992594cb2902aa 0x23c45942658bda 0xa6c4e84e1f9016)) (q (w 0x38863198271084e 0x27fa289c513081d 0x135426780490052 0x137a0aac15502b6) (w 0xeac26f4e238cb2 0xd3c1864e258752 0x186434c87909c4f 0x348c69e46198c02))))))) (q (q (q (q (q (q (w 0x20246924d3d8f32 0xb2c2c9877a9013 0x337e66f874c9a4b 0xdba714c359146d) (w 0xd6c51b436f9592 0x2be03e80ae9593 0x38ae70286471b71 0xf4c115822f0b91)) (q (w 0x28a44278a7a9c5b 0x213e16f823706b6 0x38be45186030f89 0x1ae43d2837f1125) (w 0x135c3ee8b631c63 0x229c00d8011002e 0x38c2719c5d50d6a 0x1f744538e33066e))) (q (q (w 0x1e642ea84d70d6a 0x5c008801b0c06 0x1aac69188a69c63 0xce43ee86af1146) (w 0x38ce00b80110036 0x8a4116828704b1 0x348c3ee42598526 0x229c4518259050f)) (q (w 0x6c71986ab0d5e 0x224a719c0170022 0x348c3cc86b9109e 0x4400d8b630f4a) (w 0x94c718484f802e 0xcdc13087a50f8a 0x8bc00b80110036 0x2d2435a8e2e9c63)))) (q (q (q (w 0x38be00b80110036 0x229c12c884f0fb9 0x38cc4558e311c5e 0x213e00b80110036) (w 0x9843e28de50ce5 0xce419b87dd0f4a 0x6c00b8011045e 0x1d5c0be8a129bcb)) (q (w 0x335c12987bf01c2 0x2d243d287c50cbe 0x6c4558de516c6 0x2d8e42780170022) (w 0xd6c3e28de319ad 0x1f743d2826105be 0x4400d8339066e 0x1aac453822f002e))) (q (q (w 0x379669188a29bc7 0x378c12c87dd0d5e 0x213c5b186ab114e 0x213e00b80110036) (w 0x1f740cd86b90f31 0x6c008801709ae 0x225c35c8d348337 0x28b444987a50336)) (q (w 0x8b4435838d146e 0xa4c146822f0456 0x1f741ad8e331156 0x5c008801b09ae) (w 0x197c12086188527 0x19a400b80110036 0x283a30cc89706b6 0x4400d87a5066e))))) (q (q (q (q (w 0x18645a14a2d802e 0x8ac44b85c90b8e 0x1866455828d045e 0x66c449825306fd) (w 0xa4c0978a2d0c32 0x4400d84d70fba 0x66e71988ab002e 0x28b2149cdbf150d)) (q (w 0x4400d87a5026a 0x8dc1494619802e 0x3792516c35b0527 0x2a1e51688970b9e) (w 0x2a1c43f833904b1 0x66e30c867f0336 0x384c27484b513d5 0x1a4400f88931146))) (q (q (w 0xc1c5b986b70d6a 0x44116801b0672 0xaaa12cc229002e 0x3bc32085ef108e) (w 0x2a3419385ab004a 0xed45b589e11282 0x32141a8889309d2 0xa5469e889706ae)) (q (w 0x8bc11b8da51752 0xb7c32f889d1112 0x228c30c82590fba 0x22ac00d80170022) (w 0x38cc0cd88a70d6a 0x4400d884f0efa 0xd6c1c94025802e 0x9601288288337)))) (q (q (q (w 0x27fa12cc73d0aa5 0xf1c1f242ab80de 0x154e3078258864f 0x1bd2284c5370a11) (w 0x186616f80ef01fa 0x78423084670fe5 0x1bd607789208d23 0x139405e846103b5)) (q (w 0x76e1fc83de817b 0x284a39ec45507bd 0x1bc23f9c34f06b6 0x308457048299ab6) (w 0x80c414484f8406 0x24863008897804a 0x225a509c6ab1155 0x443e28a130c06))) (q (q (w 0x213a44bc0170036 0x8bc11585cd078a 0x213e44b8921004a 0x9244bc50f0d9d) (w 0x24863d38757157e 0x229c490851f12b9 0x213e0128203109e 0x361a490c43710fd)) (q (w 0x257623f851f1bfa 0x38aa543ccf30b05 0x17cc49d4ae181f2 0x180c3e045f38762) (w 0x2d8e65a83ca9277 0x16c2444c89d1112 0x325a40cc5b31032 0x174c716489d8406)))))) (q (q (q (q (q (w 0x80c4eb88a6996b 0x33cc1ad892099e7 0x32d44474921914e 0x144444488f909e) (w 0x18c42d885b308f2 0x38745de86030c82 0x213c35588ab17be 0x27f4490888f0f8a)) (q (w 0x1d4c3e7874d12d2 0x5c008801b157e 0x213c32e8a12909f 0x44490888f0f8a) (w 0x213e012801b002e 0x2d0a444c4ed15c1 0x18a42e385c90d62 0x224c146822f0456))) (q (q (w 0x191c6de428d909e 0x13b456582b10eca 0xd3c18680e9076a 0x9403f8229045a) (w 0x1ac445586690742 0x224c2f68d2310fe 0x1adc4534229909e 0x174c3be83c50452)) (q (w 0x6c4278893051a 0xe4a114c0170022 0x1f543ab86630fe6 0x180435b88a7184e) (w 0x8ac14682290b9a 0x8a64278893045e 0x94c3f186b11155 0x213c44983350f4a)))) (q (q (q (w 0x4400d82290f8a 0x1ac4449422b802e 0x8b414588aa845b 0x1f14427822b0fe6) (w 0x5c008801b0452 0x6c4538287114e 0x1032114c0170022 0x8ae08886490abe)) (q (w 0x213c44986b70451 0x8b625385c08453 0x1f12117c1411575 0x27ea143c2490b9a) (w 0x8a4712428d825e 0xb741188e268743 0x19418b839304f2 0x1f74084833902e6))) (q (q (w 0x1d5c3a387211aea 0x1e9432f89390ffe 0x342c2718111026a 0x21ac0f581e707f6) (w 0x150c2ae855f0f22 0x107435b878f0742 0xeac20984170752 0x138a206c1e50452)) (q (w 0x283411483ab0752 0x2aac10181f307f6 0x104c20b841d081a 0x504271440d8452) (w 0xeac1d48dfe894f 0x147c34345c18452 0x1e9416f83170c72 0x1d343a789551296))))) (q (q (q (q (w 0x1f8e088835b072a 0x1f8c09a84eb0fb1 0x1fce1748b0c8fc7 0x174c3e286611a8d) (w 0x196c27482dd1b16 0x1e940a284d70d42 0x4443f187dd0fe6 0xeb426f84e30ae2)) (q (w 0x2aac20683ab0752 0x105c355878f0b82 0x196e1148413083a 0x42410a81750375) (w 0x1c44685853d038a 0x5143d3834f06c2 0x4442c3874110d6 0x137c27185430ae2))) (q (q (w 0x1fcc3c78aab0a3e 0xea428f8dc50fbe 0x1704555840d0756 0x107420b86ab0f1e) (w 0x51632d82290826 0x265c26f85430a81 0x1f741ad83950eaa 0xeac1d4865b028a)) (q (w 0x1e3c2e08aab081a 0x104c20e84170d56 0x13a44ae41458452 0x15dc2ba8e2482eb) (w 0x5141148417083a 0x17346ed877c838b 0x1f143008a850bbe 0xe640548ccf0ea2)))) (q (q (q (w 0x1e3c11483a9075a 0x2aac26f85430d6e 0x105c1d4841d038a 0x103411483ab0826) (w 0xea425381450f22 0xa1a0e2c2290756 0x333c30d8c950c02 0x25a411483a9075a)) (q (w 0x3892143c3990e9a 0x8a414384a78a86 0x1e940a28791081a 0x14a42f941c5838a) (w 0x4d468e87a4850f 0xeac1d484e30222 0xfec0a28791081a 0x107420b8413038a))) (q (q (w 0x5161d085430452 0x17242e282c90c4d 0x1f142e985c8838b 0xb261d6824904a6) (w 0xe8623f8dfd07cd 0x4ae2b182110255 0x279a1f3cbc70e55 0x1a0c206c6430c82)) (q (w 0x2d1c07d8a088a7b 0x5122a0c99313c2 0x742b1c44b0026 0x377a286c4990a1a) (w 0x255434545c1810a 0xd840fa8baa8b8b 0x174c1e88c828b93 0x2cd4264858c87a3)))))))) (q (q (q (q (q (q (q (w 0x1d544f08955132e 0x2084102839b0e9e 0xebc202846b0952 0x17ce460835b0a3e) (w 0x27844aa8a751451 0x1a86102839a8cb7 0x1df64f0895518f5 0x24aa3e2c1ef0735)) (q (w 0x244c26647e38a3e 0x1c723f9c9931282 0x32238ec2530b3a 0x15a4141445b88b6) (w 0x223e1ad8a7a909f 0x244e24089990d41 0x24861f28c9f0b05 0x2b9202ec05d1a4d))) (q (q (w 0x1674442495d87b2 0x36406f81b69333 0x1406280819693cf 0x6fa0eec20903b9) (w 0xe6a4acc1b912b2 0x26624fdc36103f2 0x11bc6bd4999846e 0x284e2ab82829413)) (q (w 0x2b1a526c4eb1499 0x17543324a7589de 0x2b862748903158f 0x2084350865b0e9d) (w 0x2462572c35b011e 0x208443084a919da 0x1d3c39b86a10f5e 0x235416f865b1452)))) (q (q (q (w 0x2b942f9835b066e 0x210419c88c10a3e 0x175435a892b09d6 0x17ce57084e91206) (w 0x2cca0d3c641034d 0x1ac44864ae18abe 0x3ec6d94ae58d56 0xe62586c85d1022)) (q (w 0x23745d54b3583de 0x80c2a1875e9687 0x2d1e3aa83988ebf 0x11d4236869715e5) (w 0x2f1e28f8ab91326 0x1e742c68beb1bd5 0x29d408b80ad178e 0x2f2c5268c0f18ee))) (q (q (w 0x138a526c51f0406 0x387c4154a758252 0x312a5e3c2050406 0x115c2584c0f89d6) (w 0x305c1e780129897 0x104422c83d0982f 0x2e8a22cc5df038a 0x177e46e893912d6)) (q (w 0x1f2a63bc1471476 0x2bc459045c58b8a 0x2bc6301865d04a6 0x31ee20a85371a5d) (w 0x202c45984831709 0x354c044808d0a1e 0x388265ac10702d6 0x1ffc56a893909ea))))) (q (q (q (q (w 0x1d1c4aa831f0f9e 0x19a4189873f0e86 0x182c4ad83550bda 0x33ce32f838f0c12) (w 0xc5c39f84b90ee9 0x211c2e382e70b36 0x32d40888cf30492 0xd3c1aa835f0c02)) (q (w 0x256c1c786690bda 0x24f432f88bf042e 0x22b446088bd0d6e 0x2b5c35886b90cca) (w 0x171e01088b9115e 0x2fa49ec10702d5 0x342466b40bf859e 0x2b5c4564cb58cba))) (q (q (w 0x22f42f18b9504a6 0x1ae4462865d0d72 0x171c45b86b11182 0x33ce35b88be8b8f) (w 0x1f455445c78b8e 0x22c46a48b349553 0x342e33185c69a13 0x41c46e8acf0d11)) (q (w 0x1ac4460468981d2 0x202c2418b851a3b 0x22cc68581730112 0x33cc28785ed0d12) (w 0x23742e288b08d13 0x1a2410d82171016 0x22cc2878cf30bda 0x1a2657c89fa8b8b)))) (q (q (q (w 0x171457cc6b91179 0x22b40e68d1c8b8b 0x22f43e88111026a 0x171c2e988b70baa) (w 0x342e0f28b42970b 0x143c0068d5f170a 0x175445e85ed011a 0x198c67985c70b8a)) (q (w 0x14b468545c58b8e 0x294a5c2c2171092 0x2b5429688490cc6 0x230433488c50fce) (w 0x22f42f68b850d62 0x33cc2e385d50ba6 0xd3c4ba86328fcf 0xcc40581bf0906))) (q (q (w 0x19a408385ed0112 0x25d4331817292eb 0x22cc2e28cf30b8e 0x347408382170fce) (w 0x17146b385988b8f 0x1fb43e785ed170a 0x33cc296866915aa 0x18ec52085c71092)) (q (w 0x1fac4b487ad0b4a 0x2b3c3348ad50fca 0x33cc29685ed0fce 0x2be468e85c71092) (w 0x171e2ae88c08b8b 0x2c6c1788b6f03b5 0x23841a487dd097a 0x76c2c9817083b7)))))) (q (q (q (q (q (w 0x19942ad85c511c2 0x22b42a185c718ee 0x76e2e385430bbe 0x1f944b48543177d) (w 0x19a435c88bd15aa 0xd243ee47e78b8e 0x25d669c81710202 0x1f9c4568a3b11c2)) (q (w 0x17140a381db042e 0x28ec10b897483b7 0x171445688e1028e 0x1f9c29688488fcf) (w 0xd7c6b747e783b6 0xe3c4ad860906aa 0x18246b748e18cbe 0x19a418188e092eb))) (q (q (w 0x76c3f3865f0bda 0x22bc45c85430b8e 0x1f720edccf315f2 0x30a2181c1330252) (w 0xf1445b85c78bc6 0x21fc18184e5054e 0x51c5ee8a3a8fcf 0x294e0808d389483)) (q (w 0x22f446087e7117d 0x76c35c86b10d6e 0x190460241db8b8a 0x17b431689770f96) (w 0x29042578cb48b8b 0x51c51d82530c06 0x1f9e32586ce895f 0x1f02520c6ab117d)))) (q (q (q (w 0x230445f86b5118a 0xc8c4564af99482 0x18043a685cb12ca 0x4442a687c10732) (w 0x2d2422c865509c6 0x1ad457c85d307a6 0x290446088bf1166 0x4bc2714af983e6)) (q (w 0x2d24130833b0caa 0x23146e94b8587a6 0x27f44b48b85116e 0xc4432f83990e9a) (w 0x1ad445e8a411182 0xf145ae4bdd917e 0x27f44b484e5177a 0xe64667874d0a86))) (q (q (w 0x19bc51c4b5d8cba 0x1d6c3ac8729190e 0x22dc4628b5c9473 0x22b40a088bd1182) (w 0x22cc35a8a4117ba 0x2d7645f8af910ca 0xf4c4d1865508b1 0x5045ae8c058ba6)) (q (w 0x1ad45208bdd115a 0x2be443288bf1166 0x2f76242863096bb 0x94c4d585431b75) (w 0x41c32f88b7028a 0x28844568b850202 0x20ac6cf880b025e 0x80c5e382051092))))) (q (q (q (q (w 0x23045ae81e503fa 0x22cc35a8a41117a 0x288657c8865117e 0x94c32f8af71969) (w 0x2bde66b87bf0e8e 0x32a4317824f0711 0x27f44b487cf172a 0x1d343a9854f0aa2)) (q (w 0x19740f58399199e 0x2d7635b88b495f3 0x321a510c8bf1442 0x38925c2c58b0866) (w 0x2f1e153813f0272 0x231645e88c50de1 0x2b3c36782ab1781 0x17bc1dc83e11172))) (q (q (w 0x18244c98a6d0557 0x32ac584879d0f3e 0x11fc52088c10b1a 0x3121dcca21117a) (w 0x24843ce89930556 0xaae1f08acf08fe 0x1e843678ac50b05 0xaac3b28b2d1326)) (q (w 0x11fc52088c10c12 0x2b3c49042ab9442 0x1f343e98a6d132e 0x219409782ab0c62) (w 0xee410181f31056 0x22f4510847f07c2 0xee62bd83988557 0x80c40d84cb02b5)))) (q (q (q (w 0x1c0c23f882b00fe 0x24863e68a6d0faa 0x11fc5c2868f0bb1 0x17642bd8aa08bb3) (w 0x2b3c5358bc100de 0x1f343e98a6d132e 0xf8445c88af0c62 0x11fc52088c10b5a)) (q (w 0x1bc1e645d99442 0x1a3e23f8a6b1782 0x2efc6dc8a3b143d 0x18cc1c48671127e) (w 0x2a8c4c989690fa6 0x1d6c34787650ec6 0x144428e8acf0e52 0x15ec4158865025e))) (q (q (w 0x22bc0f2820303e6 0x290446083e11172 0x1a3a50fca2108fe 0x2b3c562c7290eb6) (w 0x22e445785110a3a 0x182450f8c2107c2 0x230415585d90c16 0x22f451085ad1482)) (q (w 0x22fc51084e90d6a 0x1d1c3dc88908557 0x4bc0a0833a8bb3 0x23144908caa9123) (w 0x22dc314847f0c06 0x1994257882b0406 0x22f445b84e91182 0xf8415585d71482))))))) (q (q (q (q (q (q (w 0xaae45f86b51442 0x16742db876b1595 0x8e407b8c96895f 0x22fc1558b5c8ed7) (w 0x237454b85fa8557 0x1c0c0a948c59092 0x16445e487dc943f 0x137c19d81430276)) (q (w 0x116432a8b491346 0x76c31485d307a6 0x211a520c8b31443 0x94436d4a9785ca) (w 0x18f432586bd0236 0x1036206841e8db7 0x1a643ff85d90ff1 0x28e440c45d98cbe))) (q (q (w 0x2d764fe89691473 0xf7a5c2c64719c1 0x139a072c6c101ca 0x119c05f43df8282) (w 0x1d40368788817f 0x1b062a689d888cf 0x25cc39185f5000d 0x114c15d8c5b0d06)) (q (w 0x72449b869d0cba 0x1e6c388895512d2 0x15342c487a70f3a 0x4bc14140078cd2) (w 0x36a215dc8650393 0xaec4154453811e 0x233a15dc20303e6 0x17d630189fd12d2)))) (q (q (q (w 0x23c20fdc48503f5 0x15a44324711809e 0x15a42b78b44919f 0x305c6f38b4491e3) (w 0x4bc5dd49d990fe 0x137c1e285b09777 0x31a22d8c4b50c8e 0x10442694c21811a)) (q (w 0xefc055844289a7 0x31a633f82aa8157 0x8ba0c7c3b1031d 0x11b42c1422f8416) (w 0x27fc2664c778a92 0xadc2664ca981ee 0xbc409d832c99c3 0x342e70c87ca99e7))) (q (q (w 0x18b2693c8b10bda 0x82c46e49c7938e 0x7942c3854d10ca 0x34d602b8dde9a5f) (w 0x29fa69ec2190b31 0x296421d4a7f88da 0x1e9c39d80fb14b3 0x18ba6a3c79d1326)) (q (w 0x354e3018d0b9a16 0x22cc42881091065 0x17b40388db89abf 0x1c64a08993076a) (w 0x18bc15c846f13a1 0x6e240dca111036 0x12f441784e301be 0x32545538c288373))))) (q (q (q (q (w 0x138c1fc8c00905f 0x12742e04aa79aaa 0x9dc3008b668b83 0x7f404e4b678c62) (w 0x44c08b8788813b 0x192c32388848227 0x5143cc411789a2 0x8a611488a28f33)) (q (w 0x1a0a442c4a11b55 0x228e41f8d0d0a5a 0x2e2a600c1eb1085 0x50c5c54d678262) (w 0x29dc4458ba09af7 0x4343cc4d9f85d2 0x7ac3b44da9820a 0x1fc5e647698e1e))) (q (q (w 0x1e0c07d888c9b57 0x22360f988288f07 0x343e25b85171a1d 0x1ca469084b709a1) (w 0x13526d9c75b0ec2 0xd7c1c94ca99952 0xe4c5238ba29b77 0x15a40e44dbd86c2)) (q (w 0x2cf610a8b3c8393 0x8b26e9c65f1731 0x12f453a42138426 0x29d62748dfc845b) (w 0x31ea2b9c5730d21 0x13a41d04691801e 0x63e274818e8743 0x32ca1b1c3630f05)))) (q (q (q (w 0x82c55d47838bba 0x10862108b229577 0x1fca1e8c41107a1 0x19742fa4411876a) (w 0x1fce6488d9e8beb 0x1a22591c4ef165d 0x1984388468986c2 0x16c631e85b08e23)) (q (w 0x244a597cd551871 0x1cc3b54913840a 0x1e0f980068ed7 0x280230cc1a90c31) (w 0x3e445f4a0198da 0xabc4ac4c39907e 0x6042b142af8882 0x89c3d24441830a))) (q (q (w 0x2412113c3a90756 0x198c664495990c2 0x56408d8d2098f7 0x11d444f4c9182b6) (w 0x2b469081d8913f 0x1b6648807500da 0x76629c8371037d 0x25600780150129)) (q (w 0x1f6a29cc66915a9 0xc5a648c1290266 0x29c2e0433f867e 0x5cc01b81448b83) (w 0x357c10b830f197e 0xd3c1b08bb70312 0x24044598339028e 0x2ede35c88ff0d6e)))))) (q (q (q (q (q (w 0x19a455e89bb0d09 0x1adc35c8901176e 0xe62342c6b11206 0x3dc0ab4bb783f2) (w 0x36ec4234cb380e6 0x2b826cfc2e705ca 0x8443e8817100ae 0x14e2570c12f051a)) (q (w 0xb3431148e191c2 0x4fc1ed81e108d2 0x12542ad8598859b 0xc5c6cf831287b7) (w 0xb5a311c3110006 0x2612147c289051e 0x367e358892b06b2 0x85c42e88111259))) (q (q (w 0x16742db492d83ca 0x24b616f892c9b77 0x21e26edc74d0e1d 0xe9c2714de39352) (w 0x379e5a582da9bcb 0x1bac11986150e31 0xc4c32482e5108e 0x85c4084615862e)) (q (w 0x37f609a88d29bd7 0xe643a88a8516e1 0x207c0f78dff80fa 0x317462989010942) (w 0x2cd44d98d749c27 0x1c3443c811111a6 0x115440f828d09ca 0x2cd440f4455892a)))) (q (q (q (w 0xd3c4088b3d0e9a 0x35d44c2878f1296 0x1c3608881330252 0x16543868a131c25) (w 0x1ac4495859108aa 0x2dc455283e88b2b 0x128440f807d060a 0xf1462e8c531202)) (q (w 0x2a96235828d0392 0x1f4461086671665 0x2bfc09a8c1d02e2 0x21e42ca88d3066e) (w 0x24ac4538455154a 0x11562cb85910d62 0xcdc22f87d10f1d 0x40c333878e8b2b))) (q (q (w 0xce40b8816d0fa2 0x4a43c74aa58556 0x7bc1a787969667 0x5cc16e881f16fa) (w 0x21e40858b591152 0x197c461812f0f1e 0x4cc08886b11256 0xba45ac4c1d8672)) (q (w 0x30744698d3f9a7e 0x11541558339154a 0x34fa22ac5910b2e 0x234a2cbc2ab0672) (w 0x165e1558597183a 0xd3c11880af1201 0x245c184830b1692 0x197c18b8af105ba))))) (q (q (q (q (w 0x27f44a583391c1e 0x1ac44958b350e9a 0x21e440f8dfd0aee 0x794108821b02ba) (w 0x2be08882ab0b2e 0x85c42e8d9f1bf9 0x65a2cbc0af0222 0x27c16081b70512)) (q (w 0x41c40f85310112 0x21e43c78b350e1a 0x1d3409781330252 0x26144a5834f1022) (w 0x165c09a88d31aea 0x24ac35c8111015e 0x110a057c4550d62 0xabc04980a70782))) (q (q (w 0x2c3448b81011346 0x314c2a1858f18ae 0x1e3c25e8d5509c2 0x24b417a84550d72) (w 0x15dc70786b11256 0x2d9a0cbc0af1426 0x245c54282af8f9e 0x195462b87510ea6)) (q (w 0x24042a18b350906 0x21c333881f09c6 0xf06032808300ae 0x13942cbc3d9122d) (w 0x7bc629858f19e2 0x381c40f869112c6 0x1f4404480350066 0x1941e08197001e)))) (q (q (q (w 0x383c358892b125a 0x21e40578a130aee 0x10d432a8bf6801f 0x10d643e89168067) (w 0x404083878f0066 0x5c40b58e070cc6 0xce2bb892d015e 0x24220887d0b2d)) (q (w 0x1f440448e07017a 0xa342af8057032e 0x115435c8033001e 0x262bb892d015e) (w 0x1652007c08d1279 0xb7417882951bd6 0x1652019c337065a 0xe6440881e514a6))) (q (q (w 0xc7c3a983370726 0xce0198249145e 0x2f619b834902e1 0x20441248cc30725) (w 0x1e3c1788101065a 0x5b43e88065017a 0x2e0a05ec33702e2 0x164c10d881f1552)) (q (w 0xcc48080bd03ca 0x2bc00488d3066e 0x42c692878e8013 0xba43f9832d0206) (w 0x241558339015e 0x1f424183e88067 0x174c1e28901060a 0x2bc448b84d709ca))))))))) (q (q (q (q (q (q (q (q (w 0x1d444a589fd14da 0x86c1cc881f0e9a 0x2bc70781e50b26 0xcc46980090556) (w 0x2f6358892b0aee 0x15c14683c110f1 0x5b43e881030f1e 0xcc46980bd02e2)) (q (w 0x2bc00482ab0672 0x1ac449585771c1e 0x324c37588468013 0x44408c8de28067) (w 0x2bda057c009107e 0x376c43c40bd8c06 0x2bc2a1855f12ca 0x9841e9865509be))) (q (q (w 0x245c1888009107e 0x1ac44954197817a 0x225a0cbce0b032e 0x157c26f8599096a) (w 0x5643b481e510f2 0x2441f84ed00fe 0x46c6d983cc851b 0x11dc23783c5051a)) (q (w 0xb6c05e8acb08d6 0x13b4477891f060a 0x20fc70589f50e02 0x1ac44958aa30012) (w 0xc4a146c1971202 0x151a179ca1105e6 0xcfc15580af1b52 0x843658847190a)))) (q (q (q (w 0x157c5e3885d001a 0xa6c43c81f5069e 0xe4c128824b0462 0x284461b870f0732) (w 0x229c477891f0d72 0x1d14604871f0eaa 0x1ac4495865f051a 0x2441f81971202)) (q (w 0xc541158878801b 0x245c1298b8f0626 0xa343a287bd001a 0x20fc358892b0cbe) (w 0x362418c400d8012 0x1e2c32484b2815f 0x3e411b88891c0a 0x250458f419789da))) (q (q (w 0x13b461b87191326 0x2dd402989828457 0x6d457a8da91722 0x36b440f885d0432) (w 0x2b6c545834f00f6 0x13b4453822b0462 0x65c15582e9066a 0x344698009107e)) (q (w 0x5043b4887880f7 0x1ec0748ba10222 0xcd435c86650bae 0x13b40cb82ab0d62) (w 0x240403f800d11a6 0x1b1a03dc009107e 0x25044fe8a8d0e96 0x9e438c871713c2))))) (q (q (q (q (w 0xf4c48b859d0cba 0x6d6477891f078a 0x8ae4f1864913d1 0x21e40a08b511351) (w 0x245c407860315f2 0x229c47783351692 0x344698009107e 0x1ac44958e0b00f6)) (q (w 0xa3411b88be851b 0x31ec03c881e8537 0x2e0c629878f036a 0x284c4b88aff09ca) (w 0x92428381410abe 0x2be407085f110f2 0x23bc32e860316b6 0x344698009107e))) (q (q (w 0x22fc358892b00f6 0x6d614d8e0b051a 0x19545e48de507f9 0x26c470b81c518ba) (w 0x234c45385d307a6 0x382c314807b001a 0x6d448b400d8d62 0x2461c400d801a)) (q (w 0x305a004c28d001a 0x1a9c195400d8a12 0x198c5a8827f00f7 0x34a0dac5d30cb2) (w 0x40c3c740d3814a 0x369464241c58216 0xa6e2878a62851b 0xbb419fc08d1661)))) (q (q (q (w 0xdca1e0c1c702de 0x264c3d78b6b0b36 0x11061da82370f0e 0x115604480830f1d) (w 0x2cca259c3d317dd 0x40c6b545478266 0xa6a2cac2e90216 0x12e415b429b869e)) (q (w 0x165e26a84cf096e 0xcb21a2c1330689 0xed45c446c785d2 0x1ef601b878e8e1b) (w 0x2a1a444c23306e5 0x288c2908543060a 0xcfc42e86671502 0x3a408481c50106))) (q (q (w 0x24486816d02e2 0x1c3219fc3391186 0xd3c3e2875114da 0x288c40f8a8116fa) (w 0x282c45481731202 0x4cc2a38879038a 0xce4486833f025e 0x1ef4372433f8012)) (q (w 0x1c362708667097a 0x794540830514dd 0x1944808009121a 0x5840b3870d0a86) (w 0x331a0b0c339067e 0x58422a808905da 0x58619c833f02ce 0x1e743c28cf50b0d)))))) (q (q (q (q (q (w 0x34444f9899308fe 0x2404004890d060a 0x243429081e5041e 0xc1457441678012) (w 0x59c40f8a8100fa 0x3a4084885d0a42 0xce419f81e502de 0x59e4808009121a)) (q (w 0x1d4453683051b01 0x24486881f0732 0x33d462243059202 0x2448687850f56) (w 0x1c3623f8ab888ab 0x85442e852108aa 0x4bc09a88d3060a 0x24040b081670222))) (q (q (w 0x24486833f03ca 0xf04088857c82c3 0x148442e81678212 0x79412989db0b1a) (w 0x245c004890d067e 0xc160b083391692 0x4d417481b504dd 0x1aec18288d3036b)) (q (w 0x175419c8009114e 0x6d2137c4d702c2 0x1b720dac4d70672 0x12408e87b30e96) (w 0xe64588857d0eae 0x6d44698253060b 0x207c10786bb10f2 0x249c2ce826f090a)))) (q (q (q (w 0xf845a485d5122e 0x7940a388a702c2 0x244868339067e 0xc1443c416189ae) (w 0x7940a3881f041e 0x7940b3821c84df 0x234c129826f0182 0x175445386bb036a)) (q (w 0x288c5a489170b3a 0x24340b084e90672 0x30619f84d70012 0x4bc4d681c50781) (w 0x175419c86bb0182 0x2448681611446 0x8c44a440c189ae 0x17b4184830b069e))) (q (q (w 0x1ca43f78c3082c3 0xf346dc875b13ea 0x11bc02685af13fe 0x55c6498acb08ee) (w 0x1f2c3198a110c5e 0x17b437d87190eca 0x59e03f83b500e2 0x11140dac74b13fd)) (q (w 0xb6c56586470db6 0x264c4a08b2d1b72 0x2f1437d86ff0a56 0x1fc1da81f502b6) (w 0xa1c4ee881a838b 0x1f2c55183b50bda 0x1a5c3d787ed1282 0x87627687b113ea))))) (q (q (q (q (w 0x6d632387350369 0x1b3a137cd210d19 0x1bdc15642878c8e 0x192c25b84b9081e) (w 0xd7c2fc8baa855b 0x3484035824c860b 0x33fc60784471652 0x264c54286bf132e)) (q (w 0x2afc3a787510eaa 0x13ac45788b90e5a 0x147c1018cbd060a 0x101a126cc69117e) (w 0x168c34b827900f2 0x201c2078859180e 0x13ac67f8c0f088e 0x1d3c4aa89930efe))) (q (q (w 0x1d544cb8751150a 0x2f8427d8ad4867f 0x22e428f8cff181e 0x1d3c4aa8203115e) (w 0x2e1a1e0c755132e 0x101e4598e1f068a 0x111e1aa89bb13b9 0x149c41581db1169)) (q (w 0x2d0a22ac849118a 0x2fea27dc84903fa 0x76c415452b87ae 0x29d453688b505b6) (w 0x17b431987cb0f9a 0x61c3ee45af8556 0x11c04f80a5056a 0x1e240dd81bf0e5a)))) (q (q (q (w 0x103c1a7835506be 0x3194076850f17aa 0x31434b8c8d01d2 0x264c4a0895500e2) (w 0x17b445788b910fe 0x13320c3c4ed0556 0x8744fa83551ade 0x27fc2cd85a50f62)) (q (w 0x14430082b90b9a 0x2b2c6138249078a 0x1f2c6498a110dd6 0x1fc2f687190eca) (w 0x8640c3405189da 0x13b40288071155a 0x22d440581db1056 0x11fc23b846f0906))) (q (q (w 0x22e44598acf0b5e 0x29020c3c2ab115e 0x61c1f0821d8d62 0x16be1558bf9116a) (w 0xebc2e6c5d31a09 0x16be23581870b5e 0x13ac10ec21d1169 0x17222fcc82b07c2)) (q (w 0x28840c3468d8a5a 0x63237bc6b1116e 0x33fc66983d30a86 0x180437b88b50406) (w 0x16bc3ce87cb184e 0x174c155882b0bf2 0x202a0c6c8b7030e 0x76c45a84850966))))))) (q (q (q (q (q (q (w 0x61c2e9846b031a 0xb2413b418d916e 0x22b40328087011a 0xf4c56b82250802) (w 0x2e0434581a7075e 0x174c0ed88b50a3e 0x25043ea8721030e 0x17b431987cb12aa)) (q (w 0x80c60742c98556 0x265c164882b043a 0xf840c686330fa6 0x22dc15585ed030e) (w 0x309c303872c830f 0x636336866b1176 0x114a10ec45509f5 0x326c164c8ad1476))) (q (q (w 0x344c119818d043a 0x167445c87af0f76 0x202c2388147030e 0x387c1d783ff078a) (w 0x11fc459846b18c6 0x22d415585ed0c66 0x149c27d421d83b6 0xd7c0c644539092)) (q (w 0x1fb428f8ad50d16 0x11c40c388b9043a 0x22d415585ed0c66 0x12c040418d83b6) (w 0x1c7464d82770472 0x1b84164859d04a6 0x27f43f68d17081e 0x1ecc3d487af0e42)))) (q (q (q (w 0x202c459818d18fe 0x318c238847908fe 0x61c45788b90c66 0x76c45a8453028e) (w 0x101a025c2ab0bda 0x17b4229880b042a 0x247415581db116a 0x1f543ab81db116a)) (q (w 0x250463f83b50096 0x17b40c3804b0f96 0x2f6c18a418d8556 0x28ec33082530a3e) (w 0x1f2c3a38955031a 0x76c45a804b0faa 0x61c15585ed028e 0x63628f82aa8097))) (q (q (w 0x2d842128c3113a1 0x181c12785b283b7 0xb2635888b4843b 0x101e15585a1030d) (w 0x8cc302860703b5 0x1f246898633184e 0x1edc4fe894112aa 0xf041cc41db8bda)) (q (w 0xd540c386070e5a 0x20ac10189d706be 0xf0615588b90096 0x2f8440c844d0b11) (w 0x25e4395872d0eba 0x345c56a8639043a 0x1f4c4aa8997031a 0xd7c1e08c270f96))))) (q (q (q (q (w 0x22d410189d706aa 0x76c20388c10d62 0x12c41588af1172 0xaac2f681870b3a) (w 0xb242f68d1883b7 0x230445788b90e5a 0x79416042c98556 0xe6c04c880b00ca)) (q (w 0xd7c151897b0dd6 0x2d8416482990466 0x1f2c3f6863308d6 0x1ebc30387570e42) (w 0x342c6a987b31282 0x17b431481db18fe 0xaac025882b030e 0x18cc4908b088133))) (q (q (w 0x11fc41584ef0406 0x12c04c82ab0bda 0x22d42038d1c8133 0x273c39a40998132) (w 0x107a0c3c5ed08ee 0x22f20edc5f70a52 0xb943cb42998132 0xb5416942a386aa)) (q (w 0xb4e35c82988593 0x233a1e0c52d1b79 0x2a4a15dc2bb03e6 0x22d2203c1f30a9a) (w 0x386a0c6c2d3031a 0x136220fc53d142e 0x22d40f9818d13b6 0x12c45e445385a6)))) (q (q (q (w 0x13ac415404b8d5e 0x15c443284530096 0x12e2a182d3116a 0x28c24e8ddf0fb9) (w 0x2192051c4d3014e 0x23c05188f114d2 0x13ac415822d042a 0x202c0c685df144a)) (q (w 0x24e43ff8757123a 0x22d402588c10a86 0x5aa051c2ab05a6 0x12d426780e91bda) (w 0x20ac116812f09c6 0x161c69788650406 0x2e8c40580a309b2 0x264c4aa8997123a))) (q (q (w 0x1ffc3fb87fd0eae 0x22d402588c11272 0x150c0c682ab05a6 0x1dec20389b88147) (w 0x22dc134865d093e 0xcac35d82c50b9e 0x2b5c62f84e30cb2 0x22d433f8135066e)) (q (w 0x2304334818d05a6 0x80c65b44538556 0x27442484531056 0x150c0c682d3116a) (w 0x230433480a3115a 0x175414c44538556 0x2894275882b15ae 0x22b416988b508a6)))))) (q (q (q (q (q (w 0x1d7c15544538146 0x115641582d3116a 0xcdc271865900f5 0x22b42298455026a) (w 0x197457d40a38146 0x6ec21f81b688a7 0x3c3ee81810202 0xaac1a788dd0412)) (q (w 0x2e8c59b87e4887f 0x114c51283d5087e 0x150c0c688b50cba 0xaac46080a309ba) (w 0x12c16984d308aa 0x12e40378616887f 0x1b3c688823907d6 0x1e7c4c9841114da))) (q (q (w 0x2b3c2c3809d0f3a 0xb4c45a88b3144a 0x272204ec2ab031a 0x25cc34189790bee) (w 0x1fe44aa87b918b6 0x305c27989370fee 0xf4c45b865d087e 0x634457887f013a)) (q (w 0x19a405183c50a86 0x51c155804b1182 0x23c06d409d88aa 0xd3c0db443f87aa) (w 0x1d940c081011602 0x19404483eb0fba 0xf14155887f01b6 0x22cc5128acf1a6a)))) (q (q (q (w 0x212425180a7087e 0x7f45a285751016 0x2740f282bb040a 0x22d443f8099117a) (w 0x137422e818d05a6 0x12e22a804b0146 0x305c3ee849b19dd 0xa0c25e8c2107aa)) (q (w 0x27643f84e109ca 0x10041e98be5116d 0x7cc181808d0222 0x4bc43282d3116a) (w 0x175404e8135115a 0x28e0258099117a 0x1674330825303a9 0x137c1e283d3116e))) (q (q (w 0x28c1df89d90976 0x4d418188ad011a 0x22f42ea809d0222 0xe6204ec04b0132) (w 0xa64314824d067e 0x80c15588af1172 0xb4c45a809d1056 0x94c0f9857c813b)) (q (w 0x4d409788ad10ca 0x28e16988b50222 0x12d41e28aef0d9d 0x22b20c0c4e109ca) (w 0x604088814119ce 0x1fc5268acf10ca 0xaac45788b90406 0x2894459804b031a))))) (q (q (q (q (w 0x22dc16988b5013a 0x2d420eac2990b9e 0x326c4568a3b1672 0xf14367878113fa) (w 0x13842728659096a 0x16740ea882b0146 0x21fc14c85cf116e 0x2894459804b031a)) (q (w 0x28e16988b5013a 0x24e40eac57f0731 0x25a459688c107ca 0x1e043c386af0eae) (w 0x26436788bd0f16 0x2894459818d159e 0xaac16988b5013a 0x12d41e286651476))) (q (q (w 0x28c02584e109ca 0x19a432f84068147 0x26445e86af1182 0x4d409788ad10ca) (w 0x634155882b0146 0xb4c45a809d144a 0x22b44238ce48133 0x50407b80ed197a)) (q (w 0xc140c08bc50222 0x1fc101818d159e 0x22e40258a4d10ca 0xb4c45a8a25115e) (w 0x27445980990556 0xd7c52487948097 0x2760528a828133 0xfbc3b084450799)))) (q (q (q (w 0x28e0a58d2107d6 0x371a0a5c46d0b15 0xab4367418d820e 0xc6454785b6849b) (w 0xa6632584b50c8e 0x2b7202dc46100b5 0xccc3f942ab8496 0x370c0fa8bca8577)) (q (w 0xf945b4863085a7 0xc165fb87988607 0x1e6218cc2e7152d 0x40c3cc4125824a) (w 0x36fc546433f998e 0x147c267443f85be 0x2be12980ae88a7 0x2ba0a9c1e902a5))) (q (q (w 0x1e62057c2df0cc2 0x21c3cc41e98a0e 0xa0a22ac00f02d6 0xd143cc445d8ace) (w 0x2d3a230ca0b1186 0x1e641788225097a 0xd1609a83450fa2 0x12760a1813b0f31)) (q (w 0x127e2e883d31791 0x12ce1e7855b08d1 0x4ec1d383a907f9 0x153443643a78286) (w 0x1366060883e87fb 0x13ee0cd8a4717ad 0x25122d7c4931059 0x2b5c41f45d186a2)))))))) (q (q (q (q (q (q (w 0x20f424989268bbf 0x185e2778a308bf3 0x2afa37bc0091219 0x17b420646d38da6) (w 0x1bfe35286ba881b 0xf142a184b509bd 0x25a40018a008e53 0x1cd63a789410e9a)) (q (w 0x8146c082f70ed9 0x374451b475f80fa 0x224443381f30a9a 0x194037816b0d96) (w 0x3f46e582151b5e 0x110471580e901de 0xc4638ad9147e 0x29a23b0c237119a))) (q (q (w 0x16a443387b30eae 0x100441383af1776 0x9841e9808f0b36 0x235411b83390ec2) (w 0x234c35b88c90d56 0x10060a38a3b1a46 0x137c27181651585 0x1d8613083d30caa)) (q (w 0x2b6451f807d1b5d 0x10044068761118e 0x234c33186b71192 0x51c51d82371a46) (w 0x1adc469440191a2 0x1d9e41687670f0b 0xdb44b180950581 0x14dc2cc81bf0abe)))) (q (q (q (w 0x25610c84a1014e 0x139402ec65500b9 0x1e5e1ec855b12ba 0x2d2a3cfc0951891) (w 0xf142cc8acb08d6 0x1e7c2988b050aae 0x3a451382190f2e 0x198c46985ed02ce)) (q (w 0x23243b3880d0d6e 0x65c276804b086e 0x233400188c715b2 0x1d9e200882d11a2) (w 0x51434681b91095 0x2f242f68053087a 0x234c62484030b9a 0x1e5c2c9858f0b22))) (q (q (w 0x137c2e986b71362 0x98432a83d309c6 0x1e7c1cb88c88f3f 0x2344200882d0ece) (w 0x3234074829a8803 0x255403880c50432 0x1a34028884b1282 0xed446680030bda)) (q (w 0x11dc0cb804b09da 0x203423f88c908de 0x11fc46487850906 0x1adc21b88c88537) (w 0x234c2f68de68ecf 0x65c025829b0ece 0xa6c5a488c68537 0x103628f840c8537))))) (q (q (q (q (w 0xa6e200829b11a1 0x22454e81ef1019 0x32fc5318145069e 0x85c08488c302e6) (w 0x17b4287852d1096 0x1d9c5fe85388ecf 0x12c35888d50cd2 0x1adc46985ed1a46)) (q (w 0xe4c5a08ce28f0b 0x1fc43f587570f5a 0x235433487670a72 0x3a435b88d30d62) (w 0x348c02547678f0a 0x234c43387670f0b 0x234411486b70bd2 0x2d2456c829b105a))) (q (q (w 0x1ca420647678802 0x24fa1d0c1750742 0xf14535876312d2 0x4bc27084e30a86) (w 0x18f43218a9910ce 0x4bc433472988fe 0x7940f9816d0f3f 0x1e84268858b01d2)) (q (w 0x1ee63b28b2d1326 0x1ef609981070289 0x85411684e302e6 0x29ac032880d078a) (w 0x1f7623f8bc11b02 0x150c2a6879f09c1 0x27ac42587dd0f72 0x2f1a394c47f0e52)))) (q (q (q (w 0x219c09782090fa2 0x5c23cfc5430a9a 0x203410a81730f7a 0x1ee45e08d8100ca) (w 0x12f44f5884b0f3e 0x1aac46a8729096a 0x28fc23f83a111a6 0x231c56c87671192)) (q (w 0x8a414d882d1692 0x2fda14dc40111a2 0x1fbc6464401827e 0x1ca63c389f50f5e) (w 0x4d44198ac11081 0x2a2c1848231069e 0x12c35882e91742 0x4d45c581448ecf))) (q (q (w 0x1e7e174810b0206 0x14b43d68b5f0b49 0x228c18e8d0d0fd6 0x21041da8669101e) (w 0x17b433f879f1066 0x1cb23dcc0e91692 0x1ee43b347bd86be 0x12c51d86b11692)) (q (w 0x2fca3b3c29b1a46 0x2a2a3dcc2170212 0x338c07487dd8462 0x1c61da894100e2) (w 0xed427687291b71 0x8644c147298bda 0xe4c3a88a8510d2 0xec1a78af516ea)))))) (q (q (q (q (q (w 0x2a2c18488310462 0xcd45a4822905d2 0x1ff46bd8da88ffb 0x348c025833505d2) (w 0x1ff63b381470536 0x4f45578ad119f1 0xba419a85ff1716 0x21441da8ce2900f)) (q (w 0xc7c4a087530bf6 0xca412482710e32 0x19fc54580dd0462 0x214206ec2e9066a) (w 0x17b439482718d1a 0x59e27681668bf7 0x17ec34683a310a2 0x37407485b50bda))) (q (q (w 0x1d9c3fe83351692 0x17ee14d8a43069e 0x59a138cabd04e1 0x2c440fa884d10ae) (w 0x43c06c832d0492 0x3a4138807f0bf6 0x1ff43b3814701ba 0xa6c19a8b4905d2)) (q (w 0x1adc00440d98f0a 0x202206cc0d901bb 0x12c47f83b506b6 0xe9a087c6b70012) (w 0x195424c89a31792 0x1ac470b84590842 0x43c2e983d31362 0x2f12087c2290b5a)))) (q (q (q (w 0x9c629680f303ea 0x21dc38087550b75 0x2bd408884bf02b2 0x8a41848ba1069e) (w 0x203c6d443a785d2 0x9c442d86b1074e 0x1fc27686b70012 0xcd45a488ff076a)) (q (w 0x4f45c543a7821e 0x2bd452181890f32 0x7ac43b8421897e 0x24138885b074e) (w 0xed417482290d6e 0x2d2447f84ed00fe 0x1082138c10f066a 0xe9e17483350452))) (q (q (w 0x207410d88a9067d 0x2e8c3f8875713f6 0x201c42d83610a5a 0x1ac43dc8d650012) (w 0xba4138883d0d6e 0x15dc06c810f066a 0x2e745d040d98536 0xcfc08586e9026a)) (q (w 0xcd4114883d1ace 0x10dc485410f85d2 0xa1c1b9410f821e 0x1cdc3d7851f09d2) (w 0xc1210dc73913ea 0x32bc40e4271893a 0x150c115892f01d2 0x139413184b50756))))) (w 0x8a458d8c5f09c6 0x4d41da84e9046e 0x143c197107a 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,4686036001304925888565),(1,1491011),(2,8560329695528098078856),(3,21104029996758604115383481038377574422),(4,16913277052),(5,1805979735667294212),(6,557140121105095484698547978397),(7,7416311779893550694533),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(18,1335320),(21,127006949040225),(23,1396180759362314287),(25,6003855705918639039780018345623560),(28,887310291930628229),(29,1351821),(31,846777897163571333),(32,7342691439533838475398),(33,1044949476249477253),(37,1474612),(39,13208400238163494363143),(40,566268242550400899593634997307741749919769),(45,126457260597391),(46,8560329697726920310935),(47,77078245444448234050519202),(49,59847953106111429574983815),(52,38387453493361539205955616),(54,1012719580189769844942967144473),(56,126037269018376328773828681),(61,9408843881476127080598),(74,39881403955512119769153516879410790545),(75,27917778976),(76,68727664386080),(78,72845455256526777952116878),(80,463901000336662553),(81,54500416850860635578928672801154048006),(84,572025879736934432),(85,71334740861516989435453573),(86,1842008532686258180),(87,56628540252182),(94,69826572509239),(95,131402243891334),(96,138550613057660),(97,140203907670242),(98,1878060424416133188),(99,27808540784355812424466452),(105,72845197002109746018394248),(108,131956899323958),(109,492749102924242514252317917318),(110,1843324),(112,531485236081893414),(113,4169459615997574643780),(114,9408875427566655750344),(115,99516473909395),(122,84628054238689389224984581),(135,8855477610052092076144),(137,14647012049144898576388),(139,12544182324276656111636),(145,19949268407121976427069444),(146,8855153311844110745732),(149,8301967165713808564359),(162,80273342496881),(165,106389051217824415813804064),(169,84625951183758698876117000),(170,56497869158019043935460539569312833556),(176,455616644918064994845545259100),(179,37783101304539517173309460),(186,563012082338611273),(187,2150128559605231334346751075393563),(190,2621629),(192,67100917426213581190889497),(193,626464157218677831915835392145),(195,563012082405580873),(196,846777897163399315),(198,5903665252851260727429),(199,1531277205123473481),(200,175928370495517),(201,628946084066479763374172848263),(202,100067236438167),(203,4899381273),(205,21475860533),(208,29139205857300),(209,1751936540138848260),(210,2695489),(211,1603350195075579965),(212,548888),(218,107599010109147619405668358),(220,8117459193129889587340),(225,7637857378905661579399),(226,32039781175537657324970004),(227,6789217068524472811668),(228,14698143897),(229,122059683471495),(230,572019281995685910),(232,1612358493171146819),(234,175928370782289),(236,76472859940697968619978892),(237,4612235505965942284361),(238,8191345248066774179987),(241,13503584176538181550119),(244,8855450575808333234308),(248,106389051217824415410806801),(253,106389641527148872808505361),(256,10330613578821393350673),(265,1013430875927601297),(269,1391681010844377124),(270,13208400243661388660783),(271,14094316844858177626215),(272,238051180077109),(273,12986944727638820331537),(274,127007083143315),(275,5977434210898224906294),(276,1966243),(277,3246996289529277874196),(278,13288808595),(279,67102135271651103913255057),(288,3137596),(289,12081004709),(290,11544076420),(291,12080947332),(294,31060366569418350582241930181307687130127799664664),(300,262472306053458110236139733022),(301,10847144912193109417990),(304,127008761258166),(306,572025879736934494),(307,126456052433063),(308,126455515504774),(309,126456052375686),(311,30830486412040401749975046),(312,8855477602355510395012),(317,11474771095051286888486),(319,122059281064071),(320,563012082002665504),(321,14899962006),(323,4868350293023168044397923937099829),(325,572025879736934460),(326,14905500694591557787701),(327,16107659441),(328,37783433282890696573395004),(329,56628875812917),(330,4026966066),(331,102266259734690),(332,886458768070238260702302625830),(333,131956898971702),(334,6789226077373397647508),(336,195719646912557),(337,4612217475622701891606),(339,1040453570586132612),(340,1148541613326655641),(341,1950123513528860719),(342,51509978423467097389424556553449750552),(343,1052338502426638400652017532936),(344,32644613087790338870378504),(347,32039854985041848588976134),(349,824258247879999636),(351,628940642055373859503874424974),(352,72543223797119520225722504),(356,1085469776657268881),(357,14899536007),(358,42207857213995476494639027634643779719),(361,396332711805108244),(364,16107577488),(365,180325276262425),(377,328793011918151702),(379,1950087777857216520),(383,1866130252360779871084523250941964),(385,61151141008452736484956080636428886084),(393,170427993604118),(396,32038969437731422795522052),(397,819740900598718518),(398,6752192951796724375576),(399,3481897),(400,48380189507601),(402,77075699505508196780597405),(403,99135717634039529469452356),(414,122059683520647),(415,72542338393946274955051140),(416,8301958157414907936913),(418,8855342480073038233753),(419,810734804546076693),(420,828762947018891399),(421,3375164),(433,68725382750237),(434,307041168527758110209454997532),(436,1139514621721690274),(437,860288145685758111),(439,7748454942596971101487434813939806),(441,195719647010852),(442,103915929854108),(443,1607818055877165076),(444,3246897190544387244040),(446,1148522920622260386),(447,4686035998005652791334),(448,8523220018653901873302),(452,34156176199688194714189870),(453,139650796011678),(455,572025880072560750),(456,270245117116547092),(459,833265996823011353),(462,1144046262788145329),(464,563012082338562121),(466,86871619936289),(467,8855477587511969308829),(468,896305396087570564),(469,950348591616016516),(470,124804368744580),(473,484580037223537549774615604054156277825580),(476,175928370782301),(480,8523849757),(481,13691822212),(485,1468216364308684806),(486,1468229558850871302),(488,127007553347785),(493,1013430876330262673),(495,999914579286220959),(499,1000371008844342418965220769836),(504,210015244501043),(505,15385147560759407444028),(509,981897982155882520),(510,7379409268050443886664),(512,127007687172231),(515,38387896309796549945917471),(516,15237542086271545425958),(518,4612194978517500969033),(519,15053020595190753755202),(520,1878051628054552612),(521,923326993851793540),(523,932334193106534532),(525,4026982453),(526,986377388634980484),(527,4612172463818167484489),(536,911161349783844494285801537564),(537,12987016787981637361696),(538,1135033558256508981),(539,12147499033),(540,72845455265533977341075596),(541,12544222867670365020189),(543,56628540252180),(544,103069449026869281069539381),(547,8389492795),(549,1080983771162443888),(551,33550348145244432408559620),(553,12544348973408136609812),(554,594271973283083419918869364882),(556,76775645027646455489831110),(557,63174011819632395212128392),(558,17114554518),(559,7416419880578728534151),(560,8855342480072904016025),(562,1616862088905768998),(563,14647043593583743614985),(573,106389051217826614702506001),(579,117269346642315638051766288),(581,2271892347914856037619194541916176),(584,1085487370991116421),(585,68725986730009),(590,131953677492356),(591,1085494517749588101),(595,729663412976517215),(598,39881383643390443131807643919503704200),(599,292184982358160579810591817753),(601,8781663603365007401102),(608,176475307556886),(609,1148555905367113890),(617,1144037465621373086),(619,15570739353),(620,138550612819992),(636,124825944748215754623172658),(637,68727664902197),(638,126035018123768025208995866),(640,995397782834733202),(641,9371954909023969722518),(642,1144052859455406281),(643,123708548309127),(644,8302034745000006516893),(646,8855450585157538005193),(649,1010196854899879905402200621122),(650,106390158035981287140098077),(658,106389051190796770332639261),(661,8560329696077853892743),(666,53329871126557),(668,1711437685778686044),(670,14020088505352483176521),(672,1878049427688955933),(675,1134991228871409788),(681,21103746043025966528323443806664409118),(682,311992929939422357805041467422),(688,1148541615004549255),(689,8855419053362740609158),(697,9408771827179080376470),(702,30239120162838),(714,60150848751905175040630933),(715,841831266642875643820152881158),(719,6789217058628868022323),(720,69827377897575),(727,6715299458699623841845),(728,1612410719772139603),(730,876598),(732,108207051885482860851552294),(733,175925887229977),(736,61964864567030738534408327),(737,13245334269153927553118),(738,4612194985664594968644),(739,572025879736934470),(740,563009333223464985),(742,127007553298628),(744,169328750534681),(748,4686022494356817502246),(751,1135034661728124952),(753,1616862093603905639),(754,1860051521249927206),(755,14093884496543895789647),(756,8523409173135913902233),(761,1144046804959764569),(762,1860056472676524102),(764,9298239960630583631925),(766,131957301805228),(767,104465887043719),(778,51509978423464074632059062427569946628),(779,900803494868099145),(780,767558489697994957380697366534),(781,1860056471401062438),(782,720660063086247957),(784,1144046262788341966),(785,792375321505881011157704294404),(786,1080995317645164718),(787,1144046262788145326),(795,1008916274136948761),(806,162734633574436),(813,1878069770264739893),(819,14899290247),(825,170431214968885),(827,229256563720269),(829,1044949476249239623),(830,1657386792527700041),(832,34714098371530974360876913147404806476809793323014),(834,1013419877589385268),(836,563009333223464977),(838,68726724730905),(839,6653437521059279943795791186436164),(840,68009641239055924328562821),(843,1531292598890332233),(846,210015244632158),(847,194072326029406),(848,175928370495505),(849,126457260195987),(854,2941239),(862,10330573028283274960903),(863,3449113),(864,314474552489432272435614580767),(865,8523224525002106986646),(866,104465887043734),(867,828762948898177174),(868,1751958533056086060),(869,1823994134176776196),(870,9334881264245931221125),(871,1531274456747098185),(872,4612100382582011854868),(873,3579064684660725563412),(874,396334361072549908),(875,100067437764742),(876,62129655382076),(877,3247000785980670287879),(878,21761550277852453192908804),(879,3252489),(880,3350793),(882,950360688592978068),(883,68727664812061),(885,19864592392),(886,563017030207938637),(888,1657386792662081609),(889,3252503),(890,1787965339506745350),(891,16912449632),(892,4685896366076104802324),(894,1531277204183556121),(895,1135039063533551839),(896,3514649),(897,3547417),(899,3318043),(901,3547421),(902,4169401060405654659104),(903,21475090457),(904,108210298300759652438523911),(909,115462614098079),(910,59380540563492),(912,3547433),(913,1769972931565568044),(914,14352044320389790793794),(915,1783483730447679532),(917,1819512527466643500),(918,1842030525603495980),(919,2515281263158786803703400460992540),(921,4686022485557503213606),(922,97023012210938852993122340),(925,3547445),(926,1035942826683719814),(928,3579091739248066789408),(931,3547447),(932,6653437517734217354454805529526278),(933,23891558405),(939,3547457),(940,3252551),(942,3318087),(943,29319698081411890118041617),(944,4868352778878360447609992362795152),(948,396333811316736008),(949,48380659310597),(951,14942340130748496445506),(952,7261974183562067068803485467795488),(953,572025878327296032),(954,15385134061506068627506),(955,1135008821527412889),(956,102770058275972433190494228),(957,828754151395762311),(958,15385147558008749203492),(961,33854018585804027250196524),(964,1787965337157812228),(967,1134987379439861884),(968,1143994578694602878),(970,208915598884909),(971,1044962122244153526),(972,131951194325124),(975,69822255308822207834267761),(977,855784546461016217),(978,819735405523927094),(981,8456732784),(982,3449189),(983,3481957),(986,69520245219352135872159897),(989,3481959),(990,15089999660526044921902),(992,69826371133471),(994,175925887229969),(995,12987070831177568550941),(999,3481969),(1000,828750302635278469),(1003,124826203092707527279206455),(1004,684627416702812184),(1005,1008886589873487968),(1006,100617461858341),(1007,657604719426961424),(1008,5172633491494854327299237135769750),(1009,1144052852273717341),(1011,1531274456747024435),(1012,1144014922814046358),(1017,828762948898046100),(1018,187473980727316),(1031,1144038012692635783),(1032,138548934582325),(1036,886463599936557923091402571848),(1043,1044945627757322376),(1044,508967237542551584),(1047,572019281996005446),(1048,828761849185075337),(1053,8302034753246343700625),(1058,15053020599040051101762),(1059,262463237744594294381683556356),(1063,14698143894),(1072,195719982514229),(1077,711649014467035166),(1082,172882219992887130619179078202590348107780),(1086,6912663605),(1088,1387137825643855877),(1089,27808540847432598708322312),(1090,68009641311112967805321352),(1091,14093884498193834369118),(1092,195719647010861),(1093,77075810226508334890238102),(1094,508967237542551583),(1095,562979093835186208),(1096,101716906467479),(1098,1143998428126150782),(1100,563009333223489565),(1101,1603343596328165444),(1102,3579064686859748802568),(1103,12986944725439058878496),(1104,1603343595321532489),(1106,122060489146518),(1108,6789217058628868120709),(1112,1657393389932978193),(1117,123324010913290516297269317),(1121,828761847977156755),(1132,139651399532613),(1136,940872817863856756863458009134),(1137,114861087508182335874367524),(1138,170435509936150),(1139,3984938101825159331860),(1140,3732416506929978754610264835981447),(1142,13208422764408774385702),(1146,21542256676),(1150,12544200349671623917573),(1156,126037453499358649667747913),(1161,3579082729848782159889),(1166,21475631121),(1170,262470492037476332793191841829),(1175,3579091737048036704273),(1176,2892057),(1177,3456759802610970293228846808983953707041439748),(1178,855785096552554646),(1179,1720444885033467998),(1180,1720444885033271351),(1181,572019281996029983),(1183,210015244501075),(1184,3416421),(1185,3023205),(1187,1387141674270367769),(1189,3383607),(1190,13208400238163494838351),(1191,292180447668761823200202113044),(1192,35666558553315652246118422),(1193,14093884498192760234015),(1194,3416445),(1195,69521425837985653746557078),(1196,13135117731547241283637),(1197,69827377897532),(1198,127008694223055),(1199,1720444885033427047),(1200,229255422582804),(1201,544759509646406076895413289100),(1202,1860056471401062422),(1203,140201826705561),(1204,3383679),(1205,3137917),(1206,4686036009553142128669),(1207,7010447377619986317336),(1208,123708951306390),(1209,1711436586065559597),(1210,21104030014093996422269793254708199468),(1211,37783433377478385121067088),(1213,175925887180817),(1214,2531613),(1215,4612217473423544467488),(1216,113260906021007),(1218,571990141716307990),(1219,572019282465767504),(1220,123153759043680),(1221,3449141),(1222,2548021),(1223,1878057675368579149),(1224,1148519072331612319),(1225,3416405),(1226,29319919527920164615618580),(1227,3514721),(1228,463908148571684884),(1229,11843246596168339816480),(1230,2629941),(1231,7220817622970876512676089870794788),(1232,14130642861308592652320),(1233,127007687516310),(1234,3449173),(1235,227805752716839498075793948684),(1237,122059280867463),(1238,140201222725767),(1239,3137857),(1240,127008694296777),(1241,2629943),(1242,3547196),(1243,1445688469291827220),(1246,1013429776952729733),(1247,1139548159443697773),(1248,139101643718728),(1249,62870636653085369849487502),(1250,1724940787072729168),(1251,1616854396015837264),(1252,314470321470415540720478142508),(1253,2547744),(1254,262474420603587145679784525828),(1256,262470492037476332793191841836),(1257,1531274456746983475),(1258,905332937381265540),(1259,563012082338332704),(1261,2891808),(1262,1711436585125773371),(1263,105015844151461),(1264,3416373),(1265,26599393603823845285068820),(1266,127007351971976),(1267,6936696433976968110220),(1268,3615958200298821156884),(1270,115462211100807),(1271,626453277218428258123119820824),(1272,3137568),(1273,29319845722925072281501716),(1274,3514709),(1275,1134990675491397656),(1276,725163659088871452),(1277,175930249289745),(1278,3383655),(1279,3911083585281550499844),(1281,950360688727212182),(1282,828762946816860199),(1283,572025878327066653),(1284,20605326109423714648438051064108302364),(1286,84122774044702),(1287,101166009729078),(1288,162732620169241),(1289,15101288598),(1290,3121461),(1292,37783433282875301464260644),(1293,37783433282875301464145940),(1294,32988905865236),(1295,15975024496765919461384),(1297,1135017065582436441),(1300,169328817643570),(1301,1657456611449118793),(1302,68726389399605),(1303,19864657958),(1304,900803494868099096),(1305,38388006873147058443141158),(1306,72845455265533977341075592),(1307,572010483016966175),(1308,285879038751120547468202322205146520944163863147380802),(1309,101708449873944),(1310,1080963974516547638),(1311,900819987542515766),(1313,103366375415941),(1314,4685743240939793858592),(1315,3121473),(1317,841831266642875643816595996676),(1319,270245117116448776),(1320,14647012062339038109700),(1322,6003855717101498032639014303055876),(1323,2621601),(1324,841892317581233613433624305684),(1325,1080990362929848399),(1326,202318529044560),(1327,270245118056071188),(1328,262463237744585288282276012038),(1329,66497856883338167377436820),(1330,7674638256168252850309),(1331,139102919057565),(1332,21475631135),(1334,3449161),(1336,240188176162202194881391362056),(1337,240188780625112002195978715144),(1339,828761849185280148),(1340,4685981958111276490805),(1341,270245118056103968),(1342,270245118056071193),(1343,106389051190797869844267039),(1346,3449129),(1348,572019281996005414),(1349,100617461989524),(1350,169328347856916),(1352,1396180759362314278),(1353,314473646569853338256736452640),(1354,1396185707164639270),(1357,7220817622970876512677189919391790),(1358,563017030878855200),(1359,169328347684884),(1360,4685981961959768834121),(1361,3514697),(1363,1049465171108610185),(1365,1008926177124515936),(1366,98966515687445),(1367,139650795937950),(1368,169328347815956),(1369,563000536862203924),(1370,563000536862203929),(1371,1531274456746844180),(1373,549700692145365843257385468049),(1374,1080973870121197640),(1375,21475631129),(1378,3657476037803210449514622727678958631576436802),(1379,16174883000),(1380,572025878662783007),(1381,12101460469257547055129),(1382,114861087508182335874629700),(1385,53332220182557),(1386,1711436586065731676),(1387,15570755737),(1389,846777897297813668),(1391,99136086609457797950652423),(1392,68009678312702350829281433),(1393,1387138925356941337),(1394,17113776224),(1395,7268863942938726662278),(1397,9335047910074916995096),(1398,10330793722806957973524),(1401,14610298737421724516418),(1402,851279847053607069),(1403,69826371182647),(1404,38387564232377722944610329),(1405,314474553264218049228617482272),(1406,15570755765),(1407,14899667091),(1408,15385147558010628374588),(1409,3407904),(1410,15101288646),(1411,34156213124710337094484000),(1413,169328482099220),(1415,67704494910301063121977368),(1416,2550398984),(1417,29319698112937086100414484),(1418,2531609),(1419,824258249356419222),(1420,1387137825643986969),(1421,13289054355),(1422,10330613559580409667606),(1424,1396185707164614694),(1425,4169401049959085842452),(1426,38386641647448567889256473),(1427,14094090335),(1429,571987392601571360),(1430,3481929),(1431,69520983161160032230490260),(1434,21475090449),(1437,900799097895395409),(1438,8117414155484079988869),(1439,103366375415972),(1440,828761847171096613),(1443,3506208),(1444,15503794360),(1446,35667481138247558564167718),(1449,122059079540889),(1450,1139511323186667673),(1451,824258248752439446),(1452,6789217068524942598277),(1453,508967238280994852),(1454,37726427271556093034153049777485050658019930079298),(1456,208915598770235),(1457,262470492037476336092599304198),(1458,1711436586065731644),(1461,8438054391725722951333813926002741),(1462,563017029805178925),(1463,70428452334171292339421334),(1464,19864657928),(1465,9334881263145278742681),(1467,19864395781),(1468,195726290993188),(1469,195726291034148),(1470,846777897163235461),(1471,1044962122310688903),(1472,4612235519711582584912),(1473,999900284628287638),(1474,209464213528644),(1477,8523224525002509566087),(1478,1013429776953188485),(1479,1396172513024925721),(1480,828762948898250902),(1481,4685981958111276531744),(1482,1612353545167495206),(1483,1657394489444892775),(1484,1720444884563509307),(1485,519972560685230351204675234093909852651551),(1487,131953275027621),(1488,9371774752393350267028),(1489,1711437685778513980),(1490,6494006103054195196039),(1491,85772108734599),(1492,69825901027381),(1494,563012082002788384),(1495,824246703410585748),(1496,1720444885033468014),(1497,1135007172124975158),(1498,1135033560404377661),(1499,21475074065),(1500,1148518522441425049),(1501,905310946544746641),(1502,1720444884832100455),(1503,1720444884831944759),(1505,32989040254984),(1506,27808540784355812424450056),(1507,1040453570586206340),(1508,1044949476249747589),(1509,2301984),(1510,396334361072533512),(1511,126037453499358649667747908),(1512,1842030525804879918),(1513,127008492822678),(1514,14610384314611744227394),(1516,32989040254996),(1518,1657386792662081553),(1519,1720444884563533915),(1520,123314603042287727034376258),(1521,1139540462862303411),(1522,56628540080150),(1523,16845947030),(1524,1135007168165814326),(1525,12986944727089064181791),(1526,24698028139),(1528,262474420603564631530274086916),(1530,126455515504783),(1531,127007687098503),(1535,40134724812825),(1536,711654505246326809),(1537,4686004472810677403680),(1538,1144046262251233430),(1539,1531277205727543364),(1540,1396180759362084883),(1541,11879620740),(1542,12987079838376621965344),(1544,38386973864503724363481108),(1545,846776247694557221),(1546,1472713363241877508),(1547,981896882443313314),(1548,140201827025055),(1549,195719982555189),(1551,1144034165945630846),(1552,7785431311701242953865),(1553,140201827098825),(1554,572019281995890743),(1555,202318529044590),(1556,1612358493171146822),(1557,1044949476249313415),(1558,15680241422743231864840),(1559,725166961448943632),(1560,208915598770267),(1561,8892375589155761168519),(1562,124833028388017547787034662),(1563,162732620152857),(1564,1135006072345427989),(1565,279808000370424893023302664236),(1566,59485346408087065186885385774189346820),(1567,896302094599389212),(1568,11437512780696078508057),(1569,54709649410832983379918876),(1571,1603350194404778052),(1572,981897982156128310),(1573,8855446084306689687696),(1574,208924121587772),(1575,1711437685778686012),(1576,1878069771674329124),(1577,1135026966690889852),(1578,1044945627757215876),(1579,572019281996005431),(1580,113812742332566),(1581,208915598639163),(1583,891813893571395737),(1584,102762089264507195226267671),(1585,1657386792527863825),(1587,1071983719068778662),(1589,68010231742057154660728856),(1590,23891632164),(1591,1878051628054626377),(1592,1720444884832075831),(1593,59243416400319521383055493),(1594,1035950523265114246),(1595,106390158035981836896297033),(1596,1711436585126035509),(1598,1135029710100594718),(1600,122408425186410819356295234),(1601,1044949476451098822),(1602,1819512527668027438),(1603,119688342092277903713206338),(1604,1008905282778824725),(1605,828749752879423623),(1607,108312969494662),(1608,1008890439305035872),(1609,19864428549),(1610,1720444884228038750),(1611,3246789104153330352136),(1612,7748752016770343659936946055667744),(1613,1612345298024710199),(1614,855784546461073567),(1615,10067107911),(1616,14093884491596093464607),(1617,195719982514212),(1618,14093884496544902422607),(1619,23891632201),(1620,6896281736338437274176344891269126),(1621,34156213124709237582856224),(1622,828746454007996425),(1624,1080962876816883733),(1625,1261056275853262853),(1626,572024230268166199),(1628,828750302635237511),(1629,98966516727829),(1631,828750302635262087),(1632,5132068672287181898430988235735185),(1634,828750303037956244),(1635,828761849185075332),(1636,1044947826981871749),(1637,115462211297415),(1638,725163654659670032),(1639,69826371108896),(1640,48664909452135469047595036),(1641,1071984270166999137),(1642,34156139337734042524712992),(1643,196819964190775),(1644,56629546901512),(1645,217901628124150118095859662856),(1646,463908148705787912),(1647,1445725307562541150),(1648,56494339984085082981924333236598751238),(1649,1603350194404491300),(1652,1396146123605008409),(1653,1531339877957435460),(1654,1085494517749588104),(1655,8560226111637156855941),(1656,56628540080136),(1657,101167352037523),(1658,9372080983420290474079),(1659,56826192044970959208398996),(1661,824256600089026713),(1662,52896666541324006669254792),(1664,3375136),(1665,8264848494286016135264),(1667,48380189523985),(1668,563012080727482385),(1670,6678405983748827086872),(1671,1878069770399211546),(1672,1531277205794529300),(1673,195720318345252),(1674,1144000075715584093),(1675,1711436585126076507),(1677,15938423779432348647456),(1679,8264965591174996852832),(1680,1842008533156143110),(1681,8389533749),(1683,4612194981815029104657),(1684,14093884496544902553647),(1685,572025876179583005),(1686,69827377233949),(1688,1657394489444892719),(1689,8301863596116719902868),(1691,1387141674136125469),(1692,8301863581822666064020),(1693,1044962120633450632),(1694,8302034753246813462673),(1696,1008892088639291413),(1697,824244503850426503),(1698,55617266207344130883035289),(1699,13023838213585336967197),(1700,3023169),(1701,23891304501),(1702,29319919527920164615618633),(1703,846776247694598277),(1704,1013431426018943123),(1706,14094557334),(1707,846776247694598292),(1708,9371954915621844795542),(1709,3022880),(1710,37387422310432),(1711,7379368705414207340568),(1712,202317723697231),(1713,1008928926910218396),(1714,131949851967584),(1715,8523224525002509590663),(1716,4686022494356817502255),(1718,2576140873485644109582157144866869),(1719,309517049787010571166598676524),(1720,106389641527147773028409361),(1721,508960090515767313),(1722,1396185707164639254),(1723,8117288054694178029629),(1724,139103656788064),(1725,1040432681274720391),(1726,1144000075715223573),(1727,828748100188831772),(1728,12101501009900731924497),(1729,21103786620225480697445307646606786604),(1730,172882219992887139989534888947869112811564),(1731,15348127970173423124560),(1733,981897982156275784),(1734,85772108308513),(1735,4685896366076239069216),(1736,1008892084880678937),(1737,1139540462795194525),(1738,1860056473280430135),(1739,549700692145365843807275499662),(1740,62569327476838052316414088),(1741,508967238280585236),(1742,569513173345939554809632964710),(1744,396336560095789073),(1745,262463237855265752722989793286),(1746,64874877460527),(1747,131400163139615),(1748,1080963426908545158),(1749,396356901530705940),(1751,34155733468820477785178120),(1752,270245116646727700),(1754,1139511872942481555),(1755,127007083372697),(1756,1531272257321115668),(1757,1612353544697462822),(1760,1130507972356915350),(1762,508960090381549585),(1764,819740897712709653),(1766,1144013271868620821),(1767,1035913683047718933),(1768,1000293939306801620494789812256),(1769,1720444882952609847),(1770,1396198906136027189),(1771,101167352012950),(1772,1819512527667970077),(1774,14942191498762626605060),(1775,62870046294216368882516103),(1776,169328817659957),(1779,508966136890073113),(1780,65894242622850078675615876),(1783,162732620152849),(1784,1387190602873348132),(1785,9371927889075674161278),(1786,6715340008692214317072),(1787,436878304268812317),(1788,508966138433634340),(1789,85771571437601),(1791,40135731445777),(1792,106389051208812818512216095),(1793,2150158270771006118226982751887364),(1794,441401146893312020),(1796,77077507408035057025532071),(1798,115459204999266212640710766),(1800,1135039062525870133),(1802,86871082541081),(1805,195720318345289),(1806,1720444884227989583),(1809,14899790003),(1810,999888187517091972),(1812,572010482547023901),(1813,1531272256716972052)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2751070 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37dc40e821510b5 0xb742a187d1125e 0xcb46798b830f32 0x2b5c14385bf07ba) (w 0x65c274883d026a 0x242c5a488ff046e 0xa6c06c810f0096 0x9c41788b6e850f)) (q (w 0x18040344305893a 0x2f242a185cb08d6 0x138c13884df0646 0x2c6c22c89290caa) (w 0x23fc2e983d30d56 0x12c2fc819709d6 0xa1c19b883d0406 0x36414d890b021e))) (q (q (w 0xa1e2f58d9a821f 0x20cc2c6846b0b99 0x13241da84cb132e 0xe6c6ae8755075e) (w 0x21043058caa8843 0x20cc2e686ab08d6 0x126626483b50996 0x21043058c87199d)) (q (w 0x12fe0d485ef0d56 0x12fc2d583af0931 0x1b2c3c48421190a 0x3f407782370352) (w 0x346a210cd23107e 0x1734032846b05ee 0x132c41985d31a76 0x12661d784c9076a)))) (q (q (q (w 0x12fe2e983d308b1 0x20cc518806f1b5d 0x20fc11b86ab097e 0x16a42cd85bf9a46) (w 0x2c0c4a084210932 0xcd402582370b6a 0x126614d8337021e 0x28c428784110fed)) (q (w 0x12fc0c18d291066 0x321435582b51082 0x16d411486cb052a 0x3bc07482370352) (w 0x43c691883f01fa 0xe946c683350096 0xcdc24c82051002 0x190431d86490536))) (q (q (w 0x17ee35584be856b 0x1b7231dc3b51066 0x9e412d82b90de2 0x250439087cb145e) (w 0xad438a85a90f66 0x16b431d85bf0d96 0x3f407782370352 0x12c0878d23107e)) (q (w 0x12641028337066a 0x3554575425b8536 0x195c32a83810306 0x20fc114825b056b) (w 0x3a4025810f1a46 0x224410288011b1a 0xcd419b8499074a 0x1104715425b8536))))) (q (q (q (q (w 0x17ec15cc8331462 0x172c6d388248703 0x1aac19181411082 0x19542e983d31346) (w 0x20fc12d83810572 0x12c19b810f1a46 0x4a12dc29b066a 0x2c6c26f83ad08ae)) (q (w 0x19541e98ccb0b9a 0x4c23185ca8703 0x138c26f82710646 0x2c8c6c543239636) (w 0xe0419183c507b2 0x195434986630a76 0x3742191cd930c9e 0x1ac3658789190e))) (q (q (w 0x240c275876b113a 0xe061018a1d046e 0xe04277807f1139 0x16a41d78323097e) (w 0x17bc355864905c6 0xd3c5468d4b0bd6 0x28744f0894112c2 0xcd402582371606)) (q (w 0x80c08785b50536 0x134c258432384b6 0xeb40a0808b08ae 0x34ec2e68b1b09be) (w 0x174c1e98ccb1346 0x3e419143ad8caa 0x96c14d83350096 0x268c08886d48647)))) (q (q (q (w 0x13ac10184bf0caa 0x118e0cb88508883 0x110423183591b61 0x12c1918aad0d56) (w 0xc8e12d829b066a 0x11060cb8d231201 0x19408b83af1a75 0x8dc5818c971326)) (q (w 0x174c10184eb01f2 0xcd4025810f0882 0x45e14d832304b6 0xcbc32c802b09c5) (w 0x33ca12dc1350f46 0x280a191c22d0056 0x98e138814504c6 0xaba138c4e91a99))) (q (q (w 0x16243d387a10e42 0x41c0228b3b00ca 0x143c29f81b3042a 0xd0c12185fd0d26) (w 0x2abc3f486bb09a6 0x150c19586a7071a 0x13942de86590976 0xac56b84e317ce)) (q (w 0x79401c8b4904be 0x6ce19182630fa2 0x240a12fc4e914e5 0x2cec032825f146e) (w 0x6c40d68215008a 0x17f4349834f06ea 0x15d455784ff0486 0x1a9c1c686bb09a6)))))) (q (q (q (q (q (w 0xbbc1e283d90a86 0xcbc5c1804b0ca6 0x6cc363832d18be 0x98c3e8803903ca) (w 0x43c06c829b0646 0xe608b8b490382 0x7cc2a6899b14d1 0x20fc3558841008b)) (q (w 0x20cc23f84e90742 0x45c5a4810f0072 0x1bc4a084208073 0x10341da8b84835b) (w 0x2d2451888330a7a 0x10820d8c5ed0a3e 0x6b46d741b380de 0x16d40f98b030572))) (q (q (w 0x2d2441983b51462 0x4d411b8117021e 0x101a0d6c29b0072 0x1534138863d0c86) (w 0x1aac4f788410a42 0x11fc51881ad0096 0x6c441f8b491066 0xa6c01c81350286)) (q (w 0x2c4a01cc117021e 0x36340748a31076a 0xe9c23f87f31046 0x2d2441288330282) (w 0x4d43cf87f2835b 0x33320d6c1ad0363 0x36bc2a0824380fa 0x7945818237076a)))) (q (q (q (w 0xac272425f89d2 0x96a015c1351706 0x21b2015c02b039e 0x98c3e8802b04be) (w 0x12c09a83231692 0x43c08b8039035a 0x6cc6d7402b8536 0x8dc27483b50572)) (q (w 0x16d458189411066 0x45c5a481ad0096 0xe4015829b021e 0x98c25e83048367) (w 0x143c2088b6a84b7 0xae40748183056a 0x8144008a31076a 0x348c41f81b31b1a))) (q (q (w 0x6b402582370452 0x20cc3618285021e 0xe441281411692 0xae01581170536) (w 0xe648183a11255 0xe020c1c4370095 0x27842f78b1905c6 0x3e458186ab12c2)) (q (w 0x80c0258441046e 0x6b62da88d7086e 0x6b40d9c1970305 0x45c5a4802b021e) (w 0xb841a882948057 0x3814323822a822f 0x13a42088d86835b 0x25044aa88e284bf))))) (q (q (q (q (w 0x359c19f42638bda 0x13b4169428585d2 0x44409a88351a82 0x1b341b488531722) (w 0x2d2447b82291486 0x214c0fa8daa855f 0x3a441a8da909da 0x127466382851716)) (q (w 0x2d2447b82e9055e 0x11bc23b8050850b 0xed42768de700e2 0x6c441a40718bda) (w 0x23dc14286f700e2 0x1c648388db1692 0x214c10a8dff1029 0x1f440f28d5d06b2))) (q (q (w 0x20d409a8ad704b6 0x2d2447b8197076a 0x6da038c0710096 0x3c46d841b18a02) (w 0x1c414d40f186b2 0x1c606c802b021e 0x23da12dc6551345 0x22443558197180a)) (q (w 0x12c41a81eb10de 0x2de2142c337066a 0x2c0c2cd83ad1282 0x174c1e9869508b2) (w 0xa140cb88f71312 0x12c11b8d23121a 0x1c419b8335106a 0xa6c06c810f0056)))) (q (q (q (w 0x12a45e487da8057 0x1d3c4bd88151866 0x2c6c1ad830113c2 0x23dc35a83d30dee) (w 0x8dc2e7819701f2 0x1c456b883480e3 0x1c6464802b0b9e 0x36607c89b712f5)) (q (w 0x1c402585cf15f9 0x21ba038c02b1192 0x1ae4015410f8282 0x14dc2988012850b) (w 0xabe50a8ba28537 0xad648181971081 0x1be2038c28500e1 0x1d643a4428583d6))) (q (q (w 0x1524643806f165a 0x133413888830f0e 0x147c33483b503b6 0xfbc03781b483b7) (w 0x6d61da8b2d0f5e 0x9c626b84371059 0x8dc1ad821b05f1 0xae632582710096)) (q (w 0x1a1c1ad82710095 0xae426689f50fde 0x28fc01585cf0cd2 0xed4038851f07c2) (w 0x9c435788d484e3 0x126c62442718056 0x44400342b9891e 0x320c4d1886708d6))))))) (q (q (q (q (q (q (w 0x13cc20a84bb0ad2 0x147c1e988cd0006 0x14c09c87a4800f 0x12f45bf87a485a7) (w 0x15d416984e30caa 0xae4676849f07a2 0x1c42bb85cf000e 0x231c35788d507a6)) (q (w 0x137a003c02b04e2 0x1c02ec4e500ba 0x231c01585cf07a6 0x1ad4469400784e2) (w 0x6b2003c02b000e 0x2f320d6c3b5046e 0x2b5a138c20301f2 0xae6003802b0b9e))) (q (q (w 0x1f9a169c4930305 0x86c3f582f9134a 0x12c1ad82370d0e 0x1f742d442e18a3e) (w 0x1b3c688864701d2 0x1a1c3f589a50f5a 0xcd41748d7b063a 0x147c00382d305c2)) (q (w 0x185c33483b500e2 0x20ca170c0710572 0x1c415c82e105a6 0xae40d9883e85c3) (w 0x1c401586b51202 0xcd45a441b385c2 0xdba170c1b3000e 0xbe432a85430c7e)))) (q (q (q (w 0x1cec4b489a309ca 0x1fc43f28141046e 0x147c2498687104a 0x173c3348ac906b6) (w 0xf4c00380710056 0x207a177c2b90366 0x19403c8ced0952 0xbbc2ef84eb04e2)) (q (w 0xac35a80710b9e 0xb8402580070366 0x18a416987aa800f 0x1c15c884100e2) (w 0x24a2003c02b0d5e 0x1ebc4878ce30d72 0xae1da87370436 0x8dc015835b1451))) (q (q (w 0xae00382df1206 0x15f40f1860d1909 0x21ec0f9888d052a 0x1f0c0b58111025e) (w 0x208437a86cb042a 0x1bc07480ef1b9a 0x6b4032807d00ee 0xc4400184e91b5e)) (q (w 0x8dc16f82f51246 0x1c435b890e80e3 0x236415a86b51252 0x240c2d6802b1256) (w 0x2944179402b800e 0x2d845ea8233108e 0x25044aa80c519c6 0x3b4237847700a2))))) (q (q (q (q (w 0x17b40b38de701ee 0x248c188800311b2 0x24a4495890309da 0x1c635b80070d72) (w 0xd3c41084830db1 0x5cc44a8b7d1152 0xce408482171a72 0xd840f38bac8367)) (q (w 0x6cc42f81e38a5a 0x17a4495887b0bda 0x1c442083390d6e 0x240c45586b91252) (w 0x2b4a038c02b0096 0x20820d9c47f09d2 0x19403e8173042a 0x2dcc08482311b5e))) (q (q (w 0x24a401c81b310be 0xce426b85cf11b2 0x243c274802b0096 0x60a01cc90300e2) (w 0x2104038890f0056 0x6e442f402b8072 0x14c42087910d1a 0x100c2f6843d112a)) (q (w 0x307c49485cd1792 0x163c2c985911256 0x26c435b87970d72 0x195426f89a30ba6) (w 0xf4c003831104c2 0x51c1cb40398056 0x14cc0df40718622 0x307c42f892b069e)))) (q (q (q (w 0xf46fb888f14f6 0xb7c11b81f308ae 0x21ec2698bc91a76 0x57c0b181650096) (w 0x210419c812f112a 0x137c01c890f00e2 0x2d2413086551346 0xf4c2e980070622)) (q (w 0x2143c8402b8056 0x20c1d540398116 0x1dba038c16b031a 0x255456641b98846) (w 0x5b2138c5ed1282 0x15c45e34125824a 0x1360268618856b 0x1cec6ba8a9505fa))) (q (q (w 0xae616f865f0e8e 0x19043e4896918e1 0x35d2071c0e30c5a 0x2e8c3f88747009a) (w 0xd6c32f837f146e 0xc5c026831485a7 0x47c6d1404d85be 0xae46ba82f905fa)) (q (w 0xc4400187470e76 0x4cc3cc42e185be 0xc1635c883485df 0x256c191c6b10055) (w 0x153c103432f907a 0x1c8c4e88713040f 0x11dc1918d311272 0xd8418880031162)))))) (q (q (q (q (q (w 0x18cc22483990fee 0xd543e58c270bda 0x1c41c832f06be 0x1d3c182883d107e) (w 0x31ac2cc4343906a 0xac49c85430a12 0x79441983d10d62 0x18cc23583990686)) (q (w 0x1c3a787cb0fee 0xd84411883d0bda 0x20fc41a8305065e 0xe3c30588e0865f) (w 0xd0e18880030cbe 0x20f419789550646 0x20e4003883f060a 0xc64189432f906a))) (q (q (w 0xdbe1888003062e 0x19bc30586091535 0x2efc34e8dd30c82 0x1d344b483110006) (w 0xcba1bac74f1282 0x22c2197c8350d6e 0x1bda1bfc9fb1a92 0xbb419f43819a46)) (q (w 0xdfc40a433f8fb6 0xe3643789f9041e 0xdfc42981091989 0xcfa1bfc8f71216) (w 0xdfc40a88a91916 0xdfe4858d230096 0x32fc08481e310a5 0x342440a88a9067e)))) (q (q (q (w 0x2d2447b837f10de 0x1aac37b8d230096 0x2eb20f1c6af1216 0x85442983610a5a) (w 0x7941c68d09102a 0x1bdc5a488f703c6 0x78e357890b0d56 0x242c19fcd2315c9)) (q (w 0xce4025837f8d5e 0x1aea0f1c32f03c6 0xe3633f81e30c52 0xcbc26b841b0095) (w 0xe3448585cf000e 0xe9e26b804a872f 0x242c2e7839706b6 0x18721c6c32f071a))) (q (q (w 0x2dc4546811100ca 0x20521cbc2df1aea 0x5144298083176e 0x5c40b687d10212) (w 0xeb619c839903ca 0x444648859f062d 0x12c19c88c3075a 0xe640f2865f072e)) (q (w 0x1d1c1cbc7210e76 0xeb600387ff0eae 0xa24147845b0581 0x14ec0db8aab0a02) (w 0x205459e809f0a66 0x3244094886f166a 0x7940af81651122 0x1f45b8428f8732))))) (q (q (q (q (w 0x3c0c688f7102a 0x11c1e683e88583 0x11f447b80930762 0xc442d688150ec2) (w 0xf46032890b000e 0x11dc11683c507d1 0x20c47b81450762 0x242c03283d1011e)) (q (w 0xf7432a819287a3 0x5ac681819397ee 0x18243ae89d107a2 0x1a741f3866f0c16) (w 0xb0415385430d36 0xd441ab8853051e 0x135c332804b06b2 0x197c48383110006))) (q (q (w 0xc7c01583ad069e 0xe640f28743165a 0x1ad4485894b0e9a 0xe2433e43d1800e) (w 0x182c30482a113a2 0x1a6c34e86410cde 0x197c18880031ba6 0xa9c33187d087cf)) (q (w 0x5cc19c828e87d3 0x20544298089020e 0x32444378b3503ce 0xf9c2a183e9025e) (w 0x7941e885d311ee 0x25043e7874d0732 0x241c39f87431296 0x242c1d6834f000e)))) (q (q (q (w 0x353a147c02b0d6a 0x35d418b804b05ba 0xf4632f81111922 0x3694546825114c1) (w 0xb7c1a88357145e 0x12a20ac3110006 0x278454284151a9e 0x19641cc874f0ea2)) (q (w 0xfa415384e103ca 0xfa61a78007120e 0xe5a150c2a10765 0xe2415087b30eae) (w 0x1904337860b0c12 0x150c6e9869b0d3a 0xc2e988f707d2 0xf4432f89070622))) (q (q (w 0xa9a150c007069e 0x5ac1608d030326 0x9e41cc806503ca 0x1cdc4f0831f0e9e) (w 0xb7c35a8237151a 0x1bd400384d70096 0xbc429872704a2 0xd641a88357152a)) (q (w 0xf4415084d70096 0xc1a783ad051e 0xac32f89070622 0x64e35a890b000e) (w 0xa3e153810b038d 0x8432488890631 0x4446488313062e 0xa8648383110006)))))))) (q (q (q (q (q (q (q (w 0x1384147c659051d 0xed41ba85430542 0x12c19c8db711ee 0x252c4f089411bc2) (w 0x64c1c9874d0e9e 0x242c003802b0cbe 0x78c1c686f70d6a 0x106a0c9c32f004a)) (q (w 0x1adc37b81e386b6 0x1e62150c193000e 0x2cd440e88a91972 0x1d5c2af88c310ee) (w 0x150c2c989390ffe 0xbbe17782a68583 0x207418b89b31669 0x2d64454811105ba))) (q (q (w 0x230c43b82ef0fa2 0x216a18cc65f0bd2 0xc641c6c2170782 0xce435c8d650582) (w 0x1bdc00382a10096 0x9419781930d6e 0x24e410389d08543 0x25a423b84830732)) (q (w 0x1fc43f28b810eae 0x1c8c1a18d6f0e26 0xd7c2ee860b0c12 0x17b44ad838f088e) (w 0x19a432f83110006 0xbd45a486850782 0x1adc37b82a1000e 0x5b2103c32f0326)))) (q (q (q (w 0x1fc40f287471baa 0x19a42f68b65153a 0xb061ad8bd901d2 0x2a5430482510d01) (w 0x252c4f0893918e2 0x81c160804a8633 0x1adc37b80070542 0xc62103c32f0326)) (q (w 0x1fc43ff80d50bb6 0x261427d874d0e9e 0xc44001819b136a 0xd6c5ec82df0cd2) (w 0x1c10383390096 0x64c35b86f70542 0x3544234207865e 0x18e43368a91062e))) (q (q (w 0x35616f83110006 0x64e0c982070645 0xa9a103c4e90741 0x138a150c2ef0252) (w 0xf4c4f2865502ca 0xa9e003831104c2 0x3162160c05518cd 0xb045fb42ef825e)) (q (w 0x230c0b8879907ba 0x81c43642c1941a 0xc8e07d81ac8633 0x14f422881b50fd9) (w 0xed40ba840d0b8a 0x13a423f851f0bda 0x137c2a1825e82eb 0x11fc2878aeb07b2))))) (q (q (q (q (w 0x355c02541b58326 0xcbe334840684bf 0xe5e16f8237111d 0x8dc6f0821b11fd) (w 0x49210dc35b1a46 0x4961078c8b1152 0x25546288b410d15 0x5121d0c51f0bda)) (q (w 0x230c08488a9197e 0x306435d43ad8672 0xc4413083d30caa 0x19fc0c98577000e) (w 0x20e40ba88328767 0xf461d981930783 0x64c003821b0095 0x15c4147421b8766))) (q (q (w 0x15dc19c86bb12ce 0x4bc33f80250326 0x2d2418c421b8436 0x21dc691804b0672) (w 0x5d210dc1930436 0xf4441241759072 0x239210dc21b107a 0xa3e27185cb0222)) (q (w 0xb414080d50d0d 0x252c16f8a5f111e 0x1d3c4aa8c4d0e9a 0x147c33f835b072a) (w 0x86c003804b03e6 0x357c1d040d58326 0x275c1cc83610e9e 0x7cc19c82071692)))) (q (q (q (w 0x172a18cc2f50326 0x92432a84df0dfe 0x15f42e9826107a6 0xc4418c81751066) (w 0x7cc003867f0aee 0x5d606a81930436 0x1c188825b04c1 0x86c18c83c084b7)) (q (w 0x44412d80d50326 0xd3c1f940d582ea 0xed4581851f179e 0xce45a488ff09d2) (w 0x35441e83970096 0x64c003821b03e6 0xf3425c8c1481ab 0xf940ed806f00ee))) (q (q (w 0x32941cc857f07de 0xc32f8669126e 0x1d941da84e90622 0x1abc01540778fee) (w 0x1c2d6807702eb 0x3542e784d71072 0x31dc01540778326 0x1d140618725132e)) (q (w 0x3fc18a86570dde 0x18f425c8847061a 0xd3c1b080e90c96 0x316c3ca8231005a) (w 0x34443678697034e 0x255420883f30cee 0xed403b89931282 0x1c188800309d2)))))) (q (q (q (q (q (w 0x135c28f883905ea 0xb60c980d50b9e 0x1f6426f813909a5 0x14ac5e48c830caa) (w 0x9841e9825b0d5e 0x200401688330952 0x1c2bb8311123a 0x3542e784d70326)) (q (w 0x4840248276805b 0xc5418986f305ce 0x1e0c2fb824b190e 0x1a6465286830f2a) (w 0x197c3348953126e 0x1c18880030b5a 0x25a44a588390c52 0x316c3a88a850e9a))) (q (q (w 0x135c28f874f12aa 0x5d40c980d50b9e 0x12a016c0d5005a 0xb6003802d03c6) (w 0x3bc03bc2ab05c1 0x288c1b981ad0f66 0x8dc16f8901123e 0x3562cd80c38cbe)) (q (w 0x3bc34c80770ffd 0x288c06181ad0c82 0x8dc16f8901123e 0x35466986010cbe) (w 0x1c357802b0b9e 0x6b203bc02d0326 0x30e48080e91446 0xb406080770095)))) (q (q (q (w 0x15f41258c8480ef 0x4bc43c81f3052a 0x207c10a816b0222 0x1d7c032806f0d96) (w 0x6b46d780ef01fa 0x21740618a23076a 0x8dc03b89270a6a 0x247c480804b05be)) (q (w 0x64c18880030182 0xaa03bc02d000e 0x15341ba40c38d56 0x24a06ac6ab0056) (w 0x85401b865917ee 0x2dcc0b6816f0612 0xe62049c33906e2 0x1c0c981f301aa))) (q (q (w 0x377414640d580ee 0xa546d780ef01fa 0xc16f8237035a 0x3fe32f84e90622) (w 0xdc6d7824302e5 0x24c5b98a0d0462 0x66403b81930672 0x5d607f80c28243)) (q (w 0x21b427481210096 0x1c0c980d510e6 0x153406140d580ee 0x94451741218326) (w 0x1b841d680810096 0x35cc59d8be1042a 0x2a1418880030b16 0xe643aa89970ea2))))) (q (q (q (q (w 0xeb4585804a834f 0x16242648b3b042a 0xeb402541db8b0e 0x2cec11b821b842a) (w 0x13140d3858b04f2 0xef409081db0a22 0x1f3c4cb8bed076a 0x1d4c3aa89e1150a)) (q (w 0x7cc1cc874f0ea2 0x1dc35a80070326 0x69c1da886c834f 0xdc453140d581aa) (w 0x47c2be41a78672 0x12c0d686f504a2 0x20742878215034e 0x2fac0f8858715e6))) (q (q (w 0xc44001889f14fe 0x276c27481f31236 0x4840c981f3000e 0x1ad406a88ff10ee) (w 0x1d7c40e40d580ee 0xae43b683ea834f 0xad4116802b078a 0x69c04480830f32)) (q (w 0x8dc1da84e9035a 0x1c012819311fe 0x1940e080770d6a 0xbc5ef89d0834f) (w 0x1aac015865f1c3a 0x1f5463686330bde 0xd444a0894b12d2 0x1c6438b872106ae)))) (q (q (q (w 0xc11b8b711786 0x64c23f80070622 0x211c59080c283b7 0x252c54680ef01fa) (w 0xd4438c871713c2 0x8dc5e1827906ae 0xb7c0d381db11f6 0x24c0b5804b00ca)) (q (w 0xc06a812f0412 0x24e03b80070622 0x20742a6812510ed 0x2c0a06ac9130e82) (w 0x1eac06a834f179e 0x7f4191804b0672 0x216c1da84e90a42 0x1ad4016819311fe))) (q (q (w 0x6cc66640d580ee 0x496032807d02e6 0x8c43a9817d061d 0x1140928daf185a) (w 0xac23f83b509d2 0x64c02583390d56 0x5d61da8174824b 0x49416f853510ae)) (q (w 0x3540c98077000e 0x22459d41258126 0x2fdc2a181450b12 0x20c432c82ed09c2) (w 0x265c18b811102de 0xe643a687551296 0xce4355802b0cbe 0x1dc00385350096))))))) (q (q (q (q (q (q (w 0x214429081fd01aa 0x35609281930126 0x4bc3a683fd12c9 0xac0b7839b0222) (w 0x355c3558831069e 0xb7416f804b0672 0x49442881fd01aa 0x1dc00381930126)) (q (w 0x29a40fe88428127 0x148460840d58732 0xa8442d854303fa 0x12c08581090f56) (w 0x64c47f84e9035a 0x1dc35a802d004a 0x2492092c09301d2 0x190431985a708f2))) (q (q (w 0x2f7c5df8dd30712 0x18244b489410f9e 0x1d3c3a985dd0c16 0xc1cc8ccf0e9a) (w 0xb020a2c65f0622 0x3fc02583391152 0x215c55083b50c02 0x7f40f98dfb10a2)) (q (w 0x1ad40c9814503ca 0x5f6003812500ee 0x214442b83b501fd 0x42c02582df0a6a) (w 0x940be85430542 0x1ad40c98093000e 0x267a07fc12500ee 0x2f7c70e8bbf0c82)))) (q (q (q (w 0x1cc439b89690f5e 0x45c6d28a8d0a86 0x12c15082df046e 0x197c07f8109020e) (w 0x1c01283110006 0x1ad40c9809301d2 0x1dc061812500ee 0x321c3ac868e80ef)) (q (w 0xdd42f78a6d0a92 0xc1c986d90ea2 0x24e23f83b50622 0x1d943ab83b91211) (w 0x321c3ac868f0eda 0x1dd2061c3b50a92 0x1f3c18182ad0b36 0x1fec124874714da))) (q (q (w 0x1ccc3ff87f70ff2 0xd9417286711732 0x30c550860b0c12 0xc4400185f10bde) (w 0x197c1da81b30096 0x16b4049847f008a 0x301c28e8ac48127 0x18244c9890914da)) (q (w 0x18cc07187cb0f9a 0xc4400185ad0126 0x24e23f804b076a 0x15ec3a389930499) (w 0x2a843ea87cb0a92 0xc4400188290de2 0x17bc23f80450cbe 0x6d46d48c128187))))) (q (q (q (q (w 0x195c32a86930802 0x18043318cd30c9e 0x209431485eb0186 0x28c4355802b008a) (w 0x6cc411837108fe 0x1c41c88330326 0x30e0168077107e 0x16942bd8641177d)) (q (w 0x250406289690732 0x1f543e587c90eae 0xac04980c30c66 0x6cc41183710d56) (w 0x28c441c800708fe 0x20fc41983b50326 0x24e025802d00ee 0x24c061c6b51079))) (q (q (w 0x24e0168077107e 0x24c35a81751079 0x20fc41c80070326 0x1de03b8833005a) (w 0x314c53d84ff1aed 0x34ec22b81f3007a 0x137c5e488790eee 0x58c0af8165054e)) (q (w 0x8dc32a8547025e 0xf4c12d8b4905be 0x20fc060804b04c2 0xb400381930622) (w 0x35d2016c0770ba6 0xd3c08882f9131a 0x8540478cc102d6 0xf6299867505be)))) (q (q (q (w 0x1ad40c985770ec1 0x1c18886650676 0xb403b85d305ea 0xa9c0098c548127) (w 0xac35a803d07a6 0x24c04780050d56 0x174c01686650676 0xbd4003831100ee)) (q (w 0x209c1eb80da800b 0x1201ec08f02be 0x24c012803d046e 0x1c18886650676) (w 0x1603b85d305ea 0x210c06a81210e69 0x37dc42d825b025e 0xac32f8005046e))) (q (q (w 0x199435a86ab0676 0x1dc2e981930622 0x1c16f82f5005a 0x2bac6d481ba800b) (w 0xdc438d89ed03a6 0x5140f28d8d074a 0x96c32a84df0a86 0x36dc41e826107a6)) (q (w 0x1aac002802b0096 0x64c03b802d0d6a 0x33da002c0070622 0x7944f681d31b52) (w 0x1d34387839910de 0x1adc002843712ca 0x195c355802b0d6a 0x137c2a1825b0222)))))) (q (q (q (q (q (w 0x1c18882610caa 0x3402016c37107a6 0x10dc429896503ea 0x44426f8543005a) (w 0x9841e9825b0caa 0x1adc00280070622 0x77a016c6ab0056 0xc9201ec0b3070e)) (q (w 0x1de01e81b7014a 0x23e3a3887506dd 0x320a049cb8d1791 0x32cc31140c58ba6) (w 0x36e659836e81ab 0x1aec3ed8491093d 0x15c409f81390ad2 0x18d43a3828e81c7))) (q (q (w 0x134c49c80c50ffe 0x150c2e9802b0d76 0x195426f80e30dee 0x96c1e9831104c2) (w 0x9242be40ff800e 0x7ac07f86a50b96 0x174c00280e310de 0x195426f825b0222)) (q (w 0xf4c003831104c2 0x3fe21b800481c7 0xe7431382cf019d 0x1b5c16380ce8243) (w 0x24409085cb032a 0x100c062843d00a6 0x16442c980930b9a 0x1ae435889b10f2e)))) (q (q (q (w 0x195426f80ff01c6 0xb413083d304b6 0x140a380070622 0x37a2016c04b0ba6) (w 0x642b140538026 0xcc2188b988127 0xe646048a1103ea 0x1cfc38c87cb0fee)) (q (w 0x197c18880030e9e 0x10c41f3403380fe 0x1d5c4b487d30726 0xc3b687631546) (w 0x192439940c58622 0x169433784f504a2 0x2b2c3158a0904de 0xc07980c505b6))) (q (q (w 0x25041da84ed0622 0x1cba067c6090066 0x13440e284b71142 0xc440018609019e) (w 0x25044c983b509da 0x1d1c30a40cf8066 0x1ffc07b80ed0292 0x13d434c8db9199e)) (q (w 0xc44001866f096e 0x38e03f84ed0cbe 0xc0628a0905b5 0x31601989410622) (w 0x314076c0f30389 0xcc4c980cf01c6 0x241c47b890b09da 0x31841cc4033886e))))) (q (q (q (q (w 0x1d5c3a38993062e 0x220c3b687650c96 0xed4276865f05b6 0x94417940c580fe) (w 0x13546548149019f 0x4440c040e389da 0x324c1f3836f0a86 0x1ebc3e783930dd6)) (q (w 0x1d5c3a3872112d2 0x197c3c587810f0e 0x3ce03f83b509da 0x1b3c65480e30db5) (w 0x31423b846f01e6 0x23dc48584ed076a 0x3160258437120e 0x9bc65485ef0561))) (q (q (w 0x13b43678647076a 0x13842b8886e81c7 0x11bc66d81110232 0x1b3c25a86db01c6) (w 0x2f1448383110006 0x38e1da84ed00fe 0x2cb435e80a302b1 0x38c3c587870e06)) (q (w 0x13b41888003178a 0x9ba071c07f076a 0xb6c565825108de 0x1c8459681571422) (w 0xc3c587870e06 0x1fc1da84ed0622 0x3fe528836e81e7 0xe3c1af808f0fe1)))) (q (q (q (w 0x197c4ad8343088e 0x324a047c3110006 0x23c3f881218e42 0x2af4358802b0686) (w 0x23fc47d8005000e 0x49635b86f6811f 0x24a047c577011e 0x55e29b8d510a62)) (q (w 0x142049c01d0125 0x182423b834312aa 0x17b41c78de70bba 0xed432f83110006) (w 0x142bb8007024a 0x1d4453680a280a3 0xc8468383990236 0xc44001881d03fe))) (q (q (w 0x1c0c06a40a389da 0xfac3b687570e8e 0x2c1414183c50222 0x13b432f807f0aae) (w 0x4640f58a1e81ab 0x157c49c88770ffe 0x2542cc80e90a86 0x51c1ed844b0942)) (q (w 0x1c0c06d40958432 0x1334088878b0e8e 0xf642ad84b509ca 0x143c0ab8b6d12ba) (w 0x19a405180d5012a 0x3b442d86b70012 0x16b41da80511236 0x1c015865f00fe))))))))) (q (q (q (q (q (q (q (q (w 0x34f2028c00509da 0x14404740958942 0x10dc04788f680a3 0x33c690408f800a) (w 0x1a5c23b846f081e 0x3cc0b384ed1bce 0x16b4483890b0bda 0x1aea051c3110006)) (q (w 0x2f54071405180a2 0x3dc0a4846f0f12 0xc4400181671bce 0x46c08a85ed120e) (w 0x144358890b0146 0x16b404784370dee 0x12c0038005005a 0x2bcc304806880a3))) (q (q (w 0xcc062408f990e 0x14016804b0b5a 0xac35b867f000e 0x962019c0510d56) (w 0x1a5c63884510e1e 0x1d5c4c9867712d2 0x2b2c3b687650ec6 0xc2a1805d078a)) (q (w 0xed427686690622 0x103c0ff806c80a3 0x2b2c16d84450916 0x264c33b8a6d0d2e) (w 0x1ffc3fb87f90e06 0x13b41da80511272 0xc47b86f7120e 0x10dc0038311000a)))) (q (q (q (w 0x1ad435c8629005a 0x1abc01580050b9e 0x2c82016c04b0066 0x6402940338c96) (w 0x329c643858680a3 0x11d43d7879d08ce 0x27cc3c38993022a 0xc68880c7178a)) (q (w 0x161a029c3b50622 0x7b4592405d8d3e 0x28e4c9859680db 0x316299853b0125) (w 0x1d407a8b151101 0x11b4309806880eb 0x31e6438af30e4e 0x31c5158943194d))) (q (q (w 0x14c03a851d14a2 0x300c4a883110006 0x297c1ab83510cbe 0x14e16f820301f2) (w 0x23a03ac33b1691 0xeec52880ad17c2 0x300c1888003077a 0x46c08a84eb0cbe)) (q (w 0x150c3218d94818f 0x22045e389e30e62 0x33e16f8021047a 0x2f84047851d13e5) (w 0x31c0678a51015a 0xc4400188fb10da 0x454601806d01f2 0x197c27589510236))))) (q (q (q (q (w 0x1ad4602406d8406 0x197c27589510222 0x1410186ab0056 0x23fa047c007005a) (w 0xac029808f00da 0x8a401680070d56 0xae00284eb0d6a 0x51c003831100e9)) (q (w 0x14e002802d05ea 0x1435b819711ed 0xc4403a802b005a 0xbd40028147000e) (w 0x65c480402b805a 0xb4015800500a6 0x1c101839680a7 0x16029802d000a))) (q (q (w 0x14e10089311ae1 0xac37b81e3000d 0x313a002c005005a 0x30ea003c88712d6) (w 0xae3178633084e 0x14e43f2896912bd 0x12f409c84e0805b 0x1f9423c8b5c80db)) (q (w 0x180c2f68ad512ee 0x1d6334859d0cba 0x148c2bc89c71471 0x197444385e700ea) (w 0x180c2f686690b3a 0x17c411d8b5a80eb 0x1d44b58538811f 0xfe01f804a80eb)))) (q (q (q (w 0x70a063c3cf05dd 0x15c39e40cf879e 0x16c05289c30192 0x356335829080b7) (w 0x12a06dc1610095 0x1b1402540e38212 0x3ce0388b2e81db 0x39207ac65d065d)) (q (w 0x12a072c4190ace 0x264c0c7410985da 0x5260f780a8822b 0x12a0acca430095) (w 0x8fc025415f86da 0x59619c804a82c3 0x12a0b3c3070095 0x24d402541758616))) (q (q (w 0x606184804a82fb 0x12a0c9c3350095 0xc3c0254195861a 0x436086804a834f) (w 0x12a082c1050095 0x42c02541038206 0x6ce199804a8217 0x12a0dac2e90095)) (q (w 0xd9c02541b785d6 0x70e17a82468377 0x12a0e2c3710095 0x2cfc02541d395b6) (w 0x77e14e804a83b7 0x12a0f1c6cd0095 0x2a2c02541ed95ea 0x8665dc804a83e3)))))) (q (q (q (q (q (w 0x12a114ca770095 0x2e44025422d86d2 0x39e073804a8477 0x12a11ecbcf0095) (w 0x1fa4025423f8bfe 0x91e407804a8487 0x12a125cae70095 0x22a402541c7838e)) (q (w 0x94658b804a849b 0x12a12dcb550095 0x2e84025426196ae 0xa0e17a8c8884df) (w 0x32ea146c2f5068d 0x3434025428f85ea 0xa86192804a853b 0x12a153c2f51961))) (q (q (w 0x351402542ab9886 0xac65b9804a855b 0x12a0c4c1890095 0x27bc02542b59b6a) (w 0xb3e17a8c388583 0x12a170c7f30095 0x76402542e99b52 0xbae363804a83b3)) (q (w 0x12a060c0c10095 0x165402542ed8dca 0xbce57e804a85df 0x12a17ac4d90095) (w 0xaec02542f988c2 0xc0e1d0804a8577 0x2c62025c0770095 0xa401384d10c96)))) (q (q (q (w 0xc1e16f8d3680ef 0xc262ce86031031 0x1a6449b845104b1 0x95c595430b8cd2) (w 0xcb43bd826884af 0xc3e2f68898861b 0x143218bc941188d 0x1e45884319891a)) (q (w 0xc8e1a782628643 0x35bc4e883bb04e1 0xc962f689551862 0x6ee0db81bb0329) (w 0x33a20f4c0e703d1 0x18e4476432f9366 0xcd61aa87bc8667 0xf6025803d03d9))) (q (q (w 0x1f62025c1b302f9 0x2e6a0bec025044e 0x146c2a942278cd2 0x13940b181748673) (w 0x6c40df41639c46 0x27844c987788363 0x21c099816a8677 0x41c080841282d7)) (q (w 0x59416e81748687 0xcca1a3ca951642 0xd962ec864508ca 0x1d0c2ec87bb0665) (w 0xb4c15782fa86cf 0xabe28f82df06b6 0x13a4169c5ed083d 0x1ebc65143698a3e))))) (q (q (q (q (w 0x147c1b4807486db 0x180c242898680eb 0xdd6301863086e3 0xd9e12983670ce5) (w 0x5ca084c1090301 0x2fc417e438781c6 0x268464a426d84da 0x13607c804c872f)) (q (w 0x165a1cec0470b2d 0x87c2d843a18dea 0x1df210fc6030c86 0xd6c63c83f30b46) (w 0xb421d6c9550a3e 0x170c61440bb8176 0xed41b6878685a3 0xccc5de436d9a22))) (q (q (w 0xcce30189fd12d2 0x2c421d9c2491511 0x148442e43b980fa 0xccc38b43c18a3e) (w 0xe461018390879b 0x1d444c986bf02a9 0x11e423883990e9e 0xf2c16841559956)) (q (w 0xf464e2869885a3 0x6021e9c5ed1215 0x19d46ac43d78cb2 0x1ab464d43d98ca2) (w 0x426081810887b7 0xd321eec13504a1 0x312c1ff434d836e 0x138a1f3c4dd09a6)))) (q (q (q (w 0x4cc0b7805707ae 0x227c2aa858680af 0xfa6329818087af 0x4a600281290d45) (w 0x322149c2931191 0xb1c435809f0112 0x1ed41948131024e 0x8a417081ed06fa)) (q (w 0xaac40280e304be 0x6d418882190366 0x33f2098c0250d2a 0x1f64150809f006e) (w 0xa7409b81f10452 0x64c11f80ed0652 0x20046c68385036a 0x7cc1028131074a))) (q (q (w 0x4c601281e503fa 0xe140a089570661 0x20d40f281b50aca 0xc444b742a18262) (w 0x9a40c9832c8557 0xaae0da82ab0706 0x76c0c982a511d1 0x6d41be815f014a)) (q (w 0x6f428586a8854b 0x55c31280190ac2 0x32c16a84950942 0x16402a80a5174a) (w 0x34424a8018858f 0x62c35982d7110a 0xb1c2618297069a 0x15402c825d03da))))))) (q (q (q (q (q (q (w 0x6d415582a50662 0x50c068c823004a 0x20940f381ef1002 0x79409888350542) (w 0x2944f381b08317 0x17a0afc28902be 0x12841fd86790ab2 0x32406582c3092a)) (q (w 0x6c425582d68363 0x32e01280c90196 0x27c0d8c13b0fb1 0xdc0f840cb8196) (w 0x57c41a80cb0362 0x130c05b83fa8197 0x17e2ae805f0cf2 0xd0402f41b18d22))) (q (q (w 0x2fc0d887d901be 0x62c14e815f0196 0x20d401281e501a2 0x20040f388230262) (w 0x17e150882503de 0x98413480610551 0x79c437813504a2 0x32e02f82190262)) (q (w 0x214a068c13500bd 0x1840b480e30552 0x944130826900aa 0x17c0d980cb01a2) (w 0x2fd202fc1e50262 0xe1407640b38166 0x7ac10186b110de 0x3460a080cb80be)))) (q (q (q (w 0x157441d80e512c5 0xb4a06fc09f021a 0x187c259886d09da 0x2de3598877016e) (w 0x1aa405f82d714c9 0x26f435980b70986 0x37c28785310536 0x57c0ec837d10f2)) (q (w 0x50c435810d013e 0x218c438855d0276 0x32c08780d11c2a 0x79402f820303d6) (w 0x2dc0a08842816f 0x17c0f581f50196 0x7d40f3882480bf 0x2dc6008822816f))) (q (q (w 0x21bc0f58834816f 0x4d40a080bf874a 0x1f6c0fe801e8197 0x7f40f9884281a3) (w 0x36346c8883481bf 0x7c0f3886a81cb 0x17a087c10b0206 0x224402405f800a)) (q (w 0x4c6421886b03f2 0x7bc00f80891005 0x5cc093813103ce 0x7e0f2816d197e) (w 0x43c6a1877b0659 0x6cc0f281b5003e 0x4ac22f8ae0803f 0x51c01281b303ca))))) (q (q (q (q (w 0x40c0be410f803e 0x34cc0a383110216 0x7e0d9801f021e 0x7c07181b31a71) (w 0x7e4429401f826a 0x9441568dfb102a 0x42c0b48089006e 0x51c01281b303ca)) (q (w 0xaea044c135003e 0x6cc137410f81c6 0x342093c13500be 0x49c08180d19916) (w 0x43c42981f9102a 0x4d400f81b310de 0x3446fd410f8112 0x6cc071810301be))) (q (q (w 0x43c1378089003e 0x22609a81b300be 0x7cc42980e304dd 0x7c09a808903ce) (w 0x377a00fc05f0366 0x80c40a408980aa 0x81441a40d19002 0x277c5d240df83fe)) (q (w 0x7b405287db03b6 0xdac1bd810d020a 0x3b4137832d0476 0x76a081c1b51126) (w 0x7b40528ba51816 0x8ec1b5810d053a 0x94076826f065a 0x7940da81030406)))) (q (q (q (w 0x34405f819900be 0xca2081c01f01be 0xdac0f6803719fa 0x8a40c08175013e) (w 0x9414e87d9021f 0x43a093c199036a 0x80c4498d1f021a 0x40c09e8137024e)) (q (w 0x6d405f80df01a2 0x21aa081c01f03ca 0x7ac0ac81890286 0x1ae443b410f8282) (w 0x21c402f887b0516 0xd3c0e28009000a 0x40c0a081eb021e 0xa2c182883c821f))) (q (q (w 0xb040c08009069e 0x15dc0cc81b5053a 0x21040a18005106e 0x17c00f8103021e) (w 0x49e0a08824821f 0x43408282470fbd 0x40c02f81ff04de 0x91c14e412b821e)) (q (w 0x7c02f812b04de 0x4ae08781030332 0x1645cf803b0191 0x4340f2879900aa) (w 0x3260f681db020a 0x9a4121803b0111 0x7b40ed80c90956 0x9bc6eb832d0476)))))) (q (q (q (q (q (w 0x17c0f281b5000a 0xee095810f0206 0x4f402f8ba704dd 0x17e00f803b016e) (w 0x6d4196823b04d1 0x2dc02f80050282 0x7e0c9801f0076 0xee2b3856d0125)) (q (w 0x1e6202fc2150319 0x1f6a044c78f0d6a 0x7402840b78306 0x326252831880a3) (w 0xcf2081c4eb1461 0x37c068410f8ade 0x37e0028d7881a3 0x1702017c65f005d))) (q (q (w 0x14dc04a412b8416 0x4c60d982ee812b 0x35a209bc0051b39 0x854038413d8c22) (w 0xf6105803c80e3 0x1b4a05cc0b90599 0x3dc03b415f8406 0x3de3018af880ef)) (q (w 0x222a0b4c63d0531 0x89a0bec311141e 0x4bc2ba41898cba 0x1e6435c8e2509c6) (w 0x105c20e83a90756 0x1e643578147004a 0x124c35c87da804b 0x943ec87990112)))) (q (q (q (w 0x1e6435c80b68113 0x9604480250fb2 0x1c140bf840b1495 0x2e06b80490016) (w 0x9f42c284730135 0x10bc4ff800b190e 0x1ce44fa86fd0876 0x68c3c489470dc6)) (q (w 0x1bec0ad80490246 0x35c07c8d470676 0x67c4be89468017 0x56c024800b0246) (w 0x35c07c833b0df6 0xbfc32589a68017 0x8e01380290046 0x1c244d2898b14b1))) (q (q (w 0x56c011800b033a 0x2e07c833b0df6 0x2112011c0051221 0xa62c6858b0a92) (w 0x133c325864711cd 0x29a2024c2370fea 0x380204dc6731366 0x4c01240b788e2)) (q (w 0x92009c01d0032 0x5c40b683490202 0xbf200cc7d1026a 0x9a200ec0eb05c6) (w 0xbc4679832b0706 0x2340438025044a 0x25fa043c13502de 0x5c448680e303ca))))) (q (q (q (q (w 0x241433086ab02de 0x21f448240d7800a 0x348c10d40eb800a 0x1aac4868d27102a) (w 0x24141da86af1216 0x9a2091c8f7000a 0x21f40b2417f8596 0x14482825301ae)) (q (w 0x232419b807a81af 0x32444ea84e501ae 0x224c25e8c210cb2 0x5bc19b88c880f7) (w 0x8c419140d781ae 0x594176825f0e7e 0x1aac43e8313121a 0x44409a88c904a6))) (q (q (w 0x242c03d810701ae 0x196425e8c210d5e 0x1ee00289051126 0xbe406bc74d14ad) (w 0xc4c0b286af1296 0x4d4464825310fa 0x62e00289050222 0xcdc0b280eb1191)) (q (w 0x234083818b02de 0x1940b2816e81d7 0x21a0c5ccd910fa 0xd0c0c588c9066e) (w 0x138c55583c507aa 0x308c0758c9108ba 0x14482889300f6 0x2bc482407b8246)))) (q (q (q (w 0x5445f240af800a 0x1d0c18f827701d7 0x241412988350626 0x48e03d8111000a) (w 0x1d3a0c5cd230325 0x5d41cd823104c6 0x6d40ac82e9069e 0x2434485818b1a46)) (q (w 0x9406586ab0d5e 0x48c464813b0286 0x5d613f82688247 0xbac076823b1c11) (w 0x1abc48580051a46 0x2820c5c6ab121a 0x28641a886f017e 0x15c417482ed09c1))) (q (q (w 0x1c7411880a1135a 0x1abc48585ed1a46 0x62c46486ab121a 0x24320c5c005120a) (w 0x1d4c1c9418d9a46 0x17b4486419f863e 0x68e357890b0d56 0x139460b8c310371)) (q (w 0x21bc30385710e56 0xd7c674862f1ac2 0x25544a587d506aa 0x1c6438b8721033e) (w 0x1174483889311b6 0x242c002890504a6 0x9dc0a780ea833f 0x64c4648253033e)))))))) (q (q (q (q (q (w 0xdfc3578005120a 0x1ec41a81230316 0x20d431b8ae50346 0xf4c486407b80f6) (w 0x1ebc35586af1a26 0x3ec11b8a9f0e6e 0x14482807b10a6 0x19844a58c3481d7)) (q (w 0x142eb412384a6 0x62e07583a70d5e 0x5de0f381770339 0x179434486c9090d) (w 0x5dc587866104a6 0xeec26482330c0e 0x169c6138d610c66 0x1c2c3d687cf188e))) (q (q (w 0x1fc43f287eb0fda 0xf842ce85ed0d16 0x242c29683610316 0x241407586af15ca) (w 0x1a5448388db000a 0x3ae0a3807b10a6 0x277433582330055 0x17b45b282630b92)) (q (w 0x1d4c3e7874f12aa 0xae1b081f50736 0x1448288db15ca 0x1ec42986af1216) (w 0x214a03dc0eb106a 0x20d442981f50342 0x4e43ed40eb9a82 0x16e209cc9ab09ca)))) (q (q (q (w 0x325470685430492 0x5de30189fd12d2 0x8540c5cb351029 0x17d20cec85313f2) (w 0x67e4b48c95193e 0x4d40bb80d70689 0x243c00289050cba 0x232419b890b00f6)) (q (w 0x1ec487890b017a 0x243435a8005120a 0xf8c38b827681af 0x6861298c250666) (w 0x23240d1c5d715ad 0x23dc35a890b0342 0x243c002890501ae 0x306a06bc90d00f6))) (q (q (w 0x3a40d0c23706ee 0xd6c002890502de 0x6c619b813501ae 0x6c448585d511ed) (w 0x6c606b8ad71a46 0x5bc0718d2d10a5 0xcdc0d8801f026a 0x6c606b807b121e)) (q (w 0x38c0f28d2b10a5 0x1ec487816f02e2 0x214a0b8c0d702ca 0xe5429681e5070e) (w 0x252c4aa874d1746 0x5c408883130e7e 0x2324129807b121e 0x59400289050362))))) (q (q (q (w 0x13040ce417181ae 0x38c0b781730222 0x6c4464825310a6 0x5ce0b28005120a) (w 0x35c0b9836102e1 0x35c0d888c9145a 0x281a06bc005120a 0x1ec487885301ca)) (q (w 0x5ce31b883482e3 0x19740a081771a01 0x21bc0cec193003e 0xbcc2ea890b01ee) (w 0x241403d890f11b6 0x2f9446441b1800a 0x35c41a81730362 0x242a0dcc005120a))) (q (w 0x1448285d5039a 0xc4c13d8402839b 0x73435d82530952 0x19742ce81b901a2) (w 0x6c44648005120a 0x243c06b883502e6 0x1b980f6 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,4686036001304925888565),(1,1491011),(2,231),(3,4686036006804967374908),(4,16913277052),(5,11601851317854410308559371451457149022976398794775),(6,557140121105095484698547978397),(7,7416311779893550694533),(9,14631420108),(12,6789226065828391362710),(14,1387137824704372755),(15,12281348129),(17,876646),(18,9798992004),(20,8276094666464844360089657965821984),(21,4612194981814559023129),(22,572025879736934492),(23,1396185707164639279),(25,1396185709043703846),(28,9371851293243634425982),(29,140203840495820),(30,5172564143275981133106339327909940),(31,846777896961876020),(32,7342691439533838475398),(33,1044949476249477253),(34,572010484896235551),(36,486439343196905492),(37,855784544783220788),(38,11437512780696078499861),(39,13208400238163494363143),(40,119860929085644),(41,34155733486843119746056209),(43,6936804518168800321588),(45,569512871704852527901645709457),(46,38387453493361539474456608),(47,707149264204210309),(49,59847953106111429574983815),(52,38387453493361539205955616),(54,14899470483),(56,522459663867091640850098307217),(58,38388006967747942606970946),(59,102770058257938790878355461),(61,140202765713497),(67,9408744802284324724884),(68,80273342496821),(71,508967237945040941),(73,131956026753228),(74,1013431975707648145),(75,27917778976),(76,68727664386080),(77,463924091624529951),(78,72845455256526777952116878),(80,8264852997332800372791),(81,1032474032692824206154618011654),(84,572025879736934432),(85,71334740861516989435453573),(86,1842008532686258180),(87,1008859096780546070),(89,1035919734187630735),(91,106389641527147772424486943),(92,5152326320067807189286990678057095),(93,4827723574395753611402740665286790),(94,69826572509239),(95,123155906756641),(96,138548733771828),(97,139098422378520),(98,1139542661952815261),(99,113812943659161),(100,123709689569481),(101,123157584470049),(103,932355636938875015),(104,123155504037921),(105,72845197002109746018394248),(106,37782326473742674372927548),(107,1008890438298107993),(108,270245117116489745),(109,455615737116792050061920665652),(110,1843324),(111,16979378272),(112,531485236081893414),(113,86321931657268),(114,123155772538913),(115,87421711704116),(117,1008892088639291445),(118,104465886789684),(120,3557007385),(121,38219361761877997234283809028713889937),(122,38388006922706997792669727),(123,4685981958109397245977),(127,8052884171141292779720498225553412),(129,109961364119641),(130,86321663205428),(132,846777895284269108),(133,84122639835188),(134,86321663090740),(135,13892837511),(137,14647012049144898576388),(138,1878054376431001673),(139,483381),(144,29058342917),(145,227056063922231),(146,15100510304),(147,824242304826195992),(148,13423026323),(149,7564070381167729320071),(152,7342628389138921070644),(155,60755274664628356035821670),(156,67708037158120348248473696),(158,572024229798010927),(162,4685981954812741607456),(164,4686036006804966858769),(165,106389051217824415813804064),(169,84625951183758698876117000),(170,2292184664061394844084036362772500),(171,1080987620459790493),(172,103366375022644),(175,436897544044462100),(176,95118829854772),(177,67102688637943968022298676),(178,12416393268),(179,846777896962129972),(180,108210298836690758753771558),(181,905311496300560519),(184,67705601967186100443906137),(185,1008916277895102553),(186,8486502183536870932647),(187,1022594089789610320757422694503),(190,9408668240540568223894),(191,126458736787623),(192,846777896961998900),(193,6509985817),(195,563012082405580873),(196,7748194943147648823083879702560799),(197,1441275035725332511),(198,1135030258983764021),(199,1531277205123473481),(200,175928370495517),(201,12416639028),(202,846774597487591476),(203,4899381273),(205,21475860533),(206,6752224473145020309556),(207,1860069117999849575),(208,463910897820540948),(209,1080990367829385369),(210,2695489),(211,846777896022474804),(212,548888),(214,48383411003412),(216,67707262313748379363344409),(217,101717107744820),(218,12282388532),(219,12550823988),(220,76170591389608991739248662),(221,842263300809064500),(225,11074043957),(226,139100905775156),(227,6789203543981494009908),(228,14698143897),(229,122059683471495),(232,1612358493171146819),(233,846777897297674292),(234,175928370782289),(237,103366375276596),(238,8191345248066774179987),(239,6789226065278165745716),(241,9334881264244320411700),(244,72543851117021866593648692),(246,851275997957562420),(248,100616321007668),(253,106389641527148872808505361),(256,10330613578821393350673),(259,68727060832329),(265,1013430875927601297),(269,707149263868403764),(270,13208400243661388660783),(271,14094924830807268581459),(272,238051180077109),(273,12986944727638820331537),(274,127007083143315),(277,3246996289529277874196),(278,1139514621251829812),(279,67102135271651103913255057),(285,828762948495392820),(286,126037453499309721131712564),(287,104465886666804),(288,3137596),(290,11544076420),(293,7268863942936511954996),(294,6789122479187865673780),(299,4685936895723770863648),(300,262472306053458110236139733022),(301,1139511321576022068),(303,846774596749393972),(305,1878069771674026020),(306,572025879736934494),(307,126456052433063),(308,126455515504774),(309,126456052375686),(310,51177428028172845508226539878667591684),(311,9371774752391269875764),(312,1878069771674288196),(319,122059281064071),(320,563012082002665504),(321,1008889885857587221),(322,38386863030895450473570324),(323,1067415241476186132),(325,572025879736934460),(326,711652307565264917),(327,85772107948053),(328,37783433282890696573395004),(329,8264961056785352327221),(330,4026966066),(331,102266259734690),(334,5608481308422950846488),(337,4612217475622701891606),(339,1080947480969256981),(343,4686035998005652791320),(344,9334881253798960111668),(346,1139511871331786804),(347,32039854985041848588976134),(348,130870905694005449367732248),(351,628940642055373859503874424974),(356,1085469776657268881),(359,1134990677303009301),(360,6612380004436829971125920384745478),(364,16107577488),(365,180325276262425),(368,828762946817654836),(373,828762947891413044),(374,950360687451996212),(377,15570755636),(378,138546787024920),(379,1950087777857216520),(380,8855342480071494672436),(385,126037305763245688489779252),(386,132501352480792),(387,1387141674270367773),(388,886463600268635350713087148104),(389,63473212974270073737466467388511240222),(390,569508035411287266775251755158),(391,563012082002559005),(393,170427993604118),(395,1878069771674378308),(397,819740900598718518),(398,6752192951796724375576),(400,20892868616209),(402,8458074323888633377028687889023020),(403,99135717634039529469452356),(407,1445685719506083865),(409,1860056472676524070),(410,1842040974185308206),(412,1416267479735343670697610428981486495205670941),(413,15384998937022022721556),(415,140195316629557),(417,7563894739682481840262),(418,8855342480073038233753),(419,93697802241322053144076326),(420,828762947018891399),(421,3375164),(433,68725382750237),(434,572017632728244262),(435,572017632728244277),(436,563012082741289033),(437,860288145685758111),(438,3800466178930456690708),(439,93696104929146956517916676),(440,4685981958111478136849),(441,195719647010852),(442,1657394489444851792),(443,1607818055877165076),(444,3246897190544387244040),(448,138546049187893),(452,34156176199688194714189870),(453,139650796011678),(454,72543850936874580950622320),(455,572025880072560750),(456,3578938595416769503252),(459,314470925933356883129806749728),(462,841840031871594703841940545556),(464,65969835572562788630125600061901938694),(467,15570509876),(470,1878069770600513589),(473,752170964343382110),(476,40134724812817),(480,138548934877277),(481,13691822212),(485,1468216364308684806),(486,1337638915901546534),(488,38387896309805347247063120),(491,3925102674868556391585732791224401286610026526),(492,9372085538153919922326),(493,1400676115538296887),(494,100617059246132),(495,999914579286220959),(499,42207857199140497996365410265264685192),(500,1130506872912248884),(504,210015244501043),(509,981897982155882520),(515,38387896309796549945917471),(516,15237542086271545425958),(519,15053020595190753755202),(520,1878051628054552612),(537,12987016787981637361696),(538,1135033558256508981),(540,72845455265533977341075596),(541,12544222867670365020189),(543,56628540252180),(547,8389492795),(551,33550348145244432408559620),(553,12544348973408136609812),(554,594271973283083419918869364882),(573,106389051217826614702506001),(584,1085487370991116421),(585,68725986730009),(590,131953677492356),(595,729663412976517215),(598,39881383643390443131807643919503704200),(599,292184982358160579810591817753),(617,1144037465621373086),(636,124825944748215754623172658),(638,126035018123768025208995866),(641,9371954909023969722518),(642,1144052859455406281),(643,123708548309127),(644,8302034745000006516893),(649,1010196854899879905402200621122),(650,106390158035981287140098077),(658,106389051190796770332639261),(666,53329871126557),(668,1711437685778686044),(670,14020088505352483176521),(697,9408771827179080376470),(702,30239120162838),(720,69827377897575),(727,6715299458699623841845),(730,876598),(733,175925887229977),(739,572025879736934470),(744,169328750534681),(753,1616862093603905639),(761,1144046804959764569),(762,1860056472676524102),(764,9298239960630583631925),(766,131957301805228),(781,1860056471401062438),(784,1144046262788341966),(795,1008916274136948761),(806,162734633574436),(813,1878069770264739893),(819,14899290247),(829,1044949476249239623),(838,68726724730905),(846,210015244632158),(848,175928370495505),(863,3449113),(864,314474552489432272435614580767),(868,1751958533056086060),(872,4612100382582011854868),(879,3252489),(883,68727664812061),(885,19864592392),(886,563017030207938637),(890,1787965339506745350),(891,16912449632),(892,4685896366076104802324),(896,3514649),(897,3547417),(899,3318043),(902,4169401060405654659104),(903,21475090457),(904,108210298300759652438523911),(910,59380540563492),(912,3547433),(913,1769972931565568044),(915,1783483730447679532),(917,1819512527466643500),(918,1842030525603495980),(921,4686022485557503213606),(925,3547445),(931,3547447),(933,23891558405),(939,3547457),(940,3252551),(943,29319698081411890118041617),(948,396333811316736008),(949,48380659310597),(951,14942340130748496445506),(952,7261974183562067068803485467795488),(953,572025878327296032),(964,1787965337157812228),(968,1143994578694602878),(982,3449189),(983,3481957),(989,3481959),(992,69826371133471),(994,175925887229969),(995,12987070831177568550941),(999,3481969),(1000,828750302635278469),(1003,124826203092707527279206455),(1004,684627416702812184),(1005,1008886589873487968),(1008,5172633491494854327299237135769750),(1009,1144052852273717341),(1032,138548934582325),(1047,572019281996005446),(1053,8302034753246343700625),(1058,15053020599040051101762),(1059,262463237744594294381683556356),(1063,14698143894),(1072,195719982514229),(1086,6912663605),(1100,563009333223489565),(1101,1603343596328165444),(1102,3579064686859748802568),(1106,122060489146518),(1117,123324010913290516297269317),(1132,139651399532613),(1146,21542256676),(1150,12544200349671623917573),(1161,3579082729848782159889),(1166,21475631121),(1177,3456759802610970293228846808983953707041439748),(1179,1720444885033467998),(1180,1720444885033271351),(1181,572019281996029983),(1183,210015244501075),(1184,3416421),(1189,3383607),(1190,13208400238163494838351),(1191,292180447668761823200202113044),(1194,3416445),(1196,13135117731547241283637),(1197,69827377897532),(1203,140201826705561),(1204,3383679),(1206,4686036009553142128669),(1208,123708951306390),(1209,1711436586065559597),(1210,21104030014093996422269793254708199468),(1215,4612217473423544467488),(1216,113260906021007),(1219,572019282465767504),(1223,1878057675368579149),(1224,1148519072331612319),(1225,3416405),(1226,29319919527920164615618580),(1227,3514721),(1228,463908148571684884),(1230,2629941),(1234,3449173),(1237,122059280867463),(1238,140201222725767),(1239,3137857),(1241,2629943),(1247,1139548159443697773),(1248,139101643718728),(1252,314470321470415540720478142508),(1253,2547744),(1254,262474420603587145679784525828),(1256,262470492037476332793191841836),(1257,1531274456746983475),(1258,905332937381265540),(1261,2891808),(1264,3416373),(1268,3615958200298821156884),(1270,115462211100807),(1272,3137568),(1274,3514709),(1275,1134990675491397656),(1276,725163659088871452),(1278,3383655),(1279,3911083585281550499844),(1282,828762946816860199),(1288,162732620169241),(1289,15101288598),(1292,37783433282875301464260644),(1293,37783433282875301464145940),(1294,32988905865236),(1297,1135017065582436441),(1300,169328817643570),(1303,19864657958),(1305,38388006873147058443141158),(1306,72845455265533977341075592),(1307,572010483016966175),(1309,101708449873944),(1310,1080963974516547638),(1311,900819987542515766),(1314,4685743240939793858592),(1315,3121473),(1319,270245117116448776),(1320,14647012062339038109700),(1322,6003855717101498032639014303055876),(1323,2621601),(1325,1080990362929848399),(1326,202318529044560),(1327,270245118056071188),(1330,7674638256168252850309),(1331,139102919057565),(1332,21475631135),(1334,3449161),(1336,240188176162202194881391362056),(1340,4685981958111276490805),(1342,270245118056071193),(1346,3449129),(1348,572019281996005414),(1350,169328347856916),(1353,314473646569853338256736452640),(1358,563017030878855200),(1359,169328347684884),(1361,3514697),(1363,1049465171108610185),(1367,139650795937950),(1368,169328347815956),(1369,563000536862203924),(1370,563000536862203929),(1371,1531274456746844180),(1373,549700692145365843257385468049),(1375,21475631129),(1379,16174883000),(1380,572025878662783007),(1386,1711436586065731676),(1387,15570755737),(1391,99136086609457797950652423),(1393,1387138925356941337),(1398,10330793722806957973524),(1401,14610298737421724516418),(1403,69826371182647),(1405,314474553264218049228617482272),(1407,14899667091),(1408,15385147558010628374588),(1409,3407904),(1411,34156213124710337094484000),(1416,2550398984),(1421,13289054355),(1422,10330613559580409667606),(1424,1396185707164614694),(1426,38386641647448567889256473),(1427,14094090335),(1429,571987392601571360),(1431,69520983161160032230490260),(1434,21475090449),(1443,3506208),(1446,35667481138247558564167718),(1449,122059079540889),(1453,508967238280994852),(1456,208915598770235),(1457,262470492037476336092599304198),(1462,563017029805178925),(1467,19864395781),(1469,195726291034148),(1473,999900284628287638),(1479,1396172513024925721),(1481,4685981958111276531744),(1482,1612353545167495206),(1483,1657394489444892775),(1489,1711437685778513980),(1491,85772108734599),(1492,69825901027381),(1495,824246703410585748),(1496,1720444885033468014),(1497,1135007172124975158),(1498,1135033560404377661),(1501,905310946544746641),(1508,1044949476249747589),(1509,2301984),(1512,1842030525804879918),(1513,127008492822678),(1514,14610384314611744227394),(1518,1657386792662081553),(1519,1720444884563533915),(1520,123314603042287727034376258),(1521,1139540462862303411),(1522,56628540080150),(1523,16845947030),(1524,1135007168165814326),(1525,12986944727089064181791),(1526,24698028139),(1528,262474420603564631530274086916),(1535,40134724812825),(1537,4686004472810677403680),(1539,1531277205727543364),(1540,1396180759362084883),(1542,12987079838376621965344),(1544,38386973864503724363481108),(1547,981896882443313314),(1549,195719982555189),(1552,7785431311701242953865),(1555,202318529044590),(1556,1612358493171146822),(1557,1044949476249313415),(1559,725166961448943632),(1560,208915598770267),(1563,162732620152857),(1565,279808000370424893023302664236),(1566,59485346408087065186885385774189346820),(1567,896302094599389212),(1568,11437512780696078508057),(1576,1878069771674329124),(1579,572019281996005431),(1581,208915598639163),(1583,891813893571395737),(1585,1657386792527863825),(1591,1878051628054626377),(1593,59243416400319521383055493),(1594,1035950523265114246),(1595,106390158035981836896297033),(1598,1135029710100594718),(1600,122408425186410819356295234),(1603,119688342092277903713206338),(1605,828749752879423623),(1607,108312969494662),(1608,1008890439305035872),(1609,19864428549),(1611,3246789104153330352136),(1612,7748752016770343659936946055667744),(1614,855784546461073567),(1616,14093884491596093464607),(1622,828746454007996425),(1626,572024230268166199),(1631,828750302635262087),(1634,828750303037956244),(1636,1044947826981871749),(1637,115462211297415),(1638,725163654659670032),(1639,69826371108896),(1640,48664909452135469047595036),(1642,34156139337734042524712992),(1643,196819964190775),(1646,463908148705787912),(1647,1445725307562541150),(1648,56494339984085082981924333236598751238),(1653,1531339877957435460),(1655,8560226111637156855941),(1656,56628540080136),(1657,101167352037523),(1658,9372080983420290474079),(1661,824256600089026713),(1671,1878069770399211546),(1674,1144000075715584093),(1675,1711436585126076507),(1680,1842008533156143110),(1681,8389533749),(1686,69827377233949),(1699,13023838213585336967197),(1700,3023169),(1701,23891304501),(1706,14094557334),(1709,3022880),(1710,37387422310432),(1713,1008928926910218396),(1718,2576140873485644109582157144866869),(1719,309517049787010571166598676524),(1721,508960090515767313),(1722,1396185707164639254),(1724,139103656788064),(1726,1144000075715223573),(1727,828748100188831772),(1728,12101501009900731924497),(1729,21103786620225480697445307646606786604),(1730,172882219992887139989534888947869112811564),(1734,85772108308513),(1735,4685896366076239069216),(1737,1139540462795194525),(1739,549700692145365843807275499662),(1740,62569327476838052316414088),(1741,508967238280585236),(1744,396336560095789073),(1746,64874877460527),(1757,1612353544697462822),(1760,1130507972356915350),(1762,508960090381549585),(1764,819740897712709653),(1767,1035913683047718933),(1772,1819512527667970077),(1783,162732620152849),(1784,1387190602873348132),(1785,9371927889075674161278),(1786,6715340008692214317072),(1788,508966138433634340),(1793,2150158270771006118226982751887364),(1798,115459204999266212640710766),(1800,1135039062525870133),(1805,195720318345289),(1806,1720444884227989583),(1809,14899790003),(1812,572010482547023901)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2751070 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6e435a80bd1215 0x6c44648005120a 0x243c06b883502e6 0x33c448241b980f6) (w 0x6e40a7814d000a 0x5cc41a81b11192 0x14b40b8414f81ae 0x29f441a417190a6)) (q (w 0x5ce0a782df01ae 0x4e427084bd13a9 0x24cc43781110042 0x236c6208d751812) (w 0x35c41a89071126 0xb7c03d890f0cbe 0x272c0028905029e 0x242c12b8c570a86))) (q (q (w 0xd5c1a8890d0d6a 0x1ec487817306b6 0x14482814f05be 0x4e40a680ae8273) (w 0x2be0a780d7106a 0x101209cce11029d 0x1cdc25487af16f6 0x8dc06c8301102a)) (q (w 0x35c41a814f01f2 0x14482814d86b6 0x243409c85d5029e 0x11ac6ad86308273) (w 0x242c03d890f0c06 0x4e400289050d6a 0x1fec3318e0c82e7 0x21bc12487bb0282)))) (q (q (q (w 0xf1407b80e11852 0x236c0b9840507fe 0x243c301865d029e 0x2324002890500f6) (w 0x242c06b8835015e 0x2fc207bc1390d6a 0x21844cc87b30242 0x23c07080f7075e)) (q (w 0x14482865d0c06 0x243c48388db01f2 0x35c41a814f00f6 0x3de09c86b51216) (w 0x1c5a090c9f10d31 0x242c11b8279033e 0x53c03d890f0273 0x32c06b883502a2))) (q (q (w 0x241405788c901ee 0x53448640af800a 0x241405786b50baa 0x20d431b814f000a) (w 0x1ad448540af81ae 0xd6c30180cb921a 0x6c407c86f9199e 0x199c2a1807b121e)) (q (w 0x2140688005120a 0x2bc41a84ed11ee 0xe6430d874c81af 0x34406b88c904a6) (w 0x23dc0028085120a 0x1ec487883509da 0x35e05786670a86 0x1ad44b489391219))))) (q (q (q (q (w 0x315c13b890b0e2e 0x19403d890f04a6 0x3de0028905015e 0x3dc46483370691) (w 0x2bc333854301ae 0x317c63a8b8281af 0x5b40f28b110492 0x3de0028135066e)) (q (w 0x9dc38b894b068d 0xd407b88c904a6 0x4a44828025006e 0x19403d890f000a) (w 0x32a01ac0d7015e 0xe9c2a1800114f2 0x324446d8aa709c2 0x1f6c1128905097a))) (q (q (w 0xd406b80af011a 0x9a2065c07b121e 0x3de679832b058a 0x32c46482f1066e) (w 0x2343ed8c91044a 0xd606b80af006a 0x236178813b01ed 0x9dc38b89fd1b75)) (q (w 0x241432e80af00ca 0x92403d890f000a 0xdac0eb809c8197 0x214c43781e501ef) (w 0xd6c4b682850df2 0x197444986b5121a 0x1ec4878005120a 0x13b447b81b101f2)))) (q (q (q (w 0x4e42a18035106a 0xf141fb80cb0662 0x4ec57f8b1b05e2 0x1ec48787db0122) (w 0x241406b80af00ca 0x13b447b81b1000a 0x362048c035106a 0x1ad4486835b046e)) (q (w 0x24404588150362 0xd441a84ed11ee 0x278400e40cb815e 0x23c13c89cd0e32) (w 0x180c11b811701c2 0x24401080cb1216 0x19448388db0362 0x197427688f7015e))) (q (q (w 0x1ec4878005120a 0x9da048c035106a 0x2f544b940cb879a 0x184430789550e4e) (w 0x4843a78a5105ca 0x3441cc857d1656 0x39c01280210116 0x241c46d80a10002)) (q (w 0x5c4334865d01ae 0x32c48586b5121a 0x241404888c904a6 0x243c0578065000a) (w 0x20d427688f700f6 0x8d45274001806a 0x1244677402180e6 0x24ac5928878806b)))))) (q (q (q (q (q (w 0x15c41c287e080e7 0x80c00f882c80f7 0x28627b84f88123 0x1022057c3bb1135) (w 0x16bc46440cb8c8e 0x20cc103883c81af 0x70405f83988273 0x5361e48ade8277)) (q (w 0x7846e080b31301 0x1ee0a0807b0ae6 0x2ce27283c50245 0x2ca03dc38500f5) (w 0x82c03d414f8222 0x23f20a8c57100f7 0x61401e416d96ee 0x4d4025403d8ad6))) (q (q (w 0x5c603782b68097 0x8dc32d84cb0601 0x5ce4a0835b12b2 0x920c2c35b1431) (w 0x4600d8011002e 0x1e4200bc05b07bd 0xdd200dc101020e 0x306c48c405b88fe)) (q (w 0x15bc6cb41019206 0x50424b80b5013a 0xfb204ec0110416 0x33aa0b8c3e502e2) (w 0x272434e419f856e 0x1bc12a82748363 0xf240cf84e680df 0x4d4093419f878a)))) (q (q (q (w 0x24746a48bdc824f 0x1afc03b815a8373 0x1d4408989e11326 0x2bcc1cc815f0e9e) (w 0x1de07c820309d6 0x333a089cbd114bd 0x183c034415f8c22 0x1dc2034c54908da)) (q (w 0x1e9c3df87ff1932 0x44c42241cd8cba 0x108c009411385be 0x8dc1bb886083af) (w 0x78623f804483b3 0x1da0f3c54b00ed 0x30ec583807788e2 0x80c50e835706a2))) (q (q (w 0x150c6b941f981f2 0x8660f98b02840f 0x3e0b5800f0049 0xd5c1a8872114a9) (w 0x5ae4308d5d0f66 0xd443498c3b050d 0x89650e834f06ae 0x2724558899d0731)) (q (w 0x2462113c51d0a22 0x1448a81e10d56 0x21c409780f28453 0x4a440b82150452) (w 0x3e426588370ebe 0x215447c84e901d2 0x3ce00880050a42 0x6b200cc3370031))))) (q (q (q (q (w 0x245c47c84e901e6 0x245a079c0050a3e 0x8d600282298d56 0x1f041ab83511b09) (w 0x772022ca37008a 0x2eec22a8817040e 0x1144388209025e 0x3e441b82351232)) (q (w 0x237c48880e9098e 0x1474288850f122a 0x116002852110aa 0xd5c1a88a5b1b05) (w 0x237c4888a370f82 0x265c01441dd922a 0x740568b4717c2 0x1dac44e89e100d6))) (q (q (w 0x13ac10182371606 0x1428888df1222 0xbc70e81128053 0xe643a6894b12d2) (w 0x2eec0958342805f 0x232c0178205102e 0x4bc06381370026 0x299c01488370412)) (q (w 0x1aac48c81dd10e2 0x148428e8855008a 0x244448a80f30a22 0x1446f851f122e) (w 0x147c48b86b50022 0x27340704029800a 0x180c32e8117011e 0x2bcc3028630805f)))) (q (q (q (w 0x9540b586f50b02 0x1c843e58a2f17da 0x144443087b31282 0x132c07e80ef0a3a) (w 0x62022c0f90352 0x1ae1048019826a 0x1ecc00c875714ad 0x132c43e886111a2)) (q (w 0x2b602280f9107a 0x1484056804510b5 0x13ac0f381f8808b 0x21e463e807a815b) (w 0x13ac6d0881f015a 0x24ac47785b5046e 0x6e203dc43f11a6 0x207c1ab83511876))) (q (q (w 0x640f28215143a 0x23bc469807b107e 0x10fc28e8511000a 0x1040de407b808a) (w 0x305c05381bf0886 0x138c4f68df30bd6 0x19d46cd81410416 0x89461d887b0ca2)) (q (w 0x23cc4818821015a 0xd3c1ab83510d56 0x8dc1018da1143a 0x440d6843f0b6a) (w 0x2b635588408083 0x104079c6ab11a9 0x10621f80ad09d6 0x79410483d90449))))))) (q (q (q (q (q (q (w 0x6a409a80190d56 0x1ec02080f3028e 0x14442bb850f087e 0x99a020c0450a3a) (w 0x1aac494407b857a 0x261a020c041124e 0x27a2079cc8117c2 0x6a41d1839f09d6)) (q (w 0x93c395872d01e6 0x167408b808f01c2 0x3ce301865d046e 0x14742888ba90b6a) (w 0x274207ec041008a 0x9b4127873b039a 0x19743b58c9701c2 0xd444e484eb046e))) (q (q (w 0x8dc101839106ae 0x45c11387c08227 0x640f2820910ee 0x10fc4688113107a) (w 0x104022851d0a22 0x10607e891b11d6 0x217a07ec2031795 0x215c42d86ab01e6)) (q (w 0x147402280410782 0xa428f85110a42 0x2664325822a8083 0x1abc4954045846e) (w 0xb3c41f8113026f 0x144435a88ef123e 0x45c6b6416b8a3a 0x82443c8a370f82)))) (q (q (q (w 0x6a443e88d30032 0x5ac35a8137028e 0xf0209bc51d0a22 0xa402081370d6a) (w 0xa1443b40298a3e 0xa144384041907a 0xd6c0208007106e 0x21f446440078a86)) (q (w 0x1cc4050852e8083 0x2fc43648a8d0f26 0x38421583bd049e 0x16740228117011e) (w 0x19fc0cc865d0c06 0x241c00080051af2 0x1ad4485828311b6 0x4de355890e8143))) (q (q (w 0x1d340c540a18142 0x640bb89f9042a 0x2ea44648135066e 0x4dc0b5c1990cba) (w 0x28448580051af2 0x28635b80290d6a 0x2bfc17880f71939 0x4ac21c8269004a)) (q (w 0x82c00980a71992 0x213c00884a9013a 0x29e2ea80050282 0x1c0405f8aed0809) (w 0x1ce405385d50952 0x23241d788f7102a 0x7640d08da10602 0x1bdc1ad8237087e))))) (q (q (q (q (w 0xa0c00289050002 0x5404640f7906a 0x5c1174015800a 0x4410584bb0ad2) (w 0x63407b890a802f 0xa4a046c0290142 0x24141ad82090032 0x27840b940f7800a)) (q (w 0x141ad87c50e9e 0x10400c8215102a 0x1448280f710de 0xa405086f7011a) (w 0x23666f83948083 0x3de24a84a10025 0x36447f883b1039 0x2454153883d0342))) (q (q (w 0x3661ad82371a46 0x20f2095c0050abe 0x1c06c41378516 0x1e1ad813701f2) (w 0x1c0b9cd231229 0x30f2003c12b000a 0x2ac417d8c3b0c7e 0x1d3c4fe89e10ba2)) (q (w 0x7ac1cd80210e9a 0x21ec49488f31246 0x362010c84101f2 0xd6c00280210aba) (w 0x1ae400381730256 0x14a428b80050a1e 0x10401480a10dee 0xa2c43e88d0800f)))) (q (q (q (w 0x64002817306b6 0x2352010c6b9042e 0x84358891910fa 0x1400382170032) (w 0x10401480a10dee 0x8609280ea800f 0x14b435c8d2310b5 0x1c01480eb0042)) (q (w 0x5dc3988a9e8043 0x2ea44648135066e 0x1bdc07d86b51216 0x14482890f0cba) (w 0x214c29686f70d56 0x216a050c6b90083 0x1bdc408852d0516 0x28605080410d6e))) (q (q (w 0x215429680df0ded 0x492050c0050142 0x1ac4050885f0a5a 0xa400380210082) (w 0x197430183d0800f 0xa630589748043 0x10cc2c68beb00ed 0x10944ff40418406)) (q (w 0x133c26a858d0062 0x27844c987a715c6 0xc607c86fb0e06 0xcec00586fb1639) (w 0x2a32005c1f701f2 0x1de4f08993156e 0x1043d387570275 0x28642780128083)))))) (q (q (q (q (q (w 0x3664b88a130025 0x7b2075c011052d 0x44116412b8022 0x5ce0088c168277) (w 0x2aea0c5c01106d5 0x4425341a18022 0x6f60088c208373 0x320dfc0110591)) (q (w 0x44098400d8022 0x1c600880708263 0xf20e6c01113a9 0x1e40a940118022) (w 0x13a46a3858c807b 0x5dc3e48bdc82a7 0x27fa0ecc65d0c06 0x191c38885b7078e))) (q (q (w 0x135421d83b70762 0x1cfc3db873913ea 0x198416f833b060e 0x7520eec4e901f6) (w 0xcec0a985870e9e 0x3ec0fe83591a8e 0x11b419340fb89d2 0x79e1ac877283ab)) (q (w 0x7b60f9854d072d 0x1c659784bd00e1 0x1e74308811513a1 0xd5c1a880690c86) (w 0x101c601858700ba 0x19740f9854d146e 0xf1c17b80a280bb 0x29c43d3879d0792)))) (q (q (q (w 0x1f424082050446 0xe541d6874e80fb 0x1e22051c35b03e6 0x6c208ac11f023a) (w 0x25a44cb8bdf08f6 0x197459a874d0eaa 0x25fa0d8c54d03e6 0x1320fbc66104a6)) (q (w 0x7cc386404d8e7e 0x2e8c523819a83f3 0xd64005419b86b6 0x5341d889fe8017) (w 0x5b426a84cf1c3a 0x1c844c9896914da 0x1f543e587c90f9a 0x1441b883900b6))) (q (q (w 0x15140cf817082db 0x265c63b85830a86 0x1f4c0a0899314da 0x209441687cb0f9a) (w 0x11fc02e8ba900b6 0x3be0b680ef1072 0x55607c820302a9 0x248a0b6c1971205)) (q (w 0x862ed85e10042 0x1441b81a901dd 0x2b40cb8103107a 0x4e441f40ad832e) (w 0x2b60038197015a 0x1c301810302a9 0x23fc47c88fb1066 0x2b44e08005015a))))) (q (q (q (q (w 0x24040818ab481df 0x1c056883301de 0x5043b4886e815b 0x20d2077c0010222) (w 0x4da09cc0ad0d6e 0x210409c86f706b6 0x140568197106e 0x2b435b88f6826f)) (q (w 0xd6c1454139826e 0x23fc48181391202 0x4de002813711f2 0x20d43558ab50ded) (w 0x4dc05680070002 0x6b2056c1370d62 0x205c097807101d2 0x371442a8871199a))) (q (q (w 0x246427480fb03c2 0xd640a94137800a 0x32c3cd413983fa 0x18c2c18995078a) (w 0x12b415f807b0a86 0x43c04180b1041e 0x217c038801b01d2 0x1f4410820f0272)) (q (w 0x198443d84e9025e 0x845d4809b04a6 0x11fc0028311026e 0x215403588708037) (w 0x8600288cb03f2 0x31dc0c783a1190d 0x265c10f814d0b06 0x264c4fe896914da)))) (q (q (q (w 0x1f2c3e487cd0fa6 0x16e274847f00b6 0x2084031c2150031 0x1f402d88d510be) (w 0x16d427481390042 0x51c0d4847f0036 0xcdc0bb834a8037 0x214c4648359026a)) (q (w 0x243c32e816b1752 0x6e002801b120a 0x24640cd86b7122d 0x348c0044021800a) (w 0x2b400d805b8d6e 0xd640c8401b800e 0x3a41ce808880d7 0x21dc097807100be))) (q (q (w 0x216c10a84e900ba 0x1d3448e881d00d6 0x1cfc4a5860f1326 0xb7c1298b2106ce) (w 0x24540a381a90252 0x6202fc91b000a 0x1f402e885b199a 0x51c0d484e901f6)) (q (w 0x234448d8005122a 0x66494890b00be 0x1c35b819b0011 0x1c00d80191252) (w 0x4bc0384019815a 0x21c40748817199a 0x7e4559891310aa 0x11fc1ad84e90272)))))))) (q (q (q (q (q (q (q (w 0x21f400dc905122e 0x1c202fc0050d56 0x18c42e406b81d2 0x348c031c8d3103e) (w 0x11fc274807d0272 0x17c355801b0b6a 0x1ac4355818d000a 0x17e0f981f68037)) (q (w 0x2074666806b10b5 0x13a403e81dd08a6 0x15c405984b50f02 0x17c43b812f12ce) (w 0xd6c48d891504a6 0x1ae00281a280bf 0x242c355805f124d 0x6c03588d1000a))) (q (q (w 0x2b400380190d62 0x1ac43e88c68033 0x14056801911f2 0x26b403687d88033) (w 0x22ec2d5401b8ae2 0x2f444a087cf0712 0x1d3c3a985490a8a 0x36940a28117052a)) (q (w 0x20dc1018abf046e 0xc16f8ba91222 0x245202fc65f0622 0x17e02f807b90fa) (w 0x17c041c87d1231 0x2ea402d890480bf 0x20c02f807b000a 0x13ac0aa405f800a)))) (q (q (q (w 0x13ac03b407b8c06 0x2b61018b0301f2 0xb42058c005106e 0x3204079840b0cde) (w 0x1c9c395875b0dea 0x32e12782550e46 0x2d6c04780e10bde 0x1ec0d48237022e)) (q (w 0xf84058865d0c06 0x2a03dc05f0b6a 0x3034089400b89d6 0x11403b842d0f3a) (w 0xa9c27580458092 0x20f448a88eb0406 0x16d4002800700f6 0x2102024c01900be))) (q (q (w 0x1260038049015a 0x1f2c184894d0c61 0x1674301865d0f6e 0x352c3a5802e80f7) (w 0x1ec4f08941003a 0x38412787230eb6 0x8dc2ce8117011e 0x146bc865d0c06)) (q (w 0x12402f85b507c2 0x7602483810032 0x1bd403d84f100ed 0x1c8c393875b0f1a) (w 0x23c070824f04aa 0x20dc32e8603022e 0x14003801d0352 0x6402f85b507c2))))) (q (q (q (q (w 0x19a450d401d8092 0x8dc35b86f706b6 0x1c00e890b054e 0x348c092401d8092) (w 0x12400e8929121e 0xbe21a88d2803b 0x207c0a8804110f1 0x13ac078805310ba)) (q (w 0x17e42bb88ef01f2 0x17e4691802e8083 0x102017c0050d56 0x16d435585f91a46) (w 0xbe002802f0622 0x1ac44854041867e 0x20fa017c02f0082 0xbc41e8d230d56))) (q (q (w 0x103a00ec007003a 0x1ffc2118e1d17be 0x31c0e482b90026 0x197c0a381a90382) (w 0x15340f98144805f 0x2f4401788710083 0x197c6d28905052a 0x246448882df0042)) (q (w 0x860028915046e 0x8246bf8dcf153d 0xbe19b83e1000a 0x265c40b84850b11) (w 0x29a442a8755042a 0xbc4388e290a9a 0xd140f28b0313c2 0x8446580df066e)))) (q (q (q (w 0x245448c8d23122e 0x32c0704021800a 0x1974301808f022e 0x51c0d483e111aa) (w 0xbe211887d0b6a 0x2872024c65d02ed 0xe6c3a680491afa 0x217c0ec8c2e8093)) (q (w 0x122029c209025e 0x794104805306b2 0x4c0178337068a 0x8409780c70392) (w 0x235449d8866805f 0x28a45028a2e8093 0x1d3c3a889e1150a 0x76466640538736))) (q (q (w 0x5ba02fc1351276 0x2f9c0de8693035e 0x73203bc3cf1aaa 0x31400983f50156) (w 0x17ac6c980770a06 0x2b5c41084851bf2 0x24ac42f8237042a 0xd3c1ad835900be)) (q (w 0xd1400a81e500a6 0xbc0248135066e 0xbe010887d0aee 0x8443e805b1191) (w 0x1c00c801d005e 0x243c0b588528093 0xd6c1ac86f70d6e 0xcdc1a281e500a6)))))) (q (q (q (q (q (w 0x840178049026a 0xbe0038019003a 0xcb467d81cf02fd 0x216c29a82dd0656) (w 0xd1409a80050412 0x6c440e4049866e 0x216c1ab8351042a 0x12443b8e29146e)) (q (w 0x21f44688337068a 0x216a024c1470352 0x79410b800903ce 0x234419b83450d6e) (w 0x24a4024890b10fa 0x6400e8021005e 0x348c1144021800e 0x28ba017c005122a))) (q (q (w 0x4bc2b880b30e2e 0x21e2024c02f04a6 0x26c0248d230d56 0x1aac4694049805e) (w 0x1b42029c0491a46 0xacc0be405b86b6 0x37e466585eb0cb2 0x12140e1808905b2)) (q (w 0x18c08381ab042a 0x28741a783591022 0x3a40f2805b046e 0x21c1a280150d56) (w 0x1240298135066e 0x25a00ac33f005e 0x794493835b0cb6 0x234419b83450d56)))) (q (q (q (w 0x84017801510fa 0x560038019003a 0x15a400b82d50341 0x6606b88d2802f) (w 0x11200ec54513a1 0x235c47d88f901f2 0x80c0038005032e 0x23da010c16d0206)) (q (w 0x5401081970d72 0x5c0eb8af28043 0xa3437a8127013a 0x1740ea8c07051e) (w 0x20e40d4836d0206 0x5e41983b5106e 0xbe1478a9f1045 0x1bc40080170609))) (q (q (w 0x1c8455189f51bde 0x306c41687b30f62 0x20cc420823710fa 0x140038021106e) (w 0x124c48b4017802a 0x5435780168043 0x5cc0328034802f 0x1b4272815b0112)) (q (w 0x152442780311356 0x3044088811b0a86 0x247c16784eb129e 0x198410185d51256) (w 0x8600286b50042 0x124c01084eb00e5 0x3042010c2030d6a 0x24ac1678cf509d6))))) (q (q (q (q (w 0x2ad2018c4930406 0x3f410040358002 0x13ac42e80a7103e 0x23bc49582cf0016) (w 0x1ad401080190b6a 0xc424981c10aee 0x1ae401a400b8d6a 0x1ad4003800b0dee)) (q (w 0xba005c015002e 0x20b43508801014e 0x1d5c5648825055e 0xd6c34387f10e76) (w 0x1ad441f88410cd2 0x5c003800b060a 0x2e00a86af002a 0x247c511805d10f1))) (q (q (w 0x5e48b89011256 0x13a4208804d0359 0x197c43e88f9046e 0x203466680708033) (w 0x1f407d80e91b92 0x231c4658a3f035a 0x6600280190b6a 0x235408082210f65)) (q (w 0x70400280191232 0x192c0c24019825e 0xd6c33482370522 0x8647c891709d2) (w 0x288c07d807d00c5 0x6e2017c5b51202 0x83c64583f10fa2 0x1a8460d88131452)))) (q (q (q (w 0x1d5c39d89690f5a 0x2e8c3f887e50fd6 0x14010802f06b6 0xcdc188812f0252) (w 0x3a46668bae805f 0xd6c55983631226 0xbc481892b0be6 0x660e080190d6a)) (q (w 0x1fac43687ad1835 0xd6c5d18ac90042 0x51c0d48005002e 0x21ea00bc6b50032) (w 0x5c49585f30146 0x1bda00bc0190d6a 0x1ae448786b50336 0x2b5a00bc6af002e))) (q (q (w 0x66c04140198baa 0x8635a8005086a 0x20345dd82371be1 0x1fc43ab873b0d42) (w 0x2b241ad868710ce 0x8446a88d30cd2 0xbe00b86b50032 0x6401086b91191)) (q (w 0x2c3578017005e 0x2ec2003c007002a 0x24a2005c393135e 0x1f2c63140158ee6) (w 0x662518012802f 0x8440968cfb0619 0x1dba010c337000a 0x149428a8c810296))))))) (q (q (q (q (q (q (w 0x380c12c402f83fa 0xd629185128063 0x1160a0850901b1 0x12609780c70141) (w 0x1dca026c8f514d1 0x232029c36103fa 0x57c19a405b8a9a 0x1534203805b006a)) (q (w 0x14a01ac65d0cd2 0x13c67040538a4e 0x2f7c324864b05ce 0x25a44d28b210626) (w 0x1f943f5874713fa 0x13e274865f0fe2 0x138a02dc2050771 0x17601281cd0266))) (q (q (w 0x9c2db844f0b65 0x2a1418a864d0c92 0x47c08e894b13fa 0x2f94588874d0ea2) (w 0x94c33081f314d2 0x32fc1268024804f 0x17e00380e3042a 0x18e042808b0049)) (q (w 0x19600381c50d75 0x59a037c00702c1 0x1c0c04071800e 0x1de003819480e7) (w 0x42a03dc007034d 0x1c0da407d800e 0x21600381b68107 0x74a043c0070389)))) (q (q (q (w 0x1c0ed4089800e 0x23e00380ec8117 0x28ea04dc00703bd 0x1c0f1409d800e) (w 0x28e003812a8143 0x562053c00703e1 0x1c1d340ab800e 0x2c6003813a815b)) (q (w 0x39a059c0070475 0x1c11e40c5800e 0x32e0038182818f 0xfa06bc007047d) (w 0x1c12f403f800e 0x386003824a81bf 0x932073c007038d 0x1c12d40e9800e))) (q (q (w 0x3c6003826e81db 0xac2079c0070539 0x1c15a40f9800e 0x3f600382e081f7) (w 0x36a080c00705d5 0x1c06040db800e 0x41e00382ec8183 0xbca085c0070261)) (q (w 0x1c17a410f800e 0x45e00382f88227 0x41208dc0070605 0x1c10d4105800e) (w 0x49600381b2823b 0x592095c0070325 0x1c071412d800e 0x436003810c81c7))))) (q (q (q (q (w 0x58a098c0070375 0x1c0f44133800e 0x4260038108826f 0x15a09cc00707d1) (w 0x1c00f4057800e 0x4ee00383dc803f 0x2420a5c0070339 0x1c0084091800e)) (q (w 0x1e003804a8023 0xdba025c1ef0771 0x26cc5c74115822a 0x904185414d8b76) (w 0x183c2078335029a 0x14a428b86610c22 0x4640f58be482a3 0x556086802482a7))) (q (q (w 0x24fa098c13101d5 0x13f20acc4b5164e 0x153c28c84b702f2 0xcbc387415b8cde) (w 0x2f940a7874c82bf 0x474406414f8732 0x234c00581491766 0x232c35b865d0c06)) (q (w 0xf2a005c82d000a 0x2bcc14f8759186e 0x2e5c318842913a2 0x2a143e7821d04aa) (w 0x15444fe83330bea 0x1d4c320866f0ce2 0x484667874d0ea2 0x476301865d0e1e)))) (q (q (q (w 0x6606684970031 0x4bc06280e3001d 0x143c4df85aa801f 0x3e406381390462) (w 0x3364a080e3010e 0x862007c209001d 0x1a401a8113019a 0xd60f983b509d2)) (q (w 0x31ba063c34f018d 0x3602066c79d0c86 0x1dba09cc91d034a 0x3764321879d131e) (w 0x300c6c78a930b0e 0x1d1c01941498a42 0x32043d3879d131e 0x274a017c4e9005e))) (q (q (w 0x37643a78a451326 0x18440a4802f0732 0x13a457b825300d2 0x161a017c521076a) (w 0xce2748a93019a 0x192c25c88470e65 0x10442668c5b0472 0x24e43fb899312aa)) (q (w 0x402034c669076a 0x49409d8bd302ea 0x52608584e4819b 0x9207ec12501fa) (w 0x552092c0fb0142 0x31c5804105820a 0xce2a68032818f 0x32c08980531045)))))) (q (q (q (q (q (w 0x1bb42444155825a 0x2fc41286c10362 0xd5457b860f0b3a 0x4f419a877f06be) (w 0xc4a0b0c8390cd2 0x137c08883c507b6 0x10a0b1c25309c2 0x196425d80770922)) (q (w 0x26ac082802502c6 0x343c3b74043818a 0x1fdc173842302f6 0x15a449b873307f6) (w 0x70402185430ade 0xd7c395870702c2 0x20e40cc834f06aa 0x94c32f883d0baa))) (q (q (w 0x183c334813d0b3a 0x14065883715ee 0x12a433d81228087 0x3443f280c500c6) (w 0x10c3b98687017e 0x27441b85d50cd2 0xc4fb883d0226 0x14095812d0196)) (q (w 0x10c28286648087 0x94c02640438d2a 0x3e443b88d10462 0x20f4096800f01da) (w 0x10c35a89150196 0x32c061400f800a 0x140a021c12d02aa 0x940e6815d0396)))) (q (q (q (w 0x58c32c803f00e6 0x1bc2fe40bf8212 0x1f401f807b17c6 0x33c25d805080f7) (w 0x1ec01283c300ba 0x42405f84d31ac6 0x21dc2a68d8f069e 0x216c0fe859d0d2a)) (q (w 0x94c065883d022e 0x1433285d5122a 0x48c5ef8b6280a3 0x2c443a6806712d2) (w 0x83c211881d0732 0x2bdc52d80510092 0x23ac34a86bb04a6 0x1448a865d1236))) (q (q (w 0x20f408b885b03fa 0x10c33285d50196 0x2abc1224049801e 0x14603e81cf0112) (w 0x4ec07380cd0162 0x1760418135000e 0x20f408b804911a2 0x19942ea86bb0196)) (q (w 0x3e34a800f0086 0x10e5f28cad19e1 0x231c024c13501e1 0x17c40982050086) (w 0x2142021c69501c6 0x4a4480804300a6 0x32c419812d0d6a 0x1400788f911fe))))) (q (q (q (q (w 0x1a42fb801c801f 0x19a45b6853d18b6 0x40c4fb8113009e 0x18441da883907c2) (w 0x1ad412983650c1e 0x20b441e8837003b 0x4ac09680cb0006 0x2012021c00f000a)) (q (w 0x177401a8ccd198a 0x6641298cb500b6 0x4a402f81a901c6 0x175c35a81130cd2) (w 0x51c1f08005015a 0x13a41da8138806b 0x17c0028035102e 0x331201ac3e10252))) (q (q (w 0x219a027c0e30412 0x13a428f88cb01ea 0x175c35a8113006a 0x51c1f08005015a) (w 0x1a540718049009e 0x20dc0d4801c806b 0x6200ec0cb000a 0x20040df80a5114a)) (q (w 0x9a402a806100b2 0x2cc6c0837b0316 0x1d942a1808f0202 0x31c57d8825024e) (w 0x40c4fb811301ea 0x20dc32e83b507c2 0x24441686b5000a 0xd4065883d003a)))) (q (q (q (w 0x9200cc00f0086 0x200c6668c8b01d2 0xed407a81391086 0x19a4373885509d2) (w 0x4d43fb8158803b 0xf04094801c806b 0x2b42eb86b50226 0x760a383e1000a)) (q (w 0x9a2017c65d005d 0x3c4029c0b3174e 0xcc02ac1270202 0x1974290802f105a) (w 0x6a441c88371046 0x7434a80cb1b1a 0x1400780430032 0x17c0258814801f))) (q (q (w 0x232447b812904a6 0x13c02485d510de 0x1a54056812d01c6 0x1400789051216) (w 0x205406883208033 0x323c098401d906a 0x28d420280d3020a 0x175425480631856)) (q (w 0x1da017c20b018a 0x1394711813f020a 0x28cc32582908067 0xd3c01940438cd2) (w 0x1a41e285430086 0x33745b684af0462 0xbc47b807f076a 0x5440a9886f003a))))))))) (q (q (q (q (q (q (q (w 0x236c000866906ca 0x20d432e890b120e 0x4ac46482530032 0x12e002800f120a) (w 0x12c02cc6b51219 0x2842025c00f1216 0x23dc1da80c70e32 0x5440a9886f005e)) (q (w 0x236c0008365003a 0x6441a890b120e 0x14007890504a6 0x76007890b00b2) (w 0x1fc12480ef0201 0xd546908378805f 0x14a428b8d6f081e 0x7c0178b1080b7))) (q (q (w 0xbe56388f700fe 0x20d4025801d1192 0x66007890b0032 0x232200ec2530085) (w 0x740638291006a 0xd8447b852d076a 0x1ad406085d50cd2 0x242c00080ad025a)) (q (w 0x644298005120a 0x17dc19c4001801e 0x1dcc0a683651b1e 0x94c3348361153a) (w 0x241c46d8059003b 0x214c00289051216 0x441a801901ca 0x4ac0174019801e)))) (q (q (q (w 0x441a80191192 0x20da000c00f1216 0x188405d400f817a 0x5bc1f384df079e) (w 0x1bc01b82d901d6 0x9ac01280e1042a 0x3e407d8659010a 0x37c02b838b022e)) (q (w 0x13c2eb86bb00ca 0x3c056812d01c6 0x18a400286950622 0xdc440640198002) (w 0x45c465854d042a 0x13c2eb804910ce 0x1434a80ad01c6 0x1b7c040402f8c52))) (q (q (w 0x9cc3a5837317ba 0x1c5c3d487c9190e 0x9242f783331512 0x11c118810116b6) (w 0x2840928071093a 0x20c03a8113010e 0x20dc416859d0c06 0x642da809d005e)) (q (w 0x431480050352 0x1f40b740198196 0x2d4c03681cd07f2 0x21c42a1802f825e) (w 0x79405e8041028a 0x2b409685d7022e 0xd63148005001e 0xd4c127815b13a1))))) (q (q (q (q (w 0x1fdc222847906ba 0x20bc0f68b931512 0xc6c433854d1942 0x150c1d940379096) (w 0x10609a80cd0202 0x7ec1e2854316a5 0x1f4c4fe89971852 0x83c4068bdd0f92)) (q (w 0x79430185b5006e 0x45c020831b1096 0x18a400280ad0bae 0xd404e81a90032) (w 0x24ec02a40378002 0x1434a8037105a 0x401a809d0032 0x2c4028830c8033))) (q (q (w 0x4ec02486bb01fa 0x232c0418135000e 0xd404e8019106e 0x431480050d2a) (w 0x1042eb40198196 0x4ac3148005015a 0x4740a5886e806b 0x232400f8035106a)) (q (w 0x241c46d8001017a 0x60028019120a 0x66099815d09c9 0xd600086b70225) (w 0x45a01bc6b90001 0x2b409685d7071a 0xd40008037000a 0xd435c883c806b)))) (q (q (q (w 0x17dc0c440358002 0x5444aa87ff0d06 0x2e3c65a873f0e8e 0xc33480010aee) (w 0x10608c82a30622 0x16c01884c70079 0x1d4435f80790a52 0x157c0224031966a)) (q (w 0x1974020403d841a 0x1060f586690132 0x954046874b0061 0x1d3c58883551282) (w 0x1e452d86111392 0x15dc40e81210e1e 0x167432e891b11d6 0x19a404c8005122a))) (q (q (w 0x24294851703d6 0xdc00080350d6e 0xd544e481208063 0xc441d8543011a) (w 0x23ac28785170a52 0x7ac33480990cba 0x104468810f0bae 0x246c48a86b70012)) (q (w 0xdc0028001006a 0x914557808e8063 0xd3c055808b093a 0x10446880310ee6) (w 0x246c34a86b70012 0xd40f58005122a 0xc601b88770002 0x216c35b8d2d0011)))))) (q (q (q (q (q (w 0xd443b81eb0062 0x2f22018c0370002 0x4dc006803f0cc6 0x1964106855f0192) (w 0x2ffc47f400d8976 0x1a5400a834f001a 0x94c00086b70012 0x36002891511a2)) (q (w 0x11a453284db057d 0x24c05c80b5004a 0x7fc40e80f7012a 0x18040a884bb001a) (w 0x1a544688af702c6 0x246c47580350aee 0x1b400289150b3a 0x157c35b8009041a))) (q (q (w 0x3601b80010062 0x3401e85d7021d 0xc40008037000a 0x26c029832c801b) (w 0x2344041812b0282 0x7d435b8009003a 0x15dc018800d10b6 0x246c4758035028e)) (q (w 0xdc0008005122a 0x340058000801b 0x5605e800c8017 0x3400a8bb512b5) (w 0x740058866803b 0x18a408b8211042e 0x3040968005001a 0x2b42eb80010d6e)))) (q (q (q (w 0x2e002800d0c52 0x34005800f1059 0x91400c400b800a 0x1f40858aaf0b26) (w 0x4ec0248021061a 0x1434a8135000e 0x3e000812b0106 0xcb40a1831d0515)) (q (w 0x180c2f18b950492 0x2400788370cba 0x2c041812b0d6e 0x2e0068001000a) (w 0xdba007c0dd0001 0x197c08c80991926 0x232c011894b150a 0x1c3c054874d0ea2))) (q (q (w 0x66006866903d6 0x1cfc38c8c9301fd 0x182c3048727064a 0x256c1c7802306be) (w 0x17b4223865f002a 0x8c40194015801a 0x2d6c42583c5069e 0xac2e3828b0abe)) (q (w 0x5446588670c06 0x3400180190bda 0x2c0078001000a 0x14e40148c26802b) (w 0x1d4c46f89550f9e 0x111c38785a10e9e 0x35ba00cc00d0bda 0x744016821d089a))))) (q (q (q (q (w 0x16742e385e304ca 0x2642f684470cba 0x16d4334801f001a 0x7600780150622) (w 0xf43468c3f09c9 0x74438855f0282 0xf842f680990032 0x7c08785b50bae)) (q (w 0x3c33480150622 0x343148001000a 0x98c04b40018016 0x2d8468b89d08017) (w 0x8cc4aa86050c0e 0x37e43e58187169a 0x29742ce82530cc2 0x20e441688370bda))) (q (q (w 0x2bca006c47f0352 0x30c411c8639022a 0x314414080b715aa 0x1d344a5851f0bda) (w 0x1d544cb874f12aa 0x1f2c52e400f94d2 0x1bac61d8c26802b 0x1f3c0578b611862)) (q (w 0x1d4c4a08955150a 0x16742f6874f0ea2 0x7629688988033 0x6603f80190e1d) (w 0x94c1eb816901a9 0x122010c00114d2 0x8446a81350292 0x7f41b087c70a86)))) (q (q (q (w 0x754410805f10be 0x1d943ce87b71b02 0x4a4063874f0e7e 0x1f8c563890311b2) (w 0x210435a812d1256 0x23cc49180cb0be6 0x8600080051232 0x401086b9121d)) (q (w 0x150c4ed81fa8043 0x217c68a8821005e 0x9c43d804f041e 0xf84494891911e6) (w 0x2b42eb811703ca 0x2104010812d000a 0xa6000890f0196 0x45c014805d11a9))) (q (q (w 0x4b405685d70d76 0x1448780cb1082 0x217a014c0010042 0x45c0f28217003a) (w 0x2b400485d70bda 0x24a400286b7025a 0x21ea00ec0010042 0x36640ab402d82be)) (q (w 0x20841098039013e 0x3640888be503fe 0x217c012820d0a12 0x21ec015850700da) (w 0x23cc35b815f0012 0x7442080211252 0x246446a82530052 0xc60008903000a))))))) (q (q (q (q (q (w 0x2354129855f0059 0xc5c06e402d8002 0xc41da8a110e32 0x246446a8253005a) (w 0x21040108929000a 0xb60008029003a 0x1cc118834f0015 0x4ac00f8083014e)) (q (w 0x28c122808a8017 0x50c06b80b3155e 0xf40058105021a 0x175c004802b10be) (w 0xb4095810f0d6e 0x24a4014801d1082 0x1447989190042 0x32c41940018002))) (q (q (w 0x1abc000400991ee 0x58c1188106803b 0x52010c253009a 0x201443b84850236) (w 0x30407182150042 0xbc08b80010d56 0x4b405680050bae 0xc3c42140158b3a)) (q (w 0xf8400a802710ee 0x175c017811703ca 0x30428f80ad000a 0x56000812d0d56) (w 0x29a41dd82710e9d 0x8c4388915001e 0x1aac060851f002a 0xbc08b81e50002)))) (q (q (q (w 0x4b405680050bae 0x540a78904802b 0x742eb811703ca 0x5609680ad000a) (w 0x85408d80171019 0x2fa444c884b01c6 0x5446488d1147a 0x435580c10006)) (q (w 0x2b42eb811703ca 0x5600e812d000a 0x17b466a889919a1 0x5e28f81e510ee) (w 0x9c011800f1229 0x3e0f28005002e 0x181c4ff87d70649 0x1d3c11c82330c0a))) (q (q (w 0x1c745a6811f0e9a 0x19841298be50732 0x241443785ed0b3a 0x1400789071216) (w 0x37d4425400f83ca 0x2fa466a8899090a 0x3c46488d1147a 0x150c2b8803b0846)) (q (w 0xf8408b81e5002a 0x2b435585d70182 0x740008005025a 0xefc009400f8006) (w 0x27c0088c731b32 0x53c0f280d100c6 0x4603689ad020a 0x4441180e51131))))) (q (q (q (q (w 0x27dc2f6871d0462 0x209400d86ab0226 0x32c41e8837004e 0x8c40084013800a) (w 0x17b4015871d10a6 0x1b401286ab0dee 0x94c0af886f135a 0x4c4858835120a)) (q (w 0x32c4164011800a 0x9c41240139192 0x21ba00ac0cb106e 0x5441a890502a6) (w 0x2400280110ae2 0x4c001801d0002 0x1aac0894003801e 0x14065883d001a))) (q (q (w 0x335c31582da8013 0x25044fe8aa31c36 0x9dc38c87170e3e 0x20d4482807f04a6) (w 0x1400980091216 0x74000800f0006 0x1c35380cc8007 0x35a003c06b026a)) (q (w 0x3cc004c27f0d4e 0xda406d88991066 0x20f441b89f70bda 0x20c00280cb0226) (w 0x1c355812b003e 0x23dc0048104801b 0xac00c800b10a6 0x20d448286f710de)))) (q (w 0x1400688db1216 0x20c09589910d56 0x400e8003000e 0x10d62) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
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
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2751070 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3895,(R u1 Z6 1),(R u1 Z6 1)⟩,Z795,(R Z1868 u108 108),Z2806⟩,⟨⟨Z163,Z3985,Z163,Z163⟩,(R u21 Z1052 21),Z2029,Z3167⟩,⟨⟨Z486,Z4112,Z486,Z486⟩,(R (R Z1314 u28 28) u58 58),(R u101 Z2311 101),Z3437⟩,⟨Z645,Z1596,Z2450,Z3707⟩⟩,⟨⟨⟨Z35,Z3917,Z35,Z35⟩,(R u21 (R u1 Z836 1) 21),(R u101 (R Z1904 u69 69) 101),Z2853⟩,⟨⟨Z285,Z4009,Z285,Z285⟩,(R u21 Z1085 21),Z2052,(R u128 Z3240 128)⟩,⟨⟨(R Z534 u43 43),Z4159,(R Z534 u43 43),(R Z534 u43 43)⟩,Z1372,(R u42 Z2342 42),Z3515⟩,⟨Z698,(R u37 (R u1 Z1672 1) 37),(R u50 Z2551 50),Z3761⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3939,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z930 u84 84),(R u101 Z1941 101),(R u57 Z2923 57)⟩,⟨⟨Z353,Z4049,Z353,Z353⟩,(R u85 Z1158 85),(R u42 Z2122 42),Z3319⟩,⟨(R u107 Z557 107),(R u21 Z1456 21),(R Z2378 u106 106),Z3575⟩,⟨Z724,(R (R Z1762 u106 106) u114 114),Z2636,Z3820⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3961,(R u65 Z130 65),(R u65 Z130 65)⟩,Z981,(R u101 Z1997 101),(R u57 Z3014 57)⟩,⟨⟨(R u65 Z446 65),Z4090,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u57 Z1242 57),(R (R (R u107 Z2219 107) u108 108) u123 123),Z3359⟩,⟨Z596,(R u32 Z1516 32),Z2416,Z3651⟩,⟨Z775,Z1818,(R u37 (R u21 Z2720 21) 37),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3899,(R u1 Z16 1),(R u1 Z16 1)⟩,Z804,(R u37 Z1878 37),Z2814⟩,⟨⟨Z178,Z3991,Z178,Z178⟩,(R u85 Z1062 85),Z2034,(R Z3183 u58 58)⟩,⟨⟨Z497,Z4136,Z497,Z497⟩,(R Z1337 u122 122),(R u101 Z2320 101),Z3454⟩,⟨Z651,(R Z1601 u96 96),(R Z2459 u64 64),Z3713⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3921,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 (R u65 Z862 65) 85),(R u37 Z1908 37),Z2859⟩,⟨⟨Z289,Z4015,Z289,Z289⟩,(R u85 Z1108 85),Z2056,(R Z3263 u123 123)⟩,⟨⟨(R u107 Z542 107),Z4164,(R u107 Z542 107),(R u107 Z542 107)⟩,(R Z1389 u123 123),(R u42 Z2346 42),Z3522⟩,⟨Z704,(R u101 (R u65 Z1698 65) 101),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3775⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3944,(R u1 Z90 1),(R u1 Z90 1)⟩,Z936,(R u37 Z1961 37),(R u57 Z2927 57)⟩,⟨⟨Z400,Z4056,Z400,Z400⟩,(R u85 Z1168 85),(R u42 Z2132 42),Z3323⟩,⟨Z566,(R u85 Z1490 85),Z2390,Z3602⟩,⟨(R Z749 u31 31),Z1775,(R Z2644 u123 123),Z3826⟩⟩,⟨⟨⟨Z148,Z3967,Z148,Z148⟩,(R Z985 u84 84),Z2009,(R u57 Z3106 57)⟩,⟨⟨Z459,Z4094,Z459,Z459⟩,(R u121 Z1265 121),(R u42 Z2234 42),Z3394⟩,⟨Z612,Z1533,(R u107 Z2421 107),Z3656⟩,⟨Z782,(R Z1841 u52 52),(R u101 (R u85 Z2746 85) 101),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3905,(R u65 Z22 65),(R u65 Z22 65)⟩,Z810,(R u101 Z1889 101),Z2824⟩,⟨⟨(R Z188 u84 84),Z3999,(R Z188 u84 84),(R Z188 u84 84)⟩,(R u85 Z1068 85),Z2044,(R u128 Z3188 128)⟩,⟨⟨Z512,Z4148,Z512,Z512⟩,Z1341,(R u42 Z2330 42),Z3467⟩,⟨(R Z666 u69 69),(R u32 (R (R (R Z1627 u24 24) u28 28) u31 31) 32),(R u128 Z2469 128),Z3735⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3927,(R u1 Z45 1),(R u1 Z45 1)⟩,Z883,(R u37 Z1913 37),(R (R (R Z2884 u24 24) u52 52) u64 64)⟩,⟨⟨Z331,Z4037,Z331,Z331⟩,(R u85 Z1112 85),Z2061,(R u128 (R u124 Z3296 124) 128)⟩,⟨Z546,(R Z1393 u123 123),Z2359,Z3563⟩,⟨Z711,(R u42 Z1723 42),(R Z2615 u52 52),Z3782⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3949,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u20 Z944 20),(R u37 Z1972 37),(R u121 Z2940 121)⟩,⟨⟨Z404,Z4061,Z404,Z404⟩,Z1180,(R (R u42 Z2141 42) u58 58),Z3331⟩,⟨Z583,(R u32 Z1501 32),Z2402,Z3616⟩,⟨Z762,Z1797,Z2679,Z3830⟩⟩,⟨⟨⟨Z154,Z3974,Z154,Z154⟩,(R (R (R (R u20 Z1011 20) u24 24) u28 28) u52 52),Z2019,(R u57 Z3118 57)⟩,⟨⟨Z471,Z4100,Z471,Z471⟩,(R u121 Z1277 121),(R (R Z2248 u43 43) u60 60),Z3415⟩,⟨(R Z616 u108 108),Z1545,(R u107 Z2427 107),Z3663⟩,⟨Z786,Z1847,(R u50 Z2766 50),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3912,(R u65 Z27 65),(R u65 Z27 65)⟩,Z818,(R u101 Z1895 101),Z2837⟩,⟨⟨Z247,Z4005,Z247,Z247⟩,Z1076,Z2048,(R (R Z3233 u31 31) u64 64)⟩,⟨⟨Z518,Z4153,Z518,Z518⟩,(R Z1365 u28 28),(R u42 Z2336 42),Z3509⟩,⟨Z671,(R (R u32 (R (R (R Z1631 u24 24) u28 28) u31 31) 32) u64 64),(R Z2483 u108 108),Z3756⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3934,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u50 (R u20 Z899 20) 50),(R u101 Z1934 101),(R u57 Z2919 57)⟩,⟨⟨Z344,Z4044,Z344,Z344⟩,(R u21 Z1142 21),(R u57 (R u42 Z2074 42) 57),(R u128 (R u124 Z3307 124) 128)⟩,⟨(R u107 Z551 107),(R u124 Z1436 124),Z2371,Z3569⟩,⟨Z719,(R u50 Z1728 50),(R Z2619 u52 52),Z3787⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3956,(R u65 Z126 65),(R u65 Z126 65)⟩,Z956,(R u101 Z1987 101),(R u121 Z2944 121)⟩,⟨⟨(R u65 Z434 65),Z4080,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1233 u84 84) u96 96),(R u107 Z2209 107),Z3339⟩,⟨(R Z590 u28 28),(R u32 Z1512 32),Z2411,Z3620⟩,⟨Z771,(R u107 Z1808 107),Z2700,Z3835⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3979,(R u20 Z158 20),(R u20 Z158 20)⟩,(R (R (R (R u20 Z1015 20) u24 24) u28 28) u52 52),Z2025,(R u121 Z3143 121)⟩,⟨⟨(R u42 Z475 42),Z4107,(R u42 Z475 42),(R u42 Z475 42)⟩,(R (R Z1310 u28 28) u58 58),(R u37 Z2284 37),Z3432⟩,⟨Z622,(R Z1550 u96 96),Z2437,Z3670⟩,⟨(R u32 Z791 32),Z1854,(R u50 Z2771 50),Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3896,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u32 Z796 32),(R Z1869 u108 108),Z2811⟩,⟨⟨Z172,Z3986,Z172,Z172⟩,(R u21 (R Z1059 u5 5) 21),Z2030,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z488,Z4113,Z488,Z488⟩,Z1316,(R u101 Z2313 101),Z3439⟩,⟨Z647,Z1597,(R Z2456 u64 64),Z3708⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3918,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u21 (R u1 Z842 1) 21),Z1905,Z2854⟩,⟨⟨Z286,Z4010,Z286,Z286⟩,(R Z1102 u24 24),Z2053,(R u128 Z3241 128)⟩,⟨⟨(R Z538 u43 43),Z4160,(R Z538 u43 43),(R Z538 u43 43)⟩,Z1375,Z2343,Z3517⟩,⟨Z699,(R u37 (R u1 Z1677 1) 37),(R u50 Z2560 50),Z3762⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3940,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z931 u84 84) u114 114),Z1957,(R u57 Z2924 57)⟩,⟨⟨(R Z379 u24 24),Z4051,(R Z379 u24 24),(R Z379 u24 24)⟩,(R u85 Z1159 85),(R u42 Z2126 42),Z3320⟩,⟨(R u107 Z558 107),(R u85 Z1475 85),Z2382,Z3577⟩,⟨(R Z745 u31 31),(R (R Z1763 u106 106) u114 114),Z2639,Z3821⟩⟩,⟨⟨⟨Z139,Z3962,Z139,Z139⟩,Z982,(R u101 Z1998 101),(R u128 (R u124 Z3096 124) 128)⟩,⟨⟨(R u65 Z449 65),Z4091,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u57 Z1245 57),(R (R (R u107 Z2220 107) u108 108) u123 123),Z3372⟩,⟨Z597,Z1519,Z2417,Z3652⟩,⟨Z776,Z1836,(R u101 (R u85 Z2736 85) 101),Z3868⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3901,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z805,(R u37 Z1879 37),Z2815⟩,⟨⟨Z180,Z3992,Z180,Z180⟩,(R u85 Z1064 85),Z2035,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z499,Z4137,Z499,Z499⟩,(R Z1338 u122 122),(R u101 Z2322 101),Z3458⟩,⟨Z654,(R Z1602 u96 96),(R Z2460 u64 64),Z3715⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3923,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 (R u65 Z868 65) 85),(R u37 Z1910 37),Z2862⟩,⟨⟨Z291,Z4016,Z291,Z291⟩,(R u85 Z1109 85),Z2057,(R u128 (R u124 Z3291 124) 128)⟩,⟨⟨Z543,Z4167,Z543,Z543⟩,(R Z1390 u123 123),(R u42 Z2347 42),Z3524⟩,⟨Z708,(R u101 (R u65 Z1703 65) 101),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3776⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3945,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u20 Z941 20),(R u37 Z1962 37),(R u57 Z2928 57)⟩,⟨⟨Z401,Z4058,Z401,Z401⟩,(R u85 Z1169 85),(R u42 Z2135 42),Z3325⟩,⟨Z567,(R u85 Z1493 85),Z2391,Z3613⟩,⟨Z754,(R Z1787 u43 43),(R Z2645 u123 123),Z3827⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3968,(R u20 Z149 20),(R u20 Z149 20)⟩,(R Z986 u84 84),Z2011,(R u57 Z3111 57)⟩,⟨⟨Z462,Z4095,Z462,Z462⟩,(R u121 Z1268 121),(R u42 Z2236 42),Z3395⟩,⟨(R Z613 u108 108),Z1536,Z2424,Z3658⟩,⟨(R u32 Z783 32),(R Z1842 u52 52),Z2753,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3906,(R u65 Z23 65),(R u65 Z23 65)⟩,Z812,(R u101 Z1890 101),Z2826⟩,⟨⟨(R Z190 u84 84),Z4000,(R Z190 u84 84),(R Z190 u84 84)⟩,(R u85 Z1069 85),Z2045,(R Z3209 u122 122)⟩,⟨⟨Z513,Z4149,Z513,Z513⟩,(R (R Z1362 u28 28) u31 31),Z2332,Z3470⟩,⟨(R Z668 u69 69),(R (R u32 (R (R (R Z1628 u24 24) u28 28) u31 31) 32) u64 64),(R u128 Z2471 128),Z3742⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3928,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u50 (R u20 Z896 20) 50),(R u37 Z1915 37),(R (R (R Z2885 u24 24) u52 52) u64 64)⟩,⟨⟨Z334,Z4038,Z334,Z334⟩,Z1128,Z2062,(R u128 Z3298 128)⟩,⟨(R u107 Z547 107),Z1423,Z2365,Z3564⟩,⟨Z712,(R u50 Z1724 50),(R Z2616 u52 52),Z3783⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3952,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u20 Z945 20),(R u37 Z1974 37),(R u121 Z2941 121)⟩,⟨⟨Z405,Z4063,Z405,Z405⟩,Z1218,(R (R u42 Z2142 42) u58 58),Z3333⟩,⟨(R Z586 u28 28),(R u32 Z1503 32),(R Z2404 u43 43),Z3617⟩,⟨Z763,(R u107 Z1799 107),(R u124 Z2681 124),Z3831⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3975,(R u20 Z155 20),(R u20 Z155 20)⟩,(R (R (R u20 Z1012 20) u24 24) u52 52),Z2020,(R u121 Z3132 121)⟩,⟨⟨(R u42 Z472 42),Z4101,(R u42 Z472 42),(R u42 Z472 42)⟩,Z1282,Z2276,Z3425⟩,⟨(R Z617 u108 108),Z1546,Z2428,Z3665⟩,⟨(R u32 Z787 32),Z1848,Z2767,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3913,(R u65 Z31 65),(R u65 Z31 65)⟩,Z821,(R u101 Z1896 101),Z2838⟩,⟨⟨(R Z270 u5 5),Z4006,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1081 21),Z2049,(R (R Z3234 u31 31) u64 64)⟩,⟨⟨Z520,Z4154,Z520,Z520⟩,(R (R Z1366 u28 28) u31 31),Z2339,Z3510⟩,⟨Z687,(R (R u32 (R (R Z1632 u24 24) u28 28) 32) u64 64),Z2488,Z3758⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3935,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u50 Z901 50),(R u101 Z1935 101),(R u57 Z2920 57)⟩,⟨⟨(R Z348 u69 69),Z4045,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u21 Z1145 21),(R u121 (R u107 Z2102 107) 121),(R u128 (R Z3314 u96 96) 128)⟩,⟨(R u107 Z554 107),(R (R Z1441 u84 84) u96 96),Z2375,Z3570⟩,⟨Z720,(R u50 (R u42 Z1729 42) 50),Z2620,Z3789⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3957,(R u65 Z127 65),(R u65 Z127 65)⟩,Z962,(R u101 Z1988 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u65 Z437 65),Z4085,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1234 u84 84) u96 96),(R u107 Z2211 107),Z3341⟩,⟨(R Z591 u28 28),(R u32 Z1513 32),(R u107 Z2413 107),Z3644⟩,⟨Z772,(R u107 Z1809 107),(R u37 (R u21 Z2710 21) 37),Z3837⟩⟩,⟨⟨⟨Z159,Z3980,Z159,Z159⟩,(R u21 Z1045 21),Z2026,(R u121 Z3144 121)⟩,⟨⟨(R u42 Z478 42),Z4108,(R u42 Z478 42),(R u42 Z478 42)⟩,(R (R Z1311 u28 28) u58 58),(R u37 Z2290 37),Z3433⟩,⟨(R Z639 u5 5),Z1591,Z2439,Z3689⟩,⟨Z792,Z1856,Z2799,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3897,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u32 Z797 32),(R Z1870 u108 108),Z2812⟩,⟨⟨Z174,Z3989,Z174,Z174⟩,(R u85 Z1060 85),Z2031,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z491,Z4134,Z491,Z491⟩,Z1325,(R u101 Z2316 101),Z3446⟩,⟨Z648,Z1598,Z2457,Z3710⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3919,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 (R u1 Z847 1) 21),(R u37 Z1906 37),Z2855⟩,⟨⟨Z287,Z4013,Z287,Z287⟩,(R u85 Z1103 85),Z2054,(R u128 Z3245 128)⟩,⟨⟨Z539,Z4161,Z539,Z539⟩,Z1378,Z2344,Z3519⟩,⟨Z700,(R u37 (R u1 Z1678 1) 37),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3763⟩⟩,⟨⟨⟨Z87,Z3941,Z87,Z87⟩,(R (R Z932 u84 84) u114 114),(R u37 Z1959 37),(R u57 Z2925 57)⟩,⟨⟨Z388,Z4052,Z388,Z388⟩,(R u85 Z1166 85),(R u42 Z2128 42),Z3321⟩,⟨Z559,(R u85 Z1481 85),Z2385,Z3578⟩,⟨(R Z747 u31 31),Z1765,(R Z2641 u123 123),Z3823⟩⟩,⟨⟨⟨Z141,Z3964,Z141,Z141⟩,(R Z983 u84 84),(R u101 Z1999 101),(R u124 (R (R (R Z3102 u108 108) u122 122) u123 123) 124)⟩,⟨⟨(R u65 Z450 65),Z4092,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u57 Z1248 57),(R (R (R u107 Z2221 107) u108 108) u123 123),Z3375⟩,⟨Z599,Z1525,Z2418,Z3653⟩,⟨Z777,(R Z1839 u52 52),(R u101 (R u85 Z2742 85) 101),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3902,(R u65 Z19 65),(R u65 Z19 65)⟩,Z807,(R u37 Z1882 37),Z2816⟩,⟨⟨Z182,Z3993,Z182,Z182⟩,(R u85 Z1065 85),Z2042,(R u128 Z3186 128)⟩,⟨⟨Z502,Z4139,Z502,Z502⟩,(R Z1339 u122 122),Z2325,Z3460⟩,⟨Z656,(R Z1603 u96 96),(R Z2461 u64 64),Z3726⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3924,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 (R u65 Z873 65) 85),(R u37 Z1911 37),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z292,Z4034,Z292,Z292⟩,(R u85 Z1110 85),Z2058,(R u128 Z3292 128)⟩,⟨Z544,(R Z1391 u123 123),(R u42 Z2348 42),Z3525⟩,⟨Z709,(R u101 (R u65 Z1704 65) 101),Z2594,Z3778⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3947,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u20 Z942 20),(R u37 Z1969 37),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z402,Z4059,Z402,Z402⟩,(R u85 Z1170 85),(R (R u42 Z2138 42) u58 58),Z3327⟩,⟨Z572,Z1496,Z2392,Z3614⟩,⟨Z757,(R Z1791 u43 43),(R Z2646 u123 123),Z3828⟩⟩,⟨⟨⟨Z150,Z3969,Z150,Z150⟩,(R u20 Z992 20),Z2016,(R u57 Z3112 57)⟩,⟨⟨(R u42 Z463 42),Z4096,(R u42 Z463 42),(R u42 Z463 42)⟩,(R u121 Z1271 121),(R u42 Z2238 42),Z3397⟩,⟨(R Z614 u108 108),Z1543,(R u107 Z2425 107),Z3660⟩,⟨Z784,(R Z1843 u52 52),(R u50 Z2764 50),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3909,(R u65 Z25 65),(R u65 Z25 65)⟩,Z814,(R u101 Z1891 101),Z2829⟩,⟨⟨(R Z191 u84 84),Z4003,(R Z191 u84 84),(R Z191 u84 84)⟩,(R u85 Z1073 85),Z2046,Z3211⟩,⟨⟨Z515,Z4150,Z515,Z515⟩,(R (R Z1363 u28 28) u31 31),Z2333,Z3505⟩,⟨(R Z669 u69 69),(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),(R u128 Z2475 128),Z3746⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3931,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u20 Z897 20),(R u101 Z1932 101),(R u128 Z2893 128)⟩,⟨⟨Z335,Z4041,Z335,Z335⟩,Z1129,Z2064,(R u128 (R u124 Z3301 124) 128)⟩,⟨(R u107 Z548 107),(R u124 Z1424 124),Z2369,Z3566⟩,⟨Z714,(R u50 (R u42 Z1726 42) 50),(R Z2617 u52 52),Z3784⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3954,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u20 Z946 20),(R u101 Z1985 101),(R u121 Z2942 121)⟩,⟨⟨(R u1 Z408 1),Z4064,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1224,(R (R u42 Z2143 42) u58 58),Z3335⟩,⟨(R Z588 u28 28),(R u32 Z1504 32),(R Z2408 u43 43),Z3618⟩,⟨Z768,(R u107 Z1800 107),(R u124 Z2690 124),Z3832⟩⟩,⟨⟨⟨Z156,Z3976,Z156,Z156⟩,(R (R (R u20 Z1013 20) u28 28) u52 52),Z2022,(R u121 Z3137 121)⟩,⟨⟨Z473,Z4102,Z473,Z473⟩,Z1288,(R u37 Z2278 37),Z3427⟩,⟨Z618,(R Z1547 u96 96),Z2432,Z3666⟩,⟨(R u32 Z789 32),Z1850,Z2768,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3914,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z827 u96 96),(R u101 Z1898 101),Z2849⟩,⟨⟨(R Z272 u5 5),Z4007,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1082 21),Z2050,(R (R Z3235 u31 31) u64 64)⟩,⟨⟨Z524,Z4155,Z524,Z524⟩,(R Z1367 u31 31),(R u42 Z2340 42),Z3512⟩,⟨Z694,Z1659,(R u57 (R u50 Z2490 50) 57),Z3759⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3936,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u50 Z903 50),(R u101 Z1938 101),(R u57 Z2921 57)⟩,⟨⟨(R Z349 u69 69),Z4046,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1156 85),(R u121 (R u107 Z2106 107) 121),Z3317⟩,⟨Z555,Z1447,(R Z2376 u106 106),Z3572⟩,⟨Z721,(R u50 (R u42 Z1732 42) 50),Z2624,Z3791⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3959,(R u65 Z128 65),(R u65 Z128 65)⟩,Z979,(R u101 Z1995 101),(R u57 Z3010 57)⟩,⟨⟨(R u65 Z440 65),Z4086,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1235,(R u107 Z2214 107),Z3351⟩,⟨Z592,(R u32 Z1514 32),(R u107 Z2414 107),Z3645⟩,⟨Z773,(R u107 Z1811 107),(R u37 (R u21 Z2716 21) 37),Z3854⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3983,(R u20 Z160 20),(R u20 Z160 20)⟩,(R u21 Z1046 21),Z2027,Z3155⟩,⟨⟨(R u42 Z479 42),Z4109,(R u42 Z479 42),(R u42 Z479 42)⟩,(R (R Z1312 u28 28) u58 58),Z2299,Z3434⟩,⟨(R Z643 u5 5),Z1592,Z2442,Z3694⟩,⟨(R u32 Z793 32),(R Z1865 u108 108),(R Z2802 u114 114),Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3898,(R u1 Z15 1),(R u1 Z15 1)⟩,Z799,(R u37 Z1875 37),Z2813⟩,⟨⟨Z176,Z3990,Z176,Z176⟩,(R u85 Z1061 85),Z2033,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z496,Z4135,Z496,Z496⟩,(R Z1336 u122 122),(R u101 Z2317 101),Z3447⟩,⟨Z650,Z1599,(R Z2458 u64 64),Z3712⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3920,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 (R u1 Z849 1) 21),(R u37 Z1907 37),Z2856⟩,⟨⟨Z288,Z4014,Z288,Z288⟩,(R u85 Z1107 85),Z2055,(R u128 Z3247 128)⟩,⟨⟨Z541,Z4163,Z541,Z541⟩,Z1381,Z2345,Z3521⟩,⟨Z701,(R u101 (R u65 Z1692 65) 101),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3764⟩⟩,⟨⟨⟨Z88,Z3942,Z88,Z88⟩,(R (R Z933 u84 84) u114 114),(R u37 Z1960 37),(R u57 Z2926 57)⟩,⟨⟨Z389,Z4053,Z389,Z389⟩,(R u85 Z1167 85),(R u42 Z2130 42),Z3322⟩,⟨Z565,(R u85 Z1487 85),Z2386,Z3579⟩,⟨(R Z748 u31 31),Z1771,(R Z2642 u123 123),Z3825⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3965,(R u20 Z147 20),(R u20 Z147 20)⟩,(R Z984 u84 84),(R u101 Z2000 101),Z3105⟩,⟨⟨Z455,Z4093,Z455,Z455⟩,(R u57 Z1251 57),(R (R u107 Z2222 107) u123 123),Z3384⟩,⟨Z602,Z1532,(R u107 Z2420 107),Z3654⟩,⟨(R u32 Z780 32),Z1840,(R u101 (R u85 Z2745 85) 101),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3904,(R u65 Z21 65),(R u65 Z21 65)⟩,Z808,(R u37 (R Z1888 u5 5) 37),Z2823⟩,⟨⟨Z185,Z3994,Z185,Z185⟩,(R u85 Z1066 85),Z2043,(R u128 Z3187 128)⟩,⟨⟨(R Z507 u106 106),Z4140,(R Z507 u106 106),(R Z507 u106 106)⟩,(R Z1340 u122 122),Z2329,Z3465⟩,⟨Z657,(R Z1604 u96 96),(R u128 Z2464 128),Z3733⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3926,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 (R u65 Z875 65) 85),(R u37 Z1912 37),(R (R (R Z2881 u24 24) u52 52) u64 64)⟩,⟨⟨(R Z323 u5 5),Z4036,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1111 85),Z2060,(R u128 (R u124 Z3295 124) 128)⟩,⟨(R u107 Z545 107),(R Z1392 u123 123),Z2353,Z3534⟩,⟨Z710,Z1712,Z2613,Z3780⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3948,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u20 Z943 20),(R u37 Z1970 37),(R u121 Z2939 121)⟩,⟨⟨Z403,Z4060,Z403,Z403⟩,(R u85 Z1171 85),(R (R u42 Z2140 42) u58 58),Z3328⟩,⟨Z574,Z1500,Z2398,Z3615⟩,⟨Z760,(R u107 Z1796 107),(R u124 Z2678 124),Z3829⟩⟩,⟨⟨⟨(R u20 Z151 20),Z3972,(R u20 Z151 20),(R u20 Z151 20)⟩,(R (R (R u20 Z1010 20) u24 24) u28 28),Z2017,(R u57 Z3117 57)⟩,⟨⟨(R u42 Z469 42),Z4099,(R u42 Z469 42),(R u42 Z469 42)⟩,(R u121 Z1274 121),Z2241,Z3412⟩,⟨(R Z615 u108 108),Z1544,(R u107 Z2426 107),Z3661⟩,⟨(R u32 Z785 32),(R Z1844 u52 52),(R u50 Z2765 50),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3911,(R u65 Z26 65),(R u65 Z26 65)⟩,Z816,(R u101 Z1894 101),Z2832⟩,⟨⟨(R Z192 u84 84),Z4004,(R Z192 u84 84),(R Z192 u84 84)⟩,(R u85 (R Z1075 u69 69) 85),Z2047,(R Z3232 u64 64)⟩,⟨⟨Z517,Z4152,Z517,Z517⟩,(R (R Z1364 u28 28) u31 31),(R u42 Z2335 42),Z3508⟩,⟨(R Z670 u69 69),(R (R u32 (R (R Z1630 u24 24) u31 31) 32) u64 64),(R u128 Z2481 128),Z3752⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3933,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u50 (R u20 Z898 20) 50),(R u101 Z1933 101),Z2908⟩,⟨⟨Z336,Z4043,Z336,Z336⟩,(R u21 Z1141 21),(R u57 (R u42 Z2070 42) 57),(R u128 (R u124 Z3302 124) 128)⟩,⟨Z550,(R u124 Z1430 124),Z2370,Z3568⟩,⟨Z718,(R u42 Z1727 42),(R Z2618 u52 52),Z3786⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3955,(R u65 Z118 65),(R u65 Z118 65)⟩,Z954,(R u101 Z1986 101),(R u121 Z2943 121)⟩,⟨⟨(R u1 Z417 1),Z4079,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1230 u84 84) u96 96),(R u107 Z2207 107),Z3337⟩,⟨(R Z589 u28 28),(R u32 Z1511 32),(R u107 Z2409 107),Z3619⟩,⟨Z770,Z1801,(R (R Z2696 u84 84) u114 114),Z3833⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3977,(R u20 Z157 20),(R u20 Z157 20)⟩,(R (R (R (R u20 Z1014 20) u24 24) u28 28) u52 52),Z2023,(R u121 Z3138 121)⟩,⟨⟨(R u42 Z474 42),Z4105,(R u42 Z474 42),(R u42 Z474 42)⟩,Z1305,(R u37 Z2281 37),Z3430⟩,⟨Z621,(R Z1548 u96 96),Z2435,Z3668⟩,⟨Z790,Z1851,(R u50 Z2770 50),Z3882⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3916,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z830,(R u101 Z1901 101),Z2852⟩,⟨⟨Z284,Z4008,Z284,Z284⟩,(R u21 Z1083 21),Z2051,(R (R Z3236 u31 31) u64 64)⟩,⟨⟨Z529,Z4158,Z529,Z529⟩,Z1369,(R u42 Z2341 42),Z3514⟩,⟨Z697,(R u37 (R u1 Z1666 1) 37),(R Z2537 u114 114),Z3760⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3938,(R u65 Z69 65),(R u65 Z69 65)⟩,Z926,(R u101 Z1940 101),(R u57 Z2922 57)⟩,⟨⟨(R Z352 u69 69),Z4048,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1157 85),(R u121 Z2109 121),Z3318⟩,⟨(R u107 Z556 107),(R u21 Z1452 21),(R Z2377 u106 106),Z3574⟩,⟨Z723,Z1751,Z2630,Z3792⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3960,(R u65 Z129 65),(R u65 Z129 65)⟩,Z980,(R u101 Z1996 101),(R u57 Z3012 57)⟩,⟨⟨(R u65 Z443 65),Z4089,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u57 Z1239 57),(R (R (R u107 Z2217 107) u108 108) u123 123),Z3353⟩,⟨Z594,(R u32 Z1515 32),(R u107 Z2415 107),Z3649⟩,⟨Z774,Z1814,(R u37 (R u21 Z2719 21) 37),Z3861⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3984,(R u20 Z161 20),(R u20 Z161 20)⟩,(R u21 Z1048 21),Z2028,Z3158⟩,⟨⟨Z480,Z4110,Z480,Z480⟩,(R Z1313 u58 58),(R u101 Z2304 101),Z3436⟩,⟨(R Z644 u5 5),Z1595,Z2444,Z3696⟩,⟨(R u32 Z794 32),(R Z1866 u108 108),Z2803,Z3886⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
