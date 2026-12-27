import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2755178 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408225) (lf 57349) (lf 57349)) (lf 123705863905425) (lf 647245) (lf 1144046262788341966)) (node (node (lf 86321394720901) (lf 123154966773776) (lf 86321394720901) (lf 86321394720901)) (lf 4228243471) (lf 132505178579089) (lf 3080313)) (node (node (lf 17044108140563) (lf 1835104) (lf 17044108140563) (lf 17044108140563)) (lf 16711622809) (lf 139103322218715) (lf 3514795)) (node (lf 10478020867438799962132) (lf 12685025441) (lf 8302034753247350751392) (lf 3522869))) (node (node (node (lf 10000343173) (lf 3178861) (lf 10000343173) (lf 10000343173)) (lf 6912598055) (lf 14027432077) (lf 132507192074449)) (node (node (lf 927837191354310790) (lf 136349643374616) (lf 927837191354310790) (lf 927837191354310790)) (lf 7583703087) (lf 14698569875) (lf 17114833147)) (node (node (lf 87421443301523) (lf 138554572243056) (lf 87421443301523) (lf 87421443301523)) (lf 9224227824150620029082) (lf 53332690001999) (lf 3326231)) (node (lf 52231030448159) (lf 1630279) (lf 127008828350631) (lf 3326271))) (node (node (node (lf 11208302727) (lf 3506547) (lf 11208302727) (lf 11208302727)) (lf 1433773) (lf 14966989007) (lf 679987)) (node (node (lf 3422740499) (lf 117658348077086) (lf 3422740499) (lf 3422740499)) (lf 483379) (lf 135804250415255) (lf 1139548160517701820)) (node (lf 1261025489527685128) (lf 139100906021021) (lf 123710025195735) (lf 3211553)) (node (lf 1318945) (lf 118210990497927) (lf 1941613) (lf 3424585))) (node (node (node (lf 40133852274697) (lf 3441021) (lf 40133852274697) (lf 40133852274697)) (lf 11879686309) (lf 53331750395921) (lf 1728691)) (node (node (lf 1677893637) (lf 139650057355316) (lf 1677893637) (lf 1677893637)) (lf 9002857885867424759956) (lf 136904298930329) (lf 1148555360443547838)) (node (lf 10404224882845128286226) (lf 8523341871) (lf 9371954918371161194702) (lf 3195179)) (node (lf 88521357631633) (lf 1477224663142154248) (lf 69826572574799) (lf 3539285)))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 1204357) (lf 1204357)) (lf 3557138469) (lf 1695949) (lf 1974385)) (node (node (lf 112710479093893) (lf 136349106503696) (lf 112710479093893) (lf 112710479093893)) (lf 12819243183) (lf 132506252353681) (lf 1121531563521802424)) (node (node (lf 2080579607) (lf 138553498501216) (lf 2080579607) (lf 2080579607)) (lf 4094124083) (lf 123709890863261) (lf 3326217)) (node (lf 88521223397525) (lf 104466222612640) (lf 1013430876934635680) (lf 3473719))) (node (node (node (lf 11074183301) (lf 3211631) (lf 11074183301) (lf 11074183301)) (lf 3288653861) (lf 15906480269) (lf 132507057660081)) (node (node (lf 82209907429028706310520840) (lf 98966515908636) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 11216124826914795126800) (lf 186922480205844) (lf 17114816699)) (node (node (lf 118207768879239) (lf 139654889193596) (lf 118207768879239) (lf 118207768879239)) (lf 68723570860061) (lf 53332689936415) (lf 3473689)) (node (lf 52231030431759) (lf 56630687899719) (lf 8781695141208057757862) (lf 3195205))) (node (node (node (lf 11208417415) (lf 3424633) (lf 11208417415) (lf 11208417415)) (lf 1417261) (lf 16040714439) (lf 2007267)) (node (node (lf 10403111059) (lf 131951999451166) (lf 10403111059) (lf 10403111059)) (lf 12550824083) (lf 9076798002144061571222) (lf 69827243663455)) (node (lf 88520954912905) (lf 12684992669) (lf 140202833862871) (lf 3195173)) (node (lf 18144022437905) (lf 127008023044231) (lf 1639371844329504812) (lf 3162443))) (node (node (node (lf 84122371432583) (lf 3383707) (lf 84122371432583) (lf 84122371432583)) (lf 11611185293) (lf 62128917192721) (lf 16980549813)) (node (node (lf 3556941829) (lf 126457259802696) (lf 3556941829) (lf 3556941829)) (lf 4228276263) (lf 1117012018962432152) (lf 3162371)) (node (lf 87421711769747) (lf 17114325179) (lf 1843297) (lf 3326251)) (node (lf 10805829785) (lf 128107132035271) (lf 69826438291503) (lf 3473751)))) (node (node (node (node (lf 872488965) (lf 3309923) (lf 872488965) (lf 872488965)) (lf 99517413499013) (lf 1679437) (lf 62129722499121)) (node (node (lf 9961593105864873598982) (lf 86871619387416) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 11745419407) (lf 1728595) (lf 2056315)) (node (node (lf 5838675991) (lf 2031736) (lf 5838675991) (lf 5838675991)) (lf 8254873627) (lf 1008927827197264028) (lf 3522833)) (node (lf 8117288054694580748428) (lf 1613893) (lf 61029808365639) (lf 3522875))) (node (node (node (lf 1105927) (lf 3408241) (lf 1105927) (lf 1105927)) (lf 162730942447652) (lf 7449747535) (lf 1085498367919390896)) (node (node (lf 7674566190327676371080) (lf 1277980) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 16174686381) (lf 52232641372183) (lf 208915598884924)) (node (lf 1253401) (lf 68723570745373) (lf 69825364451359) (lf 3277083)) (node (lf 105014166282391) (lf 56630151012359) (lf 136905372803303) (lf 3162439))) (node (node (node (lf 1122313) (lf 3539321) (lf 1122313) (lf 1122313)) (lf 7315267629) (lf 1712209) (lf 2023651)) (node (node (lf 29138736029715) (lf 109963242962996) (lf 29138736029715) (lf 29138736029715)) (lf 29140480991253) (lf 123709622509769) (lf 1720444884832075870)) (node (lf 7969714099905612644488) (lf 139100905971885) (lf 140202833862815) (lf 3326245)) (node (lf 53328528777241) (lf 1035945575865442438) (lf 132507057627309) (lf 3342667))) (node (node (node (lf 110510650499205) (lf 3506559) (lf 110510650499205) (lf 110510650499205)) (lf 8707709976289488437388) (lf 132506252353743) (lf 17114783975)) (node (node (lf 99516339626131) (lf 139651399532616) (lf 99516339626131) (lf 99516339626131)) (lf 170428463464486) (lf 8255168603) (lf 3252619)) (node (lf 120407060603027) (lf 140200551866527) (lf 193520556818464) (lf 3211569)) (node (lf 15100813471) (lf 128107668906181) (lf 140203907735783) (lf 3440987)))) (node (node (node (node (lf 4630618117) (lf 3424615) (lf 4630618117) (lf 4630618117)) (lf 6912598055) (lf 5167947789) (lf 1657386792661942320)) (node (node (lf 113810124972175) (lf 123155503644696) (lf 113810124972175) (lf 113810124972175)) (lf 16040452239) (lf 6107619411) (lf 8523833435)) (node (node (lf 47830836371463) (lf 136354877866086) (lf 47830836371463) (lf 47830836371463)) (lf 16845873339) (lf 1826911) (lf 3277077)) (node (lf 18144022454295) (lf 1459208065542299652) (lf 1612345298024710182) (lf 3309885))) (node (node (node (lf 4764917767) (lf 3539313) (lf 4764917767) (lf 4764917767)) (lf 385069) (lf 7449862223) (lf 1007699)) (node (node (lf 1204243) (lf 138548935098396) (lf 1204243) (lf 1204243)) (lf 1466419) (lf 1540282755446259734) (lf 139104127525053)) (node (lf 18143619751945) (lf 12685107357) (lf 69825364353055) (lf 3522845)) (node (lf 8191210140627843104918) (lf 12027736550504854511622) (lf 136355549880550) (lf 3293511))) (node (node (node (lf 4899020807) (lf 3342715) (lf 4899020807) (lf 4899020807)) (lf 4094009357) (lf 53331750412305) (lf 2056403)) (node (node (lf 15944596496389) (lf 126455917625396) (lf 15944596496389) (lf 15944596496389)) (lf 1387137825643986964) (lf 119311441666201) (lf 14093884496544365527102)) (node (lf 7969822190145161560200) (lf 4228341791) (lf 140202699579599) (lf 3457321)) (node (lf 10625756950164884652056) (lf 44535120453641) (lf 1957999) (lf 3391829))) (node (node (node (lf 900799099506311300) (lf 86871082516496) (lf 900799099506311300) (lf 900799099506311300)) (lf 7449485359) (lf 132505178579145) (lf 3080313)) (node (node (lf 99516339626117) (lf 131955757547606) (lf 99516339626117) (lf 99516339626117)) (lf 1396149972701069334) (lf 14967087323) (lf 3350935)) (node (lf 981886983952621714) (lf 12819308721) (lf 123710025212065) (lf 3391797)) (node (lf 10805813393) (lf 7969930299079227113608) (lf 140203907735727) (lf 3293535))))) (node (node (node (node (node (lf 155655) (lf 3440993) (lf 155655) (lf 155655)) (lf 15100813465) (lf 745549) (lf 1080995317645164718)) (node (node (lf 95117487743109) (lf 1179664) (lf 95117487743109) (lf 95117487743109)) (lf 7449600047) (lf 132506252353737) (lf 136904835801273)) (node (node (lf 1677910035) (lf 126458870415456) (lf 1677910035) (lf 1677910035)) (lf 136351858458776) (lf 123709890977949) (lf 3547567)) (node (lf 10478020867438799962124) (lf 12416589985) (lf 1013431976714764448) (lf 3359031))) (node (node (node (lf 11074084997) (lf 3244397) (lf 11074084997) (lf 11074084997)) (lf 6912532487) (lf 14832738501) (lf 132507192074417)) (node (node (lf 1187857) (lf 138548666662936) (lf 1187857) (lf 1187857)) (lf 3288702993) (lf 5570600981) (lf 16980599003)) (node (node (lf 118207768879251) (lf 139654083887216) (lf 118207768879251) (lf 118207768879251)) (lf 1548349) (lf 69825498701911) (lf 3375385)) (node (lf 34636696870935) (lf 47834058006599) (lf 131407143297191) (lf 3350935))) (node (node (node (lf 13355786375) (lf 3252619) (lf 13355786375) (lf 13355786375)) (lf 1532077) (lf 16040730831) (lf 1666398938913718322)) (node (node (lf 82814444134824463330082835) (lf 123155906297886) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 417811) (lf 122609976533143) (lf 9335178535360133824700)) (node (lf 1261025489527668744) (lf 12685058221) (lf 140202833862875) (lf 3244321)) (node (lf 18144022470681) (lf 127007083520135) (lf 68727060930637) (lf 3457353))) (node (node (node (lf 4899086345) (lf 3506557) (lf 4899086345) (lf 4899086345)) (lf 12685025453) (lf 62128917192777) (lf 9224480056518695862450)) (node (node (lf 3556974613) (lf 117661166649416) (lf 3556974613) (lf 3556974613)) (lf 9002839869819446395028) (lf 136903761928345) (lf 1148555359906676926)) (node (lf 10404368998033204142098) (lf 8523341855) (lf 8265145767599913156766) (lf 3244331)) (node (lf 10805829789) (lf 1477224663142137864) (lf 69826572574767) (lf 3359063)))) (node (node (node (node (lf 1204359) (lf 3539297) (lf 1204359) (lf 1204359)) (lf 3020201989) (lf 1794253) (lf 62129856946257)) (node (node (lf 918828892453707908) (lf 138548129792016) (lf 918828892453707908) (lf 918828892453707908)) (lf 11879702671) (lf 8855446076609906966728) (lf 9187586568371679461560)) (node (node (lf 47830836387863) (lf 139653010145376) (lf 47830836387863) (lf 47830836387863)) (lf 8254890043) (lf 139103322218653) (lf 3244301)) (node (lf 103914654638235) (lf 104466222547104) (lf 23757373539) (lf 3506487))) (node (node (node (lf 13221666949) (lf 3285391) (lf 13221666949) (lf 13221666949)) (lf 2617548809) (lf 8707854109071898083468) (lf 132506789224625)) (node (node (lf 82209907429036952849072140) (lf 109961632350236) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 11879702673) (lf 186922480205844) (lf 2072701)) (node (lf 118208171532435) (lf 33538661785629) (lf 69825498701855) (lf 3490073)) (node (lf 86441664369572614550798358) (lf 47833655336967) (lf 9076843046387410583718) (lf 3227973))) (node (node (node (lf 13355901063) (lf 3449251) (lf 13355901063) (lf 13355901063)) (lf 3288703013) (lf 13893165199) (lf 2007251)) (node (node (lf 12013756563) (lf 136350046027806) (lf 12013756563) (lf 12013756563)) (lf 102266662445202) (lf 9076770979996205891734) (lf 69827243663423)) (node (lf 119307817394325) (lf 16980091053) (lf 123710025162911) (lf 3227941)) (node (lf 53328528793625) (lf 963883583378350214) (lf 1639378441399271468) (lf 3195211))) (node (node (node (lf 110510650499207) (lf 3408255) (lf 110510650499207) (lf 110510650499207)) (lf 15906218149) (lf 101553901283135817486237712) (lf 17114800375)) (node (node (lf 83417800140907063963435012) (lf 131954818023496) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 4228276247) (lf 1117015867454455960) (lf 3187075)) (node (lf 102815008792731) (lf 12819226783) (lf 53332689952801) (lf 3522861)) (node (lf 123705863954585) (lf 114912455614601) (lf 13503521126143398363182) (lf 3490135)))) (node (node (node (node (lf 1409359877) (lf 3342691) (lf 1409359877) (lf 1409359877)) (lf 11544076420) (lf 5436448837) (lf 1657386792662171728)) (node (node (lf 87420906365063) (lf 98966247473176) (lf 87420906365063) (lf 87420906365063)) (lf 16040452263) (lf 712787) (lf 8523849851)) (node (node (lf 2080563219) (lf 2064508) (lf 2080563219) (lf 2080563219)) (lf 94905178124558541550665754) (lf 1135030266232520860) (lf 3358995)) (node (lf 8117414157133615939732) (lf 5167980613) (lf 61029808136231) (lf 3178813))) (node (node (node (lf 1543577607) (lf 3441009) (lf 1543577607) (lf 1543577607)) (lf 162730271342600) (lf 6375989319) (lf 1085498367650955440)) (node (node (lf 7674638256168252850316) (lf 126454307012636) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132503030833297) (lf 1540282755446358086) (lf 1711436586065690684)) (node (lf 18143619768341) (lf 11658617006051033448476) (lf 69825364418639) (lf 3293467)) (node (lf 87421577519247) (lf 56630687883271) (lf 132506789404873) (lf 3211591))) (node (node (node (lf 1140924423) (lf 3187075) (lf 1140924423) (lf 1140924423)) (lf 4094009381) (lf 53331750412361) (lf 2023635)) (node (node (lf 1677893651) (lf 117659824472116) (lf 1677893651) (lf 1677893651)) (lf 33538661720085) (lf 136904298930391) (lf 1720444884832075838)) (node (lf 7969822190145161576596) (lf 139100905971869) (lf 140202699612375) (lf 3375401)) (node (lf 53328528777233) (lf 1646665) (lf 139104127393965) (lf 3359055))) (node (node (node (lf 110511187370117) (lf 3539327) (lf 110511187370117) (lf 110511187370117)) (lf 1433647) (lf 123709085573265) (lf 17114783959)) (node (node (lf 86321931657349) (lf 123159664394326) (lf 86321931657349) (lf 86321931657349)) (lf 170428463464470) (lf 6376087579) (lf 3260675)) (node (lf 837756402579759250) (lf 140200551768223) (lf 1585320401457250336) (lf 3244337)) (node (lf 88521223381137) (lf 128107668971721) (lf 132507192058063) (lf 3490139)))) (node (node (node (node (lf 2483200005) (lf 3457383) (lf 2483200005) (lf 2483200005)) (lf 319495) (lf 14027432133) (lf 1657386792527724592)) (node (node (lf 113810124955783) (lf 1245208) (lf 113810124955783) (lf 113810124955783)) (lf 8781505959783715618958) (lf 5839151123) (lf 8523833403)) (node (node (lf 5838725143) (lf 138553901154406) (lf 5838725143) (lf 5838725143)) (lf 12819325083) (lf 53332690034775) (lf 3211543)) (node (lf 34636831121435) (lf 112713432342661) (lf 1612349146650951718) (lf 3211583))) (node (node (node (lf 4765048839) (lf 3359091) (lf 4765048839) (lf 4765048839)) (lf 483373) (lf 7449731087) (lf 1007667)) (node (node (lf 1543675923) (lf 139648446742556) (lf 1543675923) (lf 1543675923)) (lf 434227) (lf 119311441748167) (lf 1139548161054703836)) (node (lf 10330320810210796666888) (lf 16980091067) (lf 105784551419033653416149022) (lf 3440927)) (node (lf 8191210140627843104910) (lf 118211393167559) (lf 131957033582792) (lf 3342663))) (node (node (node (lf 1677795333) (lf 3375485) (lf 1677795333) (lf 1677795333)) (lf 7315365933) (lf 53331750395977) (lf 2056371)) (node (node (lf 29139004497941) (lf 131953475846196) (lf 29139004497941) (lf 29139004497941)) (lf 1387141674136010772) (lf 136903762043033) (lf 140203773386943)) (node (lf 1269787) (lf 8523341883) (lf 122609976598687) (lf 3506473)) (node (lf 10625756950164884652048) (lf 44535120437257) (lf 69826572574823) (lf 3424597))) (node (node (node (lf 24740957921293) (lf 98965710602256) (lf 24740957921293) (lf 24740957921293)) (lf 4228243495) (lf 114912724066449) (lf 3080313)) (node (node (lf 702645114753925252) (lf 136353804124246) (lf 702645114753925252) (lf 702645114753925252)) (lf 12416622745) (lf 14832853147) (lf 3416479)) (node (lf 1286173) (lf 12819308705) (lf 123710025179297) (lf 3424565)) (node (lf 123705863938193) (lf 8560262138234951729288) (lf 132507191861423) (lf 3318163))))) (node (node (node (node (node (lf 141838207991812) (lf 3473761) (lf 141838207991812) (lf 141838207991812)) (lf 15100813457) (lf 745551) (lf 1144046262788145326)) (node (node (lf 95118293082253) (lf 126453501706256) (lf 95118293082253) (lf 95118293082253)) (lf 91277957943850287122137102) (lf 123709085524113) (lf 1121531563521933528)) (node (node (lf 47830433718291) (lf 131956428636256) (lf 47830433718291) (lf 47830433718291)) (lf 1531963) (lf 139103053766813) (lf 3383707)) (node (lf 10478020865789331144716) (lf 855787295642878112) (lf 1013431976714698912) (lf 3408183))) (node (node (node (lf 13221568645) (lf 3309933) (lf 13221568645) (lf 13221568645)) (lf 11678310534) (lf 15906480325) (lf 132507057856721)) (node (node (lf 26940249612297) (lf 139648178307096) (lf 26940249612297) (lf 26940249612297)) (lf 7583703085) (lf 22817685572) (lf 16980598971)) (node (node (lf 87421443301511) (lf 138555109113976) (lf 87421443301511) (lf 87421443301511)) (lf 33539064504349) (lf 53332690001951) (lf 3408153)) (node (lf 52231030431771) (lf 56630151028807) (lf 9076870068535266394310) (lf 3547567))) (node (node (node (lf 11208351879) (lf 3375481) (lf 11208351879) (lf 11208351879)) (lf 1532079) (lf 14027448463) (lf 2023669)) (node (node (lf 10134659219) (lf 1294366) (lf 10134659219) (lf 10134659219)) (lf 12550840499) (lf 9076798002144061571270) (lf 1139544861982818492)) (node (lf 88520954929289) (lf 12685058205) (lf 123710025195679) (lf 3293473)) (node (lf 18144022470673) (lf 127008023109831) (lf 68727060930605) (lf 3490121))) (node (node (node (lf 4899151881) (lf 3539325) (lf 4899151881) (lf 4899151881)) (lf 15906250925) (lf 53331750363153) (lf 16980582645)) (node (node (lf 1946329093) (lf 123158724870216) (lf 1946329093) (lf 1946329093)) (lf 9002857884217955877012) (lf 1117015867454570696) (lf 1148553160883421374)) (node (lf 10404369013426501156891) (lf 11732696719070832476190) (lf 9371954918371161129118) (lf 3260715)) (node (lf 123705863954589) (lf 114912455614661) (lf 62129856700463) (lf 3408215)))) (node (node (node (node (lf 9798992004) (lf 3195235) (lf 9798992004) (lf 9798992004)) (lf 3557072901) (lf 1794255) (lf 62129856946225)) (node (node (lf 25840603766799) (lf 139647641436176) (lf 25840603766799) (lf 25840603766799)) (lf 16040468655) (lf 8265082710607389065360) (lf 1121531562716496056)) (node (node (lf 1677910023) (lf 1884262) (lf 1677910023) (lf 1677910023)) (lf 4228341787) (lf 139103053652125) (lf 3211535)) (node (lf 121506840682645) (lf 104465954111648) (lf 1884387) (lf 3522871))) (node (node (node (lf 13221798021) (lf 3342703) (lf 13221798021) (lf 13221798021)) (lf 3288653833) (lf 1695823) (lf 1085498367919587536)) (node (node (lf 79724190736521) (lf 117658213859356) (lf 79724190736521) (lf 79724190736521)) (lf 16174686383) (lf 22817570836) (lf 208915598884972)) (node (lf 118208171532423) (lf 68723570810925) (lf 69825364451415) (lf 3522841)) (node (lf 86441664369572614550765582) (lf 56629748359175) (lf 9076870068535266164902) (lf 3293509))) (node (node (node (lf 13356032135) (lf 3473785) (lf 13356032135) (lf 13356032135)) (lf 4094042157) (lf 16040845519) (lf 2007219)) (node (node (lf 7748434236364146507923) (lf 138549069316126) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1482805) (lf 9076798002144061472918) (lf 69827243532351)) (node (lf 119307280490633) (lf 16980091037) (lf 140202833862863) (lf 3260709)) (node (lf 53328528793617) (lf 1035941177416278150) (lf 139104396091597) (lf 3244363))) (node (node (node (lf 110511187370119) (lf 3441023) (lf 110511187370119) (lf 110511187370119)) (lf 15906349229) (lf 123709085573321) (lf 16712130791)) (node (node (lf 86321931657363) (lf 136352864600136) (lf 86321931657363) (lf 86321931657363)) (lf 3422871575) (lf 1794139) (lf 3195139)) (node (lf 120407194837147) (lf 17114325167) (lf 193520556818512) (lf 3457327)) (node (lf 10805829777) (lf 119310502125705) (lf 13503584177088541343790) (lf 3539287)))) (node (node (node (node (lf 2483101701) (lf 3359079) (lf 2483101701) (lf 2483101701)) (lf 1368103) (lf 7315529805) (lf 1657386792662171696)) (node (node (lf 96216999387271) (lf 109961363914776) (lf 96216999387271) (lf 96216999387271)) (lf 12819226767) (lf 745555) (lf 8389615707)) (node (node (lf 5838659603) (lf 2080894) (lf 5838659603) (lf 5838659603)) (lf 12819341499) (lf 1135028616763637916) (lf 3178773)) (node (lf 8117414157133615890572) (lf 4899512325) (lf 1612349146651181126) (lf 3244349))) (node (node (node (lf 4764803079) (lf 3457393) (lf 4764803079) (lf 4764803079)) (lf 162730942447624) (lf 7449731143) (lf 1085497268139327664)) (node (node (lf 7674638256168252850312) (lf 131951865233436) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16174686353) (lf 1540282755446358038) (lf 208915598770236)) (node (lf 13745439023113) (lf 11658900734477227884572) (lf 52232641437727) (lf 3440925)) (node (lf 7010483411371519295630) (lf 12027664488512367419398) (lf 136904835915977) (lf 3227975))) (node (node (node (lf 1677795335) (lf 3219847) (lf 1677795335) (lf 1677795335)) (lf 3020201997) (lf 62127843434569) (lf 2023603)) (node (node (lf 1946329107) (lf 123157382692916) (lf 1946329107) (lf 1946329107)) (lf 1387141674136125476) (lf 123709622509721) (lf 1720444884831944766)) (node (lf 7969822186296669536392) (lf 139100905906333) (lf 122610245099679) (lf 3408169)) (node (lf 53328528744465) (lf 44535120453701) (lf 131957301805228) (lf 3293521))) (node (node (node (lf 110511187435657) (lf 83572547584016) (lf 110511187435657) (lf 110511187435657)) (lf 3288719399) (lf 132505178595473) (lf 16577781975)) (node (node (lf 99516339658901) (lf 1753174) (lf 99516339658901) (lf 99516339658901)) (lf 170427658059798) (lf 8255135771) (lf 3293443)) (node (lf 981886983952629915) (lf 1144019321196232862) (lf 1585320401457250336) (lf 3326257)) (node (lf 10805813401) (lf 128107668906121) (lf 132507192058031) (lf 3211615)))) (node (node (node (node (lf 4630683653) (lf 3506535) (lf 4630683653) (lf 4630683653)) (lf 843815) (lf 14832771277) (lf 132507192107241)) (node (node (lf 927828394321764486) (lf 126454038577176) (lf 927828394321764486) (lf 927828394321764486)) (lf 1450033) (lf 14698602707) (lf 8255135803)) (node (node (lf 5838659591) (lf 139653412798566) (lf 5838659591) (lf 5838659591)) (lf 12550824091) (lf 69825498701915) (lf 3227927)) (node (lf 34636831121431) (lf 13423386756) (lf 131407277777095) (lf 3277119))) (node (node (node (lf 9597689991) (lf 3391859) (lf 9597689991) (lf 9597689991)) (lf 483375) (lf 100949364644900102929432590) (lf 811091)) (node (node (lf 1812111379) (lf 98966650126366) (lf 1812111379) (lf 1812111379)) (lf 3959857203) (lf 122610110881991) (lf 1139548161054703804)) (node (lf 1261025489527685140) (lf 103916399665309) (lf 105785658228184424664121374) (lf 3490079)) (node (lf 8191210140627843072142) (lf 127007486189767) (lf 136355080093896) (lf 3375433))) (node (node (node (lf 40133852209157) (lf 3391869) (lf 40133852209157) (lf 40133852209157)) (lf 7315234829) (lf 62127843418185) (lf 1859795)) (node (node (lf 1946361877) (lf 136351522422836) (lf 1946361877) (lf 1946361877)) (lf 6936804533563976614036) (lf 136904298930377) (lf 1148555360443678942)) (node (lf 32437673631771) (lf 69823216705567) (lf 140202699579551) (lf 3522857)) (node (lf 10625756950164884619280) (lf 1477224663142154308) (lf 62129856897103) (lf 3473749))) (node (node (node (lf 42333143965709) (lf 109960827043856) (lf 42333143965709) (lf 42333143965709)) (lf 3154436111) (lf 132506252353741) (lf 3080313)) (node (node (lf 810733704834072708) (lf 138552827412566) (lf 810733704834072708) (lf 810733704834072708)) (lf 16711622837) (lf 14967070875) (lf 3449251)) (node (lf 33537051025429) (lf 12685090993) (lf 123709890961569) (lf 3473717)) (node (lf 15100813469) (lf 8560262142083443769480) (lf 140203773452495) (lf 3342687))))) (node (node (node (node (node (lf 1106053) (lf 3490145) (lf 1106053) (lf 1106053)) (lf 1351717) (lf 181425459019852) (lf 1144045712428351662)) (node (node (lf 112710479126669) (lf 131951059927056) (lf 112710479126669) (lf 112710479126669)) (lf 11879702695) (lf 132505178546321) (lf 1121531563521933496)) (node (node (lf 17044108140551) (lf 136354475212896) (lf 17044108140551) (lf 17044108140551)) (lf 4228358203) (lf 139103322218701) (lf 3178761)) (node (lf 10478020867438799912972) (lf 104466222612656) (lf 1013431976446263456) (lf 3424567))) (node (node (node (lf 11074117765) (lf 3342701) (lf 11074117765) (lf 11074117765)) (lf 15436406918) (lf 15906611405) (lf 132507057856689)) (node (node (lf 82209907356971112272592904) (lf 86871887822876) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 7583703057) (lf 22817685524) (lf 17114816731)) (node (node (lf 118208171548823) (lf 139654620758136) (lf 118208171548823) (lf 118208171548823)) (lf 68723570860085) (lf 69825498701903) (lf 3424537)) (node (lf 52231030431767) (lf 43435608825863) (lf 9076870068535266394278) (lf 3178821))) (node (node (node (lf 13355835527) (lf 3408249) (lf 13355835527) (lf 13355835527)) (lf 12483674284) (lf 14966972615) (lf 2056437)) (node (node (lf 10403094675) (lf 126454441230366) (lf 10403094675) (lf 10403094675)) (lf 12148170899) (lf 8191327264458147414166) (lf 2089087)) (node (lf 101715631349911) (lf 16980091061) (lf 123710025162959) (lf 3178789)) (node (lf 53328528793629) (lf 118211393151111) (lf 62129722466349) (lf 3539273))) (node (node (node (lf 79791760533807327459983364) (lf 3359103) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12684992677) (lf 62127843385361) (lf 16712114357)) (node (node (lf 3557007381) (lf 1638472) (lf 3557007381) (lf 3557007381)) (lf 9002857885867424645268) (lf 1008925627905540248) (lf 9408965512754617893054)) (node (lf 10404369013426501148690) (lf 12819325087) (lf 9371950412022486253726) (lf 3309867)) (node (lf 88521357598865) (lf 119311039013063) (lf 69826438291535) (lf 3424599)))) (node (node (node (node (lf 1089541) (lf 3228003) (lf 1089541) (lf 1089541)) (lf 1315079681447600132) (lf 14631420108) (lf 62129856716849)) (node (node (lf 43432789811215) (lf 85772107743256) (lf 43432789811215) (lf 43432789811215)) (lf 12819226791) (lf 8855378520966094717072) (lf 1121530463204868280)) (node (node (lf 47830433718279) (lf 1966192) (lf 47830433718279) (lf 47830433718279)) (lf 8254906427) (lf 1135030266232520908) (lf 3244303)) (node (lf 6936696433977169445004) (lf 103366442483872) (lf 1892455) (lf 3359035))) (node (node (node (lf 7231862348606289805445) (lf 3375473) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3288637449) (lf 6376005711) (lf 1085498367919587504)) (node (node (lf 6493974569610265067656) (lf 123155772080156) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11879686289) (lf 1761367) (lf 1711436586065690684)) (node (lf 711652314142883974) (lf 68723570810909) (lf 52232909938719) (lf 3244315)) (node (lf 88521357615255) (lf 56630687948871) (lf 9076870067985174806694) (lf 3342661))) (node (node (node (lf 7305658333200028598407) (lf 3506553) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288702989) (lf 16040714383) (lf 2056439)) (node (node (lf 1220629) (lf 139648580960286) (lf 1220629) (lf 1220629)) (lf 33538661834773) (lf 9076798001593970114710) (lf 69826438225983)) (node (lf 6789122479188201341064) (lf 103915996946589) (lf 123710025097375) (lf 3309861)) (node (lf 18143888220177) (lf 1035945575462789254) (lf 139104396091565) (lf 3293515))) (node (node (node (lf 84122371432581) (lf 3473791) (lf 84122371432581) (lf 84122371432581)) (lf 15906218125) (lf 114912858284177) (lf 16712130775)) (node (node (lf 99516071190675) (lf 138551887888456) (lf 99516071190675) (lf 99516071190675)) (lf 4228177943) (lf 6376087635) (lf 3227907)) (node (lf 102814874558611) (lf 17114325151) (lf 1585320401457250336) (lf 3178801)) (node (lf 123705863954577) (lf 128106595147913) (lf 13503584176538181550126) (lf 3391835)))) (node (node (node (node (lf 4630585349) (lf 3408231) (lf 4630585349) (lf 4630585349)) (lf 385063) (lf 7315497029) (lf 13577312605488510795824)) (node (node (lf 96217938927759) (lf 117657945423896) (lf 96217938927759) (lf 96217938927759)) (lf 16040583343) (lf 679955) (lf 8389615675)) (node (node (lf 2080563207) (lf 131956831289446) (lf 2080563207) (lf 2080563207)) (lf 12685107355) (lf 1135030266232406172) (lf 3227925)) (node (lf 1302559) (lf 5167947781) (lf 1612349146651181094) (lf 3277117))) (node (node (node (lf 2617434119) (lf 3482023) (lf 2617434119) (lf 2617434119)) (lf 162730942431240) (lf 5302181903) (lf 1007715)) (node (node (lf 7674638256168252833928) (lf 136349911810076) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1080961229026328720) (lf 1540278906820018198) (lf 139105067180253)) (node (lf 18143619768329) (lf 12685107381) (lf 69825364418591) (lf 3490077)) (node (lf 8191075032088930599054) (lf 12027736546106405347334) (lf 136905372803273) (lf 3260743))) (node (node (node (lf 40133852209159) (lf 3309947) (lf 40133852209159) (lf 40133852209159)) (lf 7315234853) (lf 62128917192783) (lf 2056419)) (node (node (lf 3556941843) (lf 1474612) (lf 3556941843) (lf 3556941843)) (lf 1387141674136125460) (lf 136903762043081) (lf 1720444884026638398)) (node (lf 7969822190145161576584) (lf 1564735) (lf 140202699612319) (lf 3424553)) (node (lf 10625473221738958618640) (lf 40136939708425) (lf 138554371571884) (lf 3375445))) (node (node (node (lf 684626317392527492) (lf 85771570872336) (lf 684626317392527492) (lf 684626317392527492)) (lf 4228259887) (lf 123709085556937) (lf 2039929)) (node (node (lf 99516071190661) (lf 126458199326806) (lf 99516071190661) (lf 99516071190661)) (lf 170428463366166) (lf 12765696389844703002650) (lf 3326211)) (node (lf 981886983818403986) (lf 12819341497) (lf 193520556703776) (lf 3375413)) (node (lf 123705863938201) (lf 8560262142083443769540) (lf 140203907735759) (lf 3277151)))) (node (node (node (node (lf 4630814725) (lf 3539303) (lf 4630814725) (lf 4630814725)) (lf 6912532487) (lf 15906513101) (lf 132507192107185)) (node (node (lf 927837190414786694) (lf 131951596797976) (lf 927837190414786694) (lf 927837190414786694)) (lf 3288719377) (lf 14430134419) (lf 13946306041455445753914)) (node (node (lf 84023517438318590189256710) (lf 136355548954736) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 16845856923) (lf 53332690034719) (lf 3277079)) (node (lf 52229017165847) (lf 13691822212) (lf 128108608413863) (lf 3309887))) (node (node (node (lf 10134560903) (lf 3424627) (lf 10134560903) (lf 10134560903)) (lf 163831125229612) (lf 14027448519) (lf 811059)) (node (node (lf 3422724115) (lf 109961766567966) (lf 3422724115) (lf 3422724115)) (lf 3557187603) (lf 119311441649815) (lf 1139548161054572732)) (node (lf 1261021641035644936) (lf 139100906021045) (lf 105785658223678075989245982) (lf 3178785)) (node (lf 8191210140077751713934) (lf 127008023060679) (lf 136355549880520) (lf 3408201))) (node (node (node (lf 1677860873) (lf 3416479) (lf 1677860873) (lf 1677860873)) (lf 90673421238059478307602444) (lf 62128917192781) (lf 1859763)) (node (node (lf 29138736029701) (lf 138550545711156) (lf 29138736029701) (lf 29138736029701)) (lf 9002857885867424759972) (lf 123709622395033) (lf 1148555360443678910)) (node (lf 50029859676187) (lf 4228243487) (lf 140202699514015) (lf 3162411)) (node (lf 88521357631641) (lf 1477220814650114056) (lf 62129856897071) (lf 3490133))) (node (node (node (lf 9887797121270329483268) (lf 117657408552976) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7449468967) (lf 123709085556881) (lf 3080313)) (node (node (lf 1237015) (lf 139652339056726) (lf 1237015) (lf 1237015)) (lf 136901614280857) (lf 9224371956933029675162) (lf 3482023)) (node (lf 33537319477269) (lf 12685090977) (lf 1013431976714764496) (lf 3506485)) (node (lf 10805780625) (lf 8560262142083443753096) (lf 140203773452463) (lf 3375457))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12ca495c3a90965 0x200a496c3af0a42 0x24c6393892f9096 0x193417349338ae2) (w 0x1a4c36a42dd85ba 0x12d249bc363126b 0x18e425249398926 0xdb4123493b8d5a)) (q (w 0x18e436a493d86d2 0x1b1432386c0927f 0x1b1607182d68d83 0x156426249418576) (w 0x21a43f149438ce6 0xbd24a3c7bd128b 0x1e2c4a4c5990c7e 0x1fac37f87011036))) (q (q (w 0xea410e84b90fd2 0x253643487829297 0x4f4179894f8e46 0x254e07189518576) (w 0x21724aac52b126d 0x2566400895790be 0x25762b8895b8d5a 0x8fc1b0821705e1)) (q (w 0x1437786f10ec6 0x258614c809e92bf 0x1b4a4b1c1110279 0x196436e49658bb6) (w 0x31c0b949678ca6 0xc5c0bc40c78312 0x1c8a0c4c191032a 0x18ec1794191928a)))) (q (q (q (w 0x21b43c589698daa 0x1f9c3f586fd0e02 0x25b632084b492d7 0x46c4b7c2bb05e5) (w 0x25ce24984a692e3 0x49c4bac6730991 0x25e6434886692ef 0x1ac436a897b90b6)) (q (w 0x25fe349853712fb 0x260609081250019 0x46c29b896b0969 0x194c26649838926) (w 0x151c1dd84c7898e 0x1ab44ab88308ca7 0x36c16b49858c26 0x262632786ba930f))) (q (q (w 0x262e48481f11199 0x26361b3836b048d 0x23924c7c1e902ad 0x23b24c8c4e309c2) (w 0x264e4c8890709be 0x228444a84dd1131 0x21a442249959326 0x1afa4cbc67d10ce)) (q (w 0x21a43eb49998d42 0x7c4465499b8fc6 0x1af4494499d920e 0x267e344864f0cd6) (w 0x26863bd884b0e69 0x19ac47885b71245 0x1a324d1c6890d1e 0x1f2a347c68f0c8a))))) (q (q (q (q (w 0x7a446149a590aa 0x19a44cc49a78406 0x21a43ff49a9868e 0x190a4d6c8671357) (w 0x1a1241dc7051076 0xdcc12349af8cca 0x19b42da86849363 0x26d6425877a9367)) (q (w 0x26de47284d911e5 0x26dc26a84df11c5 0x26e61e0804e936f 0x26ee2ae836f0dc1) (w 0x26f640d88370fd1 0x1f624dfc94d0eed 0x270e40089c190be 0x1f8a4e2c7ff0add))) (q (q (w 0x271e2b789ab9356 0x201a4e4c9ab0965 0xc440b349cb9012 0x1de416c416789ea) (w 0xefc26543118df6 0x2736332868889eb 0x13224e7c84b0fb5 0x18e436849d18a96)) (q (w 0x1af24eac4b313a7 0xf0426649d78d42 0x229a266c6730aba 0x77c0da49d983ea) (w 0x27762db868e93b7 0x23724efc65505c1 0xbc24f0c8d109c6 0xb6213ec28104fa)))) (q (q (q (w 0x21a441749e38576 0x199c33288de93cb 0x1cde380873693cf 0x201c33e8701109d) (w 0x1d9c3fd87ce900f 0x1a224f4c23f080e 0x23b447189eb8cde 0x10dc21d89d493db)) (q (w 0x10ee1e0800c886f 0x275633483470d7d 0x27be0f4836f0719 0x1da611f86f90ed1) (w 0x211a4f8c64b0995 0x19f44f9c77910be 0x6f24fbc9e313eb 0x1a9412349f986de))) (q (q (w 0x25de2ae897693f7 0x15ce2b989ad126d 0xff238ec8430e39 0x1c8220dc3fb0836) (w 0x98412347218df2 0x27fe42f877893fb 0x1434500c5cd0d81 0x2816404877e9407)) (q (w 0x20243ef4a078fbe 0x282e10188d49413 0x28360fb81df1185 0x2052507c9c1108d) (w 0x1a6436a4a1190d2 0x285635184fe9427 0x103a50bc5070afd 0x1d9c11f4a198a0a)))))) (q (q (q (q (q (w 0x286e33586888ecf 0x103a433c9e510cd 0x162422384f90846 0x5c427f49e58b0e) (w 0x283c33c41718942 0x7c42a889f88943 0x7d407a815893f3 0x4a4091800c943b)) (q (w 0x7d41a6838e943f 0x288e4da88609443 0x36c19786b105ae 0x289e4258860944b) (w 0x55a514c07502a1 0x25ec3574a2b80ea 0x28b615d82d492f7 0x1582517c0f302b1))) (q (q (w 0x6f40da844709fa 0x13f632082d6836b 0x17ac20389a51051 0x28c642587e68ac3) (w 0x28d62598a3390da 0x28de401884b0f81 0x28ee2ba8a3987c2 0x1e1a51ec6a10db9)) (q (w 0x28fe43687879096 0x21d2520c6d505e2 0x210c3774a4380c6 0x291e0028763148b) (w 0x1d5a524c351048d 0x2922525c8331096 0x29143e64a49867e 0x15b2522c407000a)))) (q (q (q (w 0x2174358495b92b6 0x25643584a4d8df6 0x1f32528c577149f 0x148c2594a539086) (w 0x1f6442f87be94ab 0x5b428284fe94af 0x296e15d82f094b3 0xd061a08355048d)) (q (w 0x1b521aac50d1431 0x1be437b4a19935a 0x21c44e5856c8def 0x29764aa852b0df3) (w 0x1e2c52fc8090fd5 0x129c05e816094c3 0x299634986ac94c7 0x1a1a533c0e7094d))) (q (q (w 0x2902534c66705fa 0x29ae349852b06c6 0x8924acc9590aed 0x29be36f8a6d851e) (w 0x1b92538c04d0c8e 0x1a1425e8a7394da 0x1341124a7194e2 0x29ba53bc28f14eb)) (q (w 0x27242b84a798d42 0x78c4b188ac9393 0x894143838b0382 0xb5c191832f01c6) (w 0x1c04392877f0576 0x129c3ec87df0df6 0x124c47a4a7b81c6 0xe2a53dca7b14fb))))) (q (q (q (q (w 0x2a060e08a7f8646 0x1ffc42d85710d62 0x124c25987e30e0a 0x12ca541c2fd11a6) (w 0xa1c5414a858926 0x12f42b18a7b044a 0x1a4435386850d0e 0x111c53b86df0c8e)) (q (w 0x15a433683a10a32 0x226c2d1859f009a 0x29ee231857694ef 0x1343368a7714e5) (w 0x293c2b84a738b46 0x2a0e4d5857094ef 0x1a3c32384bd0db9 0x191c3424a878d0e))) (q (q (w 0x2a2637286df097a 0xbd2545c6a9048d 0xaec25c8a8d94c2 0x20243e24a8f8222) (w 0x1cb6381872c9523 0x2a564328a938286 0xe3c1c683491319 0x11a42ba4a9783c6)) (q (w 0x2a6e06e88a89533 0x129a54ec9cf10c1 0x21843ef86b10c72 0x1dec3bf86fd0e02) (w 0x1bc437780048ef7 0x1bf43ed84a68ddf 0x1ac416b88610c82 0x29cc48a46f18ef6)))) (q (q (q (w 0x1f8c52a88f48fb7 0x29f425387d70e0a 0x129c4cd8a548fbf 0xefc3ef4a738926) (w 0x70454a47df8742 0x18bc2e0838b0d5a 0x129a54fc28f050e 0x2a8e16c8aa18c82)) (q (w 0x2a9614782870715 0x200c2bb8463121d 0x2a7c0a187270dfa 0x89455281c100ca) (w 0x1bc419187df11ce 0x38c2d1859f009a 0x1f6e3ed86931136 0x6e23efc2fd11ad))) (q (q (w 0x1f6c3ef4a9f82d6 0x2aa633388d6954f 0x167c3368aa70d0e 0xc8c35847db8fb6) (w 0x2aae17e88e0954f 0x20b2556c05f0281 0x105c3564aaf8ed2 0x2ace03288aa9563)) (q (w 0x1d5a1cec02d0739 0x1c0c3ae4757925e 0x1e32497c2350ebb 0x118c1f04ab58e06) (w 0x278a55cc065156f 0x5ac1234abb81c6 0x6e44548291157b 0x2afe0e081d1037a))))))) (q (q (q (q (q (q (w 0x239a381c7030f01 0x291c11f4781872a 0x2b062e086ac948f 0x8fa3bdc77b05ad) (w 0x18fc17847638ec6 0x2b1654e84a69587 0x18e43564ac78d5a 0x1f5c42d8ac9894e)) (q (w 0x1f363e684069597 0x91a566c337048d 0x1ac219ec34f067a 0x1f6442e84a50c72) (w 0x20dc41a4acf8df6 0x186c402c805106b 0x1345384ad18aee 0x168c2cf866d122a))) (q (q (w 0x1de442f872494e3 0x2b5606e88aa95a7 0xb62133c26705c1 0xd8c4a94ad781c6) (w 0x20dc3e14ad98212 0x2a6a56ec72915b7 0x32c1654a9b81c6 0xb2e56e81428197)) (q (w 0x2b76231846910f9 0x2b7e37d87d90959 0x2afe0e58abf1179 0x2a6c45e81f90379) (w 0x2afc2ba81430a56 0x1d6c11a82a710f6 0x1bfc38088030e52 0x1f043e187c50dfa)))) (q (q (q (w 0x118c10a8065156e 0x1941658ab68dfb 0xd3445342cb81c6 0x7440e58aa5037a) (w 0xa3c37e82cb0382 0xbf411282410522 0x1a1434384bd097e 0x167c026866d0742)) (q (w 0xb2e332889b14e2 0x7040e581bd117d 0x50c49885768dfb 0x21f402f84690dff) (w 0x2b6445f81bd03da 0x38c148828f0dfa 0x12fc17e88d1044a 0x1343428687097a))) (q (q (w 0x42417b47c38cca 0x19b416587c2957f 0x226c53883bf0b3e 0x2b640df88be8597) (w 0x198c17e88d10196 0x18bc2e6840f0d46 0xa4414782870dfa 0x19943438225048a)) (q (w 0x1a1425e84bf0976 0x167c026866d11d6 0xf141df85a10b46 0x19b434346fd8cca) (w 0x257a570c6650f87 0x4341048ae3841a 0x2b5c16b83250206 0x1e0c3bc88b505ea))))) (q (q (q (q (w 0x6f438286fb03c6 0x50c46487230e4a 0x1de615d80e315b2 0x7040e581bd1191) (w 0x19417e88db0ef2 0x235c56c88c48ef3 0x6fc35c8aa50382 0x91417e80cb09fe)) (q (w 0x134112828f0522 0x103c35186630d46 0x12fc3bc862f0b9a 0x168c10a866d097a) (w 0xa3c1488665078a 0x2b840268225050e 0x226c53882cb0dfa 0x502065c59f0b42))) (q (q (w 0x32c34242cb929e 0x32e332859f0cda 0x199406584bb0d09 0x1c92065c59f0cda) (w 0x1ba400244bb9382 0xd8c55f44bd8dd6 0x1ae656f87be8b43 0x32e3ed80cb1225)) (q (w 0x1ba637d87d9094d 0x1dda375c3451171 0x20dc3ac46fd928a 0x15c23bcc7290eb3) (w 0x2a3425b4a7183a2 0x2b8608882bb15bf 0x4f2572c70315ad 0x129a573c4a70976)))) (q (q (q (w 0x14642b84ae98976 0x2bb6086814095d7 0x1c9a3edc7db1225 0x2a0c52a47279096) (w 0x1a8436f4a838a46 0x2bc62498a5495df 0x2aaa579c35705ed 0x1e2c17b835715de)) (q (w 0x2b8425b87eb0e02 0x23fa380c4930222 0x1a1c10a870114f2 0x78c55247018cca) (w 0x2a6c2534a79869a 0x25ac1b188bd14f2 0x2a3c3f187050fae 0x124c0888af10a46))) (q (q (w 0xbf411288f5042a 0x1f6c38086650d0e 0x13433683a10196 0x32e44d85a30b3e) (w 0xbd2380cad305b1 0xd8c46447db8576 0x1bec42e86ac9557 0x217606f81428df7)) (q (w 0x1c16382878305e9 0x2140594ae18212 0xb5c31d86b095eb 0x1cac50282d695ef) (w 0x2be603288be940b 0x202a57dc3710dcd 0x1dfc57b4a939526 0xc043434afd90c6)))))) (q (q (q (q (q (w 0x2bfe065859f0cda 0x21a43a949e793ce 0xd8c4c147838f06 0x2c0608d88cc9307) (w 0x3fc08d81b51199 0xa4414786df15be 0x1341d08215044a 0x168c33688fd0576)) (q (w 0x124c4f386470ad2 0x6d657f866511fa 0x1f5c53381f51171 0x124c57887e310d2) (w 0xa4453789288523 0xe8433688fd036a 0x279c06585a3009a 0x6d657f86650c8e))) (q (q (w 0x136c148c3010d1d 0x6d6065859f036a 0x279e19780e70ef5 0xa0c537caaf0bd5) (w 0x96c30583270862 0x1ac42b686d1126a 0x216c3ff886d0d5a 0x1f8c3f388691096)) (q (w 0xf2a3f3c69315e2 0xc743314aff89c6 0x148c3f3431d863e 0x198e15d8a6a863f) (w 0x1f9e2e2832d0d5d 0x53a535c9ab0ad9 0x2adc06780ff00a2 0x1f8c3e089730972)))) (q (q (q (w 0x217c434884b0fb2 0x15b440087ff1006 0x26943fa47c188c6 0x1aa457d47d9880e) (w 0xbe453084b68fc7 0x29861a18acc934b 0x278446d81c10f81 0x124c291831f1506)) (q (w 0xe8433b858f11ea 0x1a123e0c91509b6 0x1b94323844715fe 0x1f02566ca890dbe) (w 0x18cc18086870cce 0x136c27183cb087e 0xa3c56682910cda 0x32c53a8287009a))) (q (q (w 0x6d4336859f0b46 0x6d627082908197 0x29b456647c19216 0x23523e0c04d0f82) (w 0x22644798a8f05fa 0x111c34283cb09ba 0x1b7c37286470a32 0x854112828f1512)) (q (w 0xb5a536c04d0742 0x19b45364a75937e 0x29b606585a30b3e 0x26544798a8f11a9) (w 0x111c1e583d309ba 0x191c33386dd0a32 0x29b4343868d150e 0xe843368677042a))))) (q (q (q (q (w 0x32c2d1859f009a 0x168c06587c1122a 0x8d2026c66d0b3e 0x157426443cb9496) (w 0x168e2e082708b3f 0x39c4b98a9d0d61 0x46c4d2468d865e 0x107c31747c186c6)) (q (w 0xef42734a4b8c66 0x19411a4a6d878a 0x2a2631e8594950f 0xe341c482ab14c1) (w 0xe3c157893c951f 0x134c4f54a9d8712 0x2b3613082de93d7 0x2bee13286bd0cb6))) (q (q (w 0x1b4257fc46707c1 0x57c4f44b038bb6 0x219c30c415f82ba 0x21b2583c6d1160b) (w 0x16c43434b099096 0x17fc1234b0b8cda 0xa3413182b6961b 0xf8a587c38d0712)) (q (w 0x199c4f54b1194ae 0x2c562a384c49627 0x2c5e24e85410989 0xb7258cc49f0995) (w 0x132a58dc38f04c2 0x21f22bdc4cf0af6 0x207258ec06500be 0xd241234b1f9012)))) (q (q (q (w 0x15443704b218672 0x1ea642a87a89647 0x1a4c562cac50d61 0x1f1658f87c4964b) (w 0x90c162821305bd 0x179c2f489e8963f 0x2ca631e8598964f 0x20ca595c5b50d15)) (q (w 0x14b44f448339096 0x10542e2835b06c2 0x185436986d1085e 0x212c417886d0c32) (w 0x166c40a881910d2 0x20562ed8693043a 0x55a596c82f0c31 0x266c25b4b2f8082))) (q (q (w 0x2cc624983a912e6 0xbe2599c537126d 0x21b43c486d90c76 0x206440d884b106e) (w 0x2cde156838c966b 0x18fc404881d0b31 0x1fae25b89a50fd6 0x1e9431f878d05f1)) (q (w 0x2ccc59a88730b2e 0x1e361b1811b0a6e 0x269628384770b11 0x2c1a584cb091031) (w 0xac44c64b078d26 0x206a59ac389071e 0x152c2c3481b906e 0x2cee10e85989673)))))))) (q (q (q (q (q (q (q (w 0x2cf623885470b0d 0x2cfe2a085030b05 0x57a517c073145d 0x18ec36c4b41811a) (w 0x24a429b88cc8db3 0x281c2554b4391fa 0x55c01081528957 0x2d1e2d8868e968b)) (q (w 0xe325a4c0f505b9 0x29844c68287850e 0xabc4c64b4b8686 0xa6a5a6c389071e) (w 0x2d2c4c682ab012e 0x2d2e5a6834314c2 0x2d3e35f865b05c1 0x1ac4513ca271091))) (q (q (w 0x2d4e3498b518cf2 0x2112594cb29096d 0x19e425a8b55928a 0x5ac1904b578926) (w 0x28ce519893896b3 0xb725adc9971269 0x129a010c0210046 0x2d7633c8a0f941e)) (q (w 0xa3c5afc0490449 0x27f614489fc96c3 0x46c29b8a331665 0x2d8e06784a69667) (w 0x27f25b2c0430b55 0xe3c17082e7058a 0x2d9e28c81bc85cf 0x266e4b9899b1271)))) (q (q (q (w 0x2da6324865f05c5 0x16225b5c28d0dbd 0xd8c4bf4b6d883e 0x1bde37b800492ff) (w 0x6040c3807b02bd 0x1524263407b838a 0x57c198807a96df 0x6b40d5808f011a)) (q (w 0x2360e287350e76 0xf8a0afc6750b55 0xd5c1c4473580c6 0xa9c446473b8646) (w 0x176c3c64b719246 0x1fae1d487ea8f1b 0x2d725b9c0930169 0x99c1714b758926))) (q (q (w 0x20ce419884884cf 0x2c1a424c5d90dcd 0x9ac3604b778a6e 0x21d4153889e96f3) (w 0x2df654586de96f7 0x1160208045015d 0x2dfe47582a710f9 0x2e0648782a71105)) (q (w 0x2e0e0f8898d0719 0x2a2a40cc84b1031 0xcec1234b85851a 0x17642d74b878696) (w 0x251e4a383e09713 0x24d257fc06315fd 0x167436e497b92f6 0x2e3626e89dc9717))))) (q (q (q (q (w 0x1b9437085f91515 0xbcc1ab86e0971f 0x1eaa5c8c63b0d22 0x1eae1cc840714a6) (w 0x26c45c74a538b86 0x26c633885f10fc6 0x2e4e1a182b1071d 0x2a2c12383710dc1)) (q (w 0xd1c1738388972b 0x1b8c32786e4972f 0x1b9608d88c68dc7 0x2e6601382690425) (w 0x194a4b0c44f12c1 0x4b4266465389a2 0x287617d8a1c899b 0x2d3257dc35115f5))) (q (q (w 0x14cc21b4b4d83da 0x2d2e0f68b4a886f 0x1237ac6f50009 0x1bcc00246ed8dda) (w 0x30e38980c2800b 0x8fa379c75f047d 0x1d9411f47138ec2 0x97e3b5825e847f)) (q (w 0xc4a142c76d0509 0x1e44189475f8f1e 0x1d863e484068627 0x101a3b2c7cb080d) (w 0x1f44203476b8f9e 0x10f63e9843c880f 0x13da3b6c7ef09ed 0x1fc427b478f8fe6)))) (q (q (q (w 0x1e46407858a89ef 0x162a3e4c8130b15 0x20442c547cb901a 0x1f3e41e86428b17) (w 0x190a3e8c83f0c85 0x216434f46439082 0x1a7e42b869e8fa7 0x1d7a061c8690185)) (q (w 0x21a421e475f90d2 0x1db642f876c887b 0xa123e7c85f0f9d 0x212c3e84285906e) (w 0x1cae404872a8fa3 0x1e3a39ec8090e79 0x1e9439c478f9012 0x1c463d287108e73))) (q (q (w 0xc4a12fc7a504bd 0x214c3d843138f4a 0x1bce42986f28f4b 0x1d223b0c8530ec1) (w 0x2154376474990aa 0x1c4e42a87128ddb 0x1f2a3b2c8550ec9 0x210c38b47b190aa)) (q (w 0x1d2e421874a8e2f 0x1e423dac8430f69 0x20ac3a647919086 0x1ede41587b68e9b) (w 0x8fa002c82b0009 0x1fec399423f9056 0x1d163fd87448e67 0x1ee23d6c7fb0f59)))))) (q (q (q (q (q (w 0x1fec3ea47b98ff6 0x1f563fd87f88f97 0x1daa37ac7fb0de9 0x1e8c3d0476b8ff6) (w 0x1d463d187508f43 0x1dd2384c7a30e11 0x19a457d47758f46 0xafc15e8a468f47)) (q (w 0xb6c16b820d057f 0x99c01182128fdf 0x2ad417947f185c6 0x1afa3fcc8730fe7) (w 0xb5a3fdc5d504da 0xaec404c67b13e6 0x23441d488d8901b 0x126c1d586ee901f))) (q (q (w 0x1daa408c4b50972 0x2362409c5350a5e 0x1aea415c8db0bb6 0x2d040d647fb8ff6) (w 0x23e0d6808f0356 0x6ae15d8a7512e1 0x186a0d6c96b1271 0x20ce23386791066)) (q (w 0x1b8c41bc2631709 0xdbc1c683890dc2 0xe3241ec6730aba 0x9bc05b483f86da) (w 0x210e15c82f29083 0x212e1448295015d 0xb14429c02905bd 0xa241238855963e)))) (q (q (q (w 0x2e5c1c783890f46 0x215e5cc81948f47 0x216624b84951489 0xf8a42fc0dd0959) (w 0x12ec256486988c6 0x2bee06e89f38286 0x216258fc26b0ba9 0x109c58f4b4180aa)) (q (w 0x1af435f82df163f 0x133a5c2c64f0caa 0x9944fd4b9b8a32 0x1dea4fdc6c10d7e) (w 0x291a378c6f10c76 0x1b823bdc219043e 0x19a43d14b9d8d42 0x9ac10947a3868e))) (q (q (w 0x196c16f82e10052 0xb82014c6c10d7e 0x91a42ac2c510aa 0x2da5cfc2af0556) (w 0x81c5cc823700a2 0x2e8e08186ee9743 0x101a509c51d1425 0x4fa5d2c45708be)) (q (w 0x15b25d3c23505de 0x196c3614ba98d9e 0x21404382e50baa 0x1b0e33481951732) (w 0x1b5a5d5c6590995 0xbda307c56b0c1e 0x15c25d6c13f045a 0xb145ac4baf8a3e))))) (q (q (q (q (w 0xe2c5cf86a51763 0x50417782349767 0xd8c0848968976b 0x2ee61608a46976f) (w 0x2eee30c86cf0ae9 0x115c22f8859094d 0x2ea65d48618977b 0x125434c8a630f1d)) (q (w 0x8fc3b48731174a 0x15409c8bbc94c7 0x162c3e74bbf80b6 0x185442c86f50d96) (w 0x87410d82e901a6 0x8d45d3801b04ae 0x117c5318bbf046e 0x72c0e8856b08ae))) (q (q (w 0xba64e0835b06c2 0x1d7441a89cb1752 0x211c427884d0e5a 0x2962365c67d10a2) (w 0x29663518555093a 0xb1c24f812b0199 0x2ed25d3c0f102d2 0x325d4c75d0e5a)) (q (w 0x129a5dac081174e 0x7b44414bc181ba 0x16c5a04bc3918a 0x3745a0c143094e) (w 0x129c09982f2978b 0x1b5449f863b178f 0x210c1724bc98ad6 0x172a421c0cf0266)))) (q (q (q (w 0x12b25e5c76b104a 0x210c5e58bcd882e 0x1aac11b820704ae 0x2a841794bcf8cd2) (w 0x2f3c09b81391543 0x2f2430d86190bc2 0x27044bc88351426 0x21144268ab50eba)) (q (w 0x2f3e3408851108e 0x1bda5e8c8590949 0x50407080d3021a 0x34c09e4bd38286) (w 0x15437b4bd58206 0x2f4e5ea8bd300b6 0x2f5e5e98ba50aed 0x1cb44bc89cb1426))) (q (q (w 0x1a044288845109e 0x2f6e16182f297b3 0x1d644264bdd8206 0x2f625f0c68117bf) (w 0xe642524bcf979e 0x1cb45e988590f5e 0x16c03288471382 0x115c4288ba900aa)) (q (w 0x213441a8bbb08be 0x1a04365884f1396 0x2ea628e85708d97 0x2e72365c6cb179d) (w 0x23145ddc6730aba 0x2ecc4464bcf922a 0x2f3a5ecc8bb119e 0x2e725f1c3570396))))))) (q (q (q (q (q (q (w 0x7e45ec4be58ce6 0x147c5f288bb111a 0x2e945e285710a32 0x2f665e9845708be) (w 0xd5c5f1857708d2 0x12b25f1c9cb0e5a 0x86c4218bbd003e 0x2efc11b8235040e)) (q (w 0x17044eb8914977b 0x19a44e08bbd0c36 0x1294070839897cf 0x2e945f4c495094e) (w 0x2f4c231845f0f5e 0x1cb455a8be70aee 0x272c4e088510eba 0x211c4268835109e))) (q (q (w 0x40409e4be78d02 0x2f9a5f6c0d317d7 0x213c4e0885117c6 0x1b2c47a8681108e) (w 0x1af421385d48d97 0x25e449f84a697c7 0x15c440087ff1382 0x2fbe2a9840e97cf)) (q (w 0x1c8c4e0894d1541 0x2a86084813d0e4a 0x1afa365c6cb1221 0xdbc5f24bf18d4a) (w 0x9841094bf38aba 0x2fde084814097eb 0x1b5a5fcc5190da9 0x1afa5fdc3630a56)))) (q (q (q (w 0xeec4a14bfd884e 0x156c2aa840e97ff 0x1b2e1a386ca9803 0x298a601c63b05e1) (w 0x183e307856b06b6 0x1bbc531c21b05e9 0x38406981330c82 0x184c20b84ad094a)) (q (w 0x147429386cf0ed6 0xd6c3b387630ada 0x272c42389c1156a 0x213441a8851109e) (w 0x2ed405b4c058d02 0xf9e1e083e707da 0xbcc070821b1771 0xfb65ee8bad05ee))) (q (q (w 0x132426783e709d5 0x874486867507cf 0x129c320849105e2 0x14641f680ff0266) (w 0x23143078c050ada 0x15a409888b11106 0x2ad415282a1053a 0x272c42289790e5a)) (q (w 0x27040e581d1109e 0x21440e082a7108e 0x1c405b460f8d02 0x2dc40068bad8102) (w 0x7041c54bb9853a 0x301e1ab838a980b 0x2dc4237847b081d 0x2dce0358b729813))))) (q (q (q (q (w 0xa745b88c091772 0x229c1b78c0496e3 0x2ee60e581d11176 0x2f3a602c36f0715) (w 0x183c48a88c506de 0x11bc05b460f8396 0x11be0408071081e 0x3e4237850d0d85)) (q (w 0x1b2c30788f488df 0x1b0e22f85768c1f 0x5021aec35d0da9 0x21e25e7c055020e) (w 0x15da604c8a703f2 0x302e340884f1396 0x21443968ba917ad 0x2f5e340884f1396))) (q (q (w 0x2f625b8cb7111e1 0x2e9c5b84bd986de 0x2f142768bd91176 0x118c1538609174a) (w 0x23125b8c45f08ae 0x213c4e58ba5175e 0x1a04428872d17a6 0x1cb42bb8bd316e2)) (q (w 0x2f5c42789cb10a2 0x2dc634088471382 0x2f140f18bd91175 0x2ebc604845708be) (w 0x117c22b8ba5178a 0x213c4e582a717a6 0x211c4e08bd71816 0x2dc434088510e5a)))) (q (q (q (w 0x23025b8c60f0d96 0xe2c5d2836f175e 0x2f4c5eb88ff0aee 0x272c428872d053a) (w 0x21625ecc681109e 0x115c22f810700b6 0x15dc09e8143094e 0x7b445688c101ba)) (q (w 0x2dc443f8bd903f2 0x214439686cb054e 0x213c4e588471382 0x183e1a3860f0d02) (w 0x502365c10d1745 0x78c43c4b7180ca 0x4241794ba383f2 0x183e307891097b3))) (q (q (w 0x1a4c356860d0da5 0x25e442389571226 0xe2c1ab8681108a 0x30265eb829d0382) (w 0x2f5c606c1d11161 0xcca5ebcc09068a 0xc2c604c6f30f26 0x38406986ee981f)) (q (w 0xbd425387630436 0x304631d86390d2e 0x304435883071811 0x109c13843ed87da) (w 0x103c07c81950422 0x5ac0068bb5048e 0x24c04c809702da 0x304e5d381bd0372)))))) (q (q (q (q (q (w 0xdbc60980ff07d9 0x231448a88b10aba 0x7440e589131106 0x1cb455a82cd0382) (w 0xa744ab89c110a2 0x211c15282a1054e 0x1a545d24c158d02 0x244c2bb86110d5a)) (q (w 0x21443968c1517a6 0x211c42789cb12ae 0x13cc5d246118d02 0x3740c085710aee) (w 0xd146068bd31162 0x1ce439686110646 0x1a0442789cb10a2 0xf9a308c60f17ae))) (q (q (w 0x1f3c179849101fe 0x162c18282c1173e 0x24343b586750ece 0x178428c851d0d9e) (w 0x18642b685db0bc6 0xba45e443058ad2 0x1ab42e185c5060a 0x255c4e081310d26)) (q (w 0x75444181c11396 0x7440e588c51162 0x6cc01180ae85d3 0x2ed407c818f05ca) (w 0x196c609812d001a 0x1f8c3738b9f0c8e 0x15743398345174e 0x8fc3ce41b386de)))) (q (q (q (w 0xf9e183830586ca 0x345da80cf005d 0x4b41f883f5027e 0x16ac26784c501fe) (w 0xefc5d386490c96 0xf9c60886b087e3 0x239c1f88bbd05de 0x22c40ea88830b8a)) (q (w 0x24542ae867303a2 0x85411b820708c6 0x8d410e890d042e 0x18540e588c5177e) (w 0x24540d985d90c32 0x2314458834505d2 0x72c0ea89131106 0x2ad442781c103a2))) (q (q (w 0x2704428875d0e5a 0x211c422897912ae 0x6ce340884d106a 0x101c30c84390ae9) (w 0x2f4c3d78be9174a 0x6cc2bb846308be 0x213c4e589c10e5a 0x1844428860f108e)) (q (w 0x6ce340884d106a 0xba635a8c0f0d59 0x1ac21f8c55b098d 0x183e19483f58d2e) (w 0x184610786f50e9d 0x23d23cec6730dcd 0x2dcc00641b38366 0x6cc48847e3975a))))) (q (q (q (q (w 0x2e961b48bb08367 0x2ec6095812d0019 0x2ed613b82790da5 0x2ef613b82790dad) (w 0x4b44dc80850089 0x344c6806b0126 0x22342438bad1766 0x2efe5d383531246)) (q (w 0x1140de80851319 0x1ac049812d1372 0xd4c443846f001a 0x2632022ca59174e) (w 0x18e45e3406b8b9e 0x27044288ab50c76 0xfcc262446f908e 0x18bc327865907d2))) (q (q (w 0x26342e786bd0c62 0xd5c23786d30bb2 0x21144bc80450716 0x1161a981c10cd2) (w 0x874253864105e1 0x16cc10988c71086 0x176431886330b9e 0xe2c1ab846f0da6)) (q (w 0x232443c8487175a 0x211c4e08851156a 0x704334884512f2 0x301c5e443f386a6) (w 0xfcc02285190ada 0x211c4e08851156a 0x213c4e5884512f2 0xd4c0ea81cb0382)))) (q (q (q (w 0xd4c6028bbe808b 0x210e2e789d687e7 0x23241c588cf127a 0x704334804507e6) (w 0x1161a981d50396 0x173c36985d90c61 0x2ee41ab898d08de 0x229c1a384870716)) (q (w 0x75402288b510ee 0x25e40e081d10396 0x24f45f24045908a 0x26e64eb85cf07e7) (w 0x1540a080370465 0x24f25d6c75d0e5a 0x78c6024bb98b9e 0x2ecc1ab8bc8977f))) (q (q (w 0x9d46018bb4978f 0x1bcc3b74bd784ee 0xd6c178476f8552 0x19d41df84c497d3) (w 0x2fa61608be89807 0x2ad40a0822d05e9 0x18fc2cc4c0d8e5a 0x30463ba8406981f)) (q (w 0x304e13b827505ed 0x9dc17443ed87da 0x1ad4356824d08de 0xbc260ac84712ae) (w 0x93435a4c1784ee 0x306e0f68c049833 0x2d6c5de83070edd 0x1a04422897916a6))))))))) (q (q (q (q (q (q (q (q (w 0x307601c8598977b 0xb04376810d1819 0x307e154876f0ee2 0xb92610c5f11235) (w 0x3840a14c23868e 0x34c5224c2580b6 0x19a41a389b8984f 0x1bae1a386ea9373)) (q (w 0x214260ec0371839 0x19fc0a08c298e5a 0x24a42ae88cc9857 0x30be1ab82f0985b) (w 0x24742d983bf02bd 0x23220afc92311e2 0x2f944eb836f1772 0xc3c1b24bb98cd2))) (q (q (w 0xb9432d86be9863 0x1bda619c669068e 0x2fae2038c2717d6 0x1b8a613cc290d01) (w 0xefc2d24c298be2 0x30de03283e0986b 0x149c2ba84310da1 0xb6016800c9873)) (q (w 0x2bb261dc5cf0425 0x6c1194aed80aa 0x1d2c1078bac987b 0x2eb63b387630dea) (w 0x1ab261fc0dd1161 0x2eb423086970b92 0x94460c4bad8552 0x2f0c60289149833)))) (q (q (q (w 0x9cc14f8bd714c2 0x2eb25ebc8c5053a 0x9244c64bad9832 0x11845e18c1f0716) (w 0x2ee448a8ba9080e 0x2f5c5d68913068e 0x146455a82cd118a 0x2f4c4138577085e)) (q (w 0x2bb45ea86ed0ee2 0x1cb4612829d0ae2 0x190420984a4975b 0x4245d78c0d080e) (w 0x15dc2178bd3175a 0x255c4bc89cb0ae2 0x2114427872d1382 0x2eb63408851108e))) (q (q (w 0x1dd40998bcd080d 0xaa41f685270a3a 0xb3460c8c15177a 0x1cb455a81d503a2) (w 0x211c4ab89c110a2 0xe4c60843ed8d02 0x9241f184390552 0x11bc3698a130daa)) (q (w 0x1941ab898d1792 0x244c02288e70716 0x301448a8bd707da 0x2a4445888c5068a) (w 0x75455a89c112f2 0x213c0e081d10396 0x2eb44288847108a 0x1160d9829d0d02))))) (q (q (q (q (w 0x8da1f6ca91109d 0x1464263446f97c2 0x2aba3bac0ff0742 0xbca557c5eb060e) (w 0x42417a4bad860e 0x19a41a888429773 0x104c20a893a86a3 0x2e3c158838a977b)) (q (w 0x2faa5e4c36f03c6 0x2f566128baf179e 0x2f541a28bc91189 0x10bc5de8bc51162) (w 0x1cb42bb85710a32 0x211c4ab89c110a2 0x19cc340884f1396 0x2f144dc8912978b))) (q (q (w 0x213c4e585710a32 0x20942e449b98d02 0x2f5e12d8bc58ed6 0x15dc5a986ad177a) (w 0x1a4c61c86931752 0x25e442389571382 0x1a0442789cb108a 0x2ea648789b9122a)) (q (w 0x22c404285cf04e1 0xe2c5d080dd131a 0x220c5e184ad056a 0x2f4c20384610826) (w 0x10bc28e852b118a 0xd1c2bb857108a2 0x26e448a8ba91226 0x2704428875d0e5a)))) (q (q (q (w 0x1a0442789cb108e 0x1ed43e64271921e 0xe4c4dcc3b90f6b 0x149c28e83e307c2) (w 0x10c4557456b8ad6 0x15ac36886d50ada 0x8d410e82170436 0x121c3f14aaf80ca)) (q (w 0x2d4c1298aae8fc7 0x2a4442289790d26 0x19411b884f1396 0x2abe34088510eba) (w 0x15ac4898bc70ad9 0x8d410e821b155e 0x24543f188e700ca 0xd145d382b5180a))) (q (q (w 0x75445888c51106 0x9c40e081d10396 0x27044bc8a911396 0x21144278ab50eba) (w 0x243c3408851108e 0x18d2022c1b3008a 0x23d2035c38b00d6 0x28dc1f14045808a)) (q (w 0x19742d241b38aea 0x16cc1df85f1099e 0x15ae27584c884e3 0x12923f1ca390aed) (w 0x24f45c74a37892a 0xab449e8b7c9473 0x25e436a4aaf8562 0x2e8610e823296fb)))))) (q (q (q (q (q (w 0xbda022c0451221 0x7b403542cb8596 0x1d9a035c2b5090e 0x253c2d04ba986c2) (w 0x11442b7494f8282 0x253e084894e978f 0x2f9c1918357070d 0x103a5e9c69314ee)) (q (w 0x28fc4aa447988f2 0xc6442a4be78b42 0x2fae3bc82328633 0x2f3c5f68c250ddd) (w 0x30163498a76979f 0x1daa606cab5103d 0x1f32608c5270a3a 0x50260ac5270a3a))) (q (q (w 0x1d2c365820f17d6 0x231408482ca97d7 0x23c42ae88be983f 0x3106395813a9873) (w 0x1de40a04c438f16 0x3745504779846a 0x2a3c14b8a60988b 0x2d2e0f68b4d1696)) (q (w 0x91a230c4610aed 0x307a623c2b1055a 0xac41c3835706de 0x245410e8a390686) (w 0xbf434385b1121a 0x307e032866f0cce 0x2fac4018c150add 0x50c3c083930e4e)))) (q (q (q (w 0x22c412480dd15f6 0x2f0c0f1898d08ca 0xe1c1c7894f118a 0x21544868c47043a) (w 0x1ac24a7c065059a 0x22c434980dd152a 0xc8c1a383451226 0x239c0328c1f129e)) (q (w 0x199c17e86870b62 0x1c8a54ac0450cde 0xd4449e4ae195c2 0x2bee32d82e286a3) (w 0x1da41d2882d0bd9 0x18fc12585990b2e 0x1d645dc8233046a 0xd7c1ac894d1422))) (q (q (w 0x50416587230e52 0x8742ae88c50212 0x239c032890d122a 0xbf434385b10c12) (w 0x2a54022866f0cce 0x311c06e8bd297d7 0xd1419b89131162 0x2fac473894f068e)) (q (w 0x1a1c2d88a950a32 0x11417e866f0cce 0x24f42ff86e2929f 0x311254ac34314c2) (w 0x7e41c38ab306ae 0x2be442a8a9d173e 0x91a559cb1d1696 0xe1c2ff865b159a))))) (q (q (q (q (w 0x2b3654a86e30dc2 0x26e257cc7b30771 0x133a4dcc51f0a52 0x2fae07f8bd38742) (w 0xf842b783931371 0x86c56d880307c6 0x50416587290e4e 0x243c46284630212)) (q (w 0x2154566835706de 0x16ec47380650b1e 0x253c17e86670d0e 0x16ec54a80450cde) (w 0x19bc33382fd0d0e 0xb2e48a894f008a 0x50c393c9310ae9 0x2a563498a509373))) (q (q (w 0x33c267866105c1 0x1cb40a0814301fe 0x1f8c2bb83a11016 0x2b36032890f08c6) (w 0x243c2318a951225 0x239c5668323068e 0xbf433786670596 0x502165c94f008a)) (q (w 0x24ce4788ab31266 0x17fc53b86910dbd 0xd0c53088ef127a 0x4244998323068e) (w 0x24ce28c88f11872 0x15743968bf71189 0x14642ba89151016 0x24cc032890f08c6)))) (q (q (q (w 0x19bc33386870b76 0xae43e8493385fa 0x128c37b82e10f92 0x50c05d8039019e) (w 0x200c191872d0282 0x28ec53b87811016 0x118c34981b30aea 0x1af20d9c90f1226)) (q (w 0xb743e8c65b163e 0x1cb40a180cf05c2 0xd1c01485711016 0x16ec032858f0366) (w 0x1464499868711ce 0x199c17e894f0596 0x21f20d9c0450cde 0x28e2165c8bf1696))) (q (q (w 0x72c46248038aba 0x253e5a588829267 0x6cc0ea82fd1266 0xeec20741b3808a) (w 0x2a5634a86ac9267 0x1312559c3bf098d 0xfea566c3bb0ab6 0x8925fbc41b073e)) (q (w 0xa4e2d585a50526 0x961fe802507ed 0x129a60fc39f07ed 0xb82622c5711386) (w 0xa5c301485390a6 0x312e5f28a3d1893 0xbda5fecbfd13ad 0x32626c4c701fe))))))) (q (q (q (q (q (q (w 0x26b43684c4f893e 0xe7c1fc4c518ae2 0x315634986d098a7 0x199c62bc2fd0d11) (w 0x1140d984d70cde 0x6ce0438194808b 0x1a1262cc5f90dbd 0x4244604c5b8cd6)) (q (w 0x317e2db84e698bb 0x1af44298c3b05bd 0x1a22630c64f0caa 0x110c3024c5f98be) (w 0x11602288f498c7 0x1312553c691154d 0x1eb44124c658742 0xbd2633c5c90732))) (q (q (w 0x14a42ba4c698446 0x31b62a984c498d7 0x18dc37385d90b2d 0x255c50886b10d22) (w 0x31be33c8847108a 0x15c2638c63916a1 0x1342d34c73900e 0x13633586c70b4a)) (q (w 0x167463ac4490799 0x31e6064817898ef 0x31ee33784db0d11 0x144e28b840b0a25) (w 0x15c428bc9cb109d 0x31fe236858698fb 0x1a4c4c24c818a9e 0xa5404f49858bb6)))) (q (q (q (w 0xf4204fc1b9036e 0x3dc0ac4295888e 0xd0c58d4c8380e6 0x19a45cb4b1b927a) (w 0x3f40058078972f 0x321e41a8618990b 0x322633885f1155d 0xf3263bcc770db9)) (q (w 0x11f42074c8b8086 0x2d960208b64991b 0x12d2647cb890dad 0x15d2648c5711356) (w 0x275a28bc6790a2e 0x17e45c383870c3e 0x29344354c9395de 0x145e2318516949b))) (q (q (w 0x324264ac06d0019 0x111c1e64c978a4a 0x19bc24f84cb0992 0x326e09281569933) (w 0x32762ee83a50b29 0x201630c88050aed 0xe2215bc28d056d 0x2e1264fcb93127a)) (q (w 0xfc0ac4c6198c2 0x1e9c1cc4ca182a6 0x256435a4ca3897a 0x329634d86d492b3) (w 0x169a653c4911735 0x324a065c5a50196 0x2e7c54b435186a2 0x28642b843398672))))) (q (q (q (q (w 0x32a62f086d09433 0x17841d184370879 0x165221bc979128a 0x26f42cc443d937a) (w 0x219e43386129957 0x2c8219cc3391699 0xdbc1c486e3051a 0x2e72656ca9703c6)) (q (w 0x135c5954caf8cd6 0x7b45cf83849657 0x56e0ad81809963 0x265e34989970da5) (w 0x1344659c4830b0d 0x32de27784a6996b 0x27f265cc111096d 0x32ee1c783890636))) (q (q (w 0x160a65ec94d1089 0x36c09e4cbf8406 0x138465f4cc183a2 0x299c50382d69987) (w 0x17e43714cc581ce 0x1b8c14c81bc998f 0x2a660e68a989993 0x46c29281c71921)) (q (w 0x120c268857e9997 0x333e2448584999b 0x334633885f10db9 0xf7a61ac6751869) (w 0x153437143ed87da 0x12842524cd38bee 0x335e33a84ca99ab 0x54a66cc34d0d81)))) (q (q (q (w 0x19d427a4cdb83d2 0x32ee65d82dc89eb 0x33762fb855f0dc5 0xbca60fc025183d) (w 0x1fcc3f64cdf86ae 0x338623985868fe7 0x338e26484470995 0xc04270820302a5)) (q (w 0x339e0f38a2899cb 0xb5a674c2ff05c1 0xb82675c83b0eee 0x134c4e84ced85fa) (w 0x33be15d8bd893a3 0xb5a678c30118f5 0x7d40a944ab8956 0x199c6744cf38602))) (q (q (w 0x33d615d87ce99d3 0x33de33685b10d09 0x132267cc36319dd 0x273267dc4c50096) (w 0x12742074cfd8602 0x106c26584c70882 0x12433784d707fa 0x7f42c140418082)) (q (w 0x19245b28bf68837 0x1c2da83c30d0a 0x312437043c38cda 0x31263358b658dba) (w 0x19f2676c66719d9 0x18ec1798cff997a 0x340e30f838a9a03 0x33ea682c2fb172d)))))) (q (q (q (q (q (w 0x1b02683c64f0cb2 0xaec16b4b6d96da 0x54417d80fc9a13 0xd8c5ad40fd82ae) (w 0x160623b85809a17 0x3bc163849f0199 0xa243184d0d8246 0x344606781509a1f)) (q (w 0x1b8a50ac5411429 0xfe2689c4410886 0x127467d4d1580e6 0x19bc26b86889a2f) (w 0x346e24f84f49a33 0x19bc14980410b55 0x2da020c5b5077e 0xfe268ec481010e))) (q (q (w 0x4a4263806d0882 0x34861e684c49a3f 0x1322689cd130c61 0x120c1ff4d23893a) (w 0x3496036815687ff 0x2d5633f8b55096d 0xe7a693c40b0ac9 0x961fb8025084a)) (q (w 0xbd24b1c0e312c5 0xf246274d2992da 0x313e33a84c70992 0x1a2a695c28d0c09) (w 0x1a2e33684e30cca 0xe7a5aac49316a9 0xd844f4402b8056 0x1a4c4ae4d2d86b6)))) (q (q (q (w 0x31463498c5092bb 0x20f268cc6671a31 0x3a437b483d83e2 0x127450a4d2f81ae) (w 0xc6c0bb4a158a02 0x34ce23b840e9a63 0xc541234d3588da 0x34de35f86bb04da)) (q (w 0x63616e818d071d 0x31b215fc2bf05ad 0x6da636c673093a 0xcbc3584d319a62) (w 0x1ac269dc6931a73 0xd3435e4d3d865a 0x298a69fc6490cae 0x1d9c37a8a63823a))) (q (q (w 0x350e12b86b49a83 0x351614c844f0c05 0x27fc1968d4305a9 0xec25b4d4392ae) (w 0x211455a894505ea 0x24e26a3c11d10a2 0x46c6a4c78b14be 0x309c09e4d4b92e2)) (q (w 0x353e26e8a1a9a9b 0x15c23f1c4630fc5 0x138450d4d518a56 0x274e4e984b49aa7) (w 0x165a6aac05f0285 0x19841714d579036 0x19fc65e82f49ab3 0x35763388aee9ab7))))) (q (q (q (q (w 0x1c240334d5f8be2 0x358620b83dc8e13 0x31ee33382ff18f5 0x133a51fca3f0da5) (w 0x35963738d638cb2 0x25ca6b3c6590991 0x148c3684d699382 0x19ac5344d6b8d26)) (q (w 0x35be33886e09adb 0x50a6b8c0ff099d 0xf542b64d73839e 0x298449e8b369aeb) (w 0x13259bcc9f1726 0x13743424c9f8be2 0x10a413785d49aef 0xe126bcc6c1032a))) (q (q (w 0x142c35f4d7b853a 0x35fe2fc8b869afb 0x1f3a6c0c4410b11 0x9942ea4d838d32) (w 0x1a1c324804c9b0b 0x129a026c5b10be2 0x16c464f4a07940e 0x346e0918d1a993f)) (q (w 0x13d26c3c29d1441 0x141c5b64d8989b2 0x362e19182d496db 0x280a6c6c4890b0d) (w 0xc8c1c74d8f869a 0xae211802a9b23 0x1326c9c66513ad 0x136468d404d8ce2)))) (q (q (q (w 0x306e15a8c1a9a37 0x2caa065c66d0195 0x19bc4e84b2b8cda 0x365633586e093a3) (w 0x9c2345c5b50d15 0x2c64c42718ce6 0x2ff63508bfc9933 0x32325c2c6451709)) (q (w 0x19cc6254c8d88e2 0x31863228c609897 0x632014c6690051 0x14cc21b418d868a) (w 0x2ece0f18bb2886f 0x16a62d486510b59 0xd4221bc455086d 0xd345d943518cd2))) (q (q (w 0x19460628b188b5b 0x116c229805917a1 0xf7e07483dd07be 0x290e58e8a431129) (w 0x19142fe854d0db9 0x2c9c3c84b198c8e 0x96c14183070ec6 0x21c435689350da2)) (q (w 0x297c4ab87cf0eda 0x45405e89390fca 0x1d8a05ec4930586 0x1b4412d8283060e) (w 0x255c43886ad126a 0x47425b87e514be 0x1c5438b84bd0756 0x96c1838ba88e2f)))))))) (q (q (q (q (q (q (q (w 0x255c43886ad126a 0x1d8a58ec7e514be 0x20ec42d86ad04b6 0x2ea6175830706c2) (w 0x101c075817d0f1d 0x21ac43887cf059e 0xea43e48ba90daa 0x1bdc58e84b30746)) (q (w 0x47408886ef0dea 0x5f40b047178e2e 0x17242f0876b09ee 0xc1c1b086f31042) (w 0x1ab449a86d104b6 0x2c744ab88710e66 0x24e43f28a5f1462 0x2ccc24980bd0e2e))) (q (q (w 0x20ea05ec393072a 0xbac37b81618f92 0x24d41d583a9022a 0x25144bc84b3096a) (w 0x1ac405e84a682fb 0xe540be885b0fae 0x1da43e440bd8926 0xc1c1b0825b0c86)) (q (w 0x1ab435883a905d6 0x218c25984b5126a 0x1f5c504894512f2 0x2f624980bd094a) (w 0x5f610f80550465 0x34a2175c4250d81 0x13a227bc94d128a 0x190e2c185850906)))) (q (q (q (w 0x4f40c8c1911271 0x18ec3208ac48e2f 0xc1c18482f08f1f 0x2b0e5618596958b) (w 0x165258ec27904ee 0x44409f4ba98752 0x2f463508d6e9767 0xbca694c63d16b9)) (q (w 0x1fd429e4d6f997a 0xea425b4d978eca 0x19cc24e84ce9b33 0x6fc0ef81769b37) (w 0x328c2524d9d837a 0x45416182f49b3f 0x270455884a49b43 0x9fc2f74da392ae))) (q (q (w 0x12f438a80ea9b4b 0x2a1421783e08e2b 0x92c1074da78746 0x38c06986109b53) (w 0x8cc09f824b01c2 0x54a308c065046a 0x302a6d5c12301de 0x149447f4dad88ca)) (q (w 0x148c4674daf8a56 0x1b9a6d7cdaf1182 0x74c4534db18bfe 0x73443b4db390f2) (w 0x16ba6d9cdb3038e 0x23aa586c671161a 0x160a6dac46908ca 0x26ac49c4d819b02))))) (q (q (q (q (w 0x47438a49ab8ada 0x21626dbc111022a 0x170c25384ad072a 0x19cc2a484ce9b73) (w 0x11f428485849b77 0x32a631c8ca89b7b 0x2f2a591c36f1645 0x36fe309861904a2)) (q (w 0xbcc1788037023d 0xfc02184c69b83 0x2c1658286d69b87 0x371633a83bf162d) (w 0x371e085852f0969 0x1bdc6e4c7bb076d 0x4f401a80e11b97 0x12a26e6cbed0282))) (q (q (w 0x1d9437680e1072e 0x2f7401d83b70f66 0x32e46e681a105ee 0x2ad439689c1128a) (w 0x214442388450a5e 0x42c249867f16ae 0x14b429989e8872f 0x1b1615e86c49b9b)) (q (w 0x11fc6e7c473081d 0x26be33789ae9ba3 0x374e07680f30019 0x101a2b2c4f90ac9) (w 0x12f43834dd59a5e 0x375e26989cc8e0f 0x24726ecc4630c31 0x1c5a6edc66b0cda)))) (q (q (q (w 0x377e06e8ddd8222 0xe2a6f0c4f9081d 0x18fc2cb4de383f2 0x2ad46f2ca1105ea) (w 0x87442888451bcf 0x28fc52d4de98cfe 0x28fe11085e906c2 0x2bba175c42305d5)) (q (w 0x73c4534d7f9afe 0x13542c44deb8392 0x18ec4f34ded8406 0x20c057468d8d1a) (w 0xe2a6f7c06f173e 0x320a6f8c26d04ca 0x34bc3e44c8385f6 0x28a26f9c3a90756))) (q (q (w 0x2ec38a4a2989b2 0x148428d87cc9beb 0x27fc0738af69bef 0xe4c5224af792ae) (w 0xaec08882f29bf3 0x1c0c4e08aa29bf7 0x16ba551c851108e 0x19544294225844a)) (q (w 0x148c05e48538c8a 0x2f7c11a40bd8d26 0x3140ac4bdf8cfe 0x87452d4dfd82ae) (w 0x19fc4288ab51bff 0x45408e8a449c03 0x2afe10e8abe9c07 0x2afa4b2c69312c9)))))) (q (q (q (q (q (w 0x381633f8851156a 0x4fa703c1c90281 0x17144f44e0981c6 0x383633586de9c17) (w 0x8d2707c12302a5 0xea41ee4e11843a 0x1d544ff8aba9c27 0x385e33886de9c2b)) (q (w 0x8d225cc1110971 0x4445ab4e1980be 0x255c4e08ac89c37 0x387624984a49593) (w 0x2cba70fc4e11399 0x10bc5224b2f8092 0xf4602583d09c43 0x1eea690ccfb1a41))) (q (q (w 0x38961da8e238dee 0x2ca2033c70700cd 0x1d8a383c3b3023a 0x303c1784b298e96) (w 0x3442607cab51422 0x124c49c84a701fe 0x389e09384c69a23 0x38a6322865505bd)) (q (w 0x27a2715c065046d 0x1a4c3574e2d8bbe 0x4445198d6a9c5f 0x281a519c5db0a46) (w 0x38c616b8a078926 0x114719c4af09cd 0x118c291856c9c6b 0x25ac4b687f89c6f)))) (q (q (q (w 0x25ae1d488148ff3 0x313a51aca351605 0x38e60f58127168a 0x21b431e88191751) (w 0xea42ed8b03146a 0x38ee03481569753 0x29ea71ecd491bf5 0x11c1e64a7b9526)) (q (w 0x2a4e3658762808f 0x257a25cc5230971 0xaf416a4e3f8206 0x390e5f4876e9c83) (w 0x391629385e70da1 0x4fa723c6f31041 0x116c2bb4e4981a6 0x393603283b49c97))) (q (q (w 0xf8a727c5e10c31 0x9ec11a4e5180ca 0x1d8c10d86ee9ca7 0x41408786f69cab) (w 0x395e2f18762820b 0x184a72cc6931605 0x368a72dc61904a2 0x18dc2cb4e5d8926)) (q (w 0x39862ed8b031cbf 0xf82731c21d1b41 0x4743774e6580c6 0x9ec14185969ccf) (w 0x3704002871e9cd3 0x1a040e38c7c9cd7 0xa9412d861a98fb 0x39be231856c9cdb))))) (q (q (q (q (w 0xf7e1ef83db0ad9 0x8d2738c0e90ddd 0xedc01a8e738076 0x10e421786189ceb) (w 0x12cc01c8df49cef 0x21144a2849316ae 0xe6451b4e798cfe 0x2d5273dc7af080e)) (q (w 0x87c1d982350066 0x2d5633f88510eba 0x39ca73ec43518a9 0x41437b84b700aa) (w 0x39ce34a8b50820b 0x4fa73fc7f70a79 0xec1194e8180aa 0x43c02a84b70077))) (q (q (w 0x43e1a3802880ab 0x7f428586431af1 0x2f461b78bd08c87 0x3a0e0f181fd1185) (w 0x41437b8da900a9 0x1a7c41d41058ea2 0x94c12682368d3f 0x39d2742c6970666)) (q (w 0x1d341d980551b52 0x1eec3c98797097a 0x36a41194055820a 0x372c3a7821d1c22) (w 0x190c4894e878dea 0x190e37588b11202 0x100c20b853d14ca 0x4c425786770732)))) (q (q (q (w 0x12dc219851912ae 0x251408287fd0f5e 0xb34428875d108a 0x19fc42389c1094a) (w 0x14b42034e898926 0x8dc12a80a89d17 0x20ec16087670546 0x244745853d09e2)) (q (w 0x1c343a081db042e 0x1f2437686f50c22 0xe4c1ea83ab0282 0x129474480650752) (w 0x211c4e087110e5a 0x12dc21980dd019e 0x38406981050ffa 0x21443ae8845128a))) (q (q (w 0x184624982cd0cfe 0x3a261198da90469 0x186c1508c1905d1 0x165c2f6864305d3) (w 0x2afc17a835f0c7e 0x104c20b8397043a 0x4c425786770732 0x20d45088957156a)) (q (w 0x41441687af109a 0x21443ae8845128a 0x211c4e084a5059a 0x101a1cbc4930cfe) (w 0x12941cb86438726 0x270430885371b8e 0x3740678519108e 0x34c08284b70866))))))) (q (q (q (q (q (q (w 0x1d74422894501c2 0x124c166867f10a2 0x99430f82b6872f 0x275c1c586e30b5a) (w 0x244c0f1836f0cd2 0x1bac45888c5122a 0x1ad409c8e84856f 0x105c15b85770d5a)) (q (w 0x255c1cc80550826 0x12dc42789cb108e 0x21144a281050f5e 0x190c16688510eba) (w 0x148c28d8525094a 0x12dc2198105072e 0x37407080d30222 0x251470d851916ea))) (q (q (w 0x211c422875d1382 0xb34249867f10a2 0x5c1eb8ca280ab 0xccc11c8364820b) (w 0x1bb437a879b0f32 0xcd411f8796856f 0x2f241a48b8e847f 0x1a4c72e8406872f)) (q (w 0x235a2d6c52d0a66 0x15602a8b7501c6 0x8c2308c5b307ed 0xe8c522461f841e) (w 0xc2c41d46eb872a 0x1e660098c3c8f2f 0x2f26009801b046d 0xd7261ec29f0ec5)))) (q (q (q (w 0x94411b435d8d36 0x37cc34c883a84a3 0x35c24983930dd6 0x3a1605580669b8f) (w 0x93412c8e8b846e 0x24410482d504b3 0x37fc1b0835b0ec6 0xe6420084131b96)) (q (w 0x1c3c69787af1b8e 0xaec06b80e90dde 0x3a3e1ad8ca49d1b 0x3a4615d820912bd) (w 0x1292749c6f70f91 0x104c6514e9587ae 0x3a6600e84a49d2f 0x3a6e34d83070da9))) (q (q (w 0x162a74ec24d0461 0xe8c1d48e9f8ed6 0x3a843b5869e9d43 0x162c41d469f8746) (w 0xa9415087629d47 0x30f61518c3c9d4b 0x30f413a80670465 0x3902753c6ef0ec6)) (q (w 0x3a1411a4e41864e 0x3aa610b87629d0b 0x1f4a755c4011b3d 0x3a941184ead8616) (w 0x85c1184eaf958a 0x3a410689e29d63 0x296c13b82349d67 0x101c34e8d41042e))))) (q (q (q (q (w 0x82425283d70726 0x3ad61d182bb0926 0x129412683d7046d 0x3ad416a830b066a) (w 0x3ad607382bb0926 0x3ad434a86430949 0x124c15d8df31076 0x1d7455a83a30f2a)) (q (w 0x25cc75986ef0dee 0x214438188471382 0x19fc4228115023a 0xa0614080908c87) (w 0xaa441d85910c25 0x8bc6a080a7061e 0x105c20c8e85163a 0x7642528ca30826))) (q (q (w 0x1d0c15d8a110412 0x37fc140821d0ee6 0x124c0738eab1b96 0x3a9a053c6ef0e1e) (w 0x8c416a824d158a 0x3aac6e5821d014e 0x190c4e084930576 0x45402a8eb312e6)) (q (w 0x1d7455a811d0236 0x270442887110e06 0x213441a8845108e 0x15444d840a78cfe) (w 0x2454487890d118a 0x190e74a82368503 0xbec46a84df101d 0x70444d814f1a22)))) (q (q (q (w 0x129465184131d0a 0x2442c7821d00a2 0x46c07f8dcb1d0e 0x270442887110eba) (w 0x21144a284b3108e 0x1c3c06784930cfe 0x2d5c08e81150dde 0x26c6187883a8ee7)) (q (w 0x59c0c14d1185e2 0x2a4176883b03ba 0x12941eb83d51d12 0x94c12a82390122) (w 0x1cbc3878643041e 0x1bd43a786ef0e86 0x1c3e0ee81828c87 0x1d8c61e824d049e))) (q (q (w 0xbb441d81670d3a 0xe4c3758e89042e 0x162c32184a507ae 0x1d7408d83a30752) (w 0x270442887110e72 0x29c5ba8e79108e 0x19fc42289450966 0x1bbc3a1872f0926)) (q (w 0x15408a86f50e9e 0x187a127cb57023a 0x372c3b9821d0472 0x1d7465184010832) (w 0x21144a284b310a2 0x1bd43a784930cfe 0x12945ab811d022a 0x124c33f88471382)))))) (q (q (q (q (q (w 0xbc418681828c3f 0x29461e82c1158a 0x372c743821d00ce 0x1bbc65184010832) (w 0x93c30f84a5014b 0x1d7455a811d022a 0x211c4e088510e72 0x29c5ba80551cf2)) (q (w 0x19fc42289450966 0x1ab2053cb570926 0x3a64053424f8c76 0x19fc42389c116ea) (w 0x45437540a78926 0x3aa2186c3930072 0xb44377883b0d3a 0xc3425380bb1be6))) (q (q (w 0xf5c11a82370412 0x2704428875d072a 0x2d5c2598039108e 0x124c33f8845128a) (w 0x19fc42389c1094a 0x1a7461e42d18926 0xaec08d883b03ae 0x1bb4377856f0e82)) (q (w 0x37cc1ea83930dd6 0x129c25280bb01d2 0x299c42789cb05a2 0x12cc01c88471382) (w 0x19fc422894516ae 0x157c20742d18926 0x5ac0c981b90a0a 0x23141a6838b188e)))) (q (q (q (w 0xc3648a890f1162 0x3a465184130ad9 0x21144a284b30072 0x2d5c25380bb05a2) (w 0x124c42389c1094a 0x29c33f884f1396 0x275446b42d180aa 0x15bc0e980668c3f)) (q (w 0x328c20084131d0e 0x7401c8e791aea 0x25144e584a50966 0x213c05d875d1382) (w 0x2d5c4288847108a 0x29c02a84930cfe 0x357a053c2d116ea 0x236446d88bd06de))) (q (q (w 0x190e17d82dc85a3 0x1a761c983ab0dd5 0x101c25b81191a5d 0x35c24983930d3a) (w 0x1bae26f8cb28233 0x46629a852f0231 0xea3b9c1eb114d 0xcc119403b806a)) (q (w 0xee01d84b7006e 0xb6a5abc0510469 0x372a6bac2090656 0x12dc73cc2f5043a) (w 0x124c08d85350232 0x17b208cc0d70576 0x8746ff859b0506 0x39ec41d8df30b16))))) (q (q (q (q (w 0x2844202840309e2 0x3a1e41684930576 0x1f2441d830f0fa5 0xaec5088a5b0b36) (w 0xb54756883a9d2b 0x3a5410e822b0f92 0x10bc21c8eab07c2 0x1ff415d853d0866)) (q (w 0x176437189149d2b 0x8746ff859b06ae 0x39ec41d8df30b16 0x3a54202840309e2) (w 0x1bd46978a110a32 0x124c15d811901ae 0x1a6c3af4405928a 0x824169895f06b6))) (q (q (w 0x1b3c2cd475f8576 0x9626f9c21d1bfe 0xc2c19a82390122 0xb546f987c91076) (w 0x101c1c984130ebe 0x3a34296853302c6 0x251408c81d9080a 0x39c24982bb1422)) (q (w 0x12f43c9873f1a5e 0x1bb438680050e62 0x1b340b041d981ae 0x58617a82f3043a) (w 0x1d7455a81d90949 0x2a4442389c10e22 0x29c5ba8845109e 0x351c42887031d66)))) (q (q (q (w 0x154249867f0576 0x9662588e7883b3 0x24545e1836f0619 0x385a186c0ff118a) (w 0x246c1b784058be2 0xc3449489211602 0x8ac11480a90c2e 0x17bc04882d514b6)) (q (w 0x1f4c11e830b061e 0xaec3e4883b0d22 0xa9c0eb423d905a 0xa0c2f686c30c36) (w 0x8f410e8dff0b36 0x105c20c8259096e 0x104425283930826 0x1484291851b1bee))) (q (q (w 0x1cfc38681d90a4a 0x12f437686ef105a 0x33c07380d71a5e 0x2ad4053805516ea) (w 0x251442389c10e22 0x20d442789cb1422 0x21443818eb3109a 0x19fc15d8d47108a)) (w 0x1d98926 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,220453289377796),(16,846777897163235461),(18,8744801644813093511366),(20,1139531664621764789),(21,14832672917),(22,108312969494662),(29,12618906059741294002183),(32,1121523315976626377),(34,99512312578073),(35,1035941177416278159),(38,1148554810352263352),(42,8120885273),(51,21761550277852453192908804),(53,76473450466214450390360209),(61,5760397469055007308873330329813009),(70,69787005312664239050012926379311661073),(71,47521807583999111658370392702410997777),(79,549707643026093256057979797638),(82,28319895120148359886791432959965572874546058412036),(83,8120942679),(94,572025878663061577),(97,124824616366432827151122451),(99,837758051981418645),(101,9187550532977523703905),(126,534838459760142148136948793476),(130,2804224892711754342406),(135,139102986371253),(140,56830784602017189731157435886275182596),(173,10478448724796764299284),(175,628941852198629024707126280264),(176,1022661794320878134327400349718),(179,1270082716897075218),(184,9224371956933029240979),(190,1333122116966621191),(196,544759509646406076895413289100),(198,8154289642428672802973),(200,154487692648470),(213,3210012724991264808980),(214,572008835561537558),(217,66498484090639526938181777),(218,136904768757913),(236,68177841807413),(274,74357719596934552016502918),(287,4575067281746162974748),(295,208915598770227),(296,1333125416105574408),(300,51509511881002980529502381352807350276),(303,130870204740245898366582796),(307,9002839869819446468756),(312,77077913371529712034717846),(318,170427658133519),(320,8301809521581955530782),(322,128452426897000134244352014),(323,855785096015569056),(328,136904768684185),(329,9076843046387410583686),(330,1035950524204638342),(347,20936618876463671189268982585958121476),(351,762589200042650530362150666244),(357,7379526391325891215376),(360,77078355863643419344011294),(366,846777897163456660),(371,73751522499506433869217940),(372,940945655644488539371685183516),(373,139101979844796),(386,4648863265240255922206),(392,1878030185027371028),(393,130870721258093759498174490),(396,1130537659439448245),(398,9076897086833086128283),(399,38388006918203397829607477),(412,101165741351057),(414,103915996954781),(416,139100905914525),(424,9408979023553701019829),(426,139103053660317),(430,1720444882952609823),(459,77078097884006443725873309),(462,13423386789),(481,1121523315305422983),(485,202863116861448),(488,1035945575865442455),(495,58492928645919525666363454925742186505),(499,4648863266889523363870),(502,1697897196391268360),(504,7969961827575153287318),(505,1148557008100319404),(506,208915598377019),(511,72846340934460285912645768),(514,1148555360108077246),(515,224306412503116),(525,1013431976714764445),(539,15237582624165011775561),(541,968384434159108228),(542,1544795152240623686),(560,1585320400316006417),(567,66523675000840),(572,1085487370991157449),(592,2793593),(597,3025572305851933671444),(604,12618144956902162350105),(605,2793753),(606,213856219611140),(611,999917878962077846),(614,9408812373322373521543),(634,8523368657784919367830),(635,1860038328989302806),(638,1387154318989631508),(649,138553499295900),(651,4464621025928227135520),(688,33854018585810625662386222),(690,9371954918371362455710),(693,5030646715912979893411511541104790),(697,38388006895683749955239967),(701,74357239909522245437104278),(704,68010268698602297154412704),(709,27112816739),(719,77078097771412606093090966),(720,1396185706023608345),(721,6936768500367971418221),(724,1071984270166769830),(726,15386422095949110960215),(775,208915598368797),(776,72846304000435343800713412),(783,139104999931956),(801,846776246755074196),(808,9076770979995400183955),(809,1013428127551529110),(817,4686035998005518450719),(837,9335174024611331768473),(838,68725315641373),(839,136904768684216),(846,3320805786572240232466),(847,562167408009565600423533772417403038679090),(860,22079373332),(864,139104060407996),(865,1585329197751574560),(866,1387141674538803225),(869,218254736023556),(876,14093884489946221756467),(881,140203706269886),(882,1035914782559625239),(884,27985068052),(885,8892344075503443116185),(886,216055242866692),(887,218254266122244),(888,68723503702036),(889,213858904293420),(890,222652312633348),(891,224851335888900),(892,210562987049040),(893,229256563998828),(894,2810165),(895,3579028655863706583048),(896,1265540635704983572),(897,3547445),(898,227052506890262),(899,13209409044479287279623),(900,123615321494837635043082244),(903,47857968290287031035959950514738823180),(904,3547409),(905,216057927548972),(906,15717068780756244143063044),(907,3468379716618840883220),(910,3252503),(912,3350807),(915,1265564827913945120),(917,3514649),(918,3547417),(921,3318043),(922,1477224663142137873),(923,3514653),(924,3547421),(925,101165807689789),(926,3514655),(930,3318049),(932,3219749),(933,3252517),(934,3285285),(936,3350821),(939,2892073),(940,3481897),(942,3547433),(944,213861052039244),(945,217707194990636),(946,216060075294796),(947,222105241501740),(948,224854020571180),(949,222657145061452),(950,15385134048311459332122),(951,4132331908230449299472),(953,8301759998481479745564),(954,972895723387936791),(956,1771058585455820980232),(957,3800290512154428325892),(960,13422338053),(961,2548009),(963,3449143),(966,38388006967746292265304095),(967,68723503685652),(968,26643054691),(971,15237452002731642806322),(972,162730271219717),(974,9408965508355497582782),(976,3350847),(977,139100570427552),(978,3187015),(980,3219781),(981,3320765255824928448516),(982,3318085),(984,26374619235),(986,179776191578188),(987,3285319),(988,3318087),(992,38386604875566957466009631),(993,1121530463204991160),(994,2941257),(996,27381252195),(997,3318097),(998,217709342736460),(999,1878068121400131634),(1000,76473561182718684783075493),(1001,15053110685878018850874),(1002,3318111),(1004,192970331111500),(1005,170427859386390),(1007,16711622708),(1009,4169401049959085899784),(1011,14020088513050473570349),(1013,31133049957880832490520598),(1015,93089501958331363569598470),(1016,9002839869819446263945),(1017,188570405322774),(1020,14130777969297078075414),(1021,9335178535360402260172),(1025,9408947495605785428127),(1026,4169459609949052469280),(1027,2891897),(1028,544968543817842708),(1030,66524480446484),(1031,8486403092793753395252),(1032,119998505593084561550655492),(1033,1824010081726464031),(1034,38388006967746292265566256),(1036,3449191),(1037,3481959),(1045,8855473082259450224692),(1049,4464621031974131597329),(1050,3481969),(1051,1148555909729329329),(1053,1860053722890649650),(1054,1148541614467514527),(1055,1148519071861825696),(1056,71636529450430094686429320),(1057,9408979022454189424813),(1060,9408965512753543889007),(1061,7047444454062500708488),(1065,1112492474403037317),(1066,1098981675722277045),(1067,8117414159882596360340),(1068,373841655125557252),(1070,10330415389651463372805),(1071,186921540362265),(1075,1724940787072729168),(1076,12101573072442572177416),(1173,12618036868861838114889),(1174,12618036870511105556559),(1175,238047488950280),(1176,2892057),(1177,981902929958609095),(1178,1720444885033271358),(1179,1720444885033271327),(1180,188022797295638),(1181,1711554783767003204),(1182,17114325164),(1183,1720444882952806462),(1184,169328817643545),(1185,9408812373322977894598),(1186,3383639),(1187,1544778657552711688),(1188,13209264929290070573078),(1189,463922444504735766),(1190,3383607),(1191,101167217762320),(1192,2287634973514098982932),(1193,279252316102795286),(1194,1720444885033295903),(1195,3416445),(1196,4612172460518827065376),(1197,4612235516962065334352),(1198,4686036004055785652256),(1199,767561209891756051635894272004),(1200,131401304367238),(1201,1261055727976579097),(1202,14093884498193834369086),(1203,140203706269907),(1204,14094708658023879393302),(1205,38388006967746292265590832),(1206,1540282755446104086),(1207,170428463489046),(1208,1396163717401845791),(1209,22817726484),(1210,9408839395470833500310),(1211,9408812373322977501337),(1212,3383679),(1213,38388007008281438160666684),(1214,4686036011752165457980),(1215,572025877991751711),(1216,87421443301508),(1217,8523538463),(1218,4686036006805302992976),(1219,11363464594523139842073),(1220,1139546511787262172),(1221,1134995625105686558),(1222,12819202207),(1223,7969822189595405762696),(1224,1121515614495309896),(1225,977365239832772680),(1226,977347096280104984),(1227,572025880273862718),(1228,1148557009576755388),(1229,51682885156884),(1230,1116981226327769118),(1231,616567892746951952956283404412),(1232,2531613),(1233,75264635254997319425065032),(1234,9335065929974206242976),(1235,88520954478622),(1236,140204712886453),(1237,436900846740570134),(1238,3137889),(1239,1139547610493419735),(1240,15237452002731777024050),(1241,1121530463137759433),(1242,3449141),(1243,977365238222078024),(1244,29319919473846178935898120),(1245,1148555360443490463),(1246,2941271),(1247,2548021),(1248,3416405),(1249,2892117),(1250,1855536379099480096),(1251,1544788004810915872),(1252,3579091736498885148704),(1253,3514721),(1254,1139547611432943800),(1255,3449173),(1256,9187491976835109216406),(1257,115465033918161135642271766),(1258,139104999932085),(1259,1148557009576886460),(1260,725166411693146140),(1261,57429843203460139597349006),(1262,1121528812863561912),(1263,9113790554088039424148),(1264,8006697660043565269044),(1265,169328347742228),(1266,8302007725051375820960),(1267,68723033915421),(1268,3320765255823988736044),(1269,1121530462735098040),(1270,73752444890753310780997704),(1271,1148519071861694617),(1272,9076901584935490994326),(1273,306262368525123592),(1274,2531449),(1275,66524010545172),(1276,1148541610709139598),(1277,9335151500565008490670),(1278,105015844151461),(1279,3416373),(1280,1139543211641512124),(1281,1139543210634739869),(1282,1265544484197122068),(1283,20737351700),(1284,3514709),(1285,810736453881167924),(1286,725165861937872926),(1287,25300713492),(1288,3383655),(1289,1720444883154198590),(1290,1139534415481462938),(1291,9335065933273479381197),(1292,4686022487209387999264),(1293,1148554810553467064),(1294,972877035851686024),(1295,118207768879236),(1296,1139511872606937241),(1297,3121461),(1298,4612235486722340921369),(1299,3121529),(1300,64987179116064012466552977),(1301,65289410679057909309161617),(1302,169328817643556),(1303,65289410679057909577621637),(1304,3449175),(1305,38388006967746292936794137),(1306,314473646385412919117069566022),(1307,22817759300),(1308,1148553161084747948),(1309,29319919473868721944264712),(1310,1148557009711120606),(1311,572024229797994543),(1312,4686022485557972975654),(1313,109961364504585),(1314,3320765255821304053764),(1315,2140029502323630850052),(1316,139100905971886),(1317,1085498367650930864),(1318,210564866326588),(1319,194072191909948),(1320,4612235510913610252320),(1321,309519165997544756919897989124),(1322,12618144956902162448454),(1323,2793801),(1324,1139531116677685405),(1325,170428463489062),(1326,572025878663004191),(1327,3514711),(1328,12685058222),(1329,170430141186055),(1330,208915733127276),(1331,186922480082973),(1332,136905708339381),(1333,188572754493520),(1334,8523404687681248616600),(1335,33854018585804027250196524),(1336,1585320401456832537),(1337,572010484829044756),(1338,1400652473018236948),(1339,4612235510914549776416),(1340,1139506924200648861),(1341,34155733401243940500439048),(1342,1753171),(1343,104465417109565),(1344,104465416298529),(1345,4685909891720340357152),(1346,188022797295686),(1347,1333105625097617433),(1348,1612349146651058246),(1349,140204578291884),(1350,188569599918102),(1351,855785096418164881),(1352,3514697),(1353,2140029502324100751364),(1354,208915598770267),(1355,101166882218141),(1356,12987016787982039638033),(1357,98966515687445),(1358,1148521271421829265),(1359,67102393593621030745907350),(1360,279240771163594772),(1361,207261498900500),(1362,103365838430368),(1363,208924055150717),(1364,16712114228),(1365,1080950780511256639),(1366,1261025489527685137),(1367,1148553161084879025),(1368,1711436586065436741),(1369,8523395679932774949014),(1370,3547447),(1371,12101573072442572193800),(1372,12101573072442572193817),(1373,169328347742233),(1374,783720903834050715),(1375,1396172513494687769),(1376,208923115102330),(1377,13209264933140576059430),(1378,170428396429350),(1379,563017030879035412),(1380,229256563884052),(1381,226507784814612),(1382,74356907868128919269482655),(1383,229256563556412),(1384,4169450602749797728288),(1385,2531609),(1386,900805692213108757),(1387,1387137825643986969),(1388,571986291881926681),(1389,3481929),(1390,900799097895395409),(1391,3210102802481169088534),(1392,1265538985632194585),(1393,6287861431433376282501581629440006),(1394,1950087779065298969),(1395,369312763308326932),(1396,18858262548),(1397,193529012559904),(1398,153933775577095),(1399,1148557009711120574),(1400,1540300898059345990),(1401,170437120409622),(1402,62870636653085369849487502),(1403,1878069768117198877),(1404,14462706768234515324934),(1405,9261364504478491115668),(1406,1927609364018274324),(1407,1477242805084012561),(1409,14093884496544566927454),(1410,38387564232372776082063408),(1411,38388006967750141026107440),(1412,3137895),(1413,1121530463808970936),(1414,77077544414117043620905126),(1415,8855513620157480304784),(1416,1535771458297954312),(1417,1121520016703291573),(1418,74357239914028594649227462),(1419,9076811514592278274246),(1420,1148552610657870031),(1421,9408699766287916859540),(1422,13209264929288661360678),(1423,131957301944485),(1424,12685000861),(1425,1148555360443572383),(1426,572025877656207380),(1427,38387490413869084560539692),(1428,161082346160172),(1429,9187577554024458166456),(1430,1855545176266244144),(1431,7969822193993922060423),(1432,463918595274096660),(1433,69827377684511),(1434,1085470876638642335),(1435,1148550408480137376),(1436,8302007728900270194847),(1437,196819494387782),(1438,8892344072205848141984),(1439,8302021240249377882269),(1440,102769025195247311723372564),(1441,9372081014208897974367),(1442,7969822190145161576581),(1443,1121528813870317752),(1444,6936804533563037032601),(1445,101167217762449),(1446,103366442344593),(1447,76473561092628550025388180),(1448,68727665008700),(1449,69827377963068),(1450,544992185599524871),(1451,162736915218470),(1452,75564874335441879278280861),(1453,572025880273731646),(1454,8120844308),(1455,11678310551),(1456,12819161239),(1457,22818234450),(1458,77078245480486929828659406),(1459,7010483411371250794591),(1460,1022418282630906004),(1461,9408965512751396298927),(1462,9335065929974206136480),(1463,9408852906269715513494),(1464,1261048029985841174),(1465,62871559003799854343397511),(1466,8120885268),(1467,314474553079809151437581451295),(1468,1139531664621674661),(1469,1080947483116707864),(1470,1860056473280430142),(1471,1080973871395962929),(1472,16107307057),(1473,1013411083040686239),(1474,9335165022359006937269),(1475,16980091054),(1476,9076838540037124833391),(1477,77078245480483081605071047),(1478,1121528813467541688),(1479,9408947495606255337644),(1480,11438129878859730870294),(1481,1085468677414166688),(1482,9408947485157673500831),(1483,1139511872942506132),(1484,1351821),(1485,9076766473646993752159),(1486,1148557009710989502),(1487,12483698833),(1488,162734633418760),(1489,88521222373392),(1490,77078245219249011094184093),(1491,968373436358566035),(1492,38387896287281850478157897),(1493,9261373529272213880982),(1494,1396149423549333526),(1495,1585320401255530527),(1496,118208171532420),(1497,1261055726097432584),(1498,1720444884831576111),(1499,14094708658023879139353),(1500,1396143374825938969),(1501,1148557007630352543),(1502,1711554783766782029),(1503,1148521270884950173),(1504,186922479886361),(1506,4132561614353581309996),(1507,1585381974309847072),(1508,162730942308357),(1509,4575283472122610548780),(1510,186924292218900),(1511,1788082985841713177),(1512,1148557008704356511),(1513,9076798001593969721415),(1514,871594416043300410425390391321),(1515,4132561614353581310013),(1516,1396149972701011993),(1517,170428463235091),(1518,170428463259667),(1519,66523675017224),(1520,2433145),(1521,76473782561672415382306988),(1522,1148557008100319422),(1523,4686035998004511760409),(1524,170432825614374),(1525,9076798001593969074199),(1526,1261025489930362899),(1527,1148540514956067020),(1528,1139544860908814523),(1529,140204712845471),(1530,11879620740),(1531,8560262138234951237764),(1532,1720497661725851710),(1533,1720444884026662943),(1534,1148557009576632508),(1535,9408812373322977894601),(1536,122609976574111),(1537,8523395679932775022793),(1538,4686035998008270094368),(1539,103365905481791),(1540,2250764014361342476316),(1541,66526963695648),(1542,2941239),(1543,15976740411108122673190),(1544,1824027674583752780),(1545,170427591024662),(1546,1783495277937418316),(1547,1396143375564267558),(1548,208915598286893),(1549,1148550408748392593),(1550,1612345298024325127),(1551,8560262142083645120710),(1552,9408974517205159870566),(1553,9335151479123860553876),(1554,153933775577093),(1555,2302073),(1556,1148550411634589886),(1557,544953148775776264),(1558,9298163434072474353694),(1559,170437120507942),(1560,11732696752056516853790),(1561,1139531664151838868),(1562,8781695141208057897161),(1563,1477224663142154265),(1564,8228216240753963761694),(1565,1139543212782035076),(1566,217707195015185),(1567,10469187605),(1568,15827450544176243048456),(1569,11474018942780788867080),(1570,436900846404632596),(1571,16174760113),(1572,77078245493997728710770894),(1573,77078356133924276226678990),(1574,93699942347398218380722214),(1575,8523395679932774531204),(1576,4686036005155297280032),(1577,65289669023569476798447748),(1578,1720444885033402462),(1579,1121531563521802421),(1580,9408965512754818957487),(1581,1148554810553598168),(1582,963857187447447575),(1583,5050929131561961719255896442732696),(1584,1139546508028739765),(1585,1144046262788169902),(1586,9076798002144061571143),(1587,33853944681730844303654916),(1588,1396172512689307655),(1589,12986944721041146249247),(1590,1148538315999994054),(1591,5172623582532897679578209060356134),(1592,68727597588540),(1593,66526963810336),(1594,1076486768202145926),(1595,631424986976117399559463297158),(1596,981886983952621719),(1597,136903627546777),(1598,544988887534264349),(1599,8302034751047723458720),(1600,8302007724501753921695),(1601,7969898762884168753285),(1602,60452932511241459324756100),(1603,1914091971422060592),(1604,140203907670193),(1605,1035941177416278153),(1606,132506252427473),(1607,7748489604918071411913246125047870),(1608,3579091736498884837398),(1609,77078356160953571847159992),(1610,905307647540011140),(1611,3579060208549358723094),(1612,75264118746180302954217619),(1613,65288783381672462371586183),(1614,13208377720165357969481),(1615,1148554810352263394),(1616,7969822190145161560199),(1617,2804229396311381688324),(1618,1720444882952634427),(1619,9076766467046702309459),(1620,14093884491595489370191),(1621,1544791303614152742),(1622,1148539963119493277),(1623,1148557009912316094),(1624,7010609527006505984145),(1625,8892344075504450085024),(1626,8892344075504382976160),(1627,186923352809492),(1628,1540278906820018201),(1629,6936804533562768580756),(1630,3088695),(1631,1013431976714764441),(1632,10330613559580208341014),(1633,1121520017173348505),(1634,369328158350393373),(1635,1148550411030347951),(1636,77077212210581484134981782),(1637,436896998113927197),(1638,8892344075504718635209),(1639,8892344075504718184593),(1640,1148555360108077278),(1641,1148550411231813822),(1642,8120844356),(1643,8523368657784919343254),(1644,139104060407965),(1645,7969822189595405762708),(1646,1148550410023714975),(1647,170437120507926),(1648,8302034751047723122833),(1649,9076770979996205965462),(1650,1121520012542263444),(1651,65289410566464070132859025),(1652,9187325324955051303060),(1653,36875853429412795251048468),(1654,1121499673456427156),(1655,1396149972902338585),(1656,136905573982361),(1657,9187451412548800397460),(1658,1878068121400131637),(1659,1121530463808970968),(1660,1396185707030241305),(1661,9076798002144061571207),(1662,1139547611432943769),(1663,2547833),(1664,67628085788694),(1665,8892407134143825543328),(1666,1139510222265720980),(1667,1130525566757953671),(1668,169328817643540),(1669,572025880273731615),(1670,968373436022988947),(1671,8892402629995650343087),(1672,124833028297934009629294630),(1673,77077913403062605470744752),(1674,65289669010057028514816133),(1675,9076798003793396162695),(1676,1121514518205628597),(1677,1040449724912705683),(1678,72845344589573134576918664),(1679,534855084371945943980223701127),(1680,609136020754362200886062203080),(1681,9076798003793396162710),(1682,65289410679057909309161607),(1683,9371954918370355814558),(1684,8120983572),(1685,1144046262788145329),(1686,4685878361574743728172),(1687,224853684822022),(1688,4503234731599910820776388678795406),(1689,1013429776953229513),(1690,123709689569481),(1691,9335178535359059845294),(1692,1711436586065240093),(1693,1711437685778194461),(1694,1711436586065240109),(1695,139104060465309),(1696,767549120633559906445403766788),(1697,1878069767647412269),(1698,131957436235919),(1699,1697904893777821703),(1700,170980367065110),(1701,423386197889818655),(1702,544953148775776276),(1703,9408961008054606307512),(1704,1585336894332600351),(1705,9408961008054606168217),(1706,1261025489527668753),(1707,1914090321685004326),(1708,9002961468658854166676),(1709,66523809234966),(1710,1148557009174192318),(1711,1148557009375518910),(1712,12101555048698482335814),(1713,9261373532570748764310),(1714,631423777755100336306609701014),(1715,9261373532570816012438),(1716,27985109012),(1717,14093884498193632993367),(1718,140204444549301),(1719,207262102994966),(1720,9076798001593970114583),(1721,10330307299411780313096),(1722,1387137825308385300),(1723,9187586568371679535305),(1724,76473413518675958738165908),(1725,855787295642746929),(1726,9335178535359395365021),(1727,9408979023553701068989),(1728,1013430876934627488),(1729,15385156568508619440178),(1730,131957301805233),(1731,1139511871331835953),(1732,8523364151435908554902),(1733,1387212592636117028),(1734,8892344075504449749137),(1735,139104395829405),(1736,101166882226237),(1737,1148557009912430780),(1738,1148555360644874430),(1739,38084705520614419095715870),(1740,12618036865013211799574),(1741,9408839397120100843670),(1742,4503234731298638596562915014361230),(1743,102761720275584723523256324),(1744,170430141087763),(1745,1878069772278186061),(1746,13503584176538181550119),(1747,12619050174929168834568),(1748,1315079681783144452),(1749,65289927187903518518485139),(1750,544988886124986385),(1751,1144031963700273247),(1752,77078245480481981489201327),(1753,711654512695975969),(1754,1080973868241920017),(1755,3209967671400791711748),(1756,841837009815376639996708683782),(1757,9408852905719624155286),(1758,8892344075503711551645),(1759,911161349783907541930933338188),(1760,767606847874518218509843103762),(1761,999917878961578119),(1762,8523409192380991725769),(1763,68623971363839578052415451584230760454),(1764,15053002574194771812358),(1765,30830486416546749686530052),(1766,38386900045993434027507756),(1767,1013429776953213073),(1768,123709689569425),(1769,86321931657350),(1770,3320765255823652986886),(1771,9335174032859279843512),(1772,13577312605487772540976),(1773,136905774579814),(1774,423386195876323348),(1775,423386195876356121),(1776,122610379243724),(1777,855787295105851537),(1778,15238406781248626540566),(1779,15976740414958627766294),(1780,66527836299286),(1781,711654505246302225),(1782,1013430876867526809),(1783,56221433906189822879449221),(1784,130304879992992),(1785,108210298408848794959003701),(1786,15717068780757343856017412),(1787,1783478785128718412),(1788,27203708962205362278154244),(1789,1396163717401845785),(1790,7969822190145161552008),(1791,170431215026229),(1792,66527366201397),(1793,3320805789321354469380),(1794,544992183921664025),(1795,10330316306611169271816),(1796,1261037034399776776),(1797,309519165997544756920166334510),(1798,1148555360645005502),(1799,65289927187891973176590483),(1800,162734633517064),(1801,12101528030949210136644),(1802,163281033789465),(1804,1333091880531075089),(1805,66526762426393),(1806,22817726532),(1807,9335174032859279589529),(1808,28715308994614063085436932),(1809,179771359150084),(1810,25994783138088232987705348),(1811,8191327264457341788313),(1812,1112492474403037348),(1813,1333105625097601049),(1814,279808000370424894123485380652),(1815,1711437685778645052),(1816,391846156487245844),(1817,1008925626965622871),(1818,67707852686166665206702105),(1819,12987079847173117632585),(1820,571996308418526274350874878105),(1821,65288783381669163635449991),(1822,3468379733113394372630),(1823,6287861431433265575005095307821060),(1824,1387177408666705956),(1825,767561211883999909098155196432),(1826,14093884496543895789647),(1827,200664764760108),(1828,1261021641035636744),(1829,1585320400316342304),(1830,98530627489892761056911366),(1831,13577375657530682368048),(1832,1477224663142137881),(1833,1333100127539552264),(1834,2140029502325040234500),(1835,14610393325660497461292),(1836,14093884498193834369118),(1837,1657386792661942317),(1838,1878069772278227021),(1839,1612356293946564646),(1840,115465624213973144219402278),(1841,170431215230995),(1842,1477224663142154257),(1843,1787976882365546500),(1844,1612345298024652847),(1845,6287759921558969930386237879795716),(1846,1657386790648520749),(1847,1585329197751713865),(1848,1787958190533656582),(1849,68727597654076),(1850,98538375230493961570803760),(1851,1657386791655301168),(1853,15054074430906354434052),(1854,14093884498192559104071),(1855,120897230973367289347948574),(1856,1261021641035644935),(1857,88521222914078),(1858,27040813300871025591827544904630275637930446864388),(1859,37729560915577235245169875787774440832357911142404),(1860,10921787571317099266052),(1861,27040813300871025591822593144473134116830850367492),(1863,210015244501051),(1864,767561209891769558586485686276),(1865,459421589025374212),(1867,2988696837048477204484),(1869,1720444882952626235),(1870,1333099027826524196),(1871,459421593857802316),(1872,3652860698394811244615),(1873,15238830126210602385458),(1874,217710886076465),(1875,49182896321149205739581397796527325188),(1879,119695094456301604420501540),(1880,162730942521380),(1881,20669964293)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755178,get4 s2755178 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755178 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1afc459850b1205 0x1a8437086450ce2 0xc3673b85c8847b 0x3aba187c21d0b35) (w 0x1f24739821d05a6 0x2ad42788e871076 0x1bbc37a89c10eba 0x21443818eb301ae)) (q (w 0x351c5ba8d2f0b5a 0x211c24988450576 0x3ac43b3475f8cfe 0x75c1698327187a) (w 0x105c2bb8d430d6a 0x255c203853d0826 0x1ad2580c7fd0576 0xb54104822f061a))) (q (q (w 0x8be20082bb0e06 0x85c52d82770461 0x8bc169832d0ece 0xc3c3e4883b0d2e) (w 0x10bc21c839907c2 0x1d7c58084010866 0x16b439f84a50232 0x1bd437787af104e)) (q (w 0x2dd406b8d2f097a 0x1d7455a80a700aa 0x2a44508894512ae 0x213441a884f1396) (w 0x211c4e081d914ce 0x211442887031d66 0x124c33f82bb1a8e 0x1b242ed8ea28233)))) (q (q (q (w 0x8be12b823683b3 0x3a241cc87ad0e9d 0x12dc019803707c2 0xc360008433085e) (w 0x1647448037096d 0x1dac3d5874f0756 0x2914000c001061a 0xc3a364c52f0a6a)) (q (w 0x1b8c46c880f0bb2 0x1a84591836f0ce2 0x1d7e366883a8e7f 0x1d7c3d6c11517b5) (w 0x5c119475f8586 0x203e6d086f7003e 0x291600e869d1b95 0x229448582031a09))) (q (q (w 0x80c58d83889603 0x2f6e1a38bc385f6 0x235c4808b011136 0x244c5ba80cf0a6e) (w 0x385e01a8e889a0b 0x385c25b4e798436 0x1d24376811d0436 0x1e9410e83b69c2f)) (q (w 0x1d443d38e79101e 0x1e962018e7b0732 0x176431f8c2f0dc5 0x39ee10e830f0b32) (w 0x542743c393076d 0x230c272888103ce 0x17f42074e8d9132 0x2f6e5ed889c9d2b))))) (q (q (q (q (w 0x185a140c2811201 0x9241408ea5045e 0xb0410b8da50ec6 0x1f243a3883b1d12) (w 0xf5c37b86ef097a 0x13c43d283ab07aa 0x385c3fa88290a7a 0x2362117c9450926)) (q (w 0x2e7411e8671068e 0xa0658088e0847b 0x3543d683570479 0xa0400e8519045e) (w 0x1e9473f422f819e 0xecc6cc8da1000a 0x124c258822f043a 0x28f2117c01d128a))) (q (q (w 0xb445ed86711d2a 0x8f6350861f0a0e 0x83c12a82530305 0x77411e8ea50462) (w 0x3a2402880631d1a 0x20ec1e982c105da 0x13b427884f31946 0x1f243a3853d0806)) (q (w 0x1bbc25e87410fea 0x4746db8e170dee 0x12dc73d80ff0176 0x146424984af045e) (w 0xa0400e8a11128a 0x1cfc45e422f819e 0x1404283840e847b 0x3a3411e89a904ab)))) (q (q (q (w 0xf4c6d3805100c6 0x12dc07f80bb1946 0x10b42008433061a 0x124c2578281045e) (w 0x33c50889450a32 0x92c3b7422f803a 0xb043a58c13187a 0x351c01d8e791cea)) (q (w 0x385c3d98a450d3a 0x21443ae8ab50926 0x8f600e8845128a 0x162c3dc8e870ed5) (w 0x124c11e80030ebe 0x14b44288ab5108a 0x3a92140c4b10a66 0x39e473a82c10e96))) (q (q (w 0x291434e87b31a8e 0x21443ae84931c2e 0xf5e00e8845128a 0x3a943b585c70c29) (w 0xd6c2c587910ec6 0x1eb43af82170d9e 0x124c14083d71b42 0x341411785330a5a)) (q (w 0x2a44426883516ea 0x1ce442389c1109e 0x21144288ab50eba 0x1292140c6770cfe) (w 0x2ad433b8493045e 0x270442887390eba 0x213c5488845108e 0x341433f884d106a)))))) (q (q (q (q (q (w 0x29c08c86ab16ea 0x270470e422f80aa 0x3a92276c67f108e 0x184c30d81d90582) (w 0x8b45f48c3c8c2b 0x1c3a116c6ef00ce 0x59c7538c3d049a 0x3a24176883b0d36)) (q (w 0x1cc43778da9045a 0x185e25e8747000a 0x1d9c745817f04bd 0xbc410b822b0122) (w 0x2ad441d869b0d9a 0x97e37a87110eba 0xbb411882071845 0x772387c6690572))) (q (q (w 0x94c04881830152 0x8dc11a895f042e 0x20ec12f869b02ce 0x105c20c86170e1e) (w 0x2ad420384130726 0x33c38887390eba 0x2ec00287310dee 0x1d043e488d7003a)) (q (w 0x36dc70b86f70e1a 0xa0425b80bb023a 0x1d7424984ed003a 0x19fc422894510a2) (w 0x15408c8d0516ea 0x8bc299852d0d56 0x1b3c18740a9814e 0xb9415c825905e2)))) (q (q (q (w 0x8b41188207068e 0x33c33484070726 0x203c11785330a5a 0x1c1c25e87471d12) (w 0x368442289451422 0x74054821d156a 0x154053811916ea 0x77633f88510eba)) (q (w 0x234430a86eb11b5 0x101c2098393082e 0x77446a88931416 0x7440786ef0dea) (w 0x20d43ae85190926 0x15408c8b75109a 0x29c11785330a5a 0x1c1c4288ab51b42))) (q (q (w 0x251450880a9043a 0x124c252867f108a 0x2a633f88471382 0x20ea0eec2c11a21) (w 0x7743e98c3d0e1e 0x1bdc3558e8900ce 0x8b625e87470dde 0x74c03382a9046d)) (q (w 0x8ec185820f0306 0xbb441d87d302ce 0x1bdc355822d042e 0x12f43a380050e62) (w 0x186c13c85ee8307 0x10640c1822d8c26 0x12dc2098393082e 0x1bdc52287c9080e))))) (q (q (q (q (w 0x20d439c8ab50e2a 0x148c2908525109a 0x33c05380a90a36 0x7470b88290ee2) (w 0x21443ae8845128a 0x124c02a81190cfe 0x12dc1eb823c8307 0x4642498183023a)) (q (w 0x148433f8845128a 0x60e05380a90a36 0x22f44708bd111b1 0x966618883a845f) (w 0x1ecc3dd87b10f42 0x3a844d8869e84bf 0x85c12f83b70726 0x2fc6d087ad096e))) (q (q (w 0x8bc0c18003022a 0x2ad428c81190926 0x19fc422894510a2 0x148c29085250d56) (w 0x60e05380a90a36 0x17b431f828305e1 0x8be10e830f0b32 0x19c12fc1d30aed)) (q (w 0x272c20384130726 0x2a428d8521109e 0x3a244078715014e 0x284438384bd0e8e) (w 0x2ad46d08845128a 0x7410e811900aa 0x60c33f88510eba 0x211c4e08493094a)))) (q (q (q (w 0x270424984a70cfe 0x1e5a054c67f108e 0x9643d641838582 0x203c37b8217017e) (w 0x412cc7a1003a 0x14942038df70f22 0x251428d85230a42 0x9646e484b68503)) (q (w 0x18dc0bf8d471b6e 0x397435a85770c76 0x104c1c984171226 0x149405481190926) (w 0x7405385230a42 0x255c428875d156a 0x272c4228945108e 0x124c140867f109e))) (q (q (w 0x2ad44228119014e 0x213c54888510eba 0x95c10742818cfe 0x124c1408cd48553) (w 0xdc0198e888503 0xec6d48e75096e 0x12dc1d587a48617 0x29c249811d0002)) (q (w 0x21443ae8ab50232 0x21144a288471382 0x13b633f884f1522 0x39cc2f7c25b0b91) (w 0x269c0a746158d5a 0x7c46c6461785f6 0x8b415482308d3f 0x3a241ed86151d4a))))))) (q (q (q (q (q (q (w 0x21443ae811905da 0x213441a884712ae 0xb0405384f10cfe 0x1acc12b8250845b) (w 0x3a2410b87670662 0xb0411684b7020a 0x101c3a384f11076 0x328c41385ad0f92)) (q (w 0x1bdc37784bd0dea 0x211c4ab80a709da 0x21144a28e171052 0x46433f88510eba) (w 0x13a434f422d8926 0x13a6448889f10ea 0x236446d836f1851 0x13a430b88bd11c2))) (q (q (w 0x183c75244e99d1a 0x14403184e91cee 0x328c07f83d31b4e 0x14cc18684b70dde) (w 0x12bc06a822d0866 0x15408c86770926 0xa0406780a70a32 0x211c4ab88510eba)) (q (w 0x213c5488845128a 0x7433f884d106a 0xd941838b50845b 0x13c441d87c90f42) (w 0x96c696430d9b2e 0xc342968b5314ca 0x2fc6d087ad042e 0x12dc21984ed0e2a)))) (q (q (q (w 0x29c249822d1b6e 0x2ad414080550232 0x2514423895710a2 0x8b600e867f108a) (w 0x1b8c1c485ff14c1 0x1e443af430d86de 0x420387cd0dee 0xc34494852d0a66)) (q (w 0x246c466898b05f6 0x124c11688df1146 0x29c28c80550232 0x1d7455a82810152) (w 0x2a44422894510a2 0x600e867f109e 0x1ec43db830b04b1 0x1fd43fb87fd0e92))) (q (q (w 0x8b600e89450a7a 0x54c090c1210019 0x137c64182599942 0x24244c588ef05f6) (w 0x29945a188df1146 0xe4c20b822d0d8e 0x12bc00084010806 0x15408c80a70926)) (q (w 0x211414080cf0152 0x255c428875d156a 0x2982000c67f108e 0x80c5e1838d051a) (w 0x2e44338889d05f6 0xe22116c9010dc6 0xbec101830b868a 0x8b4452890b1176))))) (q (q (q (q (w 0x20ec1ab88d7045b 0x162c06a80bf0f5a 0x33c28c88130d92 0x2a44428875d156a) (w 0xa0429b801d109e 0x46c02a80a70232 0x19fc42289450002 0x1ec441d430d8926)) (q (w 0xedc1ab87b3045a 0xc06a80bf0f5a 0x214455a8519047a 0xe4c29785350a6e) (w 0x12dc06780a7061a 0x21144a280010236 0x46414084930cfe 0x3541eb400380aa))) (q (q (w 0x20d4423895705d2 0x12dc2978535109a 0x104c42289450236 0x4682830d082e) (w 0x46433f80a70502 0x235a000c49300aa 0x129408c80010006 0x124c33f88471382)) (q (w 0x1ac419885c88003 0x307455b86370d5a 0x36641d480591042 0x101c3d587610dee) (w 0x15dc0bf86b48007 0x3540018413082e 0x74053851b0a42 0x211c4ab849319aa)))) (q (q (q (w 0x2a444228a11128a 0xe33c884f1396 0xec5aa874d1b51 0x124c07587150e32) (w 0x21443ae80550232 0xee33f8845128a 0xe14103829d0461 0x398c01d40bf85ba)) (q (w 0x124c66a801d0006 0x19fc4288ab50002 0x74c15380aa8007 0x2cdc04880671242) (w 0x3a2420983930832 0x1d1c252840704e6 0x12f437b8a610e1a 0x1e6405f8e170e2a))) (q (q (w 0x7a41b78da10e0e 0x2334494821d05f6 0x284400188df1146 0x1d7438889c1128a) (w 0x21444238845156a 0x1484291851b0cfe 0x46405384930a4a 0x406780a900aa)) (q (w 0x22640f888908007 0x80c457403b934e 0x177c1b2409183ea 0x18fc117860f05e2) (w 0x87418785990872 0xea43d2853c8157 0x255c00180ab0866 0x385c41487f50f36)))))) (q (q (q (q (q (w 0x129405386f70b5a 0x1543ae87990e2a 0x251450887070232 0x410e8da1108a) (w 0x211c4e08851156a 0x3a12055c4930cfe 0x10640d081a9014a 0xbdc6cc84b70826)) (q (w 0x29c249811b0d92 0x213c54887110e72 0x1543ae87990e2a 0x251450887070232) (w 0x2ad410e8da1108a 0x1294055867f10a2 0x211c4e080010926 0x366447740a58cfe))) (q (q (w 0x5640a784df01fe 0x12f43a38e8900a2 0x28446d087990e0e 0x211455a875d128a) (w 0x87417d867f10a2 0x228c4848d051316 0x400180a511be 0x4640538493019e)) (q (w 0x65ba80a900aa 0xe13f827b132d 0x34b44f483591b2d 0x29631d86ae80ab) (w 0x29e0f681e310ed 0x24f2054c5d90c65 0x78c45840ab8686 0x22bc0f888a6817f)))) (q (q (q (w 0x39c04840eb9d06 0x7a44ec40919416 0x26c69881bc8233 0x19144ef409b824a) (w 0x224407188bc824b 0x226407188d48353 0x8be1b98cc8845b 0x8f644f80e311b5)) (q (w 0x2a6c44780e71125 0xba6071889a8503 0xc3633883731b61 0x22ba1b9c5d90dc5) (w 0x2af21dbca0d0ee6 0xd040ca8193010a 0x106622486dc87af 0x2e74577844d0ac5))) (q (q (w 0x13a60768152896f 0x1862276c6950ed9 0xd1c5a744f18bbe 0xe546fc452f8cd2) (w 0x34c07086f68a6b 0x16b62f186d28a7b 0x103a30ac7c91b05 0x53a2a7c5450a9e)) (q (w 0xede06780e7076e 0x1f3a30bc4710b09 0x1bdc30a469f8f92 0x228230ac3950a6a) (w 0x3662357c8b701ba 0x13840a946c9937a 0x37445241f783ee 0x37444847079176))))) (q (q (q (q (w 0x96c604470d914e 0x2122388c2830e1f 0x2c242cd47158a32 0x91c5458ba48e33) (w 0x1cfe284840e8e73 0x1d0608d85251271 0x325a3a4ccab1971 0x107c2c2474d8236)) (q (w 0x1d866b487848ebf 0x1db617982b905bd 0xb723b8c3531691 0xb723b9c0f5067a) (w 0x17546c94797868e 0x2ad466f47a197fa 0x1eb631d86d28f4b 0x177e2ef82210b2d))) (q (q (w 0x1cfa3d8c5c31c15 0xdbc6ca473f8a06 0x1b4a3dcc8bd0f6f 0x19c451e47d384fe) (w 0x153420747f58bfa 0x13e428847f78a86 0x24146a989228ffb 0x242c2738a1a901f)) (q (w 0x36bc067899a9027 0x146429287b89093 0x21d602b813e8f73 0x1b9a4d8c5d90b51) (w 0x18624dec1bd1a8a 0xf9a4ecc451053a 0x391c2e449df84f6 0x283630789e89417)))) (q (q (q (w 0x29162318a6b1255 0x1a4c6b5860b158d 0x25e4400856d0926 0x124c25387d71382) (w 0x24ac31b843c94d7 0x29aa21ecba90752 0x11a42bb4a6b8a46 0xdc454f4abd83aa)) (q (w 0x129c4e1856c86e3 0x2a7e26e8cb29387 0x2c060fa8b21071d 0x2d0e48081b51135) (w 0x24e24d8c3a11361 0x2b943f047f38fe6 0x88c1d98ade95cb 0x2d3e129823e9693))) (q (q (w 0x7445734b55860e 0x2e46374878496eb 0x10f25d2c4e10b0d 0xe54749443d8bb6) (w 0x22ea5e8c4ab19d6 0x148c4cd4bdb81ce 0x304e071899a97d3 0x1b841ab8b911bf5)) (q (w 0x1a843358c130a32 0x38c2611c0e30926 0x8347484c318576 0xe1c14e8231187b) (w 0xd5c1ad8c310646 0x1ba43c287551bfe 0x8742498115023a 0x2a3654684b49863)))))))) (q (q (q (q (q (q (q (w 0x22ac271811902a5 0x37fa64bc0cf0502 0x1441ab82350f06 0x7d40a7829d0712) (w 0x325c1a6889b1442 0x46c61880cf01ce 0x148c10e8a8d01fe 0x30c615d82cd0926)) (q (w 0x8cc1ad824b15c5 0x1d540288dff046a 0x269c37481570f0a 0x3fc08a811b023a) (w 0x1ba610e82bb0926 0x226c3748b9105e9 0x8744ca82bb0926 0x2d2608e8b488dd3))) (q (q (w 0x22bc453834b1705 0x8d414e8a21071e 0x2a343c485370eb2 0x56407f805105ea) (w 0x39c44d809102a6 0x265410e86e9019e 0xb3433b84931862 0xf7c11940918576)) (q (w 0x2d241ad8c3d05b2 0x1ffc10e8dff1b42 0x1d7438189c115b6 0x1f943f48945156a) (w 0x124c2918a550fda 0x32121efc3a90576 0xcec1a68b83173e 0x37cc25946e98696)))) (q (q (q (w 0x2e464a689451422 0x1444578d870469 0x39c06783b719ca 0xe2414489fa876f) (w 0x223c1a6850b152e 0x39c1db822d1122 0x2e443a987d7094e 0x2b7c3e080ff0076)) (q (w 0x2441d483df043a 0xaec16686650926 0x35f45a68c848123 0x55c5a286e50dd2) (w 0x1384672864f0cda 0xede07f86651c3e 0xc8c3f087a50711 0xedc50382d7094e))) (q (q (w 0xaec16684930406 0xede1e989011136 0x22cc1efc34d1af9 0x199470f864f0cda) (w 0x35e2372c0e71202 0x7f41a6850b1616 0x1b941168281113a 0xb3433283b7019e)) (q (w 0x251434e8a54876f 0x12ac5e887770d32 0x30f2255c49305ae 0x1f843eb8ab50306) (w 0x1bdc3e484a70307 0x12ac50382d9041a 0x124c15d8115023a 0xf8a255c5231336))))) (q (q (q (q (w 0x1a646e3840708b6 0x20ec56d8a551b4e 0x124c3eb87dd128a 0x284a34ecd2f0576) (w 0x129430a853510d6 0x114c4a384b28c2b 0xe241ab86150746 0x4640a780510d3a)) (q (w 0x33c29182bb0926 0x46c07f80d701ce 0x22c41a6889b023a 0x47469780e70f92) (w 0x227433686888747 0x30f46c5461589ce 0x46455a87030712 0xd6c1b187ed0436))) (q (q (w 0x1fcc49c8a8d06ae 0x39c06b86150746 0xedc2b485230956 0x199424984af07a6) (w 0x24321d1c0910576 0x19dc4ca86890cda 0x3a4c0c143b78cca 0x1c0c16b82d9041a)) (q (w 0x60e25382bb0fc2 0x12ae455868b1165 0x47408a84930305 0x22742da87c28307) (w 0x60c4cd4615912a 0x138c47341838a46 0x1fcc07f8cf30d17 0xd340fa838906ae)))) (q (q (q (w 0x60c06780e70956 0xe8c1db85230c2a 0x24615d86650122 0x24604883011135) (w 0x60e10d83ab15bd 0x169410a83a115bd 0x119439a43a38b4e 0x16962d8890c876f)) (q (w 0x23c449e826513ad 0x28840fa84e30712 0x376c2558cfd069a 0x2aba255c3010cca) (w 0x16ec51085a78c46 0x1a1c27188f11156 0x163c180866519fa 0x14342ea44ab8956))) (q (q (w 0x1a3c35f862704ca 0x138c1a68a21133e 0x193c33588f11176 0xc0433286ab0956) (w 0x24f42ff86de8957 0xd344598615970e 0x1e82311c6a10696 0x16944588a2104ca)) (q (w 0x188c33289d70602 0x188e18086650d0e 0x16ec45886271441 0xc04332868713ae) (w 0x1a741a688b08d3b 0xf4c48a86230b1e 0x233a34ec0e70956 0xe2456f898d0236)))))) (q (q (q (q (q (w 0xaec10e86bd04ca 0xea41a68a2103ea 0x193c3358ddb1176 0x124c07384ab0d3a) (w 0x33f2255c3010cca 0x1874624468b8d16 0x144420684f90dba 0x19944eb8bfd1332)) (q (w 0x324c2dd461d8d42 0x19ac48a469d927a 0x2312345c68b0dcb 0xd5c1b78ab512e2) (w 0x13e425386e10fc2 0x124c5fe89990a22 0x2432374c6a10cca 0x1ba41a586a10c2a))) (q (q (w 0xc0470f862302f6 0x288431385ba8c2b 0x199434389d70c3a 0x1a1a311c3011c3e) (w 0xd2c18086650d3a 0x18541e9858f0c46 0x1b94255868b122a 0x772048c0911136)) (q (w 0x11345ce41dd929a 0xbe2255c6a10dbe 0x16c455a88e9043a 0x9ac49c85d50fda) (w 0x1af41b1811b084e 0x7a415c865b117e 0x14bc16e852319da 0x264c4788347172e)))) (q (q (q (w 0x33f434384e313c2 0xbe618086650cee 0x1e8a30ac34711ad 0x33f417c89e10296) (w 0x235a17cc3010cee 0x1a2e180862798c2 0x24444d861505f2 0x27342be84e685f3)) (q (w 0xd1c5cb852f024a 0x33a234ec89305fa 0x235c29782dd0fa2 0x1f02297c3010cca) (w 0xae40f488c5043a 0xea446b8ce90f46 0x1a1c249852f0b4a 0x185448a83010cca))) (q (q (w 0x49609288d68573 0x1a7430a82b90602 0xa215cc3d3095e 0x14be1a387a30afa) (w 0xf4c25789cd09ce 0xbf41a38c6105fa 0x1e8c46b469d9126 0x1a2c1808cfd0296)) (q (w 0xbe415c869d0c2a 0x52c3cb42b98122 0x275c3d087a304d6 0x19dc4f0834706a2) (w 0xc043358cfd0cca 0x1a2e16e88d685f3 0x994135838f0296 0x275c311804d0f42))))) (q (q (q (q (w 0x19ac67e84e30cca 0x7044e346238602 0x23641c684631256 0x324c2ff828d11b6) (w 0x2e1c49e87b90dbe 0x188c1a5834711aa 0x33f418084e105f2 0xae4350866b1136)) (q (w 0x24604886650926 0x3a9215cc1151271 0x75455642f98dde 0xd5c36c8bd88c47) (w 0x2e1c035838b117a 0x121c31985d90bea 0x21c4311887b056a 0x1fb452f8ab50e5a))) (q (q (w 0x16d429181111272 0x17d60888c1280d7 0x72c38b469d8a46 0x1a7403546d98216) (w 0x1a7446d406b8122 0x242035c09100d6 0x2f8c4fd469d8d3a 0x2e7c15582af0d4a)) (q (w 0x2dd445446e58716 0x21ec372834d1536 0x1fb41ab872d0c46 0x1a740888939035a) (w 0x148c249806b0c12 0x2442da8a690cca 0x1cb4311887a80d7 0x24e445487ed03f2)))) (q (q (q (w 0x6b60e081111bbe 0x7040d680e31bb9 0x2442da8a6900d6 0x17d446b406b8a46) (w 0x1ac27389cd05fa 0x15a40488131095e 0x7546aa406b8a46 0x231419c88b08dd3)) (q (w 0x317c53447359106 0x121c054479785fa 0x16dc43d8597056a 0x1c8c31f88d10c46) (w 0x87427b8a8d1296 0x24e43f4881b0222 0x12bc3cb88d90222 0x2a62b481310926))) (q (q (w 0x24e431f8d570fd1 0x20ac10e8111151a 0x32423d2c49311b2 0xbf43d181c10222) (w 0x148c05484930f4a 0x244035869d0cca 0x38c3b08dfa80d7 0x4fc0b087228d3b)) (q (w 0x2aec104822b0ed2 0x281c1ad836105ea 0x44415d869d0ec2 0x35da0b0c0e30926) (w 0x5842fa47a58b6a 0x1e9453488d482c3 0x1f7c4e647c18b6a 0x1f0e0b0890109ba))))))) (q (q (q (q (q (q (w 0x235427382fd1399 0xbf429786888fa3 0x1f4433288d70a5f 0x58409884af0f86) (w 0x3182035c09100d6 0x1c5a3e1c2fd068e 0x1c5e08585370386 0x235a0b0c1610121)) (q (w 0xd8c3f947d18f86 0x1f4403547e98a6e 0x308c48a406b82c2 0x149436c41618222) (w 0x1f465ba88ba8db3 0x1fce048806b02c1 0x1a84470834719d9 0xdbc372482b8cb6))) (q (q (w 0xb4616888bd0c12 0x24f402884511081 0x12dc0a0856f06f2 0x21ec16881970396) (w 0x251439687ff0c46 0x6b425a85050fda 0xbf447087b91536 0x4442b48493095e)) (q (w 0x20ac33286bf0d7a 0x16d427342d1819e 0xb443448687096f 0x4c433284af0b1e) (w 0x2ad457946e58ad2 0x12d43d087ed1be2 0x1ee410e81ad0152 0x124c17e82d111c2)))) (q (q (q (w 0x33c41586bd0222 0x1ac3f986e50cca 0x1ee40d640a98122 0x99416e838f11c2) (w 0x139c2db85d504d6 0x109c05486890d0e 0x199425786bf0d7a 0x20ac2b480910262)) (q (w 0x2a603587f3019e 0x2a41a683471535 0x78c3e840a98122 0x238446782fd0f46) (w 0xb463dc899a835b 0x9942da818d0c39 0x1a243d084e704d6 0xb4417e8a690f2e))) (q (q (w 0x199425789d71332 0xb42343c6a10ad2 0x6b43508687068e 0x4c424980a90db2) (w 0x24408887f300d6 0x6b63e188e08153 0x244054866b02c2 0x2e7448a40a980d6)) (q (w 0x1a741ab85f50a32 0x23820b0c09100d6 0xb46332890b0a5e 0x18721efc66507bd) (w 0x994409818d0f82 0x275c3d0857d04d6 0xa41a887a30d12 0x235c17e834714d2))))) (q (q (q (q (w 0x4c433284af05a2 0x584054806b0122 0xaec3b082f48053 0x3740d6811102c3) (w 0x242c10e83df1176 0xa4327866b1bb6 0xa6054806b0122 0x275c1c482651279)) (q (w 0x1ae1a681f51442 0x160a048c4e119f9 0x80c3d140a983e2 0x2b4c09f418d85fa) (w 0xe2c5ac8c46835b 0xf7e08d87e885a3 0xa4297c0011221 0x15f62ff8d5c8053))) (q (q (w 0x398230ec4931995 0x1ea343ca1112f2 0xc0a03dc18700fa 0x24f42be407d859a) (w 0x215a181cb870696 0x26c22becc3303fa 0x19b43d2469d842a 0x96651782588db3)) (q (w 0x1fea372cc3d05a9 0x1b023cbc6bb083e 0xd061a082470ba6 0x2ada0b2c4f302c9) (w 0x178459644f380b2 0x38b221bc455086e 0x82416a47a18bba 0x1ee602c82348f4b)))) (q (q (q (w 0x2ff208ec11d0305 0x13446e241838cca 0x1f0e2a98d9a8f83 0x4623e8c66f1bad) (w 0xcf439c47e982f6 0x1ce62a58e38867b 0x2c7204dc00b0135 0xdbc1cb42218442)) (q (w 0x23e0e2808e872f 0x367a15bc307056d 0xd408247f390b2 0x204e0ff8dee820b) (w 0x1ce2415c32f15ed 0x103404d473989aa 0x1c5e06e87168137 0x1a3a420c0651765))) (q (q (w 0x7ac640485789c6 0x21c61ab8dfe83d7 0x22a635e8d85071d 0x23562f085db1b95) (w 0x251e3f08c0f0fad 0x1c8a4b8cc0d0b31 0x5b40dc47058e0a 0x267e10682d89327)) (q (w 0x564015c02b07f1 0x271e2a68c7e9363 0x2b7a4f0c69913d1 0x1d2608887490c7e) (w 0xcfe334833f10a9 0x1faa503cad51129 0x176c18747eb843a 0x39c4594a218752)))))) (q (q (q (q (q (w 0x297e07388b094ab 0x142c2be4a8d91ae 0xbec3d1457d86a6 0x2b6c57f47a38406) (w 0x2b563328c5a955b 0x2bce44e80dd1165 0x19a45248bf1048d 0x195c32486be95ef)) (q (w 0x1fee35187fa95ff 0x266258ec9310279 0x118c4dc49998606 0xaac4fd49b980ca) (w 0x309c0a149fb8716 0x6f25acc065165b 0x92c30d4b758132 0x17c43c4b9184ae))) (q (q (w 0xa2614482469767 0x184a42ec72d10b9 0xcac3b34bd188ba 0xaf416b432b864a) (w 0x13dc34e89d297c7 0x4444a289790972 0x26942074bf18a46 0x7ee0fd8cce981b)) (q (w 0x308e15d82091a81 0x158a0b8c171081d 0x395a613c4090816 0x117430d86190b8e) (w 0xf5a2e3c7cd1d4a 0x85c52d43d783c2 0x18c11a4c3186c2 0x8746ad4c49854e)))) (q (q (q (w 0x344c2b14c5b8576 0x25144b682d68ac7 0x4f4392872313fe 0x221423288e892db) (w 0x3186088862298bf 0x3216120824306e9 0x324e1a5893d1afd 0x324c49e85cf1b25)) (q (w 0x11a44414c978cd6 0x46c08888909957 0xbd431e89709967 0x1d24320897195be) (w 0x2b7e2a18cd08e93 0x3422664c36f19b9 0x42c4b64ccf81b6 0xea408887488217))) (q (q (w 0x29d46fd4749843a 0x1c06380884092db 0x162253ac29d16ad 0x2d5e35f879706fe) (w 0x2e1a2a6c54d0fe9 0xd6c3b347f5855a 0x22cc0e8889c99bb 0xae41ad86e499bf)) (q (w 0x30f2372c2bb14c6 0x1b9416a8a63194a 0xe2a372c2bb0572 0x1752531c36f03d2) (w 0x18e421e4ca59be2 0xa74603443d9752 0x1a1e10e86869753 0x399a675c5db1bd1))))) (q (q (q (q (w 0x7bc2c24cfd822a 0x341606d8d4c83df 0x2bda364c6c90b31 0x21125bcca4916f2) (w 0x13442624b7d96fa 0x289c33d4d118a92 0x344e32584c4944f 0x4f2698c4fd094d)) (q (w 0x85c72a4d4181c6 0x355620b85c89a8f 0x37c6a386cb05e9 0x1aca6abc2bb01a2) (w 0xcbc07382d71446 0x35a619b8c469abb 0x2e0e5c98b351706 0x232c0148b331249))) (q (q (w 0x35e62a88cac9aef 0x5ca143c28f050d 0x6bc06483170316 0x9ac063802e8317) (w 0xfac006824304de 0x131467d85d507ca 0x62c35f86c10c8a 0x2a2017c0c9035e)) (q (w 0x140465f40a98a02 0x6be0848d4c818f 0x27540fe8a9b1182 0x160c0e086a3112e) (w 0xa3e01480a90a02 0xbc26486450f2d 0x28542bf84830b06 0x102c063828f093a)))) (q (q (q (w 0xf32147c5010d46 0x62c0b984c70016 0x33ec1e6418b862e 0x1afc3228d20862f) (w 0x324097418b8316 0x62c33a8d2319f6 0x1a8c206849d142a 0x14042c181fd0152)) (q (w 0x31c0c5c02911ea 0x19943cb40c7851e 0x26fc4a0428f8906 0xc8c4ea88dd19f2) (w 0x132449386450d7e 0x28543e0802f1896 0x228446588fb093a 0x10340c58483051e))) (q (q (w 0x15fc2c186a30816 0x31c01480a90a02 0x1bda017c501197e 0x2a62038101020e) (w 0x2c8a063c0ff027d 0x73c59641018ce6 0xa3e1a586c08317 0xdfc36043e58b9e)) (q (w 0x1e5e0308b2c87d7 0x1ea54dc4490c61 0x1ee1918b8704e6 0x31fa690ca431659) (w 0x381a63fc4d10a8e 0x19742d74d7d80be 0x360e33a84c51aff 0x2d762488b5d1221))))))))) (q (q (q (q (q (q (q (q (w 0x129c32082d711ad 0x214442387031382 0x22a448883230cfe 0x2d7426286450c9e) (w 0x32f665e8a5a96bb 0x28f26c2c65d0989 0x2a345ae4d878ce6 0x2cf42a38587087e)) (q (w 0x135410187d1081e 0x2d76280850b0a0e 0x22226c5c43f081d 0x312633f891f1892) (w 0x2114624867f11d9 0xbd43c4894d0eb2 0x35ba624c2bb043a 0x231c48e867f06c6))) (q (q (w 0x312615d8c491232 0x237446d8ceb11b1 0x95459e8c4911c2 0x131c09380ff0602) (w 0x140410185871b16 0x180a46cc4d50a0e 0xddc221864b1086 0x361c262893d06da)) (q (w 0x362c46c867317ca 0x141c26a82030b0e 0x9521bbcb5d0a02 0xdde1bb88438a8e) (w 0x1ea46cc2bb1ab5 0x39c0e282d71342 0x236445b88891196 0xbda03dc3230576)))) (q (q (q (w 0x237445e836319fe 0x2d7c552807b11c2 0x3fc0938d83042a 0x15342c384c70886) (w 0x9542168547078a 0x142c5ae830106ee 0x342203dc4d50406 0xdde191834d151a)) (q (w 0x1c0c1bb8b6d081d 0xdde6c0867f10a2 0x244246cc66519e1 0x160c2a088d906ee) (w 0x27821bbc20309aa 0xd7436a85e104ae 0x25e44198b05046e 0x211413982a70eba))) (q (q (w 0x19fc5c388db10a2 0x2db423e836300c6 0x103c45e887b0822 0xddc47088dd11a2) (w 0x14642a085490a96 0x37b42c18d8108a2 0x236426a820300f6 0x37b4207847f00f7)) (q (w 0x13542c185411b02 0x11cc12a43778406 0x44c192895e9067 0x296c1798d090436) (w 0x2ad4381820d0412 0xd8c33f88511546 0x161a43dc2bb01ce 0x20cc03d48bd9086))))) (q (q (q (q (w 0x80c1bb88bd06ee 0x151c670407b89aa 0x1ee3d1807a86ef 0xba3d1c6451311) (w 0x191468948338a82 0x13544198c0c917b 0x1ee101807b18fe 0x31fc46dc833081d)) (q (w 0x19cc68848dd934a 0x13142a5812e91c3 0x2626268867509ea 0x314a46dc4d111b5) (w 0x103c2a389a19b86 0x20cc499800d1a6a 0x353444d49e189a2 0x24440fe81c10502))) (q (q (w 0xbac1bf83470fa2 0x1ec07f803f07f2 0xf0426889a508ee 0x132c32c8b56951b) (w 0x199433789eb0b6e 0xf0426885071222 0x2d5e3278baa954b 0x2d5c3d189f10d75)) (q (w 0x2cb4406889296bb 0xa0432586bf0646 0x2a9433b85b909ea 0x26940fe81c100f6) (w 0x942e68b5713aa 0x2d7421283f900a2 0xf0423b84d10a0e 0x13d64f0800d151a)))) (q (q (q (w 0x1b5a449c007025d 0xf3a36bc5270bc2 0xcbc66743cf897e 0x504009813c897f) (w 0x121c15980b693ab 0x19cc2a48b9c8567 0x2a361a5898c93c3 0x13123d2c32d0f49)) (q (w 0x10f2552c6550cc2 0x13845a34b5d8a46 0x2eae34a87b0970f 0x2eaa606c60f0d62) (w 0x9841c34bab8d2e 0x25b615d896c84c3 0x2fba624c49315cd 0x16dc42b4c538ab2))) (q (q (w 0x1ecc0ee871290af 0x1c4a0eec3b510b2 0x307441482f50582 0x211400081dd0bda) (w 0x38920eec851156a 0xbdc17880350182 0x8741108e691c22 0x161a060c75d156a)) (q (w 0x1f6429d471389aa 0x1ece2a48d868a77 0x39aa2c0c5090b01 0x1f6615d80d701d2) (w 0x19cc225844f1ac9 0x35c7384ccf837a 0x88c1d6859a99c3 0x33c624b84a68447)))))) (q (q (q (q (q (w 0x131c04f844b036d 0x6de28c8c64813f 0x31962b681a11815 0x129a42bc30110ad) (w 0x15243894cff98e2 0xe4c2e1893a8e27 0x34462da868e9277 0x211a1dac7b50769)) (q (w 0x33b23dac67d1592 0x1bf465c4ac9868a 0x32e60f88b388dfb 0x33fa689c41d0b05) (w 0xefc4c444a18942 0x19bc26984c49313 0x34c07086f499ff 0x35be25780449ab7))) (q (q (w 0xe3a6c6c0651c11 0x35026cbc38913fa 0x152467f4d998396 0xe3441b83889b37) (w 0x138c50d48378dc6 0x36862a08cfa9b3f 0x124c2528a571c25 0x3696084862294af)) (q (w 0x326d3c65d0195 0x34ca6d4c06f00d2 0x160c6c085890a86 0x1bf44a04d3389ba) (w 0x38c08546fd8926 0x33161978cc48217 0x1c026d8c21d0fb5 0x155469147018576)))) (q (q (q (w 0x8741d489709b6f 0x112422684c69b8b 0x2e860328ba09b8f 0x2c5633a83c51629) (w 0x15e02b810d1855 0x32606280c9031d 0x351a0bcc4fb02f1 0x10bc23544fb864e)) (q (w 0x36b2235c5770ae2 0x14944ef4dad83a6 0x372e2a08d229b93 0x26be26b85b7135d) (w 0x302a6ebc6651221 0x148c6024ddb977a 0x37760798150980b 0x1b7a14cc2990141))) (q (q (w 0x3b40fb4b0f961e 0x377e14b824683ef 0x313a0d8c1b10b0d 0x20645614bb19762) (w 0x192464f4819956a 0x9b46ef4c9f99ee 0x9b618a86350c66 0x18b631682ad0c0d)) (q (w 0x166a53bc51914ed 0x31123e2cab90f8a 0x293c2b64c458926 0x1c9a6efc691149f) (w 0x188e0ea862308d2 0x1c9e4328de710b5 0xe5a6f3c2c11a8d 0x20fc5804def8aba))))) (q (q (q (q (w 0x81c2d1483f83ea 0x43410d87048b47 0x3862382c64115da 0xd846044b01854e) (w 0x18b431a4df186b6 0x21cc40c886c8c5b 0x1fe449a48198da6 0x2cd41568b208ff3)) (q (w 0x1fe26f9ca9703c6 0x34423fcc5230222 0x12ec4b94df789ba 0x772420c8411bf3) (w 0x17c42de40c18182 0x11642b641dd8c6a 0xb2616480cc9c13 0x382e6368d170799))) (q (q (w 0xa62709cd8b098d 0x10342874299889e 0x125c6a382f48a1f 0x14ac2b94e178c82) (w 0xeb41d285348ae7 0x250e4b389429c33 0x2df270fc443087e 0xd8c084867d1a02)) (q (w 0x31a660e8c6896fb 0x15d629581cb0ae9 0xfea712c06d07f1 0x152462543fb805a) (w 0x38b60398c949897 0x15b25bec52b16f9 0x10246934e318a4e 0x213c4e58aea9a4f)))) (q (q (q (w 0x125c6e04e398d02 0xad46f14e478c82 0x17dc2ac8d869bc7 0xe5400d84a89b0f) (w 0xe4c2524e55841e 0x149c229856c9caf 0xf8c01a83b89cc3 0x1c4462a43b987ba)) (q (w 0xc1c4ab89790d5a 0x2d6c5a98847108a 0x28e2388c6930cf2 0xf2466b4e638ce6) (w 0x399e60a857099af 0x28f2734c6a716c9 0x1a843708d37052e 0x39ae2298c6a9a6f))) (q (q (w 0x1c0c07384fd14cd 0x13f640089c11016 0x2252405c2970c09 0x234646888ab01ea) (w 0x136468d83bf07f5 0x263e093898e87f7 0xa2618a82630511 0x13145b7849f025d)) (q (w 0x322a5b7c6730a92 0xfbe67184cb07de 0x22b2645ca43027d 0x338e469889701b6) (w 0xfb603283ed0cfd 0x32586c6a91619 0x225a078c0f101f2 0x39c3c74e718052))))))) (q (q (q (q (q (q (w 0x279c4564e7593ce 0x13b2469c8d311fa 0xc1c38744ed892a 0xdde10283768e1f) (w 0xa3a6b9c0db1ae5 0x10546b0428f8ba6 0x2a44423895714ca 0x31522e9c679109e)) (q (w 0x39de49a8d618506 0x33da0b5c16b0375 0x12c1e741bb8cca 0xf3e17e8b128097) (w 0x204a017c543005d 0x137c0f548138486 0x137e28581fa83d7 0x3682389c2030e25))) (q (q (w 0x191c18c4b13893a 0x36862ac8e1e8633 0x333a1a0c50d0681 0xa24136455f8abe) (w 0xa262ac894284db 0x39d24a1c6571619 0x4c46454b0d865e 0x333e06e8c489917)) (q (w 0x282690c1311a41 0x387e05b80b10516 0x237e45180e311bd 0x2b7a375c2030dd5) (w 0x102428a4adf8d4e 0x39e608889389ceb 0x28b273dce9f0f9d 0x1c0c1968e2f04ae)))) (q (q (q (w 0x39fe423895710a2 0x23d234ac6950d61 0x305c1184e838052 0x182c2188a6e982f) (w 0x31542b68b270506 0x2ccc4844e8596b6 0x4c401d82030052 0x261e19789869d0f)) (q (w 0x2eb2745c1290019 0x3dc32143098612 0x19cc2a48cfa975b 0x37e60718df899f7) (w 0xb7a185c2fd0615 0x196c4a18a6104c2 0x1b8c370859d0bfe 0x16c070813e84c3))) (q (q (w 0x167600088ec80b7 0x250e2a58d131671 0x341c26284770799 0x196432784090afe) (w 0x39f62198e7c9a27 0x3a36218842f18a9 0x2502748ce7f0cf9 0x1c8c3bb813d1502)) (q (w 0xa0c2cd4a8181c6 0x77c4c9459b84f6 0xbcc39d82d69d27 0xbfc344473b8576) (w 0x3106620877e85ff 0x235a74ccda10b0d 0x10742c34e9f879e 0x12ec6c64ea18b06))))) (q (q (q (q (w 0xc5e18b88bc8977 0x235a545c5ff1515 0x111c1e84b4b9696 0x16240ab89b10986) (w 0x8042428075174a 0x159a100cdf709c2 0x2e942c484f91cea 0x1cc6ee43d189c2)) (q (w 0xfdc2118c1e890b 0x32e44a18e1287ef 0x3632261c54b0847 0xbd42b3c78b0e56) (w 0xb9e173830a9363 0x211455a8a111291 0x87433f894990a2 0x5b428184fe983f))) (q (q (w 0x37de0ea888a9bbb 0xaca559c4d91565 0x8740b042b3810a 0x3fc67941618222) (w 0x8c4153806699e7 0x83437b4e138466 0x2bee3238afa9ceb 0x14d26acc64b1ab1)) (q (w 0x12b42538495092e 0x4a426c8d249d47 0x3a9e0e98c0a9a4b 0x1f324b4c36312d1) (w 0x36ac0064ea98a52 0xbec755cc831a4a 0xbf41734ead89b2 0xb9e0fe83450cce)))) (q (q (q (w 0x101c69687211b81 0x1c863208495092e 0x10a613784290bad 0x15da73bc5231ced) (w 0x1862757c469039a 0x213c4e5856d0e2a 0x28aa38ac84d106a 0x192c18b4a2b83fe)) (q (w 0x143e204850e862f 0x3ac62b684150d59 0x2dce15a848716e5 0x18f417a8beb0b31) (w 0xeda2ccc6410922 0x7c2374eb38726 0x14743d84eb5802e 0x3ae62318c0a9d6f))) (q (q (w 0xf8a61acd851869 0x43443a405d80ba 0x27046c2cea310eb 0x19fc42888470e5a) (w 0x1840e48c2a9d77 0x39a62068e689d7b 0x11a75fc2ef0b2d 0x37444f40478896)) (q (w 0x110404d444b916a 0x2d405784210916 0x22a049c09300d2 0xaac42580b50842) (w 0x35a41c6408b8482 0x2154623409b8712 0x305a057c3470cd2 0xaae10b8ab50eba)))))) (q (q (q (q (q (w 0x103a210c2fb166d 0x39c684448b938e 0x108621088d6938f 0x305e073832f1a11) (w 0xd5c1b78abf1181 0x3b0653088d69ad3 0x35a265eccbd0cfd 0x399a02fc05f1886)) (q (w 0x1a0442789cb1c96 0x171e37785c69887 0x35a61a182af0715 0x399e33886a70dc1) (w 0x36439686cb16e1 0x310c33f8b5910a2 0x134461a40d983a2 0x250261ac675077e))) (q (q (w 0x168c55d49f593ea 0x1e144a689ff1596 0x27a42d68bc48b47 0x2b2e49a86d30872) (w 0x24fe49f8ca91a59 0x2e7c157898d02d5 0x310e0948cd682d7 0x462654c2c31bcd)) (q (w 0x70415d8cc50e9a 0x18e4528474d8926 0x20044e0832f14ce 0x215c4874de78aee) (w 0x1b464d485791ce 0x232090c1211937 0xd1c5c2408d8f0e 0x38d44724787939a)))) (q (q (q (w 0x352455f4b85912a 0x240c461811b0a6e 0x1a4c50c4d4991e6 0x39e2761c1cb1c6b) (w 0x24d4460886d1462 0x35246d789131d86 0xd1c057838e90db 0x33c56487069463)) (q (w 0x233c08d85251336 0x2c2c43688ff1216 0x26341ab8b370cce 0x29a432a8b930136) (w 0x2242436c2fd1462 0x21b445288971666 0x135c2db8a311226 0x263447389dd09ba))) (q (q (w 0xbf45c9809b166e 0x2b262c984b890db 0x215c46b886d121d 0x1424281848a90db) (w 0xefc32482928917 0x13742da83c30db2 0x154c73446d98cde 0x2fa46e482f49617)) (q (w 0x17d46fd89410f4a 0x2ad438182bb0222 0x2fa624984a70fc2 0x352607180291226) (w 0x230447f81d515b1 0x1a4c4bd4dc990fe 0x233c0e5810a92f7 0x39e601489128217))))) (q (q (q (q (w 0x17046e4810b12f6 0x263414b8daf0c5e 0xc541ab893d048e 0x1a4c527410b8646) (w 0x148c15d88d2852f 0xa5e48982cd052e 0x23fc18ac0e312d9 0x254a469c35706de)) (q (w 0x17a4b6c3570222 0x230447b8ce30212 0x36bc026896d10fe 0x15ba02fcdb3059a) (w 0xc5227ec8ad09fa 0x36cc02f84fd06ae 0xd241a5829711a6 0x9b422884870216))) (q (q (w 0x16dc1c6838f0646 0x38f202fc9dd09ae 0xd9c6e481111b5e 0x1bc2085c35706d2) (w 0xcec489826d81c6 0xad408583890646 0x277426b805f188e 0x42e0718be880bf)) (q (w 0x23d214bcd550959 0x340c6c943158216 0xcee64b8c9315de 0xc541a5ce831225) (w 0xcee335833a862b 0xb4218ac31510d9 0x18ba168c64d0c8e 0x296c2d1860704de)))) (q (q (q (w 0xd5c1bc898d06d6 0x23141918acd05a2 0x2c345f386f11162 0x192c10e891301c6) (w 0x2b846d2426f8d8e 0x220c46282bb043a 0x11e431a42d1856a 0x1b842a9855d05a2)) (q (w 0x1a143258bff0c8e 0xb4626b866f0b6e 0x3fc44181d512a5 0x18d436d848712ea) (w 0xb441ab83790c5e 0x19bc2db86850c96 0x167c462436989ae 0x11e617a8bb901fe))) (q (q (w 0x9405b80430531 0x121c60d80b30c66 0x1ba41918883056a 0x1e2c4ff872b1282) (w 0x87407184790f0a 0x24541b484290576 0x10432589af04de 0x16dc26b86850c92)) (q (w 0x104486805f0cde 0x16dc26b86850c92 0x15743db405f8cde 0x215c02f83148167) (w 0x17e473890f10da 0x9be4c38ad31ae5 0xa663d28a231a79 0x17e42b805f1135)))))))) (q (q (q (q (q (q (q (w 0x279414a804307fd 0x17d447f42958906 0x2a7c28c8295193e 0x16dc241858907ee) (w 0xa542a48914852b 0x220214ac901153e 0x230c0e480510566 0xe5c51c8963027e)) (q (w 0x331428c8df9115e 0x44424985f51212 0x23cc335833b01c6 0xa5426e84d71216) (w 0x17c44d88e70576 0xa5642b886d121e 0x44454f85191825 0x73c0ad83208567))) (q (q (w 0x21fc323864d0e6e 0xdf46238cf70efe 0xcbc4c38379056a 0x22b467186350c5a) (w 0x269428484271226 0x2e342db82cd0812 0x56e26e84830b12 0x21fc39581c90275)) (q (w 0x33e415a80510f16 0x18cc1fe80e30212 0x320422684471182 0x1b1c159815b081e) (w 0x162427c82bb0b6e 0x4ee54f84dd0906 0xfdc31684271265 0x13e409d8c7f0db2)))) (q (q (q (w 0x13742418a9f0b12 0x226c48085b70d8e 0x215c436890f00be 0x310202fc8e7052a) (w 0x290c06d89870212 0x7c410288ab117e 0x4ee15d81c103fa 0x4f20adc9af1d05)) (q (w 0x4440e080e31bf2 0xace02f829591ea 0x15cc4628de7017d 0x18d41688451122a) (w 0xdec1c185b70382 0x2312168c4d713ba 0x1a4c56c8d5d017e 0x2a0205fc2bb0382))) (q (q (w 0x11e4462894d0212 0x170405f89150166 0x192c323821d05a2 0xe0c2db866f0d0a) (w 0xaec26b89dd06f6 0x1a143248041121a 0x2fe26b85b70cde 0x23144c389bf1771)) (q (w 0x24040fe81f11162 0x10405f890d043a 0x16dc33786850c92 0xacc48982bb09ae) (w 0x2fe02f88e702b6 0xc42020c6490081 0x350457387250c82 0x148c622415b81c6))))) (q (q (q (q (w 0xa0c01c8a468567 0x3a450c832d064e 0x30146288c9101ae 0x148c1598a830d26) (w 0x2fc44d42d18926 0xc8c67640bf90ae 0xc461598c05019e 0x265445286551226)) (q (w 0x35b453488971ce2 0x22542db8d1913ba 0x312218ac2fd0cee 0xc860e082e1019e) (w 0xc841a28ccf115d 0x70418a83110222 0x29a432a8667171a 0xc4617e89130b6e))) (q (q (w 0xc860888ccf1175 0xd140f1884905c1 0xc4448581110642 0x2e3425781c1062a) (w 0x195417e86671ada 0x235c01485b714d2 0x2fc42b805f11ce 0x27b41e78b848623)) (q (w 0xbf4333867711c6 0x2e3402288f28643 0xc5418883211a32 0x215c05f88d705fa) (w 0x318205fc05f0382 0x232444385250322 0x2b9c22581e303f2 0x227c0e081110926)))) (q (q (q (w 0x22d438b88c88323 0x13740fe81f11346 0x23ac02f8191120a 0xbf442b80bf113e) (w 0x35bc48241918cce 0x227c0c888f9079e 0x26ca0c8c857017e 0x2fc48741f98c92)) (q (w 0x278c09a82328623 0x2ad43ae8703187a 0x21441ad8103021a 0x87433f8cbd18b6) (w 0xc862a28ddc862b 0xcee193869716a1 0x2d3a1b4c1c31a99 0xbd4179830904f6))) (q (q (w 0xde616984a684f7 0x328a1bec41718cd 0x125c20b801f0062 0x129c3da84ad001a) (w 0x33c07680f313ee 0xe5e33e88471382 0x1ed4256801f18cd 0x19f442389c113ee)) (q (w 0xefc712800c87ef 0x2c2a1fec4d91a36 0x32540a843ff8ce6 0x154c6914429890a) (w 0x146468544478ce6 0x1136650800c8897 0xbec26c81e91d55 0x104c0868e2088f3)))))) (q (q (q (q (q (w 0x50c24b8495002e 0x217c2b8813d0aee 0x1cb40e880dd094e 0x272c42389c110a2) (w 0x131a00bc67d109e 0x2c7c16e44139c72 0xb761a389d71352 0x22b21a3ca2714c9)) (q (w 0x12545e244878002 0x255c25384ad1562 0x2d44423825b1382 0x13e6349867d0f6a) (w 0x3ac4742819b09d9 0x14ac5ad8e9b0ae2 0x272c42289790d26 0x255c532825b109e))) (q (q (w 0xb6a27ec679108e 0x147c203454584ae 0x167e1088bac8ae7 0x270a2d1c02911e5) (w 0x2bd22e0c46314fa 0x9046318605089e 0x155e2ab8992889f 0x399a302c4d31065)) (q (w 0x10459546078a86 0xe8428c8a3a8083 0x2352316c4cb0992 0x2bc46b589390072) (w 0x1a7c400462f8a46 0xeac1678e371a5e 0x124c18f85c1149e 0x1a4c47a852308c6)))) (q (q (q (w 0xeae0bc818e863f 0x17062f983c50b51 0x18ba34fc0e31081 0x273c15c84a5003a) (w 0x216c430894512f2 0x2f42918a6b0926 0x129601b87d88573 0xbc2317c6ed15f1)) (q (w 0x129615d82f3094a 0x14c42e183271595 0x24dc35682990d62 0x219415d869306c6) (w 0x2e2c6cd471790e6 0x2b8a3dbc66d0a92 0x33c16b82d9064e 0x86c07f811319ca))) (q (q (w 0x2ad43818a5b05e6 0x23141b187170532 0x1ce434982bb121e 0xf3c46b8301168e) (w 0x191c32587b7122a 0xc04148890113d6 0x134c44c42919136 0x226a148c29109b6)) (q (w 0x24f4706429989c2 0x14b437245ff8bfe 0x368c4a289791cf6 0x1efc3de8ab50e06) (w 0x16bc1d083e10f8e 0x18c233828d086e 0x231439a8a97054e 0x17fc48a86931666))))) (q (q (q (q (w 0xc8c1a48b21050e 0x3314458866d0b1e 0x3a8a372c4930576 0x270467a87c91a5e) (w 0xf8425889348e2f 0x1e143df886b05e6 0x1cd403184670e2e 0x33143498b33086e)) (q (w 0x10de24982bb023a 0x32fc5d28509091d 0x2a744628d4b0a32 0x10dc48a8d791632) (w 0xe241c78357053a 0xaec66288b10dca 0x191c324866711ae 0x124c2da868911ce))) (q (q (w 0x23d45a183010406 0x163c30482991136 0xa4648082910cda 0x226c4878301170d) (w 0x168a148c9010522 0x244c44d809111b2 0xbda048c66d0522 0xbfa148c2f31952)) (q (w 0x3a2c62742998cce 0x10de19684fa85ff 0x48c62742d585aa 0x118c52e42ff85fe) (w 0xfc2258c90f11ce 0x25e449f43f1824e 0x104424a85c50ffe 0x30044e1895b0ada)))) (q (q (q (w 0x54c17f80cf0a32 0x23140f48127168a 0x239c23186930962 0x2d1c0208091121e) (w 0x11320a9c30109b6 0x3d41a28dab0042 0x2862226c1f5143a 0x12c62958363038e)) (q (w 0x20141d08b611711 0x18c0e687e30c5a 0x118c54e83891106 0x98c2ff8b2089f7) (w 0x7d441f829d09f6 0x19244628b0d1162 0x243c32380b30c96 0x286c336829911ae))) (q (q (w 0x136c5a38153122a 0x10447380910602 0x10646c89130602 0x10447a41538696) (w 0x13405e891484c7 0x13613183010122 0x243a055c0ab151d 0x2ac54e434b809a)) (q (w 0x1a440e98a768157 0xdb42ff88b104c2 0x29841a18345050e 0x35b4333866d0646) (w 0x22c2130c0ab1106 0x23143b982879996 0xe3c1b6836f13fa 0x24413088550712))))))) (q (q (w 0x2312130c6670602 0x9840f481f5050e 0x24405e8493122a 0x26aa130c15304c6) (w 0x377a143c5250236 0xe2458785190646 0x23141b78cad0672 0x1d3448a88b1050e)) (w 0x98446b831f161a 0x163c026834b08c6 0x10418080910cda 0x26c15304c6)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,991319),(1,572025880273346599),(2,220453289377796),(11,66526963277849),(16,846777897163235461),(18,8744801644813093511366),(20,2072663),(21,66801121464007341129244808),(22,108312969494662),(23,1148557008301678808),(29,88517128732696),(32,1121523315237920792),(34,99512312578073),(35,126457260597391),(37,1035947224730230935),(38,1121523311076515864),(42,237713202851774116047855403052),(43,544975689233932295),(45,153933305790469),(46,12101424440460393521157),(47,136899935993928),(51,21761550277852453192908804),(53,9408979022450363965593),(61,139103322169497),(62,136351858229301),(69,472945991415284149890908749956),(70,51676273870094760281698555182991966225),(71,5801001902343641559859117187842065),(72,136904700592152),(73,39881383628527908515178591336019402887),(77,1085471976150442144),(79,4503229787093308596941964618891398),(82,1711436585125773363),(83,88521356574736),(84,27203708975695270909239300),(85,1148519072197247121),(87,1139543209225396401),(89,1148555360644817055),(94,572025878663061577),(95,136905371811912),(96,178144802263482390259894604279503430524254604671673687016049262596),(97,124824616366432827151122451),(99,1261090910469521416),(100,6936696433976968110220),(101,9187550532977523703905),(108,4686017983608351072281),(117,88517128732700),(120,99516339626118),(126,534838459760142148136948793476),(128,1148555359034204319),(130,342312608973602825),(133,563003285574164505),(135,139102986371253),(140,88520953937948),(142,391858252457328647),(144,534850852282842396359388225668),(146,1112492474402766900),(157,557133469909938062765486153753),(169,1121523311076933656),(173,238710573607624726),(175,628941852198629024707126280264),(176,463918593931943956),(178,10404391531424638009371),(179,1270082716897075218),(181,67101913856677374468432014),(184,75566055071188231870718099),(188,995397782834733202),(190,1333122116966621191),(193,1148557009912176828),(196,544759509646406076895413289100),(197,4464242683972142899208),(198,1139547610023370905),(200,136901345280072),(212,810734804546076693),(213,3210012724991264808980),(214,1391626030229389320),(215,544953149178454036),(216,68010268680583499658551447),(217,66498484090639526938181777),(218,136904768757913),(219,9076770979996205047879),(221,1139547611097522392),(236,1022660578643487147122712264754),(238,631424382328767180802662924464),(245,1013423729102020761),(247,8302034753246813479057),(251,75263934134592488791523475),(252,1121523316043743433),(253,8892344075504718160017),(256,9187491969136782942353),(272,1612459097813557295),(273,1612349146650976263),(274,74357719596934552016502918),(278,1008905282778824725),(279,9408839372927153725590),(286,1080962876816883733),(287,4575067281746162974748),(295,208915598770227),(296,1333125416105574408),(298,139103322218702),(300,534850852282842396359656677524),(303,1585320400517308433),(307,9002839869819446468756),(310,68723503702041),(311,37780887443024900887027720),(312,77077913371529712034717846),(317,93696326087411108552081430),(318,170427658133519),(320,98966516727829),(322,128452426897000134244352014),(323,53332153073695),(324,9408911453064871403718),(327,139102986543277),(328,1396149972298285060),(329,9076843046387410583686),(330,117658549133337),(331,13430760971113825927188),(332,1121531561642467481),(340,1315111018065862660),(341,238047623241764),(345,572010484828733460),(347,2555739608943097776962134851239940),(348,14056991010046415216727),(351,762589200042650530362150666244),(356,7748474768760792842387),(357,7379526391325891215376),(360,4686035998007800274976),(362,762608845087237279737043894276),(366,77078356151944169743884436),(371,1121520014421368980),(372,10200981525),(373,139101979844796),(380,4169225396375989043204),(383,8523395679932774555780),(385,140204712976573),(386,4648863265240255922206),(388,170428396429334),(389,1121500772967907485),(390,9408965504507206557855),(391,196819964190790),(392,16711024712),(393,130870721258093759498174490),(394,572023680042180633),(395,609140554521360683072675758280),(396,138001260150965),(398,9076897086833086128283),(400,9224385467181551575197),(405,1819487788119474205),(412,101165741351057),(413,68727597391925),(414,9408654724793481027741),(415,139100771778741),(416,1139523418150256797),(419,69827377963116),(424,9408979023553701019829),(426,139103053660317),(430,1720444882952609823),(436,4464251693370756481044),(440,77077212197062438848536726),(441,140202632265839),(443,1013428677844263057),(444,1531268957376782373),(446,4132561604457372418052),(459,47455983794665822305714229),(462,13423386789),(465,4990062092083231716573771790172182),(469,4482878044082744748514611005898892),(474,27204004132632391682940934),(475,1477234008990973969),(476,812187196989031197201966637124),(481,1121523315305422983),(485,202863116861448),(487,136904298913973),(488,42208100649953348723258708903781957785),(491,76472675441731484377055377),(495,69824827244575),(498,139104395952301),(499,4648863266889523363870),(501,1139540462862278817),(502,544975691784421401),(503,609136927743874817037295599753),(504,7969961827575153287321),(505,1148557008100319404),(506,208915598377019),(507,309521583959801396925911367700),(509,574474001627504458328219648134),(510,69823399119555766512722052),(511,1148549861811642583),(514,1148555360108077246),(515,224306412503116),(521,65289927250936868253736992),(524,9408965512753544028359),(525,1013431976714764445),(528,1148550406869295156),(529,557140121105163047488917332118),(532,534850851397385166723711402130),(539,4611960767144333033476),(541,968384434159108228),(542,4685981958111276752969),(547,1148538315999994006),(549,1004372544281583647),(550,7969961814929628700825),(551,628946084324486453285314863249),(560,1585320400316006417),(565,871611341558262905840727228432),(567,66523675000840),(572,968384432951255193),(578,65289410570969868984828037),(579,117658214146076),(581,77077323030680057580617885),(592,68727597400084),(594,93694924139366755051175957),(597,1148557009710866622),(600,572024229395161117),(603,75264229494203688565784728),(604,12618144956902162350105),(605,1535767608664727574),(606,213856219611140),(607,1387177408263856153),(609,68010121106634756192460950),(611,999917878962077846),(614,9408812373322373521543),(623,9335137992517186986129),(628,65288783381671362860073107),(630,1878069770399211546),(632,13577312601638340788271),(633,12101573072442572193799),(634,9335065929424181543044),(635,1860038328989302806),(636,4686036011203617734676),(638,4686036011202610962463),(647,138553499295951),(649,138553499295900),(651,4464621025928227135520),(663,2031703),(666,3320765254175459262470),(669,29017724957496355706208286),(670,224851805773830),(674,11363685274753373151252),(678,1148557008704381135),(679,123710025072799),(683,77077101530108795473338518),(687,77076954032733892203765910),(688,33854018585810625662386222),(689,347128062080528114399027715335780220403870),(690,9371954918371362455710),(691,1400659619843612694),(693,5030646715912979893411511541104790),(697,15052980065542886490143),(698,12987079838375883300889),(701,74357239909522245437104278),(702,1139534412930850964),(704,68010268680581851062206621),(709,27112816739),(716,886458768956150412175601197094),(717,1612345296145604655),(718,136352864329800),(719,846776247359053957),(720,1396185706023608345),(722,136905372803174),(723,1148553161084838065),(724,1071984270166769830),(726,14093884496544566591535),(736,8892375605649576943782),(739,61147063951927446503177107515975450628),(745,4686036011201268883526),(751,1612350795918622767),(759,1639371844329504829),(762,51682885410841),(770,1139547610023682263),(771,1148544913673773246),(775,208915598368797),(776,72846304000435343800713412),(778,16980090932),(779,8892344075504718569632),(782,53332152672285),(783,139104999931956),(785,4169401061500938010641),(787,1139546508028739636),(791,30830781591473526803578884),(801,846776246755074196),(808,9076770979995400183955),(809,1013428127551529110),(817,4686035998005518450719),(835,1860056472676524126),(837,846777896022474804),(838,68725315641373),(839,136904768684216),(842,208915598630972),(846,1044962114592628775),(847,47833655189529),(855,1116978479696379925),(860,22079373332),(864,139104060407996),(865,1585329197751574560),(866,1387141674538803225),(868,255045269985471699175778598934),(869,218254736023556),(875,14093884491595690663998),(876,1121523315909517513),(881,140203706269886),(882,2787932109439823818258396753900420696401059893),(884,1261061223655571473),(885,1085491220154228889),(886,216055242866692),(887,218254266122244),(888,68723503702036),(889,213858904293420),(890,222652312633348),(891,224851335888900),(892,210562987049040),(893,229256563998828),(894,391851654515171353),(895,3579028655863706583048),(896,3210062260737734287380),(897,3547445),(898,45631880241159),(899,1144000077460652053),(900,123615321494837635043082244),(902,711654513232298005),(903,4021673968383801278492),(904,4686036011202409562140),(905,1148541614467711129),(906,7647099845563655673512958924292144),(908,1724939137335214118),(910,3252503),(912,6287861439896963950566790647758872),(915,1715931938080210966),(917,3514649),(918,3547417),(921,3318043),(922,101157083250704),(923,3514653),(925,93703115043233462046867476),(926,3514655),(927,123709890871453),(928,188022998622239),(930,3318049),(932,56630687899673),(933,3252517),(934,5940540711203450314805),(936,3350821),(939,2892073),(940,3481897),(942,3547433),(943,8744770122915042140320),(944,20871569428),(945,217707194990636),(946,216060075294796),(947,222105241501740),(948,224854020571180),(949,222657145061452),(950,767596575768736796380150349846),(951,4132331908230449299472),(952,9334881263145278742681),(954,972895723387936791),(956,1771058585455820980232),(957,3800290512154428325892),(960,13422338053),(961,2548009),(963,9335174029560140726453),(966,38388006967746292265304095),(967,68723503685652),(968,26643054691),(971,4464440846204373467153),(972,162730271219717),(974,9408965508355497582782),(976,34156250045217882449068076),(977,139104798736604),(978,1387177408264028205),(980,3219781),(981,3320765255824928448516),(982,1720444884026376243),(984,37783101318059662709833774),(985,1148557009174143191),(986,68727597793300),(988,1333105625097617415),(992,1040455223679312073),(993,1148538315932745878),(994,279807698139001512914401411097),(997,3318097),(998,217709342736460),(999,1878068121400131634),(1000,1139547610023649464),(1001,14093884496541143916583),(1002,3318111),(1005,170427859386390),(1007,16711622708),(1009,4169401049959085899784),(1011,14020088513050473570349),(1012,88521223381022),(1013,3800421137436625059862),(1015,93089501958331363569598470),(1016,9002839869819446263945),(1017,102761572701632133846843396),(1018,139104395698353),(1019,140202833862860),(1020,4686035998007800348697),(1021,9335151511562272596172),(1022,1008928926910218396),(1025,9408947495605785428127),(1026,4169459609949052469280),(1027,2891897),(1028,544968543817842708),(1029,1144046262788145343),(1030,66524480446484),(1031,616567892894381771112538046560),(1032,119998505593084561550655492),(1033,779206857906569349),(1034,38388006967746292265566256),(1036,4686022494356817559590),(1037,3481959),(1045,229256563433501),(1049,1139534415481471191),(1050,3481969),(1051,9408970003156884193440),(1053,1860053722890649650),(1054,1148541614467514527),(1055,1148519071861678233),(1056,47833654960148),(1057,1139534415749947607),(1061,7047444454062500708488),(1065,1112492474403037317),(1066,1098981675722277045),(1067,136899466231880),(1068,373841655125557252),(1070,15975119076206586167301),(1071,186921540362265),(1075,1724940787072729168),(1076,12101573072442572177416),(1080,170437120942133),(1082,1261048029516038151),(1085,572023676686557213),(1097,711652314142883973),(1108,626473226745220417466010108064),(1118,1103503968993730758),(1128,7379368705414207340568),(1132,139104932782233),(1133,9335065929424517562569),(1134,9335065929974877331616),(1135,1135006072345427989),(1136,9408852905719624179910),(1173,12618036868861838114889),(1174,12618036870511105556559),(1175,238047488950280),(1176,2892057),(1177,981902929958609095),(1178,1720444885033271358),(1179,1720444885033271327),(1181,14021056788619625865289),(1182,17114325164),(1183,945824577578190843006153228332),(1184,169328817643545),(1185,8302007728900068868255),(1186,3383639),(1187,1535784102480298022),(1188,1697913689065439254),(1189,463922444504735766),(1190,3383607),(1191,101167217762320),(1192,2287634973514098982932),(1194,1720444885033295903),(1195,3416445),(1196,4612172460518827065376),(1198,4686036004055785652256),(1199,767561209891756051635894272004),(1200,131401304367238),(1202,14093884498193834369086),(1203,140203706269907),(1204,14094708658023879139350),(1205,38388006967746292265590832),(1207,170428463489046),(1208,3800421130838011592726),(1209,22817726484),(1211,9408812373322977501337),(1212,3383679),(1214,4686036011752165457980),(1215,572025877991751711),(1216,87421443301508),(1217,8523538463),(1218,4686036006805302992976),(1219,11363757328498918924313),(1220,571996308160244828022447947910),(1221,1134995625105686558),(1222,12819202207),(1223,7969961814928152273032),(1224,1121515614495309896),(1226,977347096280104984),(1227,572025880273862718),(1228,1148557009576845532),(1229,51682885156884),(1230,1116981226327769118),(1231,1387137825643855877),(1232,4503229787095079687060865711923332),(1234,9335065929974206242976),(1235,88520954478622),(1236,140204712886453),(1238,3137889),(1239,1139547611097391305),(1240,2693463353032186208278),(1241,1121530463137759433),(1242,3449141),(1243,977365238222078024),(1244,34155733495842073133391892),(1245,1148555360443490463),(1246,42374213577184149730500987348122329238),(1247,2548021),(1248,3416405),(1250,1855536379099480096),(1251,169328817643549),(1252,3579091736498885148704),(1253,3514721),(1254,1139547611432943800),(1256,9187491976835109216406),(1257,115465033918161135642271766),(1258,1261025489527685125),(1259,1148557009576886460),(1260,1657439573716639854),(1261,57429843203460139597349006),(1263,4648863266889389105182),(1264,1148557008301646014),(1265,169328347742228),(1267,68723033915421),(1268,3320765255823988736044),(1269,1121530462735098040),(1271,1148519071861694617),(1272,9076901584935490994326),(1273,306262368525123592),(1274,66524480446489),(1275,66524010545172),(1276,1148541610709139598),(1277,76473561092629649805279377),(1278,105015844151461),(1279,3416373),(1280,1139543211641512124),(1281,1139543210634739869),(1282,1265544484197122068),(1283,900805697582202901),(1284,3514709),(1285,4132561606655657492524),(1286,940872212109517221908227391517),(1287,25300713492),(1288,3383655),(1289,1720444883154198590),(1290,1139534415481462938),(1291,9335065933273479381197),(1292,4686022487209387999264),(1293,1148554810553467064),(1294,972877035851686024),(1295,118207768879236),(1296,13208440776058034905161),(1298,4612235486722340921369),(1300,64987179116064012466552977),(1301,7969898764532966408337),(1302,169328817643556),(1303,65289410679057909577621637),(1304,1139543209225396384),(1305,38388006967746292936794137),(1306,314473646385412919117069566022),(1307,22817759300),(1308,1148553161084747948),(1310,1148557009711120606),(1311,572024229797994543),(1312,4686022485557972975654),(1313,109961364504585),(1314,34155954870293305093668937),(1316,139100905971886),(1317,1085498367650930864),(1318,210564866326588),(1320,4612235510913610252320),(1321,309519165997544756919897989124),(1322,1035913683047718933),(1323,463918595744276548),(1324,1139531116677685405),(1325,170428463489062),(1327,10469416981),(1329,1148521270884950169),(1330,208915733127276),(1331,186922480082973),(1332,136905708339381),(1333,4686036006804564664340),(1334,8523404687681248616600),(1335,33854018585804027250196524),(1336,1585320401456832537),(1337,572010484829044756),(1338,162739600302118),(1340,1139506924200648861),(1341,34155733401243940500439048),(1343,104465417109565),(1345,4685909891720340357152),(1346,188022797295686),(1347,1333105625097617433),(1348,1612349146651058246),(1349,1148555909729673388),(1350,139101040255135),(1351,855785096418164881),(1352,3514697),(1353,2140029502324100751364),(1354,208915598770267),(1356,12987016787982039638033),(1357,8892393607403165769904),(1358,1148521271421829265),(1360,279240771163594772),(1361,207261498900500),(1362,999917878962077875),(1363,208924055150717),(1364,16712114228),(1365,1080950780511256639),(1366,1914091968938950673),(1367,1148553161084879025),(1368,1711436586065436741),(1369,8523395679382079217814),(1370,3547447),(1371,12101573072442572193800),(1372,12101573072442572193817),(1373,169328347742233),(1374,1585329197751148561),(1375,1396172513494687769),(1376,208923115102330),(1377,13209264933140576059430),(1378,170428396429350),(1379,563017030879035412),(1380,846789374361613980964590247961),(1381,63473212974271282773939517164658049068),(1383,229256563556412),(1384,4169450602749797728288),(1386,1148557009912398040),(1387,1387137825643986969),(1388,571986291881926681),(1389,3481929),(1390,900799097895395409),(1391,1148550411634614491),(1394,1535756613347213337),(1395,369312763308326932),(1396,18858262548),(1397,193529012559904),(1398,153933775577095),(1399,1148557009711120574),(1401,1035913686403563541),(1403,1139531664151920812),(1405,1130504673687797908),(1406,1927609364018274324),(1407,139103456428220),(1408,1333127614658977809),(1409,14093884496544566927454),(1410,38387564232372776082063408),(1411,38388006967750141026107440),(1412,3137895),(1413,9408947495057036632279),(1414,8389042205),(1415,631424986976148907163594784912),(1416,1535771458297954312),(1417,9076811514592278274183),(1418,8523409190731657134287),(1419,9076811514592278274246),(1421,9408699766287916859540),(1422,1589788262325731348),(1424,12685000861),(1425,1148555360443572383),(1426,572025877656207380),(1427,38387490413869084560539692),(1428,161082346160172),(1430,544953148775759880),(1431,7969822193993922060423),(1432,463918595274096660),(1433,69827377684511),(1434,1085470876638642335),(1435,1148550408480137376),(1436,8302007728900270194847),(1437,196819494387782),(1438,8892344072205848141984),(1439,8302021240249377882269),(1440,102769025195247311723372564),(1442,7969822190145161576581),(1443,1121528813870317752),(1444,463918595878305799),(1445,101165741252660),(1446,103366442344593),(1447,4575067281746162917404),(1448,68727665008700),(1449,69827377963068),(1450,4575076290594685100060),(1451,1130522268155822230),(1452,544975689233932308),(1453,572025880273731646),(1454,4685981958111478079561),(1455,11678310551),(1456,12819161239),(1457,22818234450),(1458,77078245480486929828659406),(1459,7010483411371250794591),(1460,1022418282630906004),(1461,9408965512751396298927),(1462,9335065929974206136480),(1463,631417430082859085714297127046),(1464,1261048029985841174),(1465,8892235955024707068039),(1466,67103020796430335752716433),(1467,314474553079809151437581451295),(1468,1139531664151920805),(1469,1080947483116707864),(1470,572023679639347225),(1471,1080973871395962929),(1472,16107307057),(1473,8892344054611380011167),(1479,9408947495606255337644),(1480,1657386790648389669),(1481,1085468677414166688),(1482,9408947485157673500831),(1483,1139511872942506132),(1484,1351821),(1485,9076766473646993752159),(1486,1148557009710989502),(1487,12483698833),(1488,1333122119449739289),(1489,88521222373392),(1491,968373436358566035),(1492,103364830945329),(1493,4612240023311276949550),(1494,846776246755074181),(1495,1585320401255530527),(1496,8523395679932774604932),(1497,711647907975208969),(1498,1720444884831576111),(1499,14094708658023879139353),(1500,1396143374825938969),(1501,1148557007630352543),(1502,1711554783766782029),(1503,1148521270884950173),(1504,186922479886361),(1505,9408852890874270654612),(1506,4132561614353581309996),(1507,1585381974309847072),(1508,162730942308357),(1509,4575283472122610548780),(1510,186924292218900),(1511,1788082985841713177),(1512,13577312605488510771273),(1513,9076798001593969721415),(1514,871594416043300410425390391321),(1515,4132561614353581310013),(1516,1396149972701011993),(1517,1144000075715223573),(1518,170428463259667),(1519,66523675017224),(1520,2433145),(1521,1387141674538803220),(1522,1148557008100319422),(1525,9076798001593969074199),(1526,1261025489930362899),(1527,1148540514956067020),(1528,124830151204862002941583385),(1529,140204712845471),(1530,11879620740),(1531,8560262138234951237764),(1532,1720497661725851710),(1533,1720444884026662943),(1534,1148557009576632508),(1535,9408812373322977894601),(1536,122609976574111),(1537,8523395679932775022793),(1538,4686035998007800332320),(1539,103365905481791),(1540,2250764014361342476316),(1541,66526963695648),(1542,940872212958207061987766419485),(1543,15976740411108122673190),(1544,1824027674583752780),(1546,1783495277937418316),(1547,169333179719709),(1548,208915598286893),(1550,1612345298024325127),(1551,66527366266902),(1552,9408974517205159870566),(1553,767549120633573417243816116228),(1554,153933775577093),(1555,1008928926440464542),(1556,1148550411634589886),(1557,544953148775776264),(1558,9298163434072474353694),(1559,170437120507942),(1560,170432825565231),(1561,1139531664151838868),(1562,71939646596775861007605961),(1563,1477224663142154265),(1564,8228216240753963761694),(1565,1139543212782035076),(1566,93696436754366401194639366),(1567,10469187605),(1569,8523368657784918974599),(1571,16174760113),(1573,77078356133924276428005582),(1574,93699942347398218380722214),(1576,4686036005155297280032),(1577,140202699579596),(1578,1720444885033402462),(1579,1121531563521802421),(1580,9408965512754818957487),(1581,66527366127638),(1582,963857187447447575),(1583,8486403073003550941265),(1586,12987052816778119340063),(1588,13209264929291949719559),(1589,12986944721041146249247),(1590,1148538315999994054),(1591,5172623582532897679578209060356134),(1592,68727597588540),(1593,66526963810336),(1594,1076486768202145926),(1595,631424986976117399559463297158),(1596,981886983952621719),(1597,136903627546777),(1598,544988887534264349),(1599,1013428127551529120),(1601,7969898762884168753285),(1602,139650795937950),(1603,1914091971422060592),(1604,140203907670193),(1605,10331077480369338105876),(1606,132506252427473),(1607,7748489604918071411913246125047870),(1608,3579091736498884837398),(1609,1148557009711145149),(1612,75264118746180302954217619),(1613,65289410679057909711839367),(1614,13208377720165357969481),(1616,7969822190145161560199),(1617,2804229396311381688324),(1618,1080994216388575392),(1619,9076766467046702309459),(1621,79172421296209),(1623,1148557009912316094),(1624,7010609527006505984145),(1625,86871619854359),(1626,8892344075504382976160),(1627,186923352809492),(1628,1013428677844271263),(1629,6936804533562768580756),(1630,66524614664230),(1631,1013431976714764441),(1632,10330613559580208341014),(1633,1121520017173348505),(1634,562995036955230237),(1635,1148550411030347951),(1636,140203907473567),(1637,436896998113927197),(1638,8892344075504718635209),(1639,391830761713639446),(1640,1148555360108077278),(1641,1148550411231813822),(1642,8120844356),(1643,8523368657784918950023),(1644,139104060407965),(1645,7969822189595405762708),(1646,1819524072674279468),(1647,8486204919017993150497),(1648,218256615055366),(1650,1121520012542263444),(1651,65289410566464070132859025),(1652,9187325324955051303060),(1653,572023680713678870),(1654,1121499673456427156),(1655,1396149972902338585),(1656,22817177619),(1657,9187451412548800380951),(1658,1878068121400131637),(1660,1396185707030241305),(1661,9408852906269715611783),(1662,218258896773124),(1663,9187491980683735875782),(1664,67628085788694),(1666,4464350774212094533654),(1667,1130525566757953671),(1668,169328817643540),(1669,572025880273731615),(1670,968373436022988947),(1671,8892402629995650343087),(1672,1121523315305423032),(1673,621515421257923492424256774349),(1674,65289669010057028514816133),(1675,9076798003793396162695),(1676,1121514518205628597),(1677,1040449724912705683),(1678,72845344589573134576918664),(1679,534855084371945943980223701127),(1680,7379346214352763166740),(1682,7933005276386017091719),(1683,1144037465621373086),(1684,8120983572),(1685,1144046262788145329),(1686,4685878361574743728172),(1687,224853684822022),(1688,1531393202123612180),(1689,9408960997608910299296),(1690,123709689569481),(1691,9408979023553902657756),(1692,1711436586065240093),(1693,1711437685778194461),(1695,139104060465309),(1697,1878069767647412269),(1698,131957436235919),(1699,261232970260692996),(1700,53332152852505),(1703,9408961008054606307512),(1704,1585336894332600351),(1705,9408961008054606168217),(1706,1639371844329447468),(1707,119997324839315563910209557),(1708,950360688592978068),(1709,222652782518278),(1711,1148557009375518910),(1712,14093884498192558972975),(1713,9261373532570748764310),(1714,631423777755100336306609701014),(1715,9261373532570816012438),(1716,855783446613852305),(1717,14093884498193632993367),(1718,140204444549301),(1720,9076798001593970114583),(1722,1387137825308385300),(1723,1116979577530286167),(1725,855787295642746929),(1726,1261024939771871249),(1727,9076870067984168173734),(1728,1013430876934627488),(1729,71939609662750368669941926),(1730,12545047020904011472916),(1731,1148557009375387855),(1732,8523364151435908554902),(1733,119860794851527),(1734,1261048031395127318),(1735,139104395829405),(1736,101166882226237),(1738,1148555360644874430),(1739,846778996876419232),(1740,10330613559580342558742),(1742,4503234731298638596562915014361230),(1743,9408961008052995555481),(1744,1148536666665394383),(1745,1878069772278186061),(1747,9187550532977523581025),(1748,84122438606985),(1749,65289927187903518518485139),(1750,544988886124961809),(1751,1144031963700273247),(1752,170431214952470),(1753,711654512695975969),(1754,1080973868241920017),(1755,9076784491345179041942),(1756,841837009815376639996708683782),(1757,9408852905719624155286),(1758,8892344075503711551645),(1759,911161349783907541930933338188),(1760,767606847874518218509843103762),(1761,999917878961578119),(1762,463918595274326038),(1763,1076479072627450006),(1765,9076811514592278274198),(1766,38386900045993434027507756),(1767,1013429776953213073),(1768,123709689569425),(1769,86321931657350),(1770,3320765255823652986886),(1771,16980549752),(1772,13577312605487772540976),(1773,114860497212376374477168672),(1776,122610379243724),(1777,1085471976418680977),(1778,15238406781248626540566),(1779,4612122911575264985117),(1780,66527836299286),(1781,711654505246302225),(1782,1013430876867526809),(1783,9408947495605785321629),(1784,4685756755037345120284),(1785,132503500480669),(1786,15717068780757343856017412),(1787,9297807599672186118169),(1789,1396163717401845785),(1790,7969822190145161552008),(1791,170431215026229),(1792,66527366201397),(1793,3320805789321354469380),(1794,544992183921664025),(1795,10330316306611169271816),(1796,1585320401457242129),(1797,5172623584951930333818784113606856),(1799,65289927187891973176590483),(1800,162734633517064),(1801,6003873038891839809186222586249220),(1802,163281033789465),(1803,11437355156357783928836),(1804,3800434643287570685970),(1805,66526762426393),(1806,22817726532),(1807,515045321926098099812703469702),(1809,179771359150084),(1811,8191327264457341788313),(1812,1112492474403037348),(1813,1333105625097601049),(1814,110511187443849),(1815,1711437685778645052),(1816,1585336894332993615),(1817,1008925626965622871),(1818,4686035998008270110752),(1820,122603667464224),(1821,65288783381669163635449991),(1823,6287861431433265575005095307821060),(1824,1387177408666705956),(1825,767561211883999909098155196432),(1826,14093884496543895789647),(1827,93702007797193945397837848),(1828,1261021641035636744),(1829,1585320400316342304),(1830,98530627489892761056911366),(1831,13577375657530682368048),(1832,1477224663142137881),(1833,1333100127539552264),(1834,102769467935117831336984613),(1835,186922480279625),(1836,14093884498193834369118),(1837,1657386792661942317),(1838,1878069772278227021),(1839,1612356293946564646),(1840,1585336894332985417),(1841,1148550411030552748),(1842,1477224663142154257),(1843,1148544913472446654),(1844,9408947495057036656859),(1845,12986944720490987782175),(1846,1657386790648520749),(1847,1585329197751713865),(1849,68727597654076),(1850,1842001387135844358),(1851,14093884498192760496175),(1852,1015895),(1853,1032478868765046555544121868338),(1854,1720444885033148487),(1855,1697926886896082989),(1856,1261021641035644935),(1857,2072790),(1859,725163661169786967),(1860,10921787571317099266052),(1862,1720444885033164879),(1863,210015244501051),(1864,572025880273395757),(1865,67103463518287554891948182),(1866,1148549312122929356),(1867,2988696837048477204484),(1868,77077323035183658147897504),(1870,1333099027826524196),(1871,136904298913844),(1872,1013431976446238880),(1873,1531266759158562822),(1874,217710886076465),(1875,544988886594723857),(1876,14610258207774662557727),(1878,968384432951263385),(1879,1585329197751197713),(1880,114860939934234693262360653),(1881,1477234009259450385),(1882,66525084385285),(1883,2576175538829759720132764454305838),(1884,544997683828957216),(1885,544978440764465172),(1886,4464440845654617669649),(1887,13208364209366475726871),(1888,12685000756)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755178 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7a41b78b4d161d 0x138c02688e684c3 0xc0468888e6809b 0x1b9413088c484c7) (w 0x1d344878463050e 0xa64323864911ae 0x23d405e89151436 0x2d1c02080910cda)) (q (w 0x54c02682630602 0xabc4b040419136 0x78c0de8b950716 0x235a026cb2106de) (w 0x345c63b409199d2 0xa420a9cc6d0aa6 0x44462e426180b6 0x199c3368c5684c7))) (q (q (w 0x374420428791ae 0x17f42ac8a3c863f 0x27f43b0876c8697 0xe3c42a80cf06ae) (w 0x7f41a282e70616 0x23d4088831f1162 0x199c1e7804111ce 0x240414384dd05fa)) (q (w 0x11402042e791ae 0x38cc185c8d705ce 0x15a414380410262 0x221a1e7c3d305ce) (w 0xf3c18844fb9b6a 0xa442e2824e8b47 0x35b446b45ff85e6 0x4c425b89150c5b)))) (q (q (q (w 0x12bc1738569050e 0x188c16544b78082 0xa1c46b85b50d06 0x1042d183cf05ce) (w 0x1ac438786ac850f 0x2fc442d87ff14e2 0x260c3fc8361050e 0xb9c25b85230d26)) (q (w 0xa1e18580410222 0xa1c48980290615 0x3a0c26b88e6850f 0xb9e0c1840e8597) (w 0x19940c18de10d7d 0x72c56c430b8d42 0x113c2ea8d3e879f 0x2642d485ab02d6))) (q (q (w 0xd542868a6d0ab6 0x25041928c3c82d7 0xb6453384970e0a 0x1c8c4ff89c1129a) (w 0x74403281430e4a 0x133a25bc0e30576 0x168e6008a7916be 0x29b42e085f31b4e)) (q (w 0x23146c78a59081e 0x104098866d1162 0xf3c2d88e8309a6 0xa1c02082cb096e) (w 0x12de74184d31202 0x118c07186b91ca1 0x29b42d1816a8b53 0x32c207865d15fe))))) (q (q (q (q (w 0x26341b5844f0682 0x4c43368b9f0716 0x12dc1a686c709a6 0xf3c4628e8314b2) (w 0x3292065c041050e 0xd9c35f86bd0a1a 0xd3434180cb0d4a 0x75445888830e6a)) (q (w 0x12dc33281c103a2 0x10414383cf118a 0x30c4195827a8197 0x253436582d91282) (w 0x1c8c60a8c1113fe 0x32c0a189b90e4a 0x243c2d483950726 0x12dc07182bb00ca))) (q (q (w 0x10414386ab0596 0x1e2c395813e8197 0x134c065890082d7 0x134c48040cb9d06) (w 0x2312165ce8303ab 0xd5c550832b97e6 0x154c4588caf03a2 0xc0c0c1840f0a0a)) (q (w 0xa1c07182cb1332 0x24541a586650082 0x32e3368e830196 0x1d8c6a386cb1361) (w 0x385471542cb8576 0x1f321a0c2a50412 0xbbc3658a130dae 0x1d6439582331b1a)))) (q (q (q (w 0x1ddc3be877f12f2 0x3a3a177c0651576 0x363416586cb182a 0x25344bc872b1862) (w 0x186a1b3c7770efe 0x21bc52088350452 0x172c747869b06b6 0x1e544118c15066a)) (q (w 0x36340a186cb03a2 0x19423180e30576 0xe541c982ef0682 0x6dc49f436b8b52) (w 0xde455c8491092a 0x1ca44e0897915b6 0xd041b587250e46 0x16a41ca839305de))) (q (q (w 0x1cac0818d8c836f 0x6dc4a0877f06ce 0x16a41ca83930682 0x1aac143866d11ce) (w 0x6de74180410196 0xbbe06586651365 0x245417781b7121d 0xb9a0dbc0cb0376)) (q (w 0xd2c2da81530606 0x3a0c0db8ad50d42 0xb9a0dbc0cb0cda 0x23d4181834b02a6) (w 0xa43368ad50d42 0x2ba464541538196 0x124426380ff0377 0x2c541e2854706ee)))))) (q (q (q (q (q (w 0xb9e41980e3081e 0x33e2177c1f11285 0x239c1a0c1090ace 0x240417382ef118a) (w 0x32c02082871d06 0x26cc0a98915036e 0xa4a065c6650196 0x54e2da866d0786)) (q (w 0x244c085c10b1201 0x23d402082870196 0x54e0fc8153077e 0xc8c695880b0715) (w 0xaec24986fd0746 0xa1c14a88f50222 0xc4430486d90082 0xa4c1de83a107a6))) (q (q (w 0x26cc324866d0786 0x34ca0dbc5b502a6 0x23d20fcc1fd0e7e 0xa1c020832f0dfa) (w 0xe8436c80cb1226 0x192433683c30526 0x22c42da81531366 0xa4c1de81b703f2)) (q (w 0x54c4d983c30c92 0x23d20a9c5b50cda 0xa1a0dbc15309ae 0x244c26e80410216) (w 0x42e0db80cb02a6 0x2ad438182d505e9 0x59c51241538576 0x43400880050e62)))) (q (q (q (w 0x61c0c081090206 0x1cac39b8143027a 0xaec4c3832f0efe 0x1040e8828701b6) (w 0x2312008c0cb1226 0x124447a890113a2 0x4fc07f8109198a 0x261c3bf872b01b6)) (q (w 0xaec06580111226 0x239a008c041050e 0x44020810b00ca 0x59e06589128023) (w 0xb2a0dbcb1d0aed 0xd641af84970412 0x72c5508ae702b6 0x385a0adc0e30212))) (q (q (w 0x25043d284a7064e 0x1c8c4ff89c1129a 0x38c15d8d8d0e4a 0x1ba44988abc83f3) (w 0xb5608588e6852b 0x1e041068ae50959 0x149c75142e781c6 0xd843c28a411382)) (q (w 0x4341658d471862 0xc9c17381f90206 0xb54071826d065a 0x59c15d89150d26) (w 0xd2e020810b050e 0x8bc26783c90099 0x15740f186590dc6 0x231407f80b306de))))) (q (q (q (q (w 0x19b4173815b03f2 0x239c02082870576 0xd2c0b388b10216 0x2e8c05388a6809b) (w 0x4f40a1810900c2 0x4402641678382 0x42426188c4809b 0x12440dd42e781fe)) (q (w 0x24520ddcb1506ee 0x106c462854919f2 0x6ec20785091286 0xb9c6c68723129a) (w 0x10414380e30216 0x22c40fe84d3167e 0x4402682d51202 0x6940b2401191ea))) (q (q (w 0x308c408849b0186 0x355c3998701041a 0x37ec4a287630ece 0x4444a682f5042e) (w 0xc9c362404d8576 0x1c8c4ff87a5009a 0x261a026c2bb0e4a 0x3632061c0db035a)) (q (w 0x44403280c3009a 0xa1c00880410576 0x10623f85848023 0x32c489801105a9) (w 0x34246ab87628023 0x34ca026c2bb0f4a 0x32061c4dd0916 0x6c46e340cb83ee)))) (q (q (q (w 0x152462587b31b42 0x22f420c83168217 0x152c47a41658c8e 0x4ac26441a5918a) (w 0x21cc4b241ad893e 0x6c667c8363156a 0x6ee00885bb0d1d 0x39a20fbc66f162d)) (q (w 0x175436042878ce6 0xb9e1a288d685ab 0x89a17ec2fd166d 0x2cf418b434b8092) (w 0x4433789eb0a96 0xd9e20587fa862f 0x2e7a1b5c6f91cb1 0x14842b643798d52))) (q (q (w 0x49c66d43a388ae 0x18c43488ac0877b 0x27d446b43c38dba 0x25ba1a2c323068a) (w 0x3af21e7cc65033e 0x13f45a9440b8212 0x106e1dd83f08833 0x113e1c687f50711)) (q (w 0x347a23fce8d1c61 0x2f5c1a3448b8776 0x147434985d316a2 0x38c5a0449b8a4e) (w 0x34d4015857e896f 0xae58983c11b86 0x130e2fc8d0f0dbd 0x382a07ac0f511ad))))))) (q (q (q (q (q (q (w 0x235a27ec40d0aa6 0x2ed430c42c7858e 0xbec46b45058bc6 0x2ac422e83e285f7) (w 0x159e6d087128a1b 0x235a13ec27d0509 0x84446b4285869e 0xb7e16f88d68423)) (q (w 0x235a171c2e311ad 0xcdc46b42e185c2 0xd0e1a188d6866f 0x235a172c2e511ad) (w 0x3bc46b40f981f2 0x3de07b88d681df 0x235a1a7c66911ad 0xd4c46b42c5858a))) (q (q (w 0x168e50e88d686a7 0x235a2d4cb9311ad 0x99c46b40218042 0x16ae52488d684cf) (w 0x235a2d8ca8f11ad 0x2e9c46b45b596d2 0x172e42a88d68b83 0x235a2e9cb9711ad)) (q (w 0x26a446b46238fe2 0x19a661988d68ccf 0x235a022c04511ad 0xd4446b466d9636) (w 0x1a0e4a788d686a3 0x235a344cced11ad 0x343446b46c59976 0x1b6663d88d68daf)))) (q (q (q (w 0x235a36fcd1911ad 0x320c46b46e59b56 0x1bf671488d68df3 0x235a380c85311ad) (w 0x43c46b47059786 0x8b6166822c821f 0xa020d4c2cd0351 0xcf446b4281859a)) (q (w 0x8f6166823c867b 0x235a38bc77111ad 0x15f446b418d831a 0xcfe19f88d68afb) (w 0x235a398caf711ad 0x2e0c46b473396f2 0x190e32188d68e73 0x237a18cc31911ad))) (q (q (w 0x3c446b42cd859a 0x1d3657d88d681e3 0x235a3b0cd5911ad 0x3ab446b476d975a) (w 0x1dce51888d68ee3 0x235a23cc47911ad 0x35a446b409b8136 0x167e2cf88d68f03)) (q (w 0x235a057c0af11ad 0xb7446b41918322 0x1e1e3c388d685bb 0x235a14cc29911ad) (w 0x2ac46b444d889a 0x1ede53488d68157 0x13f217ec2fd11ad 0x35dc49347bd89aa))))) (q (q (q (q (w 0x43474047c791f6 0x24d421c853a8f93 0xf823ecc6930da6 0x4fa3f8ce8d1cfa) (w 0x29d40a747f58d96 0xd7c3b347f9871a 0x1bd438f811f06b2 0x8344fb47fb800a)) (q (w 0x32dc29d480b81d2 0xb6e10482da8a77 0x2d621b4c0dd06d1 0x293472c48118386) (w 0x137423b85870a32 0x30c454948238d26 0x165a420c2bb05ea 0x30f22cbc4a70c7a))) (q (q (w 0x5ac17a484986b6 0x37e06f899e82d7 0x82452d835b1081 0x1d645d08841841a) (w 0x1d663bb877d129a 0x1df65b68d81081d 0x15245b780071341 0x112423684090216)) (q (w 0x27843d984d11896 0x39c19781aa8217 0x34d43e082868357 0xa1e2a48587196a) (w 0xff61df8d1507f9 0x112649283030d81 0x1b9a429c55d1c4d 0x131c2fe8d8316c2)))) (q (q (q (w 0xefc33a84c50cb2 0x351c3dc86f48dcf 0x171459482a88f73 0x2156067813e8553) (w 0x150e2a1850303f5 0x21b626884831971 0x21120f2c1e51b79 0x265a437c851181e)) (q (w 0x147412d8b271a5a 0x211c4ab8b5314ca 0x7fc21048738cf6 0x131c0a382e290ff) (w 0x31320a3c8bd154a 0xb8a2c9c3a10b26 0x152171c6450caa 0xa9415088191cba))) (q (q (w 0xc3c40a821d102e 0x14b429985db0d26 0x23062a48e98902f 0x1a4c2568ab107ed) (w 0x1ed45e683f691a7 0x74c23043f79382 0xbc463487fa88c3 0x2356320849705ea)) (q (w 0xc3a437c21d10dd 0x21bc508835706e6 0x121c45b48d7908a 0x2ae17d80aa890f) (w 0x4f21d5c3ab0329 0x270469848df940a 0x68c52d48e393fe 0x5746a38e170347)))))) (q (q (q (q (q (w 0x61c0c0825d0032 0x271c3bf873701ce 0x66c1794019892e 0x45c17a415d8332) (w 0x1bbc38541178436 0x61408b825d00fe 0xe541c981c502ba 0x125c35984ad0032)) (q (w 0x238c3c28cc50c72 0x282439b82bb01ce 0x271c38188650efe 0xaec0d182f48033) (w 0x576104825080ff 0x102420685151b01 0x1c4c20e8cbe830b 0x49c63c41878a92))) (q (q (w 0x5420ccc31d099e 0x68e03684d90252 0x15c422d851f0ed5 0x141475b42518aee) (w 0x113c5468b3484bb 0x206440d8e5e863b 0x3d4170444f8f12 0xb146cb435386a6)) (q (w 0x2aa431181588a0b 0x37fa14cc2990caa 0x2352227c21d089e 0x3fc5b345158c7a) (w 0x87442d87270d0e 0xa0c65e451f8bb6 0xa8430c862384fe 0x1c2e07f87f88d67)))) (q (q (q (w 0x1c9e3a682e3161d 0x13c239cc1f10e71 0x37dc45144f18542 0x284454484b28ed7) (w 0x14842ee83af128a 0x251429189d2875f 0x44425a44b392f2 0x1bda24cc5610932)) (q (w 0x84417244b5806a 0x35845094211850a 0x20945e286f31822 0x17262e48e611042) (w 0x35421aec52b06b9 0x34d42bf4819838e 0x7be24481ee9037 0x3ac4183825b0b91))) (q (q (w 0x1a4c49a8b51068e 0x12a624884a88b93 0x53a412ce7313d1 0x129242dc0690252) (w 0x2c4c1e644a581c6 0x7de33784d303ee 0x23561c9845b07b9 0x13142bf8d131b15)) (q (w 0x9d472f48fb8cb2 0x10340fb4931976a 0xdc4b741f78022 0x3a4711493594b6) (w 0x21a41dc8497006a 0xe4c72b88d5095a 0x3384751403588c6 0x5c6968e468773))))) (q (q (q (q (w 0x1c6e24a87650e36 0xa2649985f70511 0x13442a4802f1035 0x226c0e181ae805f) (w 0x3a8c216840e8ecb 0x220a40dc5070a02 0xc8c68448d5969a 0x235633b807d11aa)) (q (w 0x8d439880371035 0xe2c0de829d0516 0xde30a80ff131a 0x161414783671b9d) (w 0xdc44187c91036 0x4fc2a588d5069e 0x2cb40e088c500ca 0x1c0c3ae872d00ca))) (q (q (w 0x361201bc67f10a2 0x141c280840f085a 0x23142a5888303de 0x73c428872d006e) (w 0x1d940328b2d0cfe 0x73c43e40379136 0x141c50041ef9a42 0x42c2838e9486cf)) (q (w 0x9ea017c02f0f66 0x202442881c3156a 0x42433f89f7035e 0x134446e47658576) (w 0x7f4383813c9013 0x214439688090382 0x249c46781090cfe 0x202643689af0262)))) (q (q (q (w 0x206e6c38a17081d 0x20cc24188090a92 0xbc48a480989a2 0x4c426888331012) (w 0x235601488fe9013 0x206a404c8091d05 0x1524419802f0906 0xbe741807b09a2)) (q (w 0xbc452807b11a9 0x1ec44d402f9012 0x15e426248099d06 0x1af4360864f0cb2) (w 0x262400480768af3 0x134432c8b57007e 0x2cb4488481b877e 0x14440d861f01c6))) (q (q (w 0x4c400883bf07f2 0x109428384771012 0x13444d282050382 0xfc04e829a9037) (w 0x1a945ab82470696 0xdfc1c1837b0d7e 0x8142dc87d10cca 0xa3c177802507f2)) (q (w 0x269423b8507084a 0x1b1c204860109a2 0x9640d85cd005e 0x22c44418d75011d) (w 0x1e143c589ff0e7a 0xaec084836317b2 0xa6a01fc0e3118a 0x1cc4087838306f6)))))))) (q (q (q (q (q (q (q (w 0xf0404e8227007e 0x146440d8601004a 0x17342bf81fd040a 0xbbc28389a5051e) (w 0x1b1c204841108ee 0x962688809005e 0xe7c005807707f1 0x11b41dd837709ea)) (q (w 0x224a01fc4d111b6 0x32e401f80778012 0x9446d846d0ca6 0x9626888090262) (w 0x25041b189bf17b1 0xfe4fa82bb133a 0xc8c30a837f0fa2 0x151c63f88bd0af2))) (q (q (w 0x202401785690776 0xfa047c02509a2 0xc8c30a837f139a 0x141c4d286c10f46) (w 0x1344012808f11b6 0x3a0c404802f0ad2 0xbe03d8e82804b 0x124407f84bb094d)) (q (w 0x32e421f8cff098e 0xfe07184d30a8e 0x2452047c8411575 0xfc6c388c50682) (w 0x19bc26986850b76 0x163c741891111ce 0xfe6eb8809004a 0x244404ec0111219)))) (q (q (q (w 0x38c75d403f807e 0xfe01f842d1012 0xfe01f802511cd 0x103a087c07d0639) (w 0x22246c784df0a82 0x2b640e181c9116e 0x3a0c03d88a1007e 0xd2e2a483f28537)) (q (w 0xa6c465899d021d 0xd2c493807b0ad2 0x3a0c01f825507ca 0xa6e01f840e821f) (w 0x141c2e683eb0b11 0x1f443028c8d0536 0x43e741810f09a6 0x1b0419182811a11))) (q (q (w 0x1c0c28385cd1b1e 0xa6e087867f10a2 0x38c35587651189 0x1404207437f821e) (w 0xfae03e838e8777 0xeec36085850c52 0xc8c1bf81f10a96 0x1c0c33b803f1282)) (q (w 0x226c087867f10a2 0x43e017829b1d06 0x1a1214dcad9124d 0x44332866f0b76) (w 0x70414d899c86ff 0xeee269837e8537 0x141c147834b0536 0xa6e08780250ad2))))) (q (q (q (q (w 0xa6c20781f71221 0xfaa14dc03f004a 0xd2c224830304ca 0xa6c08786ab1896) (w 0x249a14dc03f04aa 0x23b4465829b0682 0x43c01283bb004a 0x1814177840e8537)) (q (w 0xa6c01f891109a6 0xa6c1dd88a08537 0xfaa14dc10f004a 0x9943b288c503e2) (w 0x103c28086c105aa 0x19dc087803f0d56 0x226c4a0832301c6 0xa6c33f88510e06))) (q (q (w 0x23140f88584807f 0x107c48a8cf9034a 0x141c14786c10696 0xc8c55a84af007e) (w 0x2144381889b1282 0x1b0201fc29b0cfe 0x3a0a132c5070ebe 0x23ea01fc02f007e)) (q (w 0x19643278547162a 0x22fc3cb8878851f 0x2edc383429b835e 0x2ad44bc829b0e1a) (w 0x226c33f8851108a 0x107c2bf85191222 0x7f410281f1081e 0x94017877d0382)))) (q (q (q (w 0xfc30a86c10cce 0xfc74f861f051e 0xa6e421828f9066 0x371c16ac5bd0c65) (w 0xd0661d86bc85df 0x193c35b8a9b0989 0xb8417283830682 0xb1c24f834f0c2a)) (q (w 0xbbc1c186268697 0xd2c06286150992 0xfc74f849f162a 0xa6c2078b3d08e2) (w 0x94419828f0a0e 0x2a941a082e4818b 0x3ec0068d07078e 0xfc1a78615018a))) (q (q (w 0x141c14d840f0a16 0x3160178833051e 0xf1416a8383015d 0x31403b84c71b8e) (w 0xa6c2078471167a 0xfc74f802f004a 0x1de14785071066 0x952057c0dd0315)) (q (w 0xa3c03b81f1167a 0x1cb461f813e80ef 0x290c33f889b10a2 0x8746c18918818b) (w 0x73c1538779042a 0x228445b891f1112 0x131c52180ff018a 0x3a7c65c8443087e)))))) (q (q (q (q (q (w 0x142c012802f007e 0x1dc20783770a8e 0x1de14785071066 0x1abc0e183631541) (w 0x228445b88cb124e 0x37ac06e8876818b 0x21443968c2b027e 0x3fc062889b0cfe)) (q (w 0x290c21f8da1098e 0x2cb4084870c818b 0x3ee521889b1856 0x3142c381c11222) (w 0xfc74f802f004a 0x103c1bb85470a16 0x1dc14785071066 0xfc74f891080ef))) (q (q (w 0x22c406e8d84818b 0x7bc455418b9136 0x1d9a0e1c895140e 0x62c47341cf8f72) (w 0x2144423872d1382 0x314012802f0cfe 0x1404207842d0a16 0x4240d2418b8a0e)) (q (w 0x1940b3813f0b0a 0x1cb4014889b006e 0x2704207841f10a2 0x1b0430f86a3005e) (w 0x211c01f86150316 0x1c3201bc0c50cfe 0x14642a586d506c6 0x8140f880fa82cf)))) (q (q (q (w 0x59c13281c101f7 0xdc067857d0e0e 0x199c012802f081e 0x187c35186910c2a) (w 0x21144bc803f0316 0x15ea01bc0c50cfe 0x18cc09785bd078a 0x17ec004800703e2)) (q (w 0x84c30b8471188e 0x9ac2a384090baa 0x7040fe80fa825f 0x3ee062802f004a) (w 0x33c334812f0e65 0x1b0474f802f004a 0x1a9432c864f0c2a 0xdc01f818b0c3e))) (q (q (w 0x226c6b88c8a825f 0x3ec2c28473087e 0x19643278025005e 0x1cb401f818b0c3e) (w 0x151c062867f10a2 0x70a01bc12f006e 0x133a07dc1fd040a 0x152c13285851b16)) (q (w 0x322c0e480ff117e 0x21f42be80cf0286 0x1cb444a8a430386 0x2fe2097c67f10a2) (w 0x37444fd858506ae 0x21144bc80fb025e 0x193c30a834f0cfe 0x187c35186910cb2))))) (q (q (q (q (w 0x62c01b866711e2 0xbc01f8025018a 0x296a012c02911ea 0xd844a689790fa6) (w 0xde05e8e78805f 0x94201fc5b31869 0x4c25a40c59cd6 0x12f207dc3e307ba)) (q (w 0x3372097c103021a 0x97a0b3c3611d22 0x1bec423418b88d2 0x70e66a867d0c72) (w 0x726204840d0a21 0x2dd20f7c8670da5 0x149c70441e783ce 0xd3c1a882dc84a3))) (q (q (w 0x152433686e084bf 0xa3e5a9891484cb 0xa6e1918e9f1222 0x1d3417182650042) (w 0x13540ac89130046 0x3dc48082030ba6 0x32132c8f505f6 0xbec10182d58dca)) (q (w 0x185417042dd89aa 0xb7448042e5869e 0x39a2132c8f504ca 0xb763398e631cce) (w 0x1854333842713ad 0x197c17042ef869e 0x81c16f43418c92 0x335c11b864b0cc2)))) (q (q (q (w 0x8de0948051029a 0x19741a0814d0995 0x19d41e485af009e 0x342c45d404f8252) (w 0xab41c742df914e 0x176c02789188683 0xa9c2338b050bb2 0x27c2027c8ed123e)) (q (w 0x91c10985cb0dfa 0xd8c02783410b52 0x1c44488cb124e 0xf40348b2f1d3e) (w 0x152c2a4829b0086 0x4a40ab8dc30a32 0x1ec26a8d251226 0x247201ec2fb0406))) (q (q (w 0x2d6c5f08e11046e 0xe3c1ab829d00a2 0x14642a4829b0712 0x328409481571b86) (w 0x80c03d84d51226 0x994480803d05f6 0x36b445d403d91ea 0x2d4c027c8f1111a)) (q (w 0x1bc19182e7046f 0x2d4a132c2fb0042 0xbec48a829d1b22 0x21e46d688be8537) (w 0x7fc02789550232 0x25e414d81f503d2 0x221214dc67b108a 0x1d9c1e182210be2))))))) (q (q (q (q (q (q (w 0x30642b8860f0a32 0x221c43c8877018a 0x15dc2288add08ca 0x211c4ab8851156a) (w 0x213c4e588451422 0x886339829d0cf6 0x302c2b884590ae5 0xa7c307876908c2)) (q (w 0x21f445582a30683 0x7a40ff8221117e 0x211c4ab81c103ea 0x88633d884f1396) (w 0xe84091849f1735 0x118c55b800d0ada 0x1ac21a5c9cb1522 0x9dc178863b1b22))) (q (q (w 0x9d614e82fb04ea 0x183c1bbc4211169 0x1a4037834b0ede 0x19cc42780510146) (w 0x28e42389571832 0xddc3078dad0edd 0xc8c412434b9832 0x183c1b7893b070a)) (q (w 0x15b421988771b66 0x2b7455b82a70aee 0x306413a80a30696 0x214455a805105f6) (w 0x272c54889571382 0x884473829d109e 0xa6c41f867b108e 0x1132051c29d05f6)))) (q (q (q (w 0xd04463422185f6 0x9d660c88b3110a 0x3424f8aeb0991 0x19cc3b881c1028a) (w 0x1cc33d884f1396 0xa6e051806d09b2 0xd06446895510f1 0x7d422c8a0d1175)) (q (w 0x1b946ed8baf1816 0xbec4aa81cd001a 0x25e442389571382 0x19ec42789cb108a) (w 0x15c430788728697 0x7d408c82751bb6 0x1b9468d82510382 0xa7c1a588cf001a))) (q (q (w 0x270417d83410546 0x213c4e5884712ae 0x19ec422897909b2 0x9440f482d484a3) (w 0x136403680750536 0x23d417d80a300e6 0x255446340a3807a 0x9460068d1b123a)) (q (w 0xcdc00681750dad 0x5140a484470c86 0x11e412882210ee2 0x1ce03984d900da) (w 0x95c6a38bc90941 0xc8c35886b50d2e 0x1d7405c80ef0c86 0x19ec423895710a2))))) (q (q (q (q (w 0x105441240b9840e 0x302c34b8257085e 0x36cc35886b518e6 0x84037832305ce) (w 0x19ec423895705f6 0x2e605c800c828b 0x1d7411a8217028a 0x144237867b10a2)) (q (w 0x133c0a68760828b 0x317c28c86751b86 0x1a40948c0b0ae2 0xb9c32141498086) (w 0x36cc0a4417581ea 0x272c17d814500d2 0x1d747088073109e 0x19ec422897910a2))) (q (q (w 0x144237820702ea 0x157418689bc828b 0x3b044c682650842 0x84171874d0686) (w 0x49c0f482fb01ee 0xc8c2ae82368293 0xb8c3b08643099e 0x886093817505f6)) (q (w 0x1c4456e833114dd 0x31547478b531d1a 0x214c28c804f0ada 0x10c110814d098e) (w 0x272c422897900f2 0x49c0ba867b109e 0x1a405c40438292 0x1cc0a281490086)))) (q (q (q (w 0x8d47088207042e 0x1d744bc80a308de 0x23d433d8851108a 0x167a021c051007a) (w 0xb41fc404f8686 0x4a409184d9028e 0x231c20c815e805b 0x302c228802c80e7)) (q (w 0x1cc10e89490742 0x263c1e986091472 0x7042c680ff05f6 0x136407b867b0df2) (w 0x32ac605402d809e 0xc8c1474073921e 0x89c731802d0e02 0x7fc039804f0252))) (q (q (w 0x10c26c86f90382 0x38e417d803d11ea 0xf426c86f90382 0xb647a8a1f11ea) (w 0x19d414983fb0b69 0x16cc03940a3877e 0x1be40e081ff0146 0x4a4016800d01ee)) (q (w 0x10c26c82fb0246 0x104a016c8f5007a 0x36cc07b80ef0876 0x263c0168a2b02aa) (w 0x23d417d84d90b46 0x1c82016c043007a 0x23440e38c391d1a 0x39bc2298bc480e7)))))) (q (q (q (q (q (w 0x129c24a80730147 0x96c55a89c112f2 0x21444238845082a 0x15b42b886790f6a) (w 0x1ce06784a10a32 0x28e2b684150145 0x23d4098880700e5 0x1c82039c03d005a)) (q (w 0x214455a841908fe 0x2e633e884512f2 0xe841e48b3b11d1 0x5164788673099e) (w 0x1c7c08f83091c2d 0x28c75180050a52 0xc40948145072a 0x18f424884ad0262))) (q (q (w 0x96c2538497092a 0x23d409880b9001a 0x28444288ab5100e 0x96c2568417108a) (w 0x270425386390d62 0x1ed433e884712ae 0x3bc07b80cf007a 0x1c52002c02d00e6)) (q (w 0x243c0bc84630632 0x9c14e818f032a 0x10841738175070a 0x1ce02782fb127a) (w 0x231448781c71d71 0x19f421080731162 0x231420c891480e7 0x4a4473800d00e6)))) (q (q (q (w 0x56409384c10246 0x13ea039c2fb029e 0x106447840a395ba 0x25e41a08465117e) (w 0x77205cc67d108a 0xac434583c304d6 0x2e43398e630686 0x302c28c84510146)) (q (w 0x7040f481ff18e6 0x19f4423895700e6 0xb4002867705f6 0x1601e88f50086) (w 0x245445888191189 0xb633f884f1396 0x3a9c4414043807a 0x7a418e80a31162))) (q (q (w 0x1448982fb0086 0x7d42e94043807a 0x244c17d804301ea 0x12c44914043800a) (w 0xb92039c8b51192 0x2e617d80ef058e 0x24c1ba80950115 0x1a60ff800700d2)) (q (w 0x9c045c84b048d 0x34010804f0eda 0xcfc5cf838500d2 0x2e430a803d0ad2) (w 0x244c02181ff0ee6 0xe12034c2fb000a 0x8402780270116 0x216c162800d173e))))) (q (q (q (q (w 0x1a407a83530e2e 0x23d417d804303fe 0x244c05c8615069e 0x7d40164021800a) (w 0xf4010877103d2 0x52c17f402191ea 0x24f412f88a9009e 0x103c3fe8b0b17ca)) (q (w 0x1a84177806b0392 0x8433983510cce 0x14489834f0c2a 0xf42b488f505f6) (w 0x8617d8b4a800b 0x23d436c80051221 0x232c0108888800b 0x118c2bb81c703a6))) (q (q (w 0x38ea010c8b7123e 0xbec2d8402783fe 0x74c602402d83d2 0x22dc4938323000a) (w 0xf630a892505ce 0x263401e802d1111 0x4002402d8686 0xb82021c911007b)) (q (w 0x232a027c6470cb6 0x124c48388b71996 0x91c5b5838680d3 0x138c2dd406b927a) (w 0xbec008862d1436 0x244021408b8c9a 0x309c220848c8123 0x103a049c6dd0c62)))) (q (q (q (w 0x17dc31084ff0856 0x9a40b980930db6 0x20fc1c3851304d6 0xd4443f839d14c6) (w 0x22c2db85a700d6 0xb1416380430c5a 0x1425780910cc2 0x1c1417d804f024a)) (q (w 0x39e4002404f8c86 0x2414349807280d7 0x8743c640739246 0x274049c8c50117) (w 0x2560028069000a 0x242c467861d1175 0x1403980950173 0x14000806b009e))) (q (q (w 0x1b145cc818e80d7 0x1ac0fa864305f6 0x12bc00087c680d7 0xe1208fc005012b) (w 0x8c5fa8213190a 0x13c32182fb02b2 0x47a092c06b0406 0x1ac027812509c2)) (q (w 0x246282809080d7 0x190c17d806b03d2 0x49659988c280d7 0x24208fc04f023d) (w 0x47a048c64305f6 0x247208fc09103d2 0x233c08d84930fd6 0x1a4c6d78a18828b))))))))) (q (q (q (q (q (q (q (q (w 0xa448981451d0e 0xb14623838706ae 0x47c0088689017e 0x12bc04881c103d2) (w 0x182402782fb000a 0x494485404f80d6 0x394377406b800a 0xc1c38780390ec6)) (q (w 0x324405d825b0506 0x25746288c051506 0x2462498e350566 0xa6205dc001124d) (w 0x14bc10182fb09c2 0x11944e240bf800a 0x1d0444480e5928a 0x232c0e081ff0a4a))) (q (q (w 0xbec00289ef071a 0x1c9c0118078823f 0xab45cf8ca102b2 0x3b0449e811f0702) (w 0xd0c17d890711da 0x2fc272804f066e 0x140008005095e 0x22ac66588be8047)) (q (w 0x16ea03cc49311ca 0x3b043168011055a 0x149408d894a823f 0x21e403187e2824b) (w 0x4961d481251192 0x4944598ccb118d 0x1a9c2eb8562824b 0x331c2fc8c59184e)))) (q (q (q (w 0x49448041458cd6 0x14008849305ce 0x51403c81ff0382 0xbec08f89ef071a) (w 0x18541738005095e 0x8c49e8ec1017e 0x367a011c04f0686 0x272208fc2fb1552)) (q (w 0x20145288bab086a 0x74c371851915a2 0x222414e828d08d2 0x22dc0348b4b13de) (w 0x24f41398001120e 0xc8c17d890f1d82 0x244c249834305ce 0x1a6002811f0c2a))) (q (q (w 0x15bc22885d70c61 0x232c3a089450ffe 0x27bc0e08519184e 0x311c21085f9198e) (w 0xbec4838ec1127a 0xcdc1a18005095e 0x4034811f0c2a 0x2fc02780050046)) (q (w 0x22bc0e288808047 0x3032034cdb31186 0x2642092c6b50746 0x4414c890312d6) (w 0xe3414e8001120e 0x25fc461803b131a 0xbec00281311216 0x2fc01183430646))))) (q (q (q (q (w 0x51602786151226 0x51e34982b90d61 0x1d8c2908cfd1921 0x2eac2e28973003a) (w 0x25644e08acf0d2e 0x11a40e9880114a2 0x51c45d888d0316 0xc8c0028493028a)) (q (w 0x8c30a891305ce 0x5160278ec104e6 0x51e45d8ccb119d 0x36bc0a3869312f9) (w 0x230a0a4c493095e 0xd5c0a4890b12fe 0x7fc5a585b10293 0xc8c00282fb028a))) (q (q (w 0x13c30a891305ce 0xe320a2c023017e 0xbec03982b50292 0x185448982e70646) (w 0x51401180bf009e 0xbec5a5800503fe 0xb6016890680e7 0x26c49180371209)) (q (w 0xb202fc05f131a 0xbec002805f0002 0x8c05f804f0686 0x51a016c1e9028a) (w 0x14249806b180a 0x185448982e70646 0x1cc01680690046 0x8e02782e7017e)))) (q (q (q (w 0xb62578daf0121 0x223446780e50e81 0xb62578daf005a 0x2442027c001120d) (w 0x17e01e82fb1aa6 0x104408d808d05ed 0x1fdc4658357043a 0x2c3c24388890a32)) (q (w 0x191c5548b651646 0xbec0c2805f0c8a 0x163c07a80cf095e 0x140148e79007a) (w 0x80c05580230c12 0x874153892e80bf 0x2d8c44480630fc2 0x2ac02f84e1132a))) (q (q (w 0xf410185690262 0x245401180050926 0x247c554880e80bf 0xbec02f89150842) (w 0x17e01e82030ad2 0x2a1418786cf128d 0x1f5c4a28a11043a 0x140c883a912e6)) (q (w 0x1a602f8023019e 0x1a448f87390129 0x1b1c01e800505f6 0x326c2dd403d80be) (w 0x3430482030b1e 0x8c07b80ef007a 0x10c27082fb036a 0x1421e803c80d3)))))) (q (q (q (q (q (w 0x244c2b4881700be 0x17c01e8043031a 0x1ae47380050752 0x8045c08b771189) (w 0x1a41e8845100d6 0x176c021818d1226 0x17c363803d0c12 0x3d425782fb0406)) (q (w 0x230a01ec0050046 0x7a464d405f94d6 0x33c045805e80d3 0x1e1c48980690172) (w 0xbec002811f09c6 0x34304803d01ea 0x10c01180f701de 0x249c0e982b280bf))) (q (q (w 0x7a45b984211112 0x1f5c4a287411196 0x241c45b800d12e6 0x3bc07a80f7019e) (w 0xf4c48788570046 0x140008005007a 0xe54701405f80be 0x2cc41d7851b0726)) (q (w 0x118c3eb8a4514ae 0x2202035c49312e6 0x25cc05587dd155a 0x33c1d4806b1216) (w 0x1ae011803d000a 0x270443e88010315 0x23c447284a70156 0x8c067806b11a2)))) (q (q (q (w 0x1402f84930262 0xd5c565406b807a 0x14b42e1838912f2 0xc8c19883290fae) (w 0x2c944b9843d158e 0x1a4c53588af11ca 0x3d406782fb00d6 0x17c73c84930046)) (q (w 0x2b2a035c03d000a 0x373450889790b36 0xca43eb852d0b86 0xea421e8ac70662) (w 0x22bc4728b2512e6 0x39e4249869314d6 0x286c03c802d1216 0x7040f481ff0296))) (q (q (w 0x3d406782fb00d6 0x39e402f803d0046 0x2632016caa9000a 0x269c035c09b0b52) (w 0x251449585371186 0x29cc48289730fae 0x124c01180cf05f6 0xb442b83a9007a)) (q (w 0x52c50d4073800a 0xbec407890b05fa 0xb4554803d0046 0x52c50d8dae80f3) (w 0x1425782fb03d2 0x3992045caa90046 0x2ac21088870146 0x22c3ee8adb0752))))) (q (q (q (q (w 0x25cc3eb89451256 0xb442b8023019e 0x1e4002805f0926 0x1ac491408d80e6) (w 0x1494045808d119e 0x25cc3eb89451256 0x33c17d807300f2 0x215c00284930046)) (q (w 0xea42ce402d805a 0x1674002406b94e6 0x1082039c02d00be 0x401088cb03d2) (w 0x1ac05d892b0a4a 0x1f5c4e089451002 0x8c07a80cf12e6 0xb4002805f0926))) (q (q (w 0xf4016804f00e6 0x2740214005800a 0xd5c0d54005800a 0x30c58788c51162) (w 0x240410182011646 0x182433580050376 0x26441808a1b0c8e 0x2c34455402190ae)) (q (w 0x21c41c44023800a 0x1bc43f08323156a 0x20e4278402d894e 0x2a743b180a30556) (w 0xc8c196832705a6 0x294a01ec2bb0c12 0x387449686b50d2a 0x124c3f087ed10ca)))) (q (q (q (w 0xbd41ab870a8087 0x10c55a875d1bfe 0x33c67080e9007a 0xaec10e8b49005a) (w 0x14180802303ea 0x215c04e84930042 0xbd46798a5e8047 0x33c00282bb043a)) (q (w 0x215c0218ab5007b 0x384a021c00501d2 0x8745a4803d0f06 0x3a402182d3059e) (w 0x274002813101ae 0x8442b802309c6 0x46401640238926 0x1f5c4a28741161a))) (q (q (w 0xc040108023094e 0x8604e8493000a 0x2312011c8371b29 0x1a34002402d86de) (w 0x1fe407f8dc4807b 0x27044b980cf043a 0x24ac3f687e50eba 0xf408c80230a32)) (q (w 0x2742498301005a 0xb600282bb0042 0x46c01ec2bb1b89 0x8404e8005005a) (w 0x1ebc1cc8e1c8043 0x21ac22f8d2f1382 0x28d4581836b0766 0x148c349849316ba))))))) (q (q (q (q (q (q (w 0xf2016ca6b01d2 0xe4c1ca87cd19fa 0x118c28d852114ae 0x10e2498005148a) (w 0x17e067825917b5 0x28bc006898109d1 0x49431b85de80d7 0x1ac45d832f1a72)) (q (w 0x2824508880110c6 0x17c4b987d71382 0x1401681e900d2 0x56403a888c80bf) (w 0x266c64880cf039a 0x51c46781f50236 0x17c24984af1b5e 0xb402188f109c6))) (q (q (w 0xb60108301000a 0x33c52a84e304b1 0x29ac0e088e9118e 0x247416880bd1666) (w 0xc040088005005a 0xdc48a402d8042 0xb6010802d10ae 0x2312010c0211229)) (q (w 0x1aa021c0211666 0xc044c888e500d2 0xea440b843c80bf 0x22bc6f9890500be) (w 0x4418089031186 0x841ef802d1d0e 0x1415d8493198a 0xb644248dfe80bf)))) (q (q (q (w 0x1d543a989ff129a 0x55c0678051046a 0xf407f811519ca 0x4742708301043a) (w 0x1ae00282bb0926 0x441808df30b75 0x1ce1e9805f036a 0x33c1ab894712e5)) (q (w 0x3fc14e8ce5071a 0x87401e83a900d6 0xc0400888b3007b 0x331401680211d0e) (w 0x1424982bb00be 0x1cc01e88c680d7 0x3a1c180801100d6 0x1415d83df005a))) (q (q (w 0x330a01ec05f0042 0x7ac458854f0e7e 0x147c358406b9046 0x1ac4558b210516) (w 0xe241c683230086 0xc042ed844f06ae 0x33140168e870d26 0x17c00282bb0926)) (q (w 0x10e010803d10ae 0x28bc03481210195 0x10c46388b311d2 0x331402f84e1007a) (w 0xc040088e8707be 0xb400282bb0926 0x374c70740218042 0x7d45178d25001a))))) (q (q (q (q (w 0xf626d8301005b 0x1e1439b807f0301 0xcbc0e3882b15fa 0x240446288b114be) (w 0xf4021c90d043a 0x245450d86470166 0x136c1808011000a 0xc040dd802111ea)) (q (w 0x182401088f509b6 0x1464583403d90ae 0x9c6e180a316fe 0x263c64c8b45001a) (w 0x198c45f81e9024e 0x239447485db043a 0x136c1808011000a 0xc3a013c8570c12))) (q (q (w 0x17e2ed8e591612 0x13241d08519121a 0x2d14006849f0ca2 0x7a40348127077a) (w 0x215c33784db0022 0x23d4180803d004e 0xb402140698042 0x1401e802700d2)) (q (w 0x23d426d83010022 0xfbc6fe40278042 0x34ec48a402d8246 0xcbc4e389b510c2) (w 0xb40068a2f1162 0x192c0dd82871a4a 0x9c4f58203036a 0x136c00283010022)))) (q (q (q (w 0x182401088f50cde 0xcbc00c402790ae 0x169c41f88c51162 0x191c059868f000a) (w 0x136c33783011436 0x6ec013802111ea 0x23d426d8301122a 0x6601383d30042)) (q (w 0x136c01383d30375 0xb6180802111ea 0x204c05b84450141 0x1bc0ff8241055e) (w 0x142423e8dec807b 0x22c441587848087 0x16241b185091bfe 0x2cf42078c8d118a))) (q (q (w 0x240410181f7062e 0x9c1e980050b4a 0x136c180868f0032 0x2312013c02111ea) (w 0x279c33188b11be6 0x9c2d2821d0576 0x136c00283010d1e 0xb400c802111ea)) (q (w 0x23d446c89128033 0x159a00cc0191cf2 0x3241d5402189aa 0x9e1218285010a) (w 0x3632016c0f10329 0x34a464e8ea3183a 0x2704428872d01c6 0x19e44228a11108e)))))) (q (q (q (q (q (w 0x1ae1e9831080d3 0x106a037c0051135 0x1364245407389b2 0x1fe33984fc80f3) (w 0xa1a042c5590dcd 0x13540c3408b89a2 0x24633987bc811b 0xff204ac6731005)) (q (w 0x1c01e409b89b2 0x2863228164807b 0xb72055c2791261 0x134401540b7927a) (w 0x2e609d88948057 0x15c205ec39701e9 0x37fc3ed819d034e 0x57471740bf843a))) (q (q (w 0x1c0c51640c3865a 0x10d424c40c990a2 0x39dc6b584b91d62 0x892065c6930a46) (w 0x39666885f10cae 0x196c32380f90421 0x3c667886f481df 0x6444e40f59ab6)) (q (w 0x11c0cc40f78022 0x6e432386570cb2 0x15742ab89bd037a 0x4560ef81270ce6) (w 0x46e3718a8b0dc1 0xb2208ec00111e9 0x19644de411f82de 0x18fc617879c8243)))) (q (q (q (w 0x28441878b3b0bb2 0x286a092c21d129a 0x1eb45ec413b8fbe 0x21444228ab512f2) (w 0x79a0a2c67b06c6 0x11c0de41478ab6 0x176c38c4149898e 0x64027414b92ca)) (q (w 0xf6041803c809f 0x7600f801d13c5 0x101a041c32717c5 0x1ec42e18e411cea) (w 0x53e3398c92829b 0x1bb20aac6731bdd 0x20a40e089d515da 0xd5c55785ed0716))) (q (q (w 0x176421a82830586 0x307c6f482f505ee 0x21443968ab50c12 0x130a0abc21d0cfe) (w 0x2ff435d85ab083a 0x5661a786a10b9a 0x19fa0aece011219 0x87456140c98192)) (q (w 0x21145088851156a 0xd8c437859302bf 0xfa0b2c851156a 0x103a01fc5470be6) (w 0x23320b7c3ff011a 0x5ce48d88a31c0a 0x181c05b836f0079 0x23417f840f091e))))) (q (q (q (q (w 0x152401084d50e26 0x2de1028780807b 0x103a0bac10904c1 0x22ca048c0210122) (w 0x60648d889d097e 0x3fc0c2c9671b75 0x57c17b83a10bb2 0x2ad42a4821d11ae)) (q (w 0x184703418790a2 0x23a444e88c7110a 0x16bc0248dba80c3 0x17c44b3867101ca) (w 0x1262a48cd10cae 0x11f4072c5d10c61 0x12602483c5081e 0x23340c5c3631bfd))) (q (q (w 0x103a0c6c9291236 0x80c59e8b3f0086 0x2cb40d78bb28087 0x1b841bd82668323) (w 0x33ec683864b0cc2 0x134433985490056 0x13c479402b8116 0x213c4e58c64809f)) (q (w 0x15b20cac67f08c6 0x2ad40ca896f033e 0x19fc42789cb10a2 0xd7c11f419588c6) (w 0x65475c419986b2 0x67e1ab84a4832b 0x272c4288ab5079d 0x6ae605867f109e)))) (q (q (q (w 0x19646838c750989 0x6be33986e10dc6 0x16120d5c1ab0ad9 0x312c3d9850b0886) (w 0xec42ca41b58a92 0x19640238dba8377 0x19cc2a489bd037a 0x1b020e2c12d037b)) (q (w 0x7266c385cf04aa 0x103c123831b1429 0x361c1b381c90bf2 0x103a0e4c9e10f66) (w 0x17dc1e140998132 0x1a9c24e8320839b 0x103c23881cc83a7 0x19cc2a481e503a6))) (q (q (w 0x77612a8d3683a7 0x22420efc36f0229 0x230a0f2c8a317e6 0x6ba0f3c90917e6) (w 0x21da0f5c36f0aba 0x7220ffc8a70816 0x17643ce414f829e 0x5400989f68393)) (q (w 0x1312009c01d10d2 0x350c1fb40158cb2 0x7633e88470576 0x103a100c45718d5) (w 0x134428485030512 0x22e2103c549199a 0x228a108c909002e 0x6ea109c8cd0396)))))))) (q (q (q (q (q (q (w 0x294c31b8ca30bba 0x1a5435a86b10b86 0x1ad20ddc957159e 0x4246cc422184a6) (w 0x13e0278898844b 0x69e0ce81a718e5 0x772113c0e30f69 0x1524338834f0a9a)) (q (w 0xe846b186e083bb 0x36c446b835701fe 0x19cc4288ab51bfe 0x91e1d684f2846f) (w 0x6741008baf0769 0xc3c01c832b032a 0x2bbc20785d90822 0x36c411b83570ab2))) (q (q (w 0x214455a86731bfe 0x213c4e588451422 0xa447a83ff0d02 0x30e20cec90f121a) (w 0x25da128c5191cde 0x8244fb41218242 0x213c4e580be84ab 0x2fe3408851156a)) (q (w 0x387c1ff850f0311 0x68c091800d0102 0x7d405e80751452 0x22cc4748451110a) (w 0x2c340ca81ab1d5e 0x89405f891b113a 0x2144396819d032e 0x48e340884f1396)))) (q (q (q (w 0x45646681151171 0x129c1f382d30555 0x45412cc7a518de 0x1b1c128859914ce) (w 0x284442389c10e06 0xaec42789cb108a 0x37fc1ab821d0ce6 0x4563408851156a)) (q (w 0x233461681e90241 0x492090c6730d8e 0x132426386590742 0x28a443c425f8ce6) (w 0x15b44538469017a 0x46412f85190aba 0xf4c26c8121161a 0x213c4e58845022a))) (q (q (w 0x36c407f8dff06ae 0x4563408851156a 0x19dc12884eb04bd 0xb3425341198d8e) (w 0x1c0c363859904b2 0x211c33982bb1382 0xd5c10e88451422 0x1a044288ab51bfe)) (q (w 0x43465184ac8243 0x6a420880df0206 0x15742a9840f1122 0x4641e981210ab2) (w 0x6746d880ff022a 0x27044288703156a 0x213c4e58845108e 0x45609182bb0d02))))) (q (q (q (q (w 0x77c4de84d91acd 0x15741b78673024e 0x17946ec411983c6 0x216414e8ca30ece) (w 0x33c41c285c301ea 0x20c3e484a7095a 0x38c1a2822701be 0x78c08c889d00fa)) (q (w 0x2c343d2836f1166 0x48c08a891b118e 0x1c0c396819d0cee 0x2704426883510a2) (w 0x45615d8681108e 0x1fea08cc0d719e1 0x2a4438182470026 0x2ad46d88dff109e))) (q (q (w 0x1452090c68110a2 0x2ad44fb84a7041a 0x211c4e088451422 0x1a0442887030f4a) (w 0xf9a091c21d0576 0x1fec0dd80390b36 0x4090812301d2 0x1c0c3d288451422)) (q (w 0x2ad46d88dff0576 0x270408c80bf10a2 0x328a05fc681108e 0x37c08684ad0b86) (w 0x2fc071822700d2 0x244c47b8db10232 0x1c0c4e082bb022a 0x1a044288847156a)))) (q (q (q (w 0x243c0ce86c70002 0x840b740699202 0x1a42a482368043 0x3fc12f40bf8cfe) (w 0x7f4084873a81d3 0x9441e8181118e 0x8444e80e300fa 0x1a044288ab50e06)) (q (w 0x4740348677017e 0x1a60f981b28043 0xf8205fcce1057d 0x45622a8059074e) (w 0x5c43e183c90019 0xd5c5ce4123881e 0x239c55980ff12de 0x2ad40108671032a))) (q (q (w 0x328a0b7c68110a2 0x6ac361820d08c6 0x71c4fb84ad0232 0x272c42389c101ce) (w 0x214455a8117109e 0x48a0cec2bb0d02 0x622091c40f0d4e 0x3cc044809b083a)) (q (w 0x21417f840f0736 0xefc26c8d1b18da 0x22e40fa819511de 0x840cb819d02de) (w 0x22419589128113 0x115c22f87f28113 0x2ad408b81950356 0xaec42789cb10a2)))))) (q (q (w 0x211c4e081191016 0xcc5ef40f38d02 0x1f6c18287fb0542 0x3cc19d8d47197a) (w 0x1b1c04487a50232 0x21443818ab5095e 0x4c434088471382 0x9f2044c80b0576)) (w 0x85c31182a106be 0x1a044288ab5109a 0x16f8576 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,991319),(1,572025880273346599),(2,1253428),(8,2040039),(9,812181757523940812707095552005),(10,9261373532570816012486),(11,66526963277849),(12,2039961),(14,4612231015559783161876),(16,1148549861810839605),(17,9408960995957629452448),(18,2072801),(19,428375616455404435738861903924),(20,2072663),(21,77077323003650211599933492),(22,66497856775238580838645812),(23,1860056473280094255),(26,56498842731014202412262672685221879861),(27,69825498636361),(29,88517128732696),(30,77077876478043213883048089),(31,8892371098751414689993),(32,8302034753246612160657),(33,8892344072205847732377),(34,53332085735449),(35,126457260597391),(36,42374031015687955969321513118195892397),(37,1035947224730230935),(38,767615916257002363178333880345),(39,123159664394264),(42,237713202851774116047855403052),(43,544975689233932295),(45,153933305790469),(46,12101424440460393521157),(47,4686036006804967374918),(48,693315942613850076918548578326),(51,21761550277852453192908804),(52,66498484090637877402304657),(53,16711753840),(55,426008),(57,968387732828315801),(59,139103322177751),(60,7933032307332046069895),(61,139103322169497),(62,136351858229301),(63,9408875425917187055816),(65,1387177408666705940),(66,9408879927867479810249),(68,5172608727253348718319385986211893),(69,1148541614467653792),(70,1148541614467686553),(71,11438368504207697559577),(72,77077507516134643631456409),(73,5829743153171955245143),(74,1148550410560438431),(76,981896879624298639),(77,8523364150336397279385),(78,2039910),(79,4503229787093308596941964618891398),(80,77078060940978702150983880),(81,1080973871396167761),(82,1711436585125773363),(83,88521356574736),(84,27203708975695270909239300),(85,14094924830806597050415),(87,544951499508293640),(89,1148555360644817055),(91,1013414381374021684),(92,68009456776115486177427509),(93,139654620758103),(94,5792966771809792761928),(95,983017480694550269633474117636),(96,178144802263482390259894604279503430524254604671673687016049262596),(97,114858873907907283361570824),(98,14943448020104784379935),(99,1261090910469521416),(100,66524480446500),(101,520014602125248725536265483570712150728729),(108,4686017983608351072281),(111,1387137825643896837),(114,8892402614602286104749),(116,124830999714605933121036311),(117,88517128732700),(119,1130498624762978356),(120,1824144767403999236),(121,544997683828793375),(122,1824144767739543556),(123,16710942744),(124,86321663090740),(125,123624766480036293507194898),(126,534838459760142148136948793476),(128,1148555359034204319),(130,342312608973602825),(133,631425893449107672498221686936),(135,139104395993141),(138,1477242805486690311),(139,170427658002439),(140,22817447955),(141,9408947490108697198764),(142,1753209),(143,7748474770410060284051),(144,20106865603577032933510751803693793298),(145,42373828151974513280492233900371918980),(146,124830999840710021222293574),(151,213856689512452),(157,1148554810553466932),(162,572023680511762457),(163,64987400612104184538513553),(164,4665503919507254166315983365726358),(165,38388006967746291124650022),(166,51177813418727112993445249178216316934),(167,1148557009375469783),(169,130870831898012608486326276),(170,1148550410560331933),(171,5172623588275221540275002429087766),(172,9408979023553701191732),(173,3578997142211589775364),(174,126451957874741),(175,207265324654654),(176,463918593931943956),(178,113949449825943252292657183),(179,14905541237437591183413),(181,1844845557902167146504),(183,544997680875954207),(184,75566055071188231870718099),(185,76170812849647856730972222),(186,11438242367683399245849),(188,995397782834733202),(190,1333122116966621191),(192,93096586305253282469953589),(193,1148557009912176828),(194,77077802664043672013160598),(195,13909993573191468769342),(197,1396185710385864735),(198,93701123101156766030725173),(200,5829819712161160830996),(202,4464621025926817685535),(204,4575076290594550833180),(206,4464621025925475328029),(207,11437841560511306776597),(209,7933005263191407755399),(210,123710024106014),(211,544988885453889559),(212,711652307565264917),(213,12987052816778119258143),(214,9076798002144061153427),(215,77077507502624395243356350),(216,38388006967746289983545369),(218,631425893449107672498221351069),(219,3579028655863706599444),(221,8458651207573976190090999691886596),(222,42374010713469497931339622816343646358),(225,68727597793348),(226,42374010713469497931339622816343646343),(228,9408965499558934593647),(230,7707947073165500541896856668864637),(231,732882568293191600346862075908),(233,7707947071653752940025418695811197),(234,136903762042976),(236,1022660578643487147122712264754),(238,9408979015306290323508),(242,9408807835082961436696),(243,9408848402114224586782),(245,9408875424267852382367),(247,38387896287285699708321854),(251,1121520016971981000),(252,4612014810338921988100),(253,8892344075504718160017),(255,47758325907513721475006489),(256,12987016787981033013279),(259,9408924968811555791005),(264,9298167905236374462489),(265,9297870665461944557601),(272,1711436585125650469),(273,1612349146650976263),(274,1261061225534709785),(278,1008889885857587221),(279,9408839372927153725590),(286,1080947480969256981),(287,4575067281746162974748),(295,208915598770227),(296,871577193204351970002871263262),(298,66524010618900),(302,4259943249667486677829061980512916913091362874),(303,124830999714605933121421415),(305,117658347577367),(310,68723503702041),(311,37780887443024900887027720),(312,77077913371529712034717846),(317,93696326087411108552081430),(320,85772107948053),(328,1396149972298285060),(330,508960085884698641),(331,13430760971113825927188),(340,309519165997400627436425879556),(341,238047623241764),(347,2555739608943097776962134851239940),(357,180756777115611993845310570500),(358,1134990677303009301),(365,1387141674136084500),(367,76772619419286514279628828),(371,12684861492),(372,10200981525),(373,139101979844796),(380,4169225396375989043204),(382,1148554810351681588),(385,140204712976573),(386,4648863265240255922206),(388,170428396429334),(389,9408979025201760682172),(391,196819964190790),(392,16711024712),(393,130870721258093759498174490),(394,572023680042180633),(399,47833654992921),(405,140204712845342),(412,101165741351057),(413,68727597391925),(414,9408623198495705374772),(419,69827377963116),(426,139103053660317),(430,1720444883153936415),(436,544952599288422422),(437,38388006967746292936851536),(440,77077212197062438848536726),(441,140202632265839),(444,140204578316433),(446,4132561604457372418052),(447,9335174029560140980424),(475,1477234008990973969),(476,14648246061284542816262),(485,202863116861448),(491,76472675441731484377055377),(498,139104395952301),(502,544975691784421401),(503,609136927743874817037295599753),(504,7969961827575153287321),(506,208915598377019),(514,1148555360108077246),(515,224306412503116),(524,572025880273756191),(529,557140121105163047488917332118),(532,534850851397385166723711402130),(539,4611960767144333033476),(541,968384434159108228),(549,1004372544281583647),(551,572017632728301621),(565,871611341558262905840727228432),(567,66523675000840),(578,65289410570969868984828037),(589,314474553374966069314753994822),(592,68727597400084),(594,11437368669356293341205),(596,186931137249300),(597,1148557009710866622),(601,15237582622516415488022),(603,102769025195247313132716057),(606,213856219611140),(611,999917878962077846),(614,9408812373322373521543),(630,1878069770399211546),(632,1657386792192180271),(635,1860038328989302806),(636,4686036011203617734676),(646,940933566386332928225162371080),(650,7261870192064668016423893586870276),(651,4464621025928227135520),(666,3320765254175459262470),(669,841828244438998064490420092948),(670,224851805773830),(673,9408924968811823866001),(674,11363685274753373151252),(687,77076954032733892203765910),(688,33854018585810625662386222),(690,9371954918371362455710),(693,5030646715912979893411511541104790),(698,12987079838375883300889),(704,68010268680581851062206621),(709,27112816739),(715,13209400041129396977684),(716,886458768956150412175601197094),(720,1396185706023608345),(726,14093884496544566591535),(736,968361341596360756),(739,61147063951927446503177107515975450628),(740,63478344985927296229829380650616733769),(759,1639371844329504829),(762,51682885410841),(767,114859390407727551508299780),(776,72846304000435343800713412),(785,66527902998575),(790,140204444549172),(791,30830781591473526803578884),(809,1013428127551529110),(833,101165740490768),(835,1860056472676524126),(842,208915598630972),(846,1044962114592628775),(847,47833655189529),(857,13577348635932917932079),(860,22079373332),(865,1585329197751574560),(868,255045269985471699175778598934),(869,218254736023556),(879,1121514518205628468),(881,140203706269886),(884,1261061223655571473),(885,1085491220154228889),(886,216055242866692),(887,218254266122244),(888,68723503702036),(889,213858904293420),(890,222652312633348),(891,224851335888900),(893,229256563998828),(895,3579028655863706583048),(897,3547445),(900,123615321494837635043082244),(903,4021673968383801278492),(909,421971238930808528638507978776740739923997),(910,3252503),(917,3514649),(918,3547417),(922,101157083250704),(927,123709890871453),(930,3318049),(932,56630687899673),(933,3252517),(936,3350821),(939,2892073),(940,93394205502135723322818585),(942,3547433),(945,217707194990636),(946,4575337494974019346452),(947,222105241501740),(948,224854020571180),(949,9297843639466133823521),(954,972895723387936791),(957,3800290512154428325892),(961,2548009),(967,68723503685652),(968,26643054691),(972,162730271219717),(974,9408965508355497582782),(976,34156250045217882449068076),(978,1387177408264028205),(980,3219781),(981,3320765255824928448516),(984,37783101318059662709833774),(986,68727597793300),(987,136905708339252),(988,1002820895025295375158432907268),(992,1040455223679312073),(994,279807698139001512914401411097),(996,153933305774087),(997,3318097),(998,217709342736460),(999,1878068121400131634),(1002,3318111),(1004,7748194943147390631728238876409886),(1005,170427859386390),(1007,16711622708),(1011,14020088513050473570349),(1012,88521223381022),(1015,93089501958331363569598470),(1016,115464517409335317105287176),(1017,102761572701632133846843396),(1018,14647975816166285312004),(1021,212944728962165915215240151044),(1029,8120606725),(1030,66524480446484),(1032,4464440845654886129684),(1034,38388006967746292265566256),(1036,1585336894332592157),(1045,229256563433501),(1050,3481969),(1053,1860053722890649650),(1054,1148541614467514527),(1056,11437553311992206630937),(1060,93696436776884399331491846),(1066,1261089810957910024),(1068,373841655125557252),(1070,15975119076206586167301),(1071,186921540362265),(1078,1085491219684466847),(1079,207264854622270),(1082,1261048029516038151),(1085,572023676686557213),(1120,9408852906269715587232),(1129,63145226133523298905841032996793450516),(1131,1697997262150230086),(1135,18135842874288826065534996),(1136,9408852905719624179910),(1137,229252201357332),(1178,170428463489031),(1179,1720444885033271327),(1181,14021056788619625865289),(1182,17114325164),(1184,169328817643545),(1186,3383639),(1190,3383607),(1192,2287634973514098982932),(1194,1720444885033295903),(1195,3416445),(1199,767561209891756051635894272004),(1203,140203706269907),(1204,14094708658023879139350),(1207,170428463489046),(1208,3800421130838011592726),(1212,3383679),(1218,4686036006805302992976),(1219,11363757328498918924313),(1221,1134995625105686558),(1227,572025880273862718),(1238,3137889),(1243,977365238222078024),(1245,1148555360443490463),(1247,2548021),(1248,3416405),(1251,169328817643549),(1253,3514721),(1260,1657439573716639854),(1261,57429843203460139597349006),(1263,4648863266889389105182),(1265,169328347742228),(1268,3320765255823988736044),(1269,1121530462735098040),(1273,306262368525123592),(1274,66524480446489),(1275,66524010545172),(1276,1148541610709139598),(1279,3416373),(1281,1139543210634739869),(1283,900805697582202901),(1284,3514709),(1285,4132561606655657492524),(1287,25300713492),(1288,3383655),(1289,1720444883154198590),(1296,13208440776058034905161),(1302,169328817643556),(1305,38388006967746292936794137),(1307,22817759300),(1310,1148557009711120606),(1311,572024229797994543),(1313,109961364504585),(1317,1085498367650930864),(1321,309519165997544756919897989124),(1324,1139531116677685405),(1325,170428463489062),(1327,10469416981),(1329,1148521270884950169),(1330,208915733127276),(1331,186922480082973),(1341,34155733401243940500439048),(1343,104465417109565),(1347,1333105625097617433),(1352,3514697),(1354,208915598770267),(1356,12987016787982039638033),(1360,279240771163594772),(1361,207261498900500),(1363,208924055150717),(1364,16712114228),(1365,1080950780511256639),(1367,1148553161084879025),(1368,1711436586065436741),(1369,8523395679382079217814),(1370,3547447),(1371,12101573072442572193800),(1372,12101573072442572193817),(1373,169328347742233),(1374,1585329197751148561),(1375,1396172513494687769),(1378,170428396429350),(1380,846789374361613980964590247961),(1383,229256563556412),(1387,1387137825643986969),(1389,3481929),(1391,1148550411634614491),(1395,369312763308326932),(1398,153933775577095),(1401,1035913686403563541),(1408,1333127614658977809),(1414,8389042205),(1416,1535771458297954312),(1424,12685000861),(1430,544953148775759880),(1434,1085470876638642335),(1436,8302007728900270194847),(1437,196819494387782),(1447,4575067281746162917404),(1448,68727665008700),(1449,69827377963068),(1450,4575076290594685100060),(1452,544975689233932308),(1453,572025880273731646),(1458,77078245480486929828659406),(1463,631417430082859085714297127046),(1464,1261048029985841174),(1469,1080947483116707864),(1470,572023679639347225),(1479,9408947495606255337644),(1480,1657386790648389669),(1486,1148557009710989502),(1487,12483698833),(1488,1333122119449739289),(1489,88521222373392),(1492,103364830945329),(1495,1585320401255530527),(1496,8523395679932774604932),(1498,1720444884831576111),(1499,14094708658023879139353),(1500,1396143374825938969),(1501,1148557007630352543),(1502,1711554783766782029),(1503,1148521270884950173),(1504,186922479886361),(1506,4132561614353581309996),(1507,1585381974309847072),(1508,162730942308357),(1509,4575283472122610548780),(1511,1788082985841713177),(1512,13577312605488510771273),(1513,9076798001593969721415),(1514,871594416043300410425390391321),(1516,1396149972701011993),(1518,170428463259667),(1519,66523675017224),(1522,1148557008100319422),(1525,9076798001593969074199),(1526,1261025489930362899),(1527,1148540514956067020),(1529,140204712845471),(1531,8560262138234951237764),(1533,1720444884026662943),(1535,9408812373322977894601),(1537,8523395679932775022793),(1539,103365905481791),(1540,2250764014361342476316),(1541,66526963695648),(1546,1783495277937418316),(1547,169333179719709),(1548,208915598286893),(1551,66527366266902),(1552,9408974517205159870566),(1554,153933775577093),(1556,1148550411634589886),(1557,544953148775776264),(1558,9298163434072474353694),(1560,170432825565231),(1563,1477224663142154265),(1566,93696436754366401194639366),(1569,8523368657784918974599),(1571,16174760113),(1577,140202699579596),(1578,1720444885033402462),(1581,66527366127638),(1586,12987052816778119340063),(1592,68727597588540),(1593,66526963810336),(1598,544988887534264349),(1603,1914091971422060592),(1604,140203907670193),(1607,7748489604918071411913246125047870),(1617,2804229396311381688324),(1619,9076766467046702309459),(1624,7010609527006505984145),(1625,86871619854359),(1627,186923352809492),(1628,1013428677844271263),(1630,66524614664230),(1632,10330613559580208341014),(1634,562995036955230237),(1636,140203907473567),(1639,391830761713639446),(1641,1148550411231813822),(1642,8120844356),(1644,139104060407965),(1647,8486204919017993150497),(1651,65289410566464070132859025),(1653,572023680713678870),(1655,1396149972902338585),(1656,22817177619),(1658,1878068121400131637),(1660,1396185707030241305),(1664,67628085788694),(1666,4464350774212094533654),(1668,169328817643540),(1669,572025880273731615),(1677,1040449724912705683),(1678,72845344589573134576918664),(1683,1144037465621373086),(1686,4685878361574743728172),(1687,224853684822022),(1690,123709689569481),(1692,1711436586065240093),(1693,1711437685778194461),(1698,131957436235919),(1699,261232970260692996),(1700,53332152852505),(1703,9408961008054606307512),(1706,1639371844329447468),(1707,119997324839315563910209557),(1709,222652782518278),(1711,1148557009375518910),(1714,631423777755100336306609701014),(1722,1387137825308385300),(1725,855787295642746929),(1726,1261024939771871249),(1727,9076870067984168173734),(1731,1148557009375387855),(1732,8523364151435908554902),(1734,1261048031395127318),(1735,139104395829405),(1742,4503234731298638596562915014361230),(1745,1878069772278186061),(1748,84122438606985),(1752,170431214952470),(1755,9076784491345179041942),(1756,841837009815376639996708683782),(1757,9408852905719624155286),(1758,8892344075503711551645),(1759,911161349783907541930933338188),(1760,767606847874518218509843103762),(1762,463918595274326038),(1765,9076811514592278274198),(1768,123709689569425),(1770,3320765255823652986886),(1772,13577312605487772540976),(1773,114860497212376374477168672),(1777,1085471976418680977),(1778,15238406781248626540566),(1779,4612122911575264985117),(1780,66527836299286),(1784,4685756755037345120284),(1786,15717068780757343856017412),(1791,170431215026229),(1800,162734633517064),(1803,11437355156357783928836),(1804,3800434643287570685970),(1805,66526762426393),(1807,515045321926098099812703469702),(1813,1333105625097601049),(1814,110511187443849),(1823,6287861431433265575005095307821060),(1825,767561211883999909098155196432),(1826,14093884496543895789647),(1828,1261021641035636744),(1829,1585320400316342304),(1830,98530627489892761056911366),(1831,13577375657530682368048),(1832,1477224663142137881),(1833,1333100127539552264),(1834,102769467935117831336984613),(1837,1657386792661942317),(1839,1612356293946564646),(1840,1585336894332985417),(1841,1148550411030552748),(1845,12986944720490987782175),(1846,1657386790648520749),(1847,1585329197751713865),(1852,1015895),(1853,1032478868765046555544121868338),(1854,1720444885033148487),(1855,1697926886896082989),(1857,2072790),(1860,10921787571317099266052),(1863,210015244501051),(1864,572025880273395757),(1865,67103463518287554891948182),(1867,2988696837048477204484),(1870,1333099027826524196),(1871,136904298913844),(1872,1013431976446238880),(1873,1531266759158562822),(1874,217710886076465),(1876,14610258207774662557727),(1881,1477234009259450385),(1882,66525084385285),(1887,13208364209366475726871)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755178 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x464377833b0ec5 0x2ad408b816f0313 0x1e9440588471382 0xaec34088510e06) (w 0x226044890082df 0x107c20e8cd910ed 0x239c175809b08f6 0x33c254409b8606)) (q (w 0xfe40d18c430722 0x21c1df84d91c3e 0x23bc0fa807508f6 0x65404d88b91116) (w 0x2704010819d1532 0x1a0442789cb108e 0x154c207855d0a32 0x157446280890ab2))) (q (q (w 0x3fc21440758112 0x346c3f480bd0fb6 0x229c08c8d4709b2 0x3cc19d8e6f04a2) (w 0x1b1c03a8b0d0f4a 0x21443818ab50042 0x211c4e0884f1396 0x146440582bb0d02)) (q (w 0x1d648080890aba 0x30dc1f684550a69 0x1cb4112889a810f 0x22603a868110a2) (w 0xdc4658409b8656 0x29c44580ff06de 0x5c374827b0646 0x23344fb821113ea)))) (q (q (q (w 0x26c45182cd185a 0x21443968ab50d8e 0x1d403e82bb0d02 0x12da00bc0890cee) (w 0x11a40198067026e 0x376411a845708be 0xc1431182a10d66 0x4646a38cbd0fb6)) (q (w 0x22400b833b0f4a 0x1d743968ab50d8e 0x213441a88510e06 0xaec34088471382) (w 0x40c21b40179016 0x2402033cd8d150e 0xf200bc90f002e 0x229a01ec2030116))) (q (q (w 0xf40104075961a 0x9400b4021802e 0x228c1668764807b 0x2260b78021007a) (w 0x5c01e883d1199 0x19dc010807d0112 0x19c3658ea4807b 0x37c04180679b1a)) (q (w 0x22440d488bf13ea 0x20ac41e80eb0116 0x1cb43ae8703007a 0x1f433d8851108e) (w 0x19dc01080890576 0x23d448780170ad2 0xd5c0e440178002 0x214455a82f71bd2))))) (q (q (q (q (w 0x12010c21d0d02 0x8045ea403d802e 0x4e425340898d86 0x2704428875d1c22) (w 0x226a04dc681108e 0x12bc00b80bd808a 0x129a079c901007a 0xf444d41379bea)) (q (w 0x2f600280bc8273 0x5043dd85dd1c99 0x42437b8c1f1bd2 0x1cb46128aed17da) (w 0x26a0a0c67910a2 0x368c3d0409b854a 0x66c31d8de909da 0x2ee408481a106b2))) (q (q (w 0x214455a8847157e 0x26e04d821d0cf2 0x38ac0e782a90441 0x1d2c72a8232832b) (w 0xa947528d471c2e 0x17fc1ac835f032a 0x2ad4032813f01a6 0x211c4ab89c10eba)) (q (w 0x2144396810900b6 0xc6c3ce419b8d02 0x1cfc0bc85fd0d52 0x1c2a4802d031e) (w 0x1964470402d8102 0x152460f80210742 0x21142a4825f01fe 0x230420741798cf6)))) (q (q (q (w 0xf140c2419d9d42 0x46a0c2c5490bfa 0x2154013411b927a 0x1f04042840e804f) (w 0x2042042c4d10b02 0x68645c88ef01ba 0x8740a085990135 0xd5c1b98de88137)) (q (w 0x24320a0c1731236 0x19ec428875d1c22 0xd5c148417380ca 0x5cc14e82a50716) (w 0xb9c33d8851156a 0x5cc04d88e882e7 0x226c084805b0282 0x19cc2578017032e))) (q (q (w 0x21443968ab50a92 0x6d433d88451422 0x2a1a0a0c03d01e6 0x22fc10e81871752) (w 0x5ce428875d118e 0xa3400680ef0679 0xdbc5df81c50dc6 0x226c0b985c10202)) (q (w 0x152400b814105ce 0x22c079867b007a 0x26c459414181e6 0x226c08481a106d2) (w 0x152433984af004a 0x21145088851156a 0x31c0de409b8cf6 0x6f407f8de8818f)))))) (q (q (q (q (q (w 0x2f0437188a70bb2 0x8740c3859906ae 0x214455a85490ce6 0x211450888471382) (w 0xdbc06341738cf6 0x23a44638af300ca 0xf404d889b02e6 0x3cc33d88510e5a)) (q (w 0x26e079808b0282 0x61439f80410245 0x3e401640418a92 0x16fc34e40098012) (w 0x119c5438c370c32 0x21443ae8677054e 0x213441a884f1522 0x4b46dd402d8cf6))) (q (q (w 0x1964077800d0792 0x21e2063c5c10202 0x3fc01340ef8336 0xb407780090082) (w 0x214439680651226 0x2606382e70cf6 0x21f41488357016d 0x22fc0848d7d00b6)) (q (w 0x92444d80c70012 0xf42a486730236 0x19ec428872d156a 0x5c079809b03ba) (w 0x26c0798549010a 0xdbc0ba88a68013 0x92443b80b706ae 0x3fc5e98086804f)))) (q (q (q (w 0x4fc6788491092a 0x9c06e8bc10f92 0x15243398065005a 0x2704428872d156a) (w 0x19ec4278a91108e 0x19cc44d811b11ce 0x3cc04d803d0a92 0x3cc0458009002e)) (q (w 0x3740ff8a068013 0x814521806f0286 0x214439681fd03e2 0xf407980170d02) (w 0x2dba013c0090382 0x19cc1df811b0056 0x2bca015c4d10a92 0x4e4015819102f2))) (q (q (w 0x13440fe81f1040a 0xf400481c1004e 0x82004c01701e6 0xe8400a401781d2) (w 0x211433988d7002e 0x5e2688178802b 0x447a8009121d 0xb0c24b883a8013)) (q (w 0x9e154824e8043 0x1fec106879913c5 0x37fc6d8821d0226 0xaec08b87030eba) (w 0x1d1c744402b956a 0xf63cc812f026a 0x32242028aa70715 0x376c5d78ea88083))))) (q (q (q (q (w 0x2160e58bcf0ae2 0x21e48d8bbb118d 0x2f946c3815917dd 0x355435a409b8ce6) (w 0x1d8a05bc957159e 0xd7c1ac8117017e 0x55446240bf8576 0x2ad44e380bf1162)) (q (w 0x202c33e88510e06 0x2fe0048e7911ea 0x6643b380e701e1 0x214455a835f022e) (w 0x202c33e88471382 0x792063c3070576 0x5541588a630422 0x31c4628bbb012a))) (q (q (w 0x39e447a80bf0646 0x244a05fc3570012 0x103c00488b11406 0x15642a980e70646) (w 0x8245c789f70192 0x23d433980bf0492 0x2fe1ab80091cf2 0x2fc04dc09b1225)) (q (w 0x2473c88f5017f 0x19400e40c786ae 0x202c01987fb01c6 0x1e9442389c10232) (w 0x19f442887030576 0x1e946a387db046a 0x202c15d833b0232 0x2144381875d156a)))) (q (q (q (w 0x7633e88471382 0x1bcc3a88e550555 0x1a5c410882706fa 0x1ad46388bc90c76) (w 0x12843588acf016e 0x255c4e088510eba 0xe6205bc67d108e 0x1e9c0e38cd5018a)) (q (w 0x1d9c6048e17177a 0xd7c0d38c650de6 0x272c4e08851156a 0x19f44238957109e) (w 0xa5c3da40c5860e 0x376c029846a8193 0x3540bf84bd0f72 0x209c3ca83330192))) (q (q (w 0x1d3c3a8874b0f96 0x8c45ef820f0e8e 0x21443ae80c513be 0x255c42789cb1382) (w 0x2dc183867d108e 0x3ad45e484ac80a7 0x211c4e088510eba 0x7402940b78cfa)) (q (w 0x11643844053816e 0xf6c1cc87ab0f5e 0x2144396808518ca 0x255c42789cb1382) (w 0x15da042c67d108e 0x18e1ed806303ae 0x1d1407a839901aa 0x1e6c3cf87a90dda))))))) (q (q (q (q (q (q (w 0x11bc10d808506ca 0x1ad420b82570462 0x1d742508acf0d2a 0x211c4ab89c110a2) (w 0x2dc33e884f1396 0x212062c2390476 0x255c4e08c65177a 0x19f442789cb108e)) (q (w 0x2ef429f856c810b 0x1f5403183990802 0x1e7c06987a90e8a 0x2141b282b70f36) (w 0x1ed454a81c30436 0xcc412d823108de 0x21443ae80c504a6 0x272c42389571382))) (q (q (w 0x8ec05b867d109e 0x12bc00e80530472 0x31c00486090d8e 0x243200ec901023a) (w 0xac431a85bd002e 0x11f437185f10cee 0x1b84353840f0ba2 0x15243398b8f19a6)) (q (w 0x14e004800111ea 0x4da00ec357003a 0x384410e80330b32 0x2704428875d156a) (w 0x19e44228a11108e 0x3fc6b24063816e 0x21bc17b85d90742 0x2ad4339821d02be)))) (q (q (q (w 0x3084371408590a2 0x22ca062cbe5010a 0x246c0438d8f18fa 0x21c6af8912810f) (w 0x103c28c80091bfe 0x31404d85530ab2 0x214455a80091202 0x4646a340878cf2)) (q (w 0x211c4e08cbd0676 0x11444e409b8cf2 0x2dc04d8c29000a 0x400480851202) (w 0x21600e80870cf2 0x302062c80b0135 0x21bc218859107b2 0x4708821d02be))) (q (q (w 0x211450888510eba 0x14084889c8183 0x30402080c7918e 0x31cc2b682910382) (w 0x2430486c7016e 0x255c4288ab5003a 0x19e442789cb108e 0x103c208855d0a32)) (q (w 0x31448085530ab2 0x10600e8087010a 0x5742f88a3d1225 0x405e80090ce6) (w 0x10741f28912810b 0x24f455785d10c62 0x1b6c20780090ce6 0x21604285590aa6))))) (q (q (q (q (w 0x18ec6d1810519a9 0xbc42cc84a701aa 0x384410e886f00c6 0x2704428875d156a) (w 0x19e44228a11108e 0x3061b780c680c7 0x18c09a8599094d 0x1d7455a8e11043a)) (q (w 0x284442389c110a2 0x15aa031c679108a 0x9c4339800512ce 0x19dc03180c10be2) (w 0x7404286730012 0x1144072406381fe 0x15b4207893d155e 0x14642ac85530db6))) (q (q (w 0x31405b829100c6 0x19cc00e8009010a 0x272c4288ab50082 0x23d44808679109e) (w 0x21404340418002 0x1e92031c00111ea 0x96c35640858576 0x398c47a408796a2)) (q (w 0x101406340b78012 0x2447a80b70aba 0x3404178821d127a 0x214043863b0d22) (w 0x104124801d00c6 0x21443818ab50002 0x240433c884712ae 0x1b84353840e8083)))) (q (q (q (w 0x2de2a4867319a6 0x234101808b0121 0x1b8c2f8890c811b 0x23d433d81870a92) (w 0x2272048c0090002 0x2272046ccef011a 0x304002829100b6 0xdbc12488c7011a)) (q (w 0xdb4024408d927a 0x17c456f893d1912 0x2ad43968091011a 0x23d433d8851030e) (w 0x7400480010082 0x10619383f4803b 0x23d40318357017d 0x18e48080010012))) (q (q (w 0x9dc3ed81a70609 0xcec08c809b1a8e 0x27044288ab51016 0x19f442389571832) (w 0x400e86c7017a 0x1fd43b1406380c6 0x18e03189008123 0x2447a814f1225)) (q (w 0x12204dc0630002 0x12612085f115be 0x150c28481cd081d 0x5c44a40bd83f6) (w 0xd5c04640bf913a 0x23d42a48015035e 0x1cb455a80630002 0x301c0c3401590a2)))))) (q (q (q (q (q (w 0x227473181fd0692 0xd5c05b408d8a92 0x7f44638dbd030e 0xb9c0ab40b78a92) (w 0x1cb433986c700c2 0x74c05b810910a2 0x23442389570136 0x23d4340801509aa)) (q (w 0x7414e80630002 0x122405e40618012 0x2dc0848d8d00c2 0x7414e81d3011a) (w 0x1cb42a486730136 0x1354423895710a2 0x23d434083d3002a 0x18603180010012))) (q (q (w 0x2360c3835700a5 0xf4c00a84d5113a 0x18c00088f50d02 0x404688f4816f) (w 0x14a05ec0630d02 0x2bcc0c0813f0182 0x18405b8065017a 0x1aac1e9801509aa)) (q (w 0x1cb400088f50136 0x18c34088510e06 0x1354375801480a7 0x400488f50a92) (w 0x234474401580c6 0x18c340800111ea 0x7c40c8406180a6 0x22c57981c1040a)))) (q (q (q (w 0x2fc0308207002e 0x23d43408053002a 0x5603180010012 0xa742a480491cc5) (w 0x400488f5003a 0x2a200ac01500c6 0x1cb45b88e6b1c96 0x272c0e58baf10a2)) (q (w 0x2144032885d109e 0x2c0bb40178396 0x11c02583cd037e 0x36c45f58124803b) (w 0xefc30840478ce6 0x12e042802a8093 0x14e4fb8b4f1019 0x78468e80990169))) (q (q (w 0x18e1a68de280c3 0x39ea046cd7b0c31 0x3ec11183930946 0x26615d8a111a5e) (w 0x14c50989351ba9 0x23204dc41906c6 0x1c6a046c3570d9e 0x97473740a98726)) (q (w 0xcd205ac69308c6 0x87c11940b78412 0x2dc16c405980b2 0x10d45e540b785ae) (w 0x8a455b8dd90c36 0x14c7368ac50456 0x214455a880d13ee 0x118c359884f1522))))) (q (q (q (q (w 0x2f6340884d106a 0x103c0b4855b1b39 0x1fa409380690326 0x32dc1c980bc80d3) (w 0x15b442389c1095a 0x1a0442789cb08c6 0x2fe00a8914817b 0x396c6df81210069)) (q (w 0x2f407184a50d9e 0x20d45488851156a 0x211c4e08119109a 0x15b428e81ab1cc2) (w 0x1a0442789cb08c6 0xd1c02080b4806b 0x25e44238957006a 0x39844268835108a))) (q (q (w 0xd6340884f1396 0xd740d5845b0135 0x86c562409b9cc2 0x2ad440680531d46) (w 0x1a0442389c110a2 0x1b3404c8406816b 0x39842b6851d0d9e 0x91404b80688133)) (q (w 0xd52034ca5907ae 0x1a60938069028e 0x28c4438eb30131 0x129411e835700d2) (w 0x24841a680b5019e 0x211c4e081191522 0x30c404d88c91cc2 0x21144bc884f1396)))) (q (q (q (w 0x1a0401a8851156a 0x1a6257817b017e 0x62421b80390fb5 0x2d4c74885c90936) (w 0x12bc01a80690073 0x272c422897912ae 0x4640bd880b109e 0x2fc61888471382)) (q (w 0x1a63408851156a 0x262031c0631105 0x2661db84650726 0x5b40b48da900c1) (w 0x63c05680608147 0x6e404b85551642 0xad409380a313b6 0x103c28c8e9280c3))) (q (q (w 0x114423a84810ada 0x222c5d1812700c2 0x26403188cd059a 0x2d406784a506ae) (w 0x270408c8a91095e 0x30c404d8e61108e 0x213c4e5817b017e 0x214455a884512f2)) (q (w 0x25e44ab80390d02 0x202c42789cb108a 0x30c442389c10232 0x1a044288ab5017e) (w 0xe647380690c12 0x22d2030c8190135 0x2a42564035806a 0x2ad40738d7514ce)))))))) (q (q (q (q (q (q (q (w 0x211c4e088510e06 0x22c442789cb1cc2 0x213c4e58c3100c2 0x214455a884512f2) (w 0x5425789150d02 0x376201cc8e70072 0xb62030c5e30542 0x2d92031c2d716aa)) (q (w 0x1a14323864b17fe 0x1a626b866f0022 0x7ba04bc21d0eb1 0x272c04440998bb6) (w 0x28e19682da8137 0x892054cd450dc5 0xe5402e40ad8e4a 0x10e26a804280bb))) (q (q (w 0x2d624b84951c31 0x1d8a05ec0ff02d5 0x222060c327065a 0x15b2044c7251002) (w 0x20046c68ab90eea 0x31623187250f7e 0x328c22b8107036d 0x37c3568ab114a6)) (q (w 0x190431c8497092a 0x27044ab84a7095a 0x31e0e580e313fe 0x172064c6731375) (w 0x3d202ec3950d72 0x28243b384ad072a 0x38c3bb877f005e 0x129c24b82ca81ab)))) (q (q (q (w 0x27fc4e0802f01be 0xaec07187250e46 0x30f43c1806681cb 0x40c06a8abb01be) (w 0xaec0728d8d10ea 0x38c378832d064e 0x372c20740d58d26 0x36c2072c4d10ca6)) (q (w 0x42460b80e9937e 0x39144d68e6081df 0x10449d89e881e3 0x1ec2020c9c112ae) (w 0x379c48d40f3864e 0xf2a07accdf1166 0x3e627882a10432 0xaec04b8063089d))) (q (q (w 0xe4c28e8bca80c7 0x39842b68e5b0c26 0x1efc40088311ca2 0x3afc6c6409788c6) (w 0x20bc04c872d1422 0x36fc1048bcb1072 0x18f424a8ad701e2 0x129c1c986410c72)) (q (w 0x25c4ff89c1095a 0x118c355809d0bb6 0x35448d409781c6 0x74403140998022) (w 0x26407c85db14f6 0x18e032846301c6 0x1bc4078851d01e5 0x18c349836b130a))))) (q (q (q (q (w 0x19404b809901f2 0x239c44d846301c6 0x8640558234812f 0x25e04b890e8157) (w 0x752078cb110959 0x2d461b4097812e 0x1ca44e08adb094e 0x2d603280f10e4a)) (q (w 0x1c0c55a821d011d 0x244404b8914811f 0x2e74255830a812f 0x254446f83570646) (w 0x11a079c2bb0212 0xc8c248818318a6 0x2704471894d094e 0x11e35087250e46))) (q (q (w 0x11c0a181cb0655 0x4403280e3121a 0xdc45cf40479136 0x231c07f855d177e) (w 0x56c0fc88851746 0x17414a80f50646 0x245c48d84630de2 0xf5459d40f581c6)) (q (w 0x2844253863d016a 0x27cc39287231382 0x1bc205ac0650286 0x180a07dc2130182) (w 0xdbc11786e30abe 0x3e407d41018aba 0x5ac07f86cb0202 0x70407182bb043a)))) (q (q (q (w 0x19423180fb80ba 0x38c00880f5016a 0x87405e8100820b 0x72c08288c90576) (w 0x38c07a80b50382 0x11c44d801100ca 0x2d60e580f2808f 0x38c3378bf3117e)) (q (w 0x3241bc8bbe817b 0x2b606380ac8193 0xc8c43e80c9117e 0x2c3413682951156) (w 0x23ac07180bd11de 0x2202023c047112a 0x4040f680eb04de 0x3fc08488c303ce))) (q (q (w 0x240c15d821d02d6 0x11c48040bd8022 0x11e48884d3012e 0x247204bc10d1d45) (w 0x1f1204cc0110132 0x1043bd87a1074a 0x82424b84950106 0x2704253864105b2)) (q (w 0x24a2020c0e313fe 0x26407c804100c6 0x38c02e80f10726 0x118c1bf8065018a) (w 0x72c07d88c68083 0x19437f846300ca 0x1040f580e308c6 0x106487837f0022)))))) (q (q (q (q (q (w 0x226a02ec01103d5 0x239c02389110082 0x1f8440f85968083 0x8b4031c08f043a) (w 0x240c482890b0bb6 0x11c1bf40998022 0x35448e40c59222 0x3266438788818f)) (q (w 0x3562ed80e300c5 0x233c2a581f10845 0x8740b580ff0212 0x31c06a80e30576) (w 0x243c0fb80650022 0x11c04c80c51226 0x36c204cc9110082 0x374407f8b7b0192))) (q (q (w 0x152c59c814908a2 0xd5c1b188910076 0x176c44c81f7089e 0xee008889d113e) (w 0x3162a583570291 0x11c04c803b1149 0xe2a01dc9110082 0xd5c1918cb913b2)) (q (w 0x6c422786b1117e 0x20e443286930172 0x225403b808f11de 0x4447488eb0bb6) (w 0x11c01d88e511e2 0x2f201dc9110082 0x244444c8065045a 0x67203bc03b0082)))) (q (q (q (w 0x2840d789eb06f6 0x1fe008807f0a92 0xec03f807711c9 0x6448880470082) (w 0x176c031403b9222 0x38c487809d122a 0x2312020c9111136 0x1a8405982e9016a)) (q (w 0xfa405840478cde 0x220c053808100e2 0x342628d451162 0x19643718b0d052a) (w 0xdbc0718069035a 0x23142ae84cd0166 0x243c26b866f0022 0xf4c4878913015a))) (q (q (w 0x42c4804047808e 0x3bc45840698022 0x22c0f881fd118a 0x1a4489890d1202) (w 0x226c023889b0022 0x64488803b0082 0x179c04b403b9222 0x23c031816b0fc2)) (q (w 0x226c48a806501c6 0xc4404e821d0576 0x106488803b0c12 0x1964353801d099d) (w 0x174059836f0486 0x55404a855d1992 0x424462866f0022 0x38c0b5401d81fe))))) (q (q (q (q (w 0x19415d821d003a 0x226c04e86090622 0x1ac488803b0082 0x6401d86091222) (w 0x8744b8401d9222 0x6444f403b8576 0x11e00c888e8083 0x229202ec01d11e9)) (q (w 0x6444d40638032 0x1ae73c805c80d3 0x124c073878f1989 0x1ac038c32f00ba) (w 0x24446a4804680ef 0x11e03b801d115a 0x44473c80e9130d 0x22bc00889030576))) (q (q (w 0x74023804f11e6 0x9448940479222 0x15441b780a8809f 0x1de07f8cb313f2) (w 0x11e0238071009d 0x64447828102c1 0x44459801d115a 0x2252023c0471222)) (q (w 0x20bc5e8404f8032 0xa941ad80550f62 0x52c29685331422 0x17c51f8a21102a) (w 0xea410e86930bb6 0x2743a488e680ab 0x17202fc91100ba 0x8b40b040719a92)))) (q (q (q (w 0x4c402e80711206 0x2442038c9110022 0x1c6038807f80d2 0x15401d807700c5) (w 0xea42b480110032 0x17c47a804f01ee 0x1c40358911003a 0x161c2818d348033)) (q (w 0x7f42fa85190b06 0x244400c804709ba 0x2444034805d00e2 0x440b089168033) (w 0x6447c891101c6 0x244400c8041003a 0x12cc56484f68033 0x17200ec523128a))) (q (q (w 0x182448883110d3e 0x1cba00cc07f0032 0x14744b781630d96 0x1a6c747835b0626) (w 0x28b400d8b7d156a 0x1c0c16b80d101b6 0x305200dc0190576 0x2dc428b86cb1c96)) (q (w 0x213c4e588510e5a 0x38c029403b8cfe 0x36401a40419d1e 0xd600c80010032) (w 0x23449a8bdd0c5d 0xd41a680410a4e 0x2ae44228979156a 0x70406c806108c6))))))) (q (q (q (q (q (q (w 0x213c54880130076 0x213441a88510e06 0xd600c80010cfe 0x233445c83390ed5) (w 0x272c2318575006a 0x2a44009803b01b2 0x19fc4288703109e 0x6c02640358032)) (q (w 0x19a00dc703156a 0x4c01a801b064e 0x2144381875d0e5a 0x213c548884512f2) (w 0x19fc426883500c2 0x6433b807d0032 0xd601c80188027 0xf4c000803b91fe))) (q (q (w 0x23e2009c0130032 0xf4c4908029006a 0x221c6ab86e88053 0x6c19c83270182) (w 0x19dc03e8c311cfe 0x25e4428872d156a 0x34ec45a8019108a 0x5c464884712ae)) (q (w 0x19fc00989230052 0xc5400c40138032 0xea41e9803b002f 0x19fc4278a911572) (w 0x248a00dc0130032 0x64009801b062a 0x394c2d640139202 0x4c44d401b8542)))) (q (q (q (w 0x94004c0190012 0x20c04840139226 0x2122014c7030e5a 0x1f6c17981530436) (w 0x37c01480d10266 0xee3818ab50576 0x1cb440580671281 0x1c0c07180830eba)) (q (w 0x4c00c867910a2 0x10605282d68027 0x214455a8c310075 0x2d6405180190cfa) (w 0x248c33e88510e06 0x24840328019002a 0x4c00480e3004a 0x125408a8d2c8013))) (q (q (w 0x843e7895f1b82 0x20c060871d0f22 0x2a4438188451a12 0xaec34987e7109e) (w 0x24ec4288ab51862 0x19fc42389c112ae 0x4e00c880b02de 0x24a2004c0091135)) (q (w 0xf4c01c4021802a 0x43c47a89010032 0xd4484403b8012 0x11e01d88fd07a6) (w 0x262c59a832313e9 0x19dc03e8cf9119a 0x11c2b48ab50032 0x19fc42880090076))))) (q (q (q (q (w 0x2fc00c40098032 0x2673c80090077 0x1a4c5da800317bd 0x6433e884512f2) (w 0x37c07180288007 0x30c42887030576 0x21443ae884712ae 0x2400c80030cfa)) (q (w 0x54467400380ca 0x5400189148013 0x5448540038032 0xcb42a28040808f) (w 0x13612a80188083 0x226a027ce910031 0xc9416b40038006 0xcc5964053857a))) (q (q (w 0xce06d80191a0a 0x8400a80251215 0x46400f8e968043 0x217c0198aa31816) (w 0x1a0442389c103a2 0x239200fc0e30032 0xc00c80250072 0x14c71f8cc08067)) (q (w 0xaec38180df156a 0x19f4428872d0f92 0x329c25340398032 0x9ec11f80ff1d1e) (w 0x19d44fb82d70072 0x25e442389c1077e 0x1c0c55a8c31108a 0xaec00c867d10a2)))) (q (q (q (w 0x94480403981c6 0xec019890d0072 0xcc071804c8067 0xce4898e831226) (w 0x27d43c98307016d 0x37c09780e3003e 0x2ad415d8dff18b6 0x6433e88510e06)) (q (w 0x82001c0330006 0xcc0018019002e 0x86472f86d08007 0x5445d40178bd2) (w 0x21443818040803f 0x2102010c84712ae 0x2aec55a80290456 0x2114381880b005e))) (q (q (w 0x38c33e802110a2 0xec00186930032 0x8617c82308007 0xa60b4812b013d) (w 0x1a1c6d88775061d 0xe001889a805f 0x1582019c73f02e1 0x21ec00c403984fe)) (q (w 0x240c0c588c28077 0x1fba020c019008e 0x2d6c051835714fe 0x18942b28cd9031a) (w 0xe7c1fc80790c56 0x7d40d180cf17ee 0x1c4288703156a 0x1464693806d0062)))))) (q (q (q (q (q (w 0x13641e08129098e 0x6400a867b0006 0xfe40e08bc68063 0x5c018839f01fa) (w 0x272c42289791422 0x214455a8041109e 0x1b4003800b0cf6 0x4a42638d270a32)) (q (w 0x5400184d90782 0x2e00c80bf0032 0xec61880311165 0x2ad400588c7123a) (w 0x6400a867b10a2 0x2c2dc8bf68017 0x19dc003806d0782 0x1e00c800309b2))) (q (q (w 0x37fc005c3631189 0x6433d8851156a 0x214455a802e802f 0x6433d88451422) (w 0x3a74516402f8bb6 0x24015821d0412 0x12bc0018131002e 0x19ec42887030eba)) (q (w 0x14423740178032 0x3b411f8151049a 0x121461e800d145a 0x24d407f811303ea) (w 0xd8c61889691166 0x14ac1ae89550076 0x1c00b88c7123a 0x2ad400184d90082)))) (q (q (q (w 0x21144bc88510e06 0x1e00c80150cf6 0x3fc10a8d7f1b11 0x2fec4b48a5b0bb2) (w 0x19d4001852b06c6 0x21144bc88c5077e 0x6433d8851156a 0x6405f80071202)) (q (w 0x146469c82de800f 0x211c4ab80430dd6 0x1c00c80150cf6 0x193c01940178006) (w 0x121432980e50876 0x146407f8581098e 0xd8c49b88b312de 0x136401788c70076))) (q (q (w 0x243c101884512f2 0x2ad40c68693002e 0x6400a867b10a2 0x5e001800700f6) (w 0x5c004804b1239 0x2ad42578131031a 0x5433d88510e06 0xc003807b0032)) (q (w 0x146432e8c8e800f 0x85407f8ab31b12 0x19d40018a5b12de 0x214455a800b077e) (w 0x6433d884512f2 0x1e00c80bf000e 0x1cc52c8d8f081d 0x1452005c003000e))))) (q (q (q (q (w 0x297c253880b009a 0x2ad40018131043a 0x211450889c110a2 0x5e00c867b108e) (w 0x2e257800b121a 0x255c4e088d30031 0x1764525402b908e 0x195462a840f07de)) (q (w 0x33462385190aaa 0x127c0b4811f0052 0x339c0398485001a 0x13640f481510346) (w 0x360018007024e 0x33c00680171165 0x244c0278d3b0056 0x255c1e984af0016))) (q (q (w 0x19ec4228979108e 0x2432005c6090032 0x243c00184d9005e 0x2e00c80bf0016) (w 0x5440678491141d 0x49c6c48e2d03d2 0xc00384d91a36 0x1e00c867b0016)) (q (w 0x2e48d882b1165 0x104006c0070069 0x2ad4001818d00f6 0x6400a867b10a2) (w 0x24240628dfe802f 0x49c00380351236 0x2402014c00303d2 0xc03d802b801a)))) (q (q (q (w 0x19ec4288ab50052 0xd448140298032 0xce26a802a8063 0x5e00180170052) (w 0x2c6ff836300e9 0xc00680410086 0x19ec4288ab5108e 0xa600b86ab0032)) (q (w 0x103c1a384111415 0xd6c0a4855b0aaa 0x2140038dff06ae 0x2ad461887030032) (w 0xc0f4812710a2 0x240c021800a8077 0x211c001800d0076 0xc3a005c6ab0c12))) (q (q (w 0x25e45088e7d0bce 0xee416980588083 0x1d8c358804109f2 0x26dc4818dff06b6) (w 0xa400584d5001a 0x12bc0018c310d26 0x27043ae8ab5108a 0x214304884712ae)) (q (w 0x19ec4288703002e 0x2e00c80bf0032 0x2ad46ff802f1555 0x5e00c867b10a2) (w 0xc2014c02f121d 0xc014891b00f6 0xd1a014c00b000e 0x14e42988113029a))))))))) (q (q (q (q (q (q (w 0xd8c49b811712de 0x25e400b88c7122e 0x30c400582bb108a 0x19ec4288703156a) (w 0xea00bc0290032 0xbe00c867b005e 0x152c009819f0291 0x23a448b80351206)) (q (w 0x65c09381e9005e 0xc0988029002e 0x214455a8007095e 0x2e00580190cf6) (w 0x2fc00580330005 0xf141f8400b8032 0xc03d8900802f 0x622014c00d1226))) (q (q (w 0x230c618880b022e 0x211c4e08ab51216 0x214438180850576 0x622017c0190cf6) (w 0x248c018c1171862 0x211c4e08ab51192 0x214438180850576 0xce00c880b0cf6)) (q (w 0x10c00f8031114d 0x2ad4415880b0066 0x21415d88471382 0xbc33d88510e06) (w 0x6400a800d0052 0x1254696400d8006 0x1bd43c8811519ea 0x35c1ad81670ec6)))) (q (q (q (w 0x22fc49d8013094a 0x12bc001813102de 0x211c4ab89c1000e 0x2c2c7884f1522) (w 0x202c0068703010a 0x19ec4288ab51862 0x1e01486930032 0x34003816f0011)) (q (w 0x1fc2003c0290032 0x213c548884512f2 0x36dc00b840e8013 0x3a8400181270cea) (w 0x2c01584d50a96 0x23d4001800703d2 0x32a001c0190002 0x25144238957003a))) (q (q (w 0x213c4e5884512f2 0x390a003c1110cfa 0x2e8470880ab0496 0x1d7455a8065043a) (w 0x21144bc8a1110a2 0x3ad4728400b8cfe 0xca4305860d032a 0x265c3ec8695152a)) (q (w 0x25e4428875d0036 0x255c349850d108a 0x19fc4278a91108e 0x3942006c00300ca) (w 0x21c5e284151562 0x1b22009c69314ca 0x8746e2863f0c82 0x25346f240178752))))) (q (q (q (q (w 0xc00288968033 0x1ab42f786b08037 0x7e29e8ea2803b 0x125422b87b10df5) (w 0xd7c1ac87250c72 0x2a8409e8ae7036e 0x222014c1cb0212 0x1cac04d402b8396)) (q (w 0xc24010402f8396 0x8610e817d0376 0xc655e87571601 0x841af8359004d) (w 0x1d6c40e85ff05ea 0x38406989570f16 0x424014802b005e 0x1f7a010c003043a))) (q (q (w 0xc55440278006 0xae00180448053 0x1b7a017c0030d05 0xc31640338006) (w 0xee0018df0806b 0x1c3a020c0031d3d 0xc3db40438006 0x11e00182fc808b)) (q (w 0x4ea002c0030009 0xc037404b8006 0xe001803c809b 0x2d4a01ec44b02c9) (w 0xc253403b8076 0x13e17882f70c82 0x1f6421c80390b41 0xe634986d5132e)))) (q (q (q (w 0x3844125803b009d 0x2c0328ba1015e 0x2704428875d156a 0x2e10e867d108e) (w 0x85c2f5801f1059 0x2ad44cb804f0436 0x211c4e088510eba 0x7e33e80650012)) (q (w 0x211c4ab84030025 0x4e33e884f1522 0x165a00ec8270039 0x33ac0018a110bb6) (w 0xb042e3403b843a 0x16c5ee821b0872 0x2edc5ec81450a62 0x2ad408483630b42))) (q (q (w 0x21144bc88510e5a 0x13e33c884d106a 0x1463da87c91b71 0x356a029c4551c9d) (w 0x1d140ed8b5900ae 0xa94150876680ab 0x1f3c1768c2a80af 0x1f343a1869903b6)) (q (w 0x82c22e86ef10b2 0x86c10b87671722 0x15c0298e2b150e 0x20d4428875d108e) (w 0x154032867b109a 0x40c7244053809e 0x2d6c2f0853a80af 0xbb40014059932e)))))) (q (q (q (q (q (w 0x13bc02a85ff03b2 0x1643ec800d01c2 0x1d7455a899716b6 0x255c49d884512f2) (w 0x19402b88471382 0xe33f88510e5a 0x3602a858b00a5 0x3600680dd00a1)) (q (w 0x190410d8da30fe5 0x16845ee853900b6 0xd8c685810917b2 0x32028c9c10d26) (w 0x1cb402b88471382 0x19fc032800910a2 0x643a98b00801b 0xdbc0f880228033))) (q (q (w 0x132011c551004e 0x23ca029c9010056 0x16ea00dc01b0056 0x19bc00880450066) (w 0x11673c80528067 0x15600280011141 0x11402a80071221 0xdc188400780a6)) (q (w 0x2442003c053000e 0x14c02685231c36 0x44519890c806f 0x1c022804d006e) (w 0x94003c90100a6 0xf446240259226 0x19f448784d110da 0xde012800711ea)))) (q (q (q (w 0x9401b800b11cd 0xd8c01c400b809a 0xe444628411146e 0x12401f886d081e) (w 0x15a426884830f82 0x2c48688471382 0x214455a884512f2 0x13401280070cfa)) (q (w 0x1da201bc90f11ea 0xd841ad801d010e 0x194004801f0026 0x255c005803711ce) (w 0x94349867d108e 0x1044884009809a 0x23d400380090017 0xc42009c0010013))) (q (q (w 0x2434004804d0e92 0x2600989110022 0x21443ae803b1089 0x2433f88471382) (w 0xd840214013809a 0x2f045a983470bfe 0x2ec424880ff001e 0x6944628c03098e)) (q (w 0xf4c26883bf00a2 0x2704428872d156a 0x2433f884712ae 0x2434003804d004a) (w 0xd6c001400f8026 0x239c016804f001a 0x134009890d001e 0x2430480070ad2))))) (q (q (q (q (w 0x2c0034003804a 0x4001c8f50006 0x24c48640019222 0xba003c0030012) (w 0x1c2ed821d0032 0xc0888009121a 0x9c0268011004a 0x1d2401540018002)) (q (w 0x400288a48007 0x242c001891c800f 0x5448840038002 0xc44004c001122a) (w 0x333a005c3d30c12 0x104485400d83a2 0x400388ff0056 0x353c019801a800f))) (q (q (w 0x9c014800b000e 0x448a40078012 0x24340108900801f 0x441e9800b121e) (w 0x3c6a780071cf2 0x13400480270052 0x1cd410e80308027 0x2c487890d1202)) (q (w 0x1340148d4f0022 0x24013801302f6 0x34458400b801e 0x134088800b1202) (w 0x9c014800f1a9e 0x2ea003c0070012 0x242c001802b0022 0x4026800711e2)))) (q (q (w 0x12bc01589008003 0x24014804b09ce 0x14003804d0002 0x5c18f88b28003) (w 0x11c18888f503fa 0xd413185bb0c12 0x44020800f0046 0x1c000804d0012)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h27 h28 h32 h42 h44 h46 h50 h52 h58 h59 h64 h96 h106 h114 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4001 u50 50) u114 114)
  have u81 := (R (R Z4002 u50 50) u114 114)
  have u33 := (R (R Z4087 u50 50) u114 114)
  have u97 := (R (R Z4088 u50 50) u114 114)
  have u53 := (R (R Z4142 u50 50) u114 114)
  have u117 := (R (R Z4143 u50 50) u114 114)
  have good : Claims4 f s2755178 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3759,(R u1 Z3 1),(R u1 Z3 1)⟩,Z821,(R u37 Z1873 37),(R Z2853 u117 117)⟩,⟨⟨Z284,Z3909,Z284,Z284⟩,(R u21 Z1143 21),Z2053,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z513,(R (R Z4133 u50 50) u114 114),Z513,Z513⟩,(R u96 Z1439 96),Z2358,Z3337⟩,⟨(R Z694 u46 46),(R u96 Z1646 96),Z2483,Z3570⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3810,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u27 Z954 27),(R u101 Z1935 101),Z2891⟩,⟨⟨(R Z352 u69 69),Z3937,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u20 Z1189 20),(R u121 Z2109 121),(R u121 Z3132 121)⟩,⟨⟨Z539,Z4163,Z539,Z539⟩,Z1496,Z2387,Z3430⟩,⟨Z734,Z1765,Z2636,Z3612⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3840,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1060 85),(R u101 Z1986 101),(R u57 Z2928 57)⟩,⟨⟨(R u1 Z420 1),Z3971,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u57 (R u27 Z1248 27) 57),Z2206,(R Z3208 u128 128)⟩,⟨(R (R Z590 u28 28) u44 44),Z1536,Z2409,Z3470⟩,⟨Z777,Z1800,Z2753,Z3654⟩⟩,⟨⟨⟨Z159,Z3876,Z159,Z159⟩,(R u85 Z1103 85),Z2026,(R u121 Z2944 121)⟩,⟨⟨(R u42 Z474 42),Z4049,(R u42 Z474 42),(R u42 Z474 42)⟩,Z1337,Z2268,(R Z3260 u128 128)⟩,⟨(R Z639 u5 5),(R u27 Z1571 27),Z2429,Z3519⟩,⟨Z805,(R (R Z1843 u44 44) u52 52),Z2814,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u20 Z894 20),(R u101 Z1889 101),Z2859⟩,⟨⟨Z291,Z3915,Z291,Z291⟩,(R u85 Z1157 85),Z2057,(R Z3101 u128 128)⟩,⟨⟨(R u27 Z518 27),Z4139,(R u27 Z518 27),(R u27 Z518 27)⟩,(R u21 Z1452 21),Z2370,Z3359⟩,⟨Z698,(R (R u96 Z1655 96) u128 128),(R Z2487 u128 128),Z3577⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3820,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u20 Z990 20),(R u101 Z1941 101),Z2901⟩,⟨⟨Z376,Z3944,Z376,Z376⟩,(R Z1206 u32 32),(R (R (R u42 Z2141 42) u44 44) u58 58),(R u121 Z3144 121)⟩,⟨⟨Z547,Z4167,Z547,Z547⟩,Z1510,Z2391,Z3436⟩,⟨Z744,Z1773,Z2643,Z3633⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3860,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1076,(R u101 Z1996 101),(R u121 Z2932 121)⟩,⟨⟨(R u65 Z443 65),Z3977,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u121 Z1280 121),Z2219,Z3225⟩,⟨Z602,(R u96 Z1540 96),Z2414,Z3489⟩,⟨Z782,Z1811,(R (R Z2776 u50 50) u53 53),Z3661⟩⟩,⟨⟨⟨Z172,Z3881,Z172,Z172⟩,(R u85 Z1108 85),Z2031,(R u121 Z2979 121)⟩,⟨⟨(R u42 Z479 42),Z4107,(R u42 Z479 42),(R u42 Z479 42)⟩,(R u27 Z1352 27),(R Z2273 u106 106),Z3317⟩,⟨Z645,(R u96 Z1583 96),Z2435,Z3525⟩,⟨(R u96 Z809 96),Z1850,Z2824,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3773,(R u1 Z36 1),(R u1 Z36 1)⟩,Z926,Z1905,Z2875⟩,⟨⟨(R Z326 u5 5),Z3919,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1167 85),Z2064,Z3105⟩,⟨⟨(R u27 Z522 27),(R (R Z4145 u50 50) u114 114),(R u27 Z522 27),(R u27 Z522 27)⟩,(R u21 Z1467 21),(R Z2377 u106 106),Z3399⟩,⟨Z719,Z1712,Z2606,Z3596⟩⟩,⟨⟨⟨Z88,Z3827,Z88,Z88⟩,(R (R (R u20 Z1011 20) u28 28) u52 52),(R u37 Z1961 37),(R Z2909 u128 128)⟩,⟨⟨Z401,(R (R Z3953 u50 50) u114 114),Z401,Z401⟩,(R u96 Z1223 96),Z2188,(R (R (R Z3181 u46 46) u58 58) u64 64)⟩,⟨Z565,Z1520,Z2398,Z3446⟩,⟨Z756,Z1784,Z2678,Z3642⟩⟩,⟨⟨⟨Z141,Z3864,Z141,Z141⟩,(R u21 Z1080 21),Z2011,(R u121 Z2936 121)⟩,⟨⟨Z462,Z4038,Z462,Z462⟩,Z1296,Z2254,(R (R Z3232 u59 59) u64 64)⟩,⟨Z613,Z1544,Z2418,Z3496⟩,⟨Z790,(R Z1817 u97 97),Z2795,Z3670⟩⟩,⟨⟨⟨Z180,Z3885,Z180,Z180⟩,Z1128,Z2045,(R u121 Z3036 121)⟩,⟨⟨Z491,Z4113,Z491,Z491⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),(R u37 Z2290 37),Z3322⟩,⟨Z651,Z1595,(R (R (R Z2458 u44 44) u46 46) u64 64),Z3546⟩,⟨(R u96 Z813 96),Z1858,Z2837,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3787,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u20 Z943 20),(R u37 Z1912 37),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z335,Z3931,Z335,Z335⟩,(R u85 Z1171 85),(R u57 Z2076 57),(R u57 Z3117 57)⟩,⟨⟨Z530,Z4151,Z530,Z530⟩,(R u85 Z1482 85),Z2382,Z3417⟩,⟨Z725,(R (R Z1735 u33 33) u50 50),(R (R Z2618 u52 52) u59 59),Z3603⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3832,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1044 21),(R u37 Z1972 37),(R u57 Z2924 57)⟩,⟨⟨Z406,Z3959,Z406,Z406⟩,Z1235,(R (R Z2195 u44 44) u59 59),Z3204⟩,⟨Z576,(R u96 Z1529 96),Z2402,Z3458⟩,⟨Z773,(R Z1791 u33 33),(R (R Z2695 u84 84) u114 114),Z3649⟩⟩,⟨⟨⟨(R u20 Z151 20),Z3872,(R u20 Z151 20),(R u20 Z151 20)⟩,(R u21 Z1084 21),Z2020,(R u121 Z2940 121)⟩,⟨⟨Z470,Z4043,Z470,Z470⟩,(R (R Z1312 u28 28) u58 58),Z2258,(R Z3237 u59 59)⟩,⟨Z617,(R u27 Z1565 27),Z2425,Z3512⟩,⟨(R Z800 u32 32),Z1825,Z2806,Z3708⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3897,(R Z190 u84 84),(R Z190 u84 84)⟩,(R u21 Z1133 21),Z2049,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z502,Z4129,Z502,Z502⟩,(R (R u27 Z1367 27) u59 59),(R u101 Z2304 101),Z3328⟩,⟨(R Z670 u69 69),(R u96 Z1637 96),Z2465,Z3564⟩,⟨(R u96 Z817 96),Z1866,Z2841,Z3755⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3760,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u96 Z822 96),(R u37 Z1875 37),(R Z2855 u117 117)⟩,⟨⟨Z285,(R (R Z3910 u50 50) u114 114),Z285,Z285⟩,(R u21 Z1144 21),Z2054,Z3098⟩,⟨⟨(R u27 Z515 27),Z4134,(R u27 Z515 27),(R u27 Z515 27)⟩,(R (R Z1444 u84 84) u91 91),Z2359,Z3339⟩,⟨(R Z695 u46 46),(R u96 Z1649 96),(R Z2484 u128 128),Z3572⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3813,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u27 Z956 27),(R u101 Z1936 101),Z2892⟩,⟨⟨Z353,Z3938,Z353,Z353⟩,(R u20 Z1194 20),(R u42 Z2126 42),(R u121 Z3137 121)⟩,⟨⟨Z542,Z4164,Z542,Z542⟩,Z1500,Z2388,Z3432⟩,⟨Z736,Z1770,Z2639,Z3613⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3854,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1062 85),(R u101 Z1987 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z429,Z3972,Z429,Z429⟩,(R u57 (R u27 Z1251 27) 57),Z2214,Z3209⟩,⟨(R (R Z591 u28 28) u44 44),(R u96 Z1537 96),Z2411,Z3471⟩,⟨Z778,Z1801,Z2767,Z3656⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3878,(R u20 Z160 20),(R u20 Z160 20)⟩,(R u85 Z1104 85),Z2028,(R u121 Z2945 121)⟩,⟨⟨(R u42 Z475 42),Z4104,(R u42 Z475 42),(R u42 Z475 42)⟩,Z1338,Z2269,(R Z3261 u128 128)⟩,⟨(R Z640 u5 5),(R u27 Z1572 27),Z2430,Z3521⟩,⟨(R u96 Z806 96),(R (R Z1844 u44 44) u52 52),Z2815,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3764,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u20 Z895 20),(R u101 Z1891 101),Z2862⟩,⟨⟨(R Z298 u69 69),Z3916,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1158 85),Z2058,Z3102⟩,⟨⟨Z519,Z4140,Z519,Z519⟩,(R u21 Z1456 21),Z2371,Z3375⟩,⟨Z700,(R (R u96 Z1656 96) u128 128),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3578⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3823,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u20 Z992 20),Z1957,Z2904⟩,⟨⟨Z377,Z3949,Z377,Z377⟩,(R u96 Z1216 96),(R (R (R u42 Z2142 42) u46 46) u58 58),Z3158⟩,⟨Z551,Z1517,Z2392,Z3437⟩,⟨Z747,Z1774,Z2644,Z3635⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3861,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1077 21),(R u101 Z1997 101),(R u121 Z2933 121)⟩,⟨⟨(R u65 Z449 65),Z3978,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1282 u81 81) u91 91),Z2220,Z3226⟩,⟨Z604,(R u96 Z1541 96),Z2415,Z3491⟩,⟨Z784,(R Z1813 u97 97),(R (R Z2778 u50 50) u53 53),Z3663⟩⟩,⟨⟨⟨Z174,Z3882,Z174,Z174⟩,(R u85 Z1109 85),Z2034,(R u121 Z3026 121)⟩,⟨⟨Z480,Z4110,Z480,Z480⟩,(R u27 Z1353 27),(R Z2275 u106 106),Z3318⟩,⟨Z647,(R u96 Z1587 96),Z2444,Z3534⟩,⟨Z810,Z1851,(R Z2829 u53 53),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3774,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R (R Z932 u81 81) u84 84) u114 114),(R u37 Z1906 37),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z331,Z3923,Z331,Z331⟩,(R u85 Z1168 85),(R u57 (R u42 Z2067 42) 57),(R u57 Z3106 57)⟩,⟨⟨(R u27 Z524 27),(R (R Z4146 u50 50) u114 114),(R u27 Z524 27),(R u27 Z524 27)⟩,Z1470,(R Z2378 u106 106),Z3401⟩,⟨Z720,(R u42 Z1723 42),Z2613,Z3598⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3828,(R u1 Z90 1),(R u1 Z90 1)⟩,(R (R (R u20 Z1013 20) u28 28) u52 52),(R u37 Z1969 37),(R Z2910 u128 128)⟩,⟨⟨Z403,Z3954,Z403,Z403⟩,Z1224,(R (R Z2191 u44 44) u59 59),(R (R Z3183 u46 46) u58 58)⟩,⟨Z566,(R Z1521 u32 32),Z2399,Z3447⟩,⟨Z761,Z1785,Z2679,Z3644⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3866,(R u20 Z147 20),(R u20 Z147 20)⟩,(R u21 Z1081 21),Z2016,(R u121 Z2937 121)⟩,⟨⟨(R u42 Z463 42),Z4040,(R u42 Z463 42),(R u42 Z463 42)⟩,Z1305,Z2255,(R (R Z3233 u59 59) u64 64)⟩,⟨Z614,Z1545,Z2420,Z3508⟩,⟨Z792,Z1818,Z2799,Z3680⟩⟩,⟨⟨⟨Z182,Z3886,Z182,Z182⟩,Z1129,Z2046,(R u121 Z3037 121)⟩,⟨⟨Z496,Z4124,Z496,Z496⟩,(R (R (R u27 Z1364 27) u28 28) u59 59),(R u37 Z2291 37),Z3323⟩,⟨(R Z665 u69 69),Z1599,(R (R Z2459 u46 46) u64 64),Z3547⟩,⟨Z814,Z1861,Z2838,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3789,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u27 (R u20 Z944 20) 27),(R u101 Z1932 101),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z344,(R (R Z3932 u50 50) u114 114),Z344,Z344⟩,Z1180,(R u57 Z2080 57),(R u57 Z3118 57)⟩,⟨⟨(R u27 Z531 27),Z4152,(R u27 Z531 27),(R u27 Z531 27)⟩,(R u85 Z1487 85),Z2383,Z3424⟩,⟨Z727,Z1751,(R (R Z2619 u52 52) u59 59),Z3608⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3833,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1046 21),(R u37 Z1974 37),(R u57 Z2925 57)⟩,⟨⟨(R u1 Z408 1),Z3960,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u57 (R u27 Z1239 27) 57),Z2198,(R Z3205 u128 128)⟩,⟨(R Z586 u28 28),(R u96 Z1530 96),Z2404,Z3463⟩,⟨Z774,Z1796,(R (R Z2696 u84 84) u114 114),Z3651⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3873,(R u20 Z155 20),(R u20 Z155 20)⟩,(R u21 Z1085 21),Z2022,(R u121 Z2941 121)⟩,⟨⟨Z471,Z4046,Z471,Z471⟩,(R (R Z1314 u28 28) u58 58),Z2259,Z3257⟩,⟨Z618,(R u27 Z1566 27),Z2426,Z3514⟩,⟨(R Z801 u32 32),Z1831,Z2811,Z3710⟩⟩,⟨⟨⟨Z261,Z3901,Z261,Z261⟩,(R u21 Z1140 21),Z2050,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z507 u106 106),Z4130,(R Z507 u106 106),(R Z507 u106 106)⟩,(R u96 Z1432 96),(R u101 Z2311 101),Z3331⟩,⟨Z671,(R u96 Z1638 96),Z2468,Z3566⟩,⟨Z818,Z1868,Z2842,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3761,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u96 Z823 96),(R u37 Z1879 37),(R Z2856 u117 117)⟩,⟨⟨Z287,Z3911,Z287,Z287⟩,Z1154,Z2055,(R Z3099 u128 128)⟩,⟨⟨Z516,Z4137,Z516,Z516⟩,Z1447,Z2365,Z3341⟩,⟨(R Z696 u46 46),(R u96 Z1653 96),(R Z2485 u128 128),Z3574⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3816,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R (R Z983 u81 81) u84 84) u91 91),(R u101 Z1937 101),Z2897⟩,⟨⟨Z370,Z3939,Z370,Z370⟩,(R u20 Z1195 20),(R (R (R (R u42 Z2138 42) u44 44) u46 46) u58 58),(R u121 Z3138 121)⟩,⟨⟨Z543,Z4165,Z543,Z543⟩,Z1506,Z2389,Z3433⟩,⟨Z740,Z1771,Z2641,Z3620⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3858,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1066 85),(R u101 Z1988 101),(R u121 Z2930 121)⟩,⟨⟨(R u65 Z434 65),(R (R Z3973 u50 50) u114 114),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u121 Z1268 121),Z2217,(R Z3210 u128 128)⟩,⟨Z596,(R u96 Z1538 96),Z2412,Z3473⟩,⟨Z779,Z1808,Z2768,Z3658⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3879,(R u20 Z161 20),(R u20 Z161 20)⟩,(R u85 Z1106 85),Z2029,(R u121 Z2973 121)⟩,⟨⟨(R u42 Z477 42),Z4105,(R u42 Z477 42),(R u42 Z477 42)⟩,Z1339,(R Z2270 u106 106),(R Z3262 u128 128)⟩,⟨(R Z642 u5 5),(R Z1577 u32 32),Z2432,Z3522⟩,⟨Z807,Z1845,Z2816,Z3718⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3767,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u20 Z897 20),(R u101 Z1895 101),Z2863⟩,⟨⟨Z308,Z3917,Z308,Z308⟩,(R u85 Z1159 85),Z2059,(R Z3103 u128 128)⟩,⟨⟨(R u27 Z520 27),(R (R Z4141 u50 50) u114 114),(R u27 Z520 27),(R u27 Z520 27)⟩,(R u21 Z1461 21),Z2375,Z3384⟩,⟨Z710,(R (R u96 Z1657 96) u128 128),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3579⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3825,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u20 Z995 20),Z1958,(R Z2906 u128 128)⟩,⟨⟨Z380,Z3951,Z380,Z380⟩,(R u96 Z1217 96),(R (R (R (R u42 Z2143 42) u44 44) u46 46) u58 58),(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨Z556,Z1518,Z2394,Z3439⟩,⟨Z749,Z1775,Z2645,Z3639⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3862,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1078 21),(R u101 Z1998 101),(R u121 Z2934 121)⟩,⟨⟨Z455,Z3979,Z455,Z455⟩,Z1288,Z2221,Z3227⟩,⟨Z606,(R u96 Z1542 96),Z2416,Z3493⟩,⟨Z786,(R Z1814 u97 97),Z2793,Z3665⟩⟩,⟨⟨⟨Z176,Z3883,Z176,Z176⟩,(R u85 Z1111 85),Z2042,(R u121 Z3027 121)⟩,⟨⟨Z486,Z4111,Z486,Z486⟩,(R u27 Z1355 27),Z2276,Z3319⟩,⟨Z648,(R u96 Z1588 96),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3540⟩,⟨(R u96 Z811 96),Z1853,(R Z2830 u53 53),Z3724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3784,(R u1 Z38 1),(R u1 Z38 1)⟩,Z936,(R u37 Z1908 37),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z332,Z3928,Z332,Z332⟩,(R u85 Z1169 85),(R u57 (R u42 Z2070 42) 57),(R u57 Z3111 57)⟩,⟨⟨(R u27 Z528 27),(R (R Z4147 u50 50) u114 114),(R u27 Z528 27),(R u27 Z528 27)⟩,(R u85 Z1475 85),(R Z2380 u106 106),Z3412⟩,⟨Z723,(R u42 Z1727 42),(R (R Z2615 u52 52) u59 59),Z3601⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3829,(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R (R u20 Z1014 20) u28 28) u52 52),(R u37 Z1970 37),(R Z2911 u128 128)⟩,⟨⟨Z404,Z3957,Z404,Z404⟩,(R u96 Z1228 96),(R (R Z2193 u44 44) u59 59),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨Z567,(R Z1524 u32 32),Z2400,Z3454⟩,⟨Z771,(R Z1787 u33 33),Z2681,Z3645⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3868,(R u20 Z149 20),(R u20 Z149 20)⟩,(R u21 Z1082 21),Z2017,(R u121 Z2938 121)⟩,⟨⟨(R u42 Z466 42),Z4041,(R u42 Z466 42),(R u42 Z466 42)⟩,(R (R Z1310 u28 28) u58 58),Z2256,(R (R Z3234 u59 59) u64 64)⟩,⟨Z615,Z1546,Z2421,Z3509⟩,⟨Z795,Z1819,(R (R Z2802 u114 114) u117 117),Z3694⟩⟩,⟨⟨⟨Z185,Z3895,Z185,Z185⟩,(R u21 Z1130 21),Z2047,(R u121 Z3039 121)⟩,⟨⟨Z497,(R (R Z4125 u50 50) u114 114),Z497,Z497⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),(R u37 Z2296 37),Z3325⟩,⟨(R Z668 u69 69),(R Z1605 u91 91),(R (R Z2460 u44 44) u64 64),Z3551⟩,⟨(R u96 Z815 96),Z1864,Z2839,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3791,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u27 (R u20 Z945 20) 27),(R u101 Z1933 101),Z2886⟩,⟨⟨(R Z348 u69 69),Z3933,(R Z348 u69 69),(R Z348 u69 69)⟩,Z1182,(R u121 Z2102 121),(R u57 Z3124 57)⟩,⟨⟨(R u27 Z532 27),Z4153,(R u27 Z532 27),(R u27 Z532 27)⟩,(R u85 Z1490 85),Z2385,Z3425⟩,⟨Z730,(R (R (R Z1762 u97 97) u106 106) u114 114),Z2626,Z3610⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3835,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1050 21),Z1983,(R u57 Z2926 57)⟩,⟨⟨(R u1 Z411 1),Z3964,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u57 Z1242 57),Z2201,(R Z3206 u128 128)⟩,⟨(R (R Z588 u28 28) u44 44),Z1532,Z2406,Z3465⟩,⟨Z775,Z1797,(R (R Z2697 u84 84) u114 114),Z3652⟩⟩,⟨⟨⟨Z156,Z3874,Z156,Z156⟩,(R u21 Z1086 21),Z2023,(R u121 Z2942 121)⟩,⟨⟨(R u42 Z472 42),Z4047,(R u42 Z472 42),(R u42 Z472 42)⟩,Z1335,Z2266,(R Z3258 u128 128)⟩,⟨Z621,Z1569,Z2427,Z3515⟩,⟨(R Z802 u32 32),(R (R Z1839 u44 44) u52 52),Z2812,Z3712⟩⟩,⟨⟨⟨Z262,Z3906,Z262,Z262⟩,(R u21 Z1141 21),Z2051,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z510 u106 106),Z4131,(R Z510 u106 106),(R Z510 u106 106)⟩,(R u96 Z1433 96),(R u101 Z2317 101),Z3333⟩,⟨Z677,(R u96 Z1643 96),Z2474,Z3568⟩,⟨(R u96 Z819 96),Z1869,Z2849,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3762,(R u65 Z19 65),(R u65 Z19 65)⟩,Z883,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2858 u117 117)⟩,⟨⟨Z288,Z3914,Z288,Z288⟩,(R u85 Z1156 85),Z2056,(R Z3100 u128 128)⟩,⟨⟨Z517,Z4138,Z517,Z517⟩,(R u21 Z1449 21),Z2369,Z3351⟩,⟨(R Z697 u46 46),(R (R u96 Z1654 96) u128 128),(R Z2486 u128 128),Z3575⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3817,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R (R Z986 u81 81) u84 84) u91 91),(R u101 Z1939 101),Z2898⟩,⟨⟨Z375,Z3940,Z375,Z375⟩,(R u20 Z1201 20),(R (R (R (R u42 Z2140 42) u44 44) u46 46) u58 58),(R u121 Z3143 121)⟩,⟨⟨Z545,Z4166,Z545,Z545⟩,Z1507,Z2390,Z3434⟩,⟨Z743,Z1772,Z2642,Z3632⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3859,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1995 101),(R u121 Z2931 121)⟩,⟨⟨(R u65 Z437 65),Z3974,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u121 Z1271 121),Z2218,Z3211⟩,⟨Z597,(R u96 Z1539 96),Z2413,Z3488⟩,⟨Z781,Z1809,Z2769,Z3660⟩⟩,⟨⟨⟨Z163,Z3880,Z163,Z163⟩,(R u85 Z1107 85),Z2030,(R u121 Z2976 121)⟩,⟨⟨(R u42 Z478 42),(R (R Z4106 u50 50) u114 114),(R u42 Z478 42),(R u42 Z478 42)⟩,Z1340,(R Z2271 u106 106),Z3263⟩,⟨(R Z644 u5 5),(R u96 Z1582 96),Z2434,Z3524⟩,⟨Z808,Z1849,Z2823,Z3719⟩⟩⟩,⟨⟨⟨⟨Z35,Z3769,Z35,Z35⟩,(R (R Z908 u17 17) u50 50),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2869⟩,⟨⟨Z309,Z3918,Z309,Z309⟩,(R u85 Z1166 85),Z2060,(R Z3104 u128 128)⟩,⟨⟨Z521,(R (R Z4144 u50 50) u114 114),Z521,Z521⟩,(R u21 Z1462 21),(R Z2376 u106 106),Z3385⟩,⟨Z718,(R (R u96 Z1658 96) u128 128),Z2594,Z3589⟩⟩,⟨⟨⟨Z87,Z3826,Z87,Z87⟩,(R u20 Z1001 20),(R u37 Z1960 37),(R Z2907 u128 128)⟩,⟨⟨Z400,Z3952,Z400,Z400⟩,(R u96 Z1222 96),Z2170,(R (R Z3180 u58 58) u64 64)⟩,⟨(R Z559 u91 91),Z1519,Z2395,Z3445⟩,⟨Z751,Z1782,Z2646,Z3641⟩⟩,⟨⟨⟨Z139,Z3863,Z139,Z139⟩,(R u21 Z1079 21),(R u101 Z2000 101),(R u121 Z2935 121)⟩,⟨⟨Z459,Z3980,Z459,Z459⟩,Z1294,Z2222,Z3231⟩,⟨Z612,Z1543,Z2417,Z3495⟩,⟨Z788,(R Z1815 u97 97),Z2794,Z3668⟩⟩,⟨⟨⟨Z178,Z3884,Z178,Z178⟩,(R u85 Z1112 85),Z2044,(R u121 Z3028 121)⟩,⟨⟨Z488,Z4112,Z488,Z488⟩,(R u27 Z1358 27),(R u37 Z2287 37),Z3321⟩,⟨Z650,(R u96 Z1589 96),(R (R Z2457 u44 44) u46 46),Z3545⟩,⟨Z812,Z1854,(R Z2832 u53 53),Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3786,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u27 (R u20 Z941 20) 27),(R u37 Z1911 37),(R Z2882 u52 52)⟩,⟨⟨Z334,Z3930,Z334,Z334⟩,(R u85 Z1170 85),(R u57 (R u42 Z2074 42) 57),(R u57 Z3112 57)⟩,⟨⟨(R u27 Z529 27),Z4150,(R u27 Z529 27),(R u27 Z529 27)⟩,(R u85 Z1481 85),(R Z2381 u106 106),Z3415⟩,⟨Z724,(R u42 Z1730 42),(R (R Z2616 u52 52) u59 59),Z3602⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3830,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R (R u20 Z1015 20) u28 28) u52 52),(R u37 Z1971 37),(R u57 Z2923 57)⟩,⟨⟨Z405,Z3958,Z405,Z405⟩,(R Z1231 u84 84),(R (R Z2194 u44 44) u59 59),Z3192⟩,⟨Z570,(R u96 Z1527 96),Z2401,Z3456⟩,⟨Z772,(R Z1788 u33 33),Z2690,Z3647⟩⟩,⟨⟨⟨Z150,Z3871,Z150,Z150⟩,(R u21 Z1083 21),Z2019,(R u121 Z2939 121)⟩,⟨⟨(R u42 Z469 42),(R (R Z4042 u50 50) u114 114),(R u42 Z469 42),(R u42 Z469 42)⟩,(R (R Z1311 u28 28) u58 58),Z2257,(R (R Z3236 u59 59) u64 64)⟩,⟨Z616,Z1553,Z2424,Z3510⟩,⟨(R Z798 u32 32),Z1822,(R (R Z2804 u114 114) u117 117),Z3707⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3896,(R Z188 u84 84),(R Z188 u84 84)⟩,(R u21 Z1131 21),Z2048,Z3052⟩,⟨⟨Z499,Z4126,Z499,Z499⟩,(R (R (R u27 Z1366 27) u28 28) u59 59),(R Z2299 u46 46),Z3327⟩,⟨(R Z669 u69 69),(R u96 Z1633 96),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3563⟩,⟨Z816,Z1865,Z2840,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3792,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u20 Z946 20),(R u101 Z1934 101),Z2889⟩,⟨⟨(R Z349 u69 69),Z3936,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u20 Z1188 20),(R u121 Z2106 121),(R Z3129 u53 53)⟩,⟨⟨Z534,Z4162,Z534,Z534⟩,(R u85 Z1493 85),Z2386,Z3427⟩,⟨Z731,(R (R (R Z1763 u97 97) u106 106) u114 114),Z2630,Z3611⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3837,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1985 101),(R u57 Z2927 57)⟩,⟨⟨(R u1 Z414 1),Z3969,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u57 Z1245 57),Z2205,(R Z3207 u128 128)⟩,⟨(R (R Z589 u28 28) u44 44),Z1533,Z2408,Z3469⟩,⟨Z776,Z1799,(R (R Z2699 u84 84) u114 114),Z3653⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3875,(R u20 Z158 20),(R u20 Z158 20)⟩,Z1102,Z2025,(R u121 Z2943 121)⟩,⟨⟨Z473,Z4048,Z473,Z473⟩,Z1336,Z2267,(R Z3259 u128 128)⟩,⟨Z622,(R u27 Z1570 27),Z2428,Z3517⟩,⟨Z804,(R (R Z1842 u44 44) u52 52),Z2813,Z3713⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3908,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1142 21),Z2052,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z512,Z4132,Z512,Z512⟩,Z1436,Z2325,Z3335⟩,⟨Z683,(R u96 Z1644 96),(R Z2482 u128 128),Z3569⟩,⟨(R u96 Z820 96),Z1870,Z2850,Z3758⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
