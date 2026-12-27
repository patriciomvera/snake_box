import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2753348 : Store4 := (node (node (node (node (node (node (lf 1161947396767268868) (lf 116560312827956) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 57727649128457) (lf 7969930299079227113608) (lf 17114718383)) (node (lf 13490266249) (lf 35737416572945) (lf 15101206673) (lf 1148553160883421374)) (node (lf 117108525670533) (lf 68723570860085) (lf 53332555702301) (lf 3522871)) (node (lf 14966546575) (lf 1441187619047702576) (lf 1013431976714764496) (lf 3342701))) (node (node (node (lf 2483200005) (lf 117660629778496) (lf 2483200005) (lf 2483200005)) (lf 10994736881380318609442) (lf 5436448837) (lf 2056419)) (node (lf 918828892453707908) (lf 12953460905) (lf 990910679573102740) (lf 3547567)) (node (lf 14429642887) (lf 103916399665309) (lf 139103322218653) (lf 3375433)) (node (lf 1368227) (lf 55530505183301) (lf 129757741613220) (lf 3539325))) (node (node (node (lf 4764803079) (lf 16644636744) (lf 4764803079) (lf 4764803079)) (lf 15906250925) (lf 7449747535) (lf 16712122584)) (node (lf 936845489248256140) (lf 1387141674136010772) (lf 15101272279) (lf 3490077)) (node (lf 14496727176) (lf 9298010295745849426076) (lf 69825364451415) (lf 3473749)) (node (lf 99517145063557) (lf 7822338331541218279556) (lf 1621353597059530792) (lf 13087506460))) (node (node (node (lf 40134925950983) (lf 16644751446) (lf 40134925950983) (lf 40134925950983)) (lf 12819243183) (lf 53331750412305) (lf 139104127525053)) (node (lf 46732801187861) (lf 9076653868811560468630) (lf 14967087323) (lf 3195179)) (node (lf 85837127663781805736280084) (lf 12953575599) (lf 17114587351) (lf 3375461)) (node (lf 56628540137479) (lf 118211393151111) (lf 16980484269) (lf 14362632278)))) (node (node (node (node (lf 1597573) (lf 13087719478) (lf 1597573) (lf 1597573)) (lf 10920940892388331929608) (lf 647245) (lf 131407143362735)) (node (lf 9887797121270329483268) (lf 97318524493969) (lf 745559) (lf 3195139)) (node (lf 1237015) (lf 68723839311925) (lf 68725718491165) (lf 3375425)) (node (lf 122058542629014) (lf 1441187618913386528) (lf 123709823844560) (lf 3309935))) (node (node (node (lf 10000343173) (lf 16644571200) (lf 10000343173) (lf 10000343173)) (lf 1532067) (lf 7315628109) (lf 17114800375)) (node (lf 13892722831) (lf 12550840499) (lf 1108007568621101254) (lf 3522833)) (node (lf 118209782145171) (lf 106115557138589) (lf 139103053652125) (lf 3490121)) (node (lf 29140078370853) (lf 55531042021381) (lf 1612345848116068390) (lf 3441023))) (node (node (node (lf 10134560903) (lf 125358553464916) (lf 10134560903) (lf 10134560903)) (lf 12684992653) (lf 14027448519) (lf 16980599003)) (node (lf 1543675923) (lf 846776247694688404) (lf 123709622493385) (lf 3326241)) (node (lf 10537361555) (lf 69823350956091) (lf 15101321435) (lf 3408215)) (node (lf 125906229436549) (lf 47834058006599) (lf 1958123) (lf 125354795368476))) (node (node (node (lf 92918464454791) (lf 16644833376) (lf 92918464454791) (lf 92918464454791)) (lf 16040452263) (lf 12396576851988690042896) (lf 1139548160517701820)) (node (lf 12147925139) (lf 12819341499) (lf 14967070875) (lf 3178801)) (node (lf 103914386186381) (lf 140200551866551) (lf 53332690051153) (lf 3506533)) (node (lf 127005338443943) (lf 8486430125394151096454) (lf 139104127393965) (lf 1335403)))) (node (node (node (node (lf 1335443) (lf 123157516910646) (lf 1335443) (lf 1335443)) (lf 792726454291169416) (lf 1794253) (lf 15973843120)) (node (lf 95118293082253) (lf 11879702673) (lf 6241820741) (lf 3293443)) (node (lf 1252047976952643590) (lf 33538661785629) (lf 139103053766869) (lf 3506497)) (node (lf 35736342732817) (lf 106115624304816) (lf 1603340847951945764) (lf 3449251))) (node (node (node (lf 11074117765) (lf 14228676692) (lf 11074117765) (lf 11074117765)) (lf 4094042157) (lf 15906513101) (lf 17114783975)) (node (lf 927837190414786694) (lf 12550824083) (lf 9076798002144061472918) (lf 3162391)) (node (lf 10134659209) (lf 139101174472861) (lf 9298167940976811278492) (lf 3244363)) (node (lf 55528088969221) (lf 112713432342661) (lf 1108012517094375590) (lf 100065222246416))) (node (node (node (lf 13355835527) (lf 16644735060) (lf 13355835527) (lf 13355835527)) (lf 1433647) (lf 14966972615) (lf 16846119099)) (node (lf 12013723795) (lf 170428463505430) (lf 14564368585) (lf 3326247)) (node (lf 120407060603027) (lf 69823216705591) (lf 140202833862863) (lf 3539287)) (node (lf 1368103) (lf 56629748359175) (lf 68726792429613) (lf 12080930868))) (node (node (node (lf 110512261111943) (lf 16644882534) (lf 110512261111943) (lf 110512261111943)) (lf 8781505959783715618958) (lf 123709085573265) (lf 210015244632158)) (node (lf 117110136283283) (lf 12819325083) (lf 68725987057755) (lf 3473717)) (node (lf 846763051944411276) (lf 17114325175) (lf 12986944728738600452128) (lf 3424615)) (node (lf 127005875364007) (lf 57729796874309) (lf 69826438291503) (lf 16912769148)))) (node (node (node (node (lf 1409359877) (lf 138550679928886) (lf 1409359877) (lf 1409359877)) (lf 96768365985928) (lf 1794243) (lf 15839396016)) (node (lf 112710479093893) (lf 106114751766673) (lf 120960776315076) (lf 3416479)) (node (lf 1237127) (lf 95509714830349899919622172) (lf 139103322218709) (lf 3227973)) (node (lf 1297071879269613584) (lf 1630403) (lf 129757741859012) (lf 3391869))) (node (node (node (lf 13221798021) (lf 15436636262) (lf 13221798021) (lf 13221798021)) (lf 7315365933) (lf 15906611405) (lf 16577781943)) (node (lf 114908697043081) (lf 169328817643556) (lf 136903762043093) (lf 3326231)) (node (lf 118757323341960) (lf 139100905906333) (lf 69825498701915) (lf 3178833)) (node (lf 88255274378863047984037892) (lf 125908377247941) (lf 57731273498665) (lf 16644177936))) (node (node (node (lf 7305658333200028598407) (lf 125358687682646) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4228243495) (lf 14966972559) (lf 208915598639164)) (node (lf 46731190509587) (lf 1107989974220161190) (lf 16711885001) (lf 3457321)) (node (lf 981886983818403986) (lf 140200686117051) (lf 14967070935) (lf 3440993)) (node (lf 56628540153895) (lf 127008023060679) (lf 16980484325) (lf 13423108168))) (node (node (node (lf 13490004101) (lf 16912449643) (lf 13490004101) (lf 13490004101)) (lf 35737416622097) (lf 15101206733) (lf 1148555360443678942)) (node (lf 12147925125) (lf 35738222026805) (lf 53332555767885) (lf 3408183)) (node (lf 990895282651824268) (lf 35738356260913) (lf 1585320401323032608) (lf 3309929)) (node (lf 8486285992611741450374) (lf 12101532530700077023240) (lf 17114718439) (lf 117659019165736))))) (node (node (node (node (node (lf 1106053) (lf 117659824472116) (lf 1106053) (lf 1106053)) (lf 10920688686960707141640) (lf 972888033719779464) (lf 16040714415)) (node (lf 7379454313395251101828) (lf 11215841098488869093392) (lf 712789) (lf 9408965512754617893054)) (node (lf 117110136348821) (lf 68723570860061) (lf 68725987057693) (lf 3391803)) (node (lf 12819030159) (lf 1441187619047702560) (lf 123709958095064) (lf 3211631))) (node (node (node (lf 4630683653) (lf 125357211287616) (lf 4630683653) (lf 4630683653)) (lf 1433773) (lf 6241787981) (lf 2056371)) (node (lf 1171471) (lf 11879653521) (lf 1761367) (lf 3383707)) (node (lf 14429905047) (lf 139100906021045) (lf 139103053717709) (lf 3408201)) (node (lf 1466531) (lf 55531042054213) (lf 1892455) (lf 3359103))) (node (node (node (lf 2617434119) (lf 139651399532616) (lf 2617434119) (lf 2617434119)) (lf 12684992677) (lf 6375989319) (lf 16712122584)) (node (lf 936845489248256136) (lf 103366241173668) (lf 136903762043081) (lf 3522845)) (node (lf 1269787) (lf 9298023808193998979228) (lf 69825364418639) (lf 3490133)) (node (lf 125906229469349) (lf 8412634141899923931268) (lf 893035) (lf 116558702215196))) (node (node (node (lf 40134925950981) (lf 138552827412566) (lf 40134925950981) (lf 40134925950981)) (lf 16040468655) (lf 53331750395977) (lf 139105000063196)) (node (lf 46732801122309) (lf 4228358203) (lf 16846135515) (lf 3244331)) (node (lf 85837127663781805736280076) (lf 140200686117039) (lf 17114587343) (lf 3391845)) (node (lf 88859811084653856798556166) (lf 127007486173319) (lf 15906480301) (lf 15033720928)))) (node (node (node (node (lf 1204359) (lf 109963377180726) (lf 1204359) (lf 1204359)) (lf 10920940892388331913224) (lf 1486246157188972620) (lf 9372022478413690945710)) (node (lf 86321394720901) (lf 11879702697) (lf 712723) (lf 3227907)) (node (lf 47832446984211) (lf 35738221912093) (lf 123709890978005) (lf 3408193)) (node (lf 122058542629006) (lf 106115624304816) (lf 15504023779) (lf 3342703))) (node (node (node (lf 11074084997) (lf 138551351017536) (lf 11074084997) (lf 11074084997)) (lf 1053944579064430754) (lf 100344827939109294114897932) (lf 16712130791)) (node (lf 11745222791) (lf 12148170899) (lf 999917878962077846) (lf 3178773)) (node (lf 14429642887) (lf 139101174472885) (lf 9298167940976811344076) (lf 3539273)) (node (lf 55528357437477) (lf 11953868503918762827780) (lf 1108016365720846534) (lf 3506559))) (node (node (node (lf 11208302727) (lf 126458065109076) (lf 11208302727) (lf 11208302727)) (lf 15906349229) (lf 14966989007) (lf 16980598971)) (node (lf 1812127763) (lf 103366241058964) (lf 136904298930389) (lf 3178789)) (node (lf 12550643867) (lf 35738356211759) (lf 123710025162959) (lf 3424599)) (node (lf 6641602578041397330052) (lf 56630151028807) (lf 2056427) (lf 126454307012636))) (node (node (node (lf 110510650499207) (lf 15772450916) (lf 110510650499207) (lf 110510650499207)) (lf 12819226767) (lf 14027448521) (lf 139104060407996)) (node (lf 14295408787) (lf 12685107355) (lf 1126021967399051418) (lf 3375413)) (node (lf 121508719730843) (lf 17114325179) (lf 53332690051105) (lf 3539301)) (node (lf 100616656707719) (lf 8486466157489704943750) (lf 9298226494919463764140) (lf 1925283)))) (node (node (node (node (lf 1597587) (lf 125356540198966) (lf 1597587) (lf 1597587)) (lf 96768366002340) (lf 1695939) (lf 130857723101360)) (node (lf 112710479126669) (lf 106114751766697) (lf 51132995510293) (lf 3318163)) (node (lf 1237139) (lf 68723570810925) (lf 121510733455517) (lf 3522881)) (node (lf 53328528777233) (lf 12953567408) (lf 1603338648727093284) (lf 3187075))) (node (node (node (lf 13221601413) (lf 14362894422) (lf 13221601413) (lf 13221601413)) (lf 7315267629) (lf 14832738501) (lf 17114783959)) (node (lf 1187857) (lf 1482805) (lf 1108007568553853078) (lf 3211543)) (node (lf 14563860617) (lf 103915996946589) (lf 9298167940976408625308) (lf 3293515)) (node (lf 55528894341157) (lf 125908377215173) (lf 1108016365720617126) (lf 116557896908816))) (node (node (node (lf 11208417415) (lf 138552693194836) (lf 11208417415) (lf 11208417415)) (lf 3288719399) (lf 16040714439) (lf 2072701)) (node (lf 801725406134829203) (lf 170427993604118) (lf 16711885013) (lf 3375401)) (node (lf 12550627475) (lf 69823216672815) (lf 15101321423) (lf 3318163)) (node (lf 30239724216359) (lf 12027736550504854511622) (lf 13429788191944845590572) (lf 12215148598))) (node (node (node (lf 9731907717) (lf 138553901154406) (lf 9731907717) (lf 9731907717)) (lf 1450033) (lf 14027448465) (lf 210015244632126)) (node (lf 10537312389) (lf 16845889723) (lf 53332555816989) (lf 3506485)) (node (lf 990878240020267148) (lf 17114325167) (lf 1585320401457348640) (lf 3457383)) (node (lf 127005338427527) (lf 12101532530700077023300) (lf 69826438094895) (lf 17046986878)))) (node (node (node (node (lf 2483101701) (lf 139650191573046) (lf 2483101701) (lf 2483101701)) (lf 385069) (lf 1925339) (lf 2056439)) (node (lf 112711552835717) (lf 12953460909) (lf 120960776315028) (lf 3449251)) (node (lf 1499287) (lf 106115557187765) (lf 123709890928797) (lf 3293509)) (node (lf 303139) (lf 1859779) (lf 129757741858980) (lf 3416479))) (node (node (node (lf 7231862348606289805445) (lf 2031811) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11879686309) (lf 14832738445) (lf 16577650871)) (node (lf 792713258540826760) (lf 169328817643540) (lf 14564384981) (lf 3293467)) (node (lf 14496743572) (lf 9298023808194401697964) (lf 53332690001999) (lf 3375445)) (node (lf 99517413531813) (lf 117111747289221) (lf 57731273269289) (lf 10940022812))) (node (node (node (lf 1122313) (lf 126458199326806) (lf 1122313) (lf 1122313)) (lf 7449468967) (lf 8781650092566125265038) (lf 1711436585126035516)) (node (lf 46732801122323) (lf 1107989974220161174) (lf 9150593986187843240136) (lf 3506473)) (node (lf 1286173) (lf 106115691372719) (lf 17114587355) (lf 3490145)) (node (lf 56627600613383) (lf 118210990497927) (lf 15906676941) (lf 14227767331))) (node (node (node (lf 11342585993) (lf 16913465468) (lf 11342585993) (lf 11342585993)) (lf 35737416605737) (lf 14027432081) (lf 1148555360443678910)) (node (lf 14295408773) (lf 35738222026781) (lf 68725987057749) (lf 3424567)) (node (lf 10403111055) (lf 35738356162593) (lf 123710025212113) (lf 3342697)) (node (lf 8486322024707295297670) (lf 12101532530700077006856) (lf 16040911055) (lf 16644374568))))) (node (node (node (node (node (lf 1204357) (lf 16644472884) (lf 1204357) (lf 1204357)) (lf 10920940892388331929636) (lf 972891882211819656) (lf 140203773452495)) (node (lf 1155085) (lf 11215908654132681342992) (lf 745557) (lf 3162371)) (node (lf 117110136283269) (lf 35738221977645) (lf 68725718556749) (lf 3326269)) (node (lf 104463940632718) (lf 11806208975238779502624) (lf 123709958095056) (lf 3244399))) (node (node (node (lf 4630814725) (lf 126456722931776) (lf 4630814725) (lf 4630814725)) (lf 1532077) (lf 7315529805) (lf 1859763)) (node (lf 9731956871) (lf 12953460881) (lf 5839052823) (lf 3178765)) (node (lf 12282159251) (lf 139100906021021) (lf 121510330736797) (lf 3424585)) (node (lf 1859747) (lf 46734143692805) (lf 1612349146718330950) (lf 3383707))) (node (node (node (lf 4764917767) (lf 117661971955796) (lf 4764917767) (lf 4764917767)) (lf 11611185293) (lf 7449731143) (lf 2040024)) (node (lf 936845489248239752) (lf 103366241173652) (lf 14564384969) (lf 3211553)) (node (lf 1270064574820999186) (lf 1564735) (lf 123710025195735) (lf 3539285)) (node (lf 99517413499013) (lf 8412670172895966150788) (lf 909419) (lf 117658213859356))) (node (node (node (lf 40134926016521) (lf 139652339056726) (lf 40134926016521) (lf 40134926016521)) (lf 12819226791) (lf 53331750395921) (lf 139105000063164)) (node (lf 10182981046450943836164) (lf 4228341787) (lf 14832853147) (lf 3309867)) (node (lf 85837127663781805736230924) (lf 17114341567) (lf 9371954918371161194702) (lf 3424613)) (node (lf 100617059377319) (lf 127008023044231) (lf 139104127590605) (lf 15302156388)))) (node (node (node (node (lf 1335431) (lf 116560447045686) (lf 1335431) (lf 1335431)) (lf 92919941079177) (lf 1695949) (lf 16040730801)) (node (lf 95117487743109) (lf 106114751783057) (lf 745491) (lf 3252619)) (node (lf 47832446984199) (lf 68723839311917) (lf 139103322218715) (lf 3440961)) (node (lf 122058542596238) (lf 106115624304816) (lf 1876069) (lf 3482023))) (node (node (node (lf 13221568645) (lf 139650862661696) (lf 13221568645) (lf 13221568645)) (lf 1417261) (lf 14027432133) (lf 16712130775)) (node (lf 13892706439) (lf 12550856883) (lf 1108007568621101206) (lf 3227925)) (node (lf 14429905047) (lf 106115557073053) (lf 8265136760400524181660) (lf 3162443)) (node (lf 29139809902597) (lf 117111747322053) (lf 1108016365720846502) (lf 3539327))) (node (node (node (lf 13355786375) (lf 14227955796) (lf 13355786375) (lf 13355786375)) (lf 15906218125) (lf 16040730831) (lf 17114816731)) (node (lf 10134659219) (lf 1499191) (lf 15101272277) (lf 3309861)) (node (lf 14698127515) (lf 69823350956087) (lf 140202833862871) (lf 3473751)) (node (lf 8412490009117514285188) (lf 56630687899719) (lf 1941613) (lf 16644276252))) (node (node (node (lf 11342520455) (lf 16644866148) (lf 11342520455) (lf 11342520455)) (lf 16040583343) (lf 114912858284177) (lf 2089087)) (node (lf 99516339626131) (lf 16845873339) (lf 1810525) (lf 3391797)) (node (lf 121506572181645) (lf 12819292335) (lf 53332689952801) (lf 3359079)) (node (lf 127005875314855) (lf 1646665) (lf 1957999) (lf 2031651)))) (node (node (node (node (lf 873787397950718084) (lf 126456051843126) (lf 873787397950718084) (lf 873787397950718084)) (lf 92919873962120) (lf 1794255) (lf 130857723101360)) (node (lf 112711552868493) (lf 97318390276241) (lf 1531274456545656852) (lf 3326211)) (node (lf 12282159251) (lf 68723570810909) (lf 139103053766813) (lf 3547567)) (node (lf 53330676293661) (lf 12953551024) (lf 13134568226422339960868) (lf 3219847))) (node (node (node (lf 11074183301) (lf 15033983072) (lf 11074183301) (lf 11074183301)) (lf 3020201997) (lf 15906480325) (lf 17114783927)) (node (lf 82209907429036952849072136) (lf 33538661720085) (lf 123709622509781) (lf 3277079)) (node (lf 14563844233) (lf 139100905971885) (lf 1826911) (lf 3342667)) (node (lf 55528894275589) (lf 117111478853765) (lf 9076870067985174806694) (lf 117657408552976))) (node (node (node (lf 13355901063) (lf 139652204838996) (lf 13355901063) (lf 13355901063)) (lf 4228259887) (lf 13893165199) (lf 208915598770268)) (node (lf 1220629) (lf 1396149973036613654) (lf 15101272265) (lf 3408169)) (node (lf 14698111123) (lf 106115691405495) (lf 17114603743) (lf 3375457)) (node (lf 56628003282983) (lf 118211393167559) (lf 13429720636300764741676) (lf 12886237248))) (node (node (node (lf 92918464454789) (lf 2031723) (lf 92918464454789) (lf 92918464454789)) (lf 35737416622121) (lf 123709085556937) (lf 210015244501054)) (node (lf 12147990677) (lf 9224227824150620029082) (lf 68725718605909) (lf 3522869)) (node (lf 990895282651873428) (lf 9371810785588751548590) (lf 12986944728738600452128) (lf 3506535)) (node (lf 127005875298439) (lf 12101424440460528091144) (lf 13503516619794991923246) (lf 100066832859176)))) (node (node (node (node (lf 4630585349) (lf 13087801408) (lf 4630585349) (lf 4630585349)) (lf 483373) (lf 1053962173398220994) (lf 2023651)) (node (lf 112711552966797) (lf 11879686289) (lf 118761551593620) (lf 3482023)) (node (lf 1761431) (lf 106115557187741) (lf 139103322218701) (lf 3211591)) (node (lf 319523) (lf 1613893) (lf 125909249589412) (lf 3441021))) (node (node (node (lf 1105927) (lf 116561655005256) (lf 1105927) (lf 1105927)) (lf 12685025453) (lf 8707854109071898083468) (lf 16712122584)) (node (lf 936828446616682632) (lf 169328347742228) (lf 123709622509769) (lf 3326235)) (node (lf 118757323341960) (lf 9298023808194401697948) (lf 69825498701911) (lf 3391829)) (node (lf 95119098552453) (lf 125907840311429) (lf 57731139051561) (lf 98966515908636))) (node (node (node (lf 22541129293831) (lf 14362173526) (lf 22541129293831) (lf 22541129293831)) (lf 7449600047) (lf 1712209) (lf 1711436585126035516)) (node (lf 29139004465157) (lf 1107986125593821334) (lf 1794139) (lf 3522857)) (node (lf 33537050976269) (lf 12953575607) (lf 140202699579599) (lf 3514795)) (node (lf 30239724199943) (lf 127007083520135) (lf 15906676909) (lf 14228414548))) (node (node (node (lf 13490069641) (lf 17047683198) (lf 13490069641) (lf 13490069641)) (lf 26941055115281) (lf 15101206729) (lf 1148555360443547838)) (node (lf 14295670933) (lf 68723839311931) (lf 53332555767837) (lf 3473719)) (node (lf 12819062935) (lf 35738221944865) (lf 123709890961617) (lf 3178861)) (node (lf 1384489) (lf 114912455614661) (lf 16040911023) (lf 100067638165556))))) (node (node (node (node (node (lf 1335429) (lf 105565330604086) (lf 1335429) (lf 1335429)) (lf 10920940888539839889416) (lf 972891882211803272) (lf 140203773452463)) (node (lf 42333143965709) (lf 106114751783081) (lf 696339) (lf 3187075)) (node (lf 7822230220957683957892) (lf 35738221977629) (lf 68725718556701) (lf 3350935)) (node (lf 122056126677134) (lf 1441187619047604256) (lf 123709958062288) (lf 3285391))) (node (node (node (lf 9463472261) (lf 12885778496) (lf 9463472261) (lf 9463472261)) (lf 1532079) (lf 7315497029) (lf 137455464104114)) (node (lf 11745239183) (lf 12282405043) (lf 1540282755446259734) (lf 3457297)) (node (lf 14429642899) (lf 106115557138605) (lf 139103053717661) (lf 3457353)) (node (lf 1351717) (lf 55530236715013) (lf 1612349146718330918) (lf 3408255))) (node (node (node (lf 4765048839) (lf 123159530176596) (lf 4765048839) (lf 4765048839)) (lf 15906218149) (lf 7449862223) (lf 17114833147)) (node (lf 1204243) (lf 99517749035156) (lf 16711885015) (lf 3293473)) (node (lf 1270064576834265106) (lf 35738356244535) (lf 140202833862875) (lf 3359063)) (node (lf 125906229502117) (lf 1630279) (lf 1941739) (lf 123155772080156))) (node (node (node (lf 9731907719) (lf 126458870415456) (lf 9731907719) (lf 9731907719)) (lf 11745419407) (lf 53331750363153) (lf 139104999932092)) (node (lf 10537312403) (lf 1414164371881811994) (lf 16846151899) (lf 3326251)) (node (lf 86322065875085) (lf 12819325111) (lf 1843297) (lf 3457381)) (node (lf 96218610196615) (lf 7896134315035445444742) (lf 139104127590573) (lf 15436374118)))) (node (node (node (node (lf 1597575) (lf 117659958689846) (lf 1597575) (lf 1597575)) (lf 97318121808009) (lf 1679555) (lf 15973843152)) (node (lf 112709673787525) (lf 12953460911) (lf 1744981) (lf 3260675)) (node (lf 1252030384766599174) (lf 68723839311901) (lf 123709890977949) (lf 3473729)) (node (lf 999903581216882830) (lf 12953567420) (lf 1603340847951945796) (lf 3252619))) (node (node (node (lf 10000375941) (lf 13423370312) (lf 10000375941) (lf 10000375941)) (lf 3288703013) (lf 14832771277) (lf 16712130743)) (node (lf 13892968591) (lf 12282388627) (lf 1108004270018969750) (lf 3326229)) (node (lf 118209782145159) (lf 139101174472877) (lf 9298167940976811344028) (lf 3195211)) (node (lf 55528894308389) (lf 125907840344261) (lf 1071983720075411622) (lf 85771570872336))) (node (node (node (lf 11208351879) (lf 15772319828) (lf 11208351879) (lf 11208351879)) (lf 8707709976289488437388) (lf 14027448463) (lf 17114816699)) (node (lf 12013707411) (lf 170428463505446) (lf 136903762026697) (lf 3211559)) (node (lf 102814874558611) (lf 69823350956079) (lf 15101321431) (lf 3490135)) (node (lf 8412526040113556504708) (lf 47833655336967) (lf 68726792429645) (lf 11275624488))) (node (node (node (lf 13490004103) (lf 15435915366) (lf 13490004103) (lf 13490004103)) (lf 16040452239) (lf 15101206735) (lf 69826438225983)) (node (lf 117108525670547) (lf 12819325107) (lf 53332555817045) (lf 3424565)) (node (lf 121508719730829) (lf 140200551833775) (lf 1585320401457348688) (lf 3408231)) (node (lf 127004935774343) (lf 40136939708425) (lf 69826438291535) (lf 2031779)))) (node (node (node (node (lf 1089541) (lf 16644489270) (lf 1089541) (lf 1089541)) (lf 96768366002312) (lf 1925327) (lf 15973613744)) (node (lf 95118293049477) (lf 11879686313) (lf 121510330671253) (lf 3350935)) (node (lf 14429642899) (lf 68723570745373) (lf 123709890928845) (lf 3178821)) (node (lf 53330676293649) (lf 1614019) (lf 130307497435301) (lf 3375485))) (node (node (node (lf 13221666949) (lf 15302418532) (lf 13221666949) (lf 13221666949)) (lf 7315234853) (lf 13758931085) (lf 16577781975)) (node (lf 82209907429036952849055752) (lf 1387141674136010772) (lf 119311441764553) (lf 3293463)) (node (lf 10067542152) (lf 139100905971869) (lf 53332690034775) (lf 3391821)) (node (lf 88253503491431971867082756) (lf 125907571875973) (lf 57731273498697) (lf 123154966773776))) (node (node (node (lf 13356032135) (lf 123159664394326) (lf 13356032135) (lf 13356032135)) (lf 7449485359) (lf 16040845519) (lf 208915598770236)) (node (lf 29139004465171) (lf 855784546461073558) (lf 16711950553) (lf 3424553)) (node (lf 14698373275) (lf 12953575611) (lf 140202699612375) (lf 3408225)) (node (lf 30239321546759) (lf 127007486189767) (lf 13429788191944845393964) (lf 1597603))) (node (node (node (lf 11342520453) (lf 2031851) (lf 11342520453) (lf 11342520453)) (lf 26941189333009) (lf 14027432137) (lf 1720444884026638398)) (node (lf 14295474325) (lf 1548349) (lf 68725718605853) (lf 3359031)) (node (lf 8117414155484147122316) (lf 1581121) (lf 1585320401457250336) (lf 3539303)) (node (lf 6715398561535624495238) (lf 12101532526851584983048) (lf 13503584176538449985582) (lf 116559507521576)))) (node (node (node (node (lf 2483134469) (lf 116561118134336) (lf 2483134469) (lf 2483134469)) (lf 876591) (lf 1679437) (lf 2023603)) (node (lf 918828891648401540) (lf 106114751733905) (lf 120960574849172) (lf 3514795)) (node (lf 12282159239) (lf 139101174472891) (lf 123709890863261) (lf 3342663)) (node (lf 1351843) (lf 46734412161093) (lf 1062975421309026468) (lf 3506557))) (node (node (node (lf 1543577607) (lf 117661166649416) (lf 1543577607) (lf 1543577607)) (lf 11879686285) (lf 1695823) (lf 2040054)) (node (lf 7674638247921714299016) (lf 1387141674136010772) (lf 136904298930391) (lf 3391773)) (node (lf 14496743560) (lf 9298023808194401632412) (lf 69825498701903) (lf 3424597)) (node (lf 125905692598437) (lf 125908377182341) (lf 1621353597059760168) (lf 100066027552796))) (node (node (node (lf 40133315338247) (lf 15772336214) (lf 40133315338247) (lf 40133315338247)) (lf 11879702695) (lf 53331750412361) (lf 139105067049149)) (node (lf 46731190509573) (lf 1107989974220062870) (lf 6376104027) (lf 3162411)) (node (lf 85835946946058649289785356) (lf 140200686117047) (lf 14967038159) (lf 3539297)) (node (lf 56628540203047) (lf 127008023109831) (lf 16980484301) (lf 14362001443))) (node (node (lf 110512261177481) (lf 35737416605713) (lf 14027399313) (lf 1148555359906676926)) (node (lf 99516339626117) (lf 33539064504349) (lf 68725987057741) (lf 3506487)) (node (lf 12819062927) (lf 11806208975238779502624) (lf 1013431976714764496) (lf 3309933)) (node (lf 26940786663461) (lf 972891882211819716) (lf 17114718415) (lf 13087703092))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb7a43fc5270f99 0x1d6216bc2d70c3e 0xccc16542df8f22 0xb6a0e2c0ff038a) (w 0x7041654881854e 0x9140b840ff81fe 0xd8c11548838486 0x1e6c3b1435986b2)) (q (w 0x221e21b809e910b 0x2226319855d0951 0x16a2445c7a50e8d 0x129c3a6869d0ee6) (w 0x1a761e685bb03b2 0x1e62446c7a50ded 0x22463ab888f8f36 0x22562b988938caa))) (q (q (w 0x225e1a981d3059d 0x1b2c37181b90442 0x1a1434586870d1a 0x18942d648998002) (w 0xdc1e1489b8c3e 0x198c24c849b0bb2 0x1ea433a489d8c92 0x191c331469b8d36)) (q (w 0xac41578374913f 0x228e31984ac9143 0x1e943d148a5823a 0x52454c797114f) (w 0x12aa455c1130232 0x1272456c54b07aa 0x22c608288af876a 0x22ce15782ad02b1)))) (q (q (q (w 0x8aa45ac61b0cc5 0x20f21abc35706c2 0x214245bc4d309b2 0x22e645b884109a2) (w 0x1d5c45dc79b0d7d 0x22fe3238666917b 0x1c2a460c0fd0935 0x1afe35f88c38f36)) (q (w 0x1d52462c7950e5d 0x23263d188c78f4a 0x18ac31e48cb8aee 0x1bbe3c886ee919b) (w 0xb5a467c88d0dd5 0xdc416d48d186e2 0x1e6c39e48d38c6a 0x1d1a46bc75711ab))) (q (q (w 0x1d743ad4747918e 0x1bb2463c7110eb7 0xdfe1bf88d99186 0x12ba46dc63b05b5) (w 0x1e4439f48dd87b2 0x237e2a784ac8e7f 0x1992470c3ad0931 0xf6c25848e38c8e)) (q (w 0x12aa258c6330ac2 0xd3433a48e587b6 0x23a63d2870891cf 0x1c22475c6b3021d) (w 0x3f43e148ed911a 0x187c16247bd8f7a 0x23c6149822a91df 0x1282479c6290c7d))))) (q (q (q (q (w 0xa841ca48f5875a 0x1bde37b82ce91ef 0x219247cc47d0b11 0x190a47dc6290c5a) (w 0x3f442848fd8c5e 0x176433548ff900a 0x1a4e34986b69203 0x1b0235bc6230cc9)) (q (w 0x1d4c399469f8d3e 0x1b06110840b0dca 0xb12481c62d0c81 0x241e07889058556) (w 0xb2a484c3db0029 0xd941c9490b8376 0x88434b86e6921b 0x243e31a82da8dcf))) (q (q (w 0x2292488c3370ccd 0x3dc40048a58ac2 0x126a3dec7bd01ea 0x10b420249138a4e) (w 0x1a5c35c49158806 0x245e11d822a8d73 0x5248cc79b0dd9 0x19aa41dc7ef1076)) (q (w 0x1bca48dc5290bbe 0x218248ec7430eba 0x20fa48fc4c509b2 0x248648f8841098e) (w 0x248e3b3878d0e81 0xb1246bc8d70af1 0xda41154925866e 0x1e8e47487a2924f)))) (q (q (q (w 0x1252474c8d90711 0x1d743a148d791ae 0x24261cc89088e87 0x19aa494c2a10431) (w 0x1514472492b8b9a 0x24be2a784aa925b 0x1d84498c7a50ed9 0x24d62ec860e9267)) (q (w 0x13aa499c9330b51 0x14742bf49378c92 0x1b9637282209273 0x161a49dc6290c81) (w 0x1484488493d8aaa 0x5460a884ea8a43 0x24fe14981bb0431 0x22aa4a0c2a10725))) (q (q (w 0x22ae08e87e11066 0x1f4c4a1c63b05b9 0x24924a2c1a10346 0xa8410b4925854e) (w 0x25261988394928f 0x1e724a5c8ed0705 0x1e443ce46ef8dde 0x253e3778658929b)) (q (w 0x140c32c49518582 0x23d629288f492a7 0x4fa4aac07d0271 0x22343cb495780fa) (w 0x25661a68659059e 0xb3a4adc34d059d 0x25761a6894b9296 0xe0c461c8c30f31)))))) (q (q (q (q (q (w 0x1bb43cd86d492bf 0x258e079814092c3 0x259636b87910e19 0x11444b3c4e90ac9) (w 0x16724b4c18d030a 0x11dc203496b8766 0xae21d6c3ad12db 0xc54281896f929e)) (q (w 0x102c462878292e3 0x25ce1a788c58bea 0xb3c34dc69b0df5 0x25de1a6853d12eb) (w 0x1c923a5c7910e95 0x25e63ac87258f22 0x25f62bb897b87f2 0x1bea4bfc6470cf1))) (q (q (w 0x1a2a37dc7a90f22 0x437189818f1e 0x261612382189307 0x1b5a4c3c3350455) (w 0xc8c4c349898f22 0x44c08730930f 0x224c2b749818816 0x1a643cc86589127)) (q (w 0x262e44886588f33 0xa9c163498d8af2 0x53428a84ea931f 0xc9419c822a9323) (w 0x26560d785929327 0xdd24cbc8c90ce9 0x26660c6818705e2 0x34a34ac6970d29)))) (q (q (q (w 0x1d8c2c746978556 0x90c11547638d32 0x220416382c506ce 0x1d6c2b7499b854e) (w 0x1d743a7499d8f56 0x241607689048e9f 0x8aa4cfc1af0409 0x22442bc49a1855a)) (q (w 0x268e1aa838e9123 0x15cc4d2c8c70705 0x257e4af8658934f 0xaec4d4c8d90705) (w 0x26b64c585729357 0x26be30b82410c1d 0x8aa4d8c60f0bd6 0x1d7439449b38c9e))) (q (q (w 0x1b6e10483f90db6 0xd5a394c5590959 0x1d761ca8393065a 0x24dac45d0af1) (w 0x1bda345c68d0d16 0x253c15d468d8d46 0x185c21885ea8d47 0x52c0c445eb8c22)) (q (w 0x7c44d082da8def 0xa9c16149a18342 0xb7e16f86d6936f 0x1c0236bc6a10db9) (w 0x7a411546dd8d42 0x1a8635086f48e03 0x15e237ac9830441 0x1b8c110498392f2))))) (q (q (q (q (w 0x1cc6398840a8dc7 0x8aa4dcc31b0455 0xfca4ddc3330642 0x13aa4dec57912f2) (w 0x26fe326855b029a 0x166a4e0c4fd11ad 0x1bb415e49c38bb2 0x90c16249c58f36)) (q (w 0x1c9e3c68726938f 0x1cf634c873d0929 0x24e4c62b0c7d 0x622342c6870d0a) (w 0x1e3436c46878292 0x272e08484a68db3 0x19ea2e5c5cb1365 0xefc2ce49b38c8e))) (q (q (w 0x273e1a6895e939b 0x27460d785bd040d 0xaea4e9c14902e9 0x15da34cc6990dda) (w 0x302376c4a70e8e 0xabc3134747853a 0x275e0a480d293ab 0xdac34149d981de)) (q (w 0x2776463857893b7 0x1cc05e49df870e 0x278e269864293c3 0x1b4a4f2c4d90c85) (w 0x131c31e47a58f4a 0x27a60a6817493cf 0x27ae18a80e10d45 0x15ba4d4c9a90571)))) (q (q (q (w 0x22c4f049ed88c6 0xcee175833a93c3 0x2c24edc64f13b5 0xa041c449ef84ce) (w 0x26e619389b893e3 0xd0a4f9c243067d 0xb5219ec33d044a 0x160216ac38711da)) (q (w 0x141c4f543438892 0x27d608d82da93d7 0x27de30b84310c21 0xb0a25fc4bf1205) (w 0x90433286230476 0x27ee147839293f3 0x1ea24fec0a70185 0x162c2d849ff8f22))) (q (q (w 0x25343b24a018c56 0x8aa501c657129b 0x8aa18ec31d065a 0xa6c1ca4a058536) (w 0xaa40e682c2940f 0x15c16e4a09844a 0x9140bc4a0b80aa 0x17bc2f886c0941b)) (q (w 0x2846025813e941f 0x3e40a0802b058d 0xe541ad831c9427 0xc744d14a158726) (w 0x285414d828f0456 0x281e1938a069347 0x16423b2c7910ec9 0x17440d5865b129a))))))) (q (q (q (q (q (q (w 0x285e2e68664942b 0xd5a4ffc9ff0ee1 0x28661c783950536 0x161a3b9c78d0ee5) (w 0x153c2c34a1b88de 0xc5e18b8a14943b 0x161a4a2c1231289 0x160a50ac46f0a96)) (q (w 0x1db250fc5450a1e 0xf1c2da476d8f4a 0x16544a6865a8f4b 0x196e3c687668b2b) (w 0x1d9e09f80290275 0x27ca4a6c0fb0935 0x27ce16382c505d2 0x1912510c0f50595))) (q (q (w 0x97c1c94a2389ae 0x289e0538270944b 0x2812514c6230589 0xe3c1ca835506b6) (w 0x28ae0f882d8940b 0x12b2516c14b05e9 0xac1654a2f896a 0x52c0ba4a318052)) (q (w 0x28d62ec86649467 0x16c248bc261122d 0xaa448b4a37809a 0x28e61ca82c50596) (w 0x27ea51dc0fd0939 0x18941614a3d86b2 0x29062fc8678947f 0x2521c625058d)))) (q (q (q (w 0x151425546958d2a 0x162c31b85b0948b 0x292603283fa948f 0x30a525c0a70319) (w 0xdbc4934a4d814a 0x249e0e482c686df 0xa9c440826505b9 0x294631c8880949f)) (q (w 0x228a4e3c9c7058d 0x1c543894a538a9a 0x63252ac3850e27 0x99e1b682d704ce) (w 0x5e252bc36f1101 0xf342d44a598062 0x266e527899a94b7 0x19ea52bc63514ad))) (q (q (w 0x13c05d4a5d8b96 0xd5c1c94a5f8096 0x1dc63c8877094c3 0x126a3c8c2cd1289) (w 0xd6c4fd49458a32 0x27ee197831f0456 0x298e2ed83af0b31 0x2996197831f0455)) (q (w 0x299e11182270681 0x1272534c58b0b55 0x46c09d4a6b805a 0x19f430085ca94db) (w 0x1c4c1c34a6f8d02 0xa9c08d88d294e3 0x29d6310859e94e7 0x172c115836b0cf9))))) (q (q (q (q (w 0x188c2e3866494ef 0xcac1c782c51472 0x19fc30d86808b8f 0xc412281cc8cff) (w 0x221e01988868d03 0x1a024f7c04f13dd 0x17243054681833e 0xfae1cc83ea8c17)) (q (w 0xf9a1f4c39907d1 0xe5c1e243e78732 0xf061cb83c0878b 0x22b21e1c3970785) (w 0x6840fb48ad897a 0x7ee0d081fa83ef 0x7320fcc1a103f1 0x67c0e541cd833e))) (q (q (w 0x73e0cf81ce8397 0x28ea51cc62f0c7d 0x67c48b4a798976 0x175e2e185d6922f) (w 0x174a2eac5c30ba9 0x6740f145d38b86 0x6de0cd81b6833b 0x17d20f1c5c50bed)) (q (w 0x66c0dc45f58b8a 0x12c609584b08373 0x296a2fbc62f13e9 0xcd44fc49f58b6e) (w 0x268631c89a093f3 0x2272114c2291411 0x1714507489d8832 0x66e0cd88989413)))) (q (q (q (w 0x2348c6910001 0x1a3c00046898d12 0x1a3e36f82208003 0xb9a110c6e10441) (w 0x1cb420542e78e06 0x1b86397840a8dbf 0x102a381c7330815 0x1cdc215440b8e6a)) (q (w 0xb9e3cd82e68857 0x1a9a215c79b0855 0x1c5436146a78f1a 0x1aa638a86a88d87) (w 0x1a3a358c7930d61 0x1e4c36f468f8f26 0x1a263ca86888dbf 0x1b82110c7950441))) (q (q (w 0x1e3c35646e18f2a 0x1c563c787188d5b 0x1aea000c7870001 0x1d4c36346bb8ea6) (w 0x1c663a9871a8d8f 0x1c0a348c7530d21 0x1c1c35e47038ea6 0x1b4638386d08d7b)) (q (w 0x1c12357c7070d5d 0x1c1c36447058e0e 0x104e20980148d93 0x521cbc3970029) (w 0xe6c00a43998732 0x103e20780148737 0x5220cc4190029 0x20bc00a4707906e)))))) (q (q (q (q (q (w 0x1cb641880148e37 0x52397c81d0029 0x202400a47339066 0x1cde41c80148e6b) (w 0x523a9c8350029 0x1f0400a47878ffe 0x4e009841c802b 0x10723c6c7d70839)) (q (w 0x3c20e40098012 0x10763f5878c801f 0x1c1a1cdc1a50735 0x1f6438d47078fca) (w 0x1cb63ee872c8e37 0x1cca397c7d50e5d 0x1f4c39a47338fc2 0x1cde3f387368e6b))) (q (q (w 0x1e1a3a9c7e30ea5 0x1eec00a47878fa2 0x1e364d082d6802b 0xaf23c7c4111139) (w 0x6bc15c4793835e 0x271c01581cc8f2b 0x24643ca479b858e 0x3c009883a8f77)) (q (w 0x101a3e0c8770012 0x20ea3e8c47d076e 0x16c23eac11f022a 0x1b7416847d78c72) (w 0x92c33347eb8f5a 0x271c19f82c48fff 0x243a327c6230c9e 0x109c360480986de)))) (q (q (q (w 0x16442c985c30466 0x122c1e7868a903b 0x11bc2bf482f894e 0xe4a419c5511063) (w 0x23a415c483586c6 0x20e601a82c2906f 0xeaa114c2290552 0x1a040bc47178e2e)) (q (w 0x12144c048998596 0x260c1fd489d890e 0xb2c0d3859291d3 0x2214487c49501aa) (w 0x76c37a498191aa 0x191c33e41d583aa 0xaa411482c49307 0xa64146822a8453))) (q (q (w 0x268629c8674851b 0x169a065c0cb0289 0xaa4516414583b2 0x19242ac8990941f) (w 0x29ee09380d29323 0x29f607681490556 0x14e44d088c90ae5 0x14e42b94a7f89de)) (q (w 0x260a541c4ef1503 0x229c33a4a858c66 0x2a264cb8572950f 0x199a545c5570f81) (w 0x13cc5404a8d8c96 0x2a3e0ec85a89503 0x1f02548c3d51111 0x238c33384390a22))))) (q (q (q (q (w 0x148c47044398c8e 0x157c2ac87c09527 0x18ec09684ad152b 0x312549c4b71526) (w 0x75c1694a978116 0x2a6e1b283909533 0x21e2472c12b11c9 0xf0a43cc5c30cae)) (q (w 0x5e424f84370066 0x12dc24d4a9d8206 0x157c2554a9f8206 0xc0e18186589543) (w 0x20ea551c5250f81 0x19ca552c1270256 0x19da553c25504ae 0x1852554c25504ae))) (q (q (w 0xdc45424aab8bda 0x1b7c3be85d6955b 0x1a3c3744aaf8b86 0x1b7c39c4285850a) (w 0x8cc2eb446988d2 0x2ac615382c48e73 0x289a559c4b70959 0xdc44c14a2786da)) (q (w 0x17241348986956b 0x95416742698342 0x2ade2e186548b93 0x196255cc2310cb9) (w 0x1142d44abb85fa 0x95c12985a6957b 0x2af60218abc957f 0xb82560c5f90c2d)))) (q (q (q (w 0x1e02561c63b025a 0x1ce62e187390dce 0x19d2562c5c50ce1 0x17e433f4ac78692) (w 0x2b2e1ec85aa9593 0x14fc2bb84410ce1 0x2b3e22f83f8959b 0x732568c039072d)) (q (w 0x841034ad38bc2 0x4c007870695ab 0x8cc55c4ad78012 0x2b662fc86829573) (w 0x19d256dc63b1101 0x67c5684add868a 0x1084212876295a3 0x1e163c285f48843))) (q (q (w 0x2b7e24e84330a61 0x238a570c5ff12fd 0x2b9619a8ae38bc2 0x2b9e05484730181) (w 0x11cc2fd83df08b5 0xe42574c55f0152 0xd945378aeb8536 0x1c0c3bf85d495db)) (q (w 0x2bc63c585f495df 0x2bce04885e1049d 0x2bd613a827b0dc9 0x2bde2fe81f10b59) (w 0x4c004800f0e65 0x25e41fd4af990be 0x2bf6543870895f7 0x25961c389650411)))))))) (q (q (q (q (q (q (q (w 0x12ba57fc6210d05 0x2c0631d83db025e 0xe0a4bdc97b0af1 0x2b1c3604b0395fa) (w 0x2c164538676958f 0x1e8e1c387a30ced 0x2c1e29485150f81 0x12aa584c64b0cd1)) (q (w 0x822585caa5152a 0xd6452e4b0d8eda 0x16a252ec29b051e 0x7642dc8145088a) (w 0x2c462f68670961f 0x1f02589c3d90809 0xf0a58ac46b08ee 0x2c5e24d849d0866))) (q (q (w 0x2f258cc00501e2 0x199258dc0a908e6 0x9b453b4b1d8c96 0x2a165728a8512fe) (w 0x8ac4c385e10cc9 0xc342e88594963f 0x3c56845958356 0x2c8e00483c29643)) (q (w 0x2c9624d849d0866 0x29ba593c6dd0eed 0xc3c4af4b2986e6 0x14e43814b2b8a06) (w 0x1a343694b2d8a7e 0x2c165828754965f 0x19da598c4b90935 0x231c2b94b338f5a)))) (q (q (q (w 0x76458685a8966b 0x114c3414b0d8b72 0x2cde28185728d07 0x2ce614d828f0455) (w 0x2cee0d1819f0585 0x206259ec62d0c7d 0x2bec2b74b3f89f6 0x40c082801495f7)) (q (w 0x2d0e19482ca9683 0x2d16384888d05a1 0x100a5a3c14d02e1 0x2d021e2c915078a) (w 0x265c2bb491581e2 0x1ac23f84049683 0x101401683fe80d7 0x2d2e16f82089693))) (q (q (w 0xb125a6c1d912c9 0xbdc50b48399072 0x240e2618902942f 0x2d3e2b988c90ce1) (w 0x5e25a8c5ff1361 0x180433d4b538126 0x177c291889e96ab 0xa4405380c096af)) (q (w 0x18041b9867a96b3 0x28ae1b68a2a96b7 0x2d7608189bb0589 0xb0a5afc0a50175) (w 0x187c332883915a6 0x110c2bb4ad38c36 0xe1a221c45f07e6 0x173c2c74b61957e))))) (q (q (q (q (w 0x173c32a4b638742 0x77c1674b65911e 0x7841694b678696 0x2dae3c181e296d3) (w 0x2db606180270181 0x6da5b7c5570951 0xc2432b4b71846e 0x14cc208852e96e7)) (q (w 0x30c01380a08a5f 0x9ac05840278182 0x502299c189030e 0x26ca5bac07901f2) (w 0x135c47e4b778c6a 0x2dee2ec866296f3 0x4ea4fdc9fb1409 0x17e452e4a058246))) (q (q (w 0x1341f44a5d8c62 0x130408e88de96fb 0x28de0258a3691bf 0x18625bfc5db0b41) (w 0x135c49d4b818bb6 0x19d43cc87a69707 0x19aa5c2c503062a 0xc544d64b878bc2)) (q (w 0x2e2e03981409713 0x12ba5c6c0a70309 0x11441f44b8f8246 0x2e4631684af095a) (w 0x19c5c9c119027d 0x281c1ac838e972b 0x4ec0248140972f 0x2246448865c9733)))) (q (q (q (w 0xb1c5cdc9c70399 0x2e7e04880c4973b 0x2e862ee81c70b35 0x166a5d1c36d0bed) (w 0x188c33e4ba58b16 0x3cc0398136974f 0x2eae2c585989753 0xb5a5d6c3cd094d)) (q (w 0x22d431f4baf83a2 0x130c3214bb18bb2 0x2ece31489828987 0x126a5dac28d0715) (w 0x1c841fc4bb7896a 0x27fe4ff86729773 0xe225ddc3a30929 0x161a55cc30d1572))) (q (q (w 0xaac5684bbd88fa 0x19fa5dfc2cb058a 0x13344604bc18c02 0x1f4603c87d09787) (w 0x257e187850712bd 0x2b62044c6a50111 0xf5c2d546a58c62 0x2f160e182ca95b3)) (q (w 0x2292520c6311481 0x152c1a14bc78976 0x2b2e31b8aca8687 0x23a25e4c0e10575) (w 0x18dc2574bcb88ce 0x2f3e12381ca979b 0x24325e8c3310cd5 0x20409e4bd38542)))))) (q (q (q (q (q (w 0x237631b88dc97ab 0x12725ebc3bf093d 0x158c33f4bd98766 0x149c3344bdb8bfe) (w 0x2f7e3238b5a97bb 0x1daa5f0c61f0c7d 0x11442574be38d42 0x135c09d4be5895a)) (q (w 0x18b425c84ac97cf 0x2fae23d861897d3 0x12725f6c07b026d 0x126a5f7c49b0866) (w 0x17fc33f4adf95be 0x2fce5a2838297e3 0xfda5fac281070d 0x145c2504bf78e4e))) (q (q (w 0x2fee35082bc97f3 0x12b25fec12b14a5 0x12aa5ffc4a900aa 0x2ffa1f0c12b07c2) (w 0x12ca600c62d0972 0x14c2574c038256 0x301e23c8588980b 0x19124bbc1d912ed)) (q (w 0x14f44734c0989b2 0x303603682169817 0x303e1a280a30319 0x12ec608c0f71225) (w 0x30561ab838a9827 0x239260bc3150575 0x11e42c048e58a9e 0x306e08c81369833)))) (q (q (q (w 0x11d623a83af0801 0x1a5a60ec32b11ed 0x7ea60fc11701d2 0x308610c82150516) (w 0x24b6456892d001d 0xe4a2bfc54d0afd 0x308e145821304ca 0x185258ec5d91639)) (q (w 0x11d44964c2584c2 0x11d6037812107b6 0x24b631b83d90b65 0x1c32613c34d05a1) (w 0x1b745994c298e4a 0x232e46586769667 0x28d23cdc0810f35 0x24c0624c2b8c8e))) (q (q (w 0x6541c14c2d88f6 0x30c61f484a8985f 0x30ce07e84bb0935 0x2f3e2ce8bcf0b31) (w 0x4fa5ecc0eb17b1 0x30de08f8c3580de 0x234a61cc64716f5 0xb5a5d3c371174e)) (q (w 0x146424c4c3b86be 0x30fe07e82c6987b 0xb601680370279 0x2e3e31d804d171d) (w 0x12b2620c62f13c5 0x18d455a4c438c76 0x70c07482c6956b 0x1e6e3cd813c988b))))) (q (q (q (q (w 0x166a570c55115c1 0xc241c14c478bba 0x10342378b509893 0x24009872c96a3) (w 0x283a625c84f001e 0x172c4dd8a0f86d6 0x313614e82910456 0x313e07480f90e59)) (q (w 0x5ca628c6370959 0x18ec4f34c538126 0x25642b5897493cf 0xb0a62ac34d12ba) (w 0x23c262bc1c30552 0x18e416c48f1850e 0x316631589e485b3 0x1b0262dc6310b55))) (q (q (w 0x18f262ec35106a6 0x13ec44a4c5f8996 0x318601c81ca912b 0x166c631c5990486) (w 0x8ac4c98b0898cb 0x36c071869498cf 0x31ae27d879898d3 0x562636c0f10d2d)) (q (w 0xdbc5bb4c6f85e2 0x31c6174822a96ef 0x31ce33386630496 0xd601a80290421) (w 0x61a5b7c63316dd 0xc544a94c6f98de 0x31d6189865892a7 0x2c41ef84590965)))) (q (q (q (w 0x31e607c89c698ef 0x4dc09d807d09b5 0x238628b88e098f7 0xc4c15c82370cb9) (w 0xe0263ec88f1232 0xc3c4d64c7f8e12 0xf1c2534c818a06 0x22c625b88b09907)) (q (w 0x28aa642c3a30b25 0xf645234a2b8c72 0x2e3e5c7813e948f 0x30ca643c5df11c5) (w 0x17645d24c898a32 0x134c24187da9917 0x1f6e59e87df0c8a 0x17e43efc6311365))) (q (q (w 0x1f6e3ed87ec991b 0xf023f6c6fb0ce5 0x24c42d34c8f886a 0x278c30f8c3e9923) (w 0x325629e86709927 0x315a64bc4670af1 0x28f44dc4c578636 0x4da51ecb97140e)) (q (w 0x134c3224b9780da 0x326e269893a9933 0x23e264ec62b13c5 0x1a8415c48f989aa) (w 0x24ae17b892a993f 0x34a650c60114c9 0xa244fe4ca382a6 0x329e2258588994b))))))) (q (q (q (q (q (q (w 0x502654c7a10cb1 0x45c46e4cab80ee 0x1864226860a995b 0x16c1034caf8c22) (w 0x32ce01c83c09963 0x246a65ac4810b0d 0x9cc3084cb78662 0x239625e88e49973)) (q (w 0x2f62627c0fd189d 0x13146564bd989a2 0x32ee1528a9a995b 0x1e3a3e8c4d50fa1) (w 0x191c327478f8a22 0x2d962828b648c9f 0x11d25c8c00b1721 0x105c5a84475898a))) (q (q (w 0x2cae0ca8b2a882f 0x16ca5a8c63718ed 0x31122d7c5af0c3a 0x16e40a245b38556) (w 0x2a163198a84828b 0x311620180370789 0x1fe3fd807f0f71 0x31de27784f90815)) (q (w 0x2442590c0131641 0x149c08183371452 0x32455e86f49223 0xaf415c825505c6) (w 0x1a8416782d3040a 0x1f6c0ec86dd0dae 0x81411882b88deb 0x76436b86a10dea)))) (q (q (q (w 0x97459782048463 0x5140ec85b9157e 0x2af406486908deb 0xaf42c982d30046) (w 0x1b4c48c8885111a 0x7642dc81af0daa 0x6415e4a298fb6 0xeaa118c6a10462)) (q (w 0xfbc2138691090e 0x1dac2c98591003a 0x28a410380410462 0x16e42d486e50e32) (w 0x17140d786f503b2 0xeaa37ac7db028a 0x109c3988715113a 0x121438b43ab8fb6))) (q (q (w 0x109c1d5848d0d0a 0x1dac2c9859107de 0x5142e28b0f0462 0x16e42d482070082) (w 0xaf2118c7db03b2 0x3d447741b5836a 0xfbe21a866a8757 0x32ca246c88d05a5)) (q (w 0x16642cd87158866 0x207a38bc5d91762 0x208426987198906 0x164a514cb3d0c8a) (w 0x169255fc2bd17c6 0x21ac56b4b0f879a 0x178419a866a90d7 0x15342608cb495af))))) (q (q (q (q (w 0x2c0018106965f 0x27d459382d2996b 0x32fe31984b2997b 0x2e2a660c10b05a5) (w 0x3a409d4b8b81f2 0x2e6c61f4cc3822e 0x13340a04b9b81fa 0x331e07e8caa998b)) (q (w 0xc9c4a0887706ad 0x134c00381c10596 0x127a663c0fd198e 0x103c20c83970a62) (w 0x14c15082109993 0xb1c0d182ab1992 0x3322665c3290656 0xca419581190226))) (q (q (w 0x331c0998ccb033e 0x2e5c6644ccb81fa 0x3f416381a30556 0x2e5e194832b198e) (w 0x3322666c4d310ed 0x2982667c19f01fa 0x2e5c0cf8ccd11e2 0x2e5e193831b1996)) (q (w 0x6ec1508ccd1829 0x3f45cb8b3b0596 0x2e5e0f382109677 0xcac6638c0d199d) (w 0x83c0a04c0d8652 0x30340408b18841f 0x2cec10781c3042e 0x2e5c115420f81fa)))) (q (q (q (w 0x332420d806d11e2 0xca40d182ab15be 0xb1c193832b0636 0x2cec66380fd0596) (w 0x3f410681408837 0x251a106c41b1676 0xaac24e839700da 0x2cec66380fd058a)) (q (w 0x83c106841b033e 0x175a106c41b041a 0x83e2c9858f046e 0x160a20dc30918a9) (w 0x147c2c24adf994e 0x2d141c0458588f2 0x9ac1248c709677 0x6240c3817302ea))) (q (q (w 0xb3c021811084d7 0x1342554b4585a2 0x150c3604b978092 0x15ca2a0c7db0a82) (w 0x2822211c5770846 0x1f6c0ea45438fb6 0x20763ed881c83ab 0x2342c7db0d09)) (q (w 0x1f6c34440018fb6 0x22763ed889c8d13 0x1a2a34ac7db0d29 0x1f6c348468b8fb6) (w 0x1b963ed86e48d23 0x1b8a373c7db0dcd 0x1f6c34746e38fb6 0x8863ed82208d1f)))))) (q (q (q (q (q (w 0x2b1a417c7db105d 0x1f6c3604a098fb6 0x2b1e3ed8af48d83 0x1ce2142c7db0509) (w 0x1f6c62e47398fb6 0x1f6e3ed8c6895eb 0x303626984bb10c1 0x20ea62ec4c71089)) (q (w 0x1b02634c0e701e6 0x3172638c46904fe 0x226c16e4c5d981a 0x331e3058612994f) (w 0x3326123823b0c25 0x6e60dc86910d99 0x2b1a665c6950815 0x33361c18389068e))) (q (q (w 0xb3a59bc195166d 0x77c2f883530fda 0x1fb62ec861883bf 0x14b21f7c43307dd) (w 0x333e332866b0c92 0x84a650cca11365 0x1622668c2170056 0x92c0bc4cd38982)) (q (w 0x684380424d849a 0x310e0918c428e03 0x335662883e90955 0xae415d80210371) (w 0x92c12083908373 0x1a2634488ea8483 0x18dc0f783e50b61 0x335e262895491d7)))) (q (q (q (w 0x336629d85370e61 0x2f2266dc2570be9 0x3e44934cdd9232 0x337e1838bc8924f) (w 0x1282670c39f1995 0x12861da80fb09a2 0x1e92671c105093d 0x7dc2da4ce583a2)) (q (w 0x2e645df8a3a99cf 0x15c2d54bbf81fa 0xf946014ce98b5a 0x33ae09182dc9807) (w 0x213a676c4c710ed 0x217c43b84d30906 0x213e43b864519da 0x332a42fc1d9059d))) (q (q (w 0x1bd243bc10b021a 0x217c15c83510472 0x1b4c498888d1232 0x6bc36a88850b22) (w 0x48c16b46f58b72 0x331607d8cc499db 0xae2677c6f50409 0x25860d7820b12c2)) (q (w 0x2bc2678c6310cf5 0xf1c4e54af18dce 0x272e31c85b505c2 0x31862cd8c610b31) (w 0x2842679c0eb0275 0x48c09f4a1180a6 0x2e6e1538b9a99eb 0x6da67bc11b027d))))) (q (q (q (q (w 0x47409b41b78042 0xbe418286e699f3 0x33f646c838099f7 0x16e40ec81af19dd) (w 0xbf418686c099df 0x34061d1899499ff 0xb0a681c6dd059d 0x2df409c4d058c3e)) (q (w 0x15c6024d07895e 0x34264988a5a980b 0x169a685c2b50711 0x150a686c99f0eda) (w 0x1dc45874d0f89e2 0x344e64a8d118f52 0x4ea68ac53d0add 0x2cd41c44d1781ee))) (q (q (w 0x233e46782b8966b 0xfa25a6c34d1699 0x2dc42c74d1980a2 0x17bc3384b718b26) (w 0x1a3c3be4d1b8a7e 0x347e3488ac69a3b 0x496157812513b1 0x75e37181d70d15)) (q (w 0x195a4ecc48b0d15 0x13e42bc4d218602 0x1b3e11086ce9a47 0x672692c3450705) (w 0xd2437246cf8d9e 0x2a0c5574d27869e 0x34a603283f89507 0x1a2a695c1d91a11)))) (q (q (q (w 0x7fc1674d2d821a 0x9742d341ff8702 0x435a425984b2 0x13145ea4001968a) (w 0x2f5615789d68d6b 0x337a5fac19717e9 0x38c3454d2f8d42 0x34ce2e886569a63)) (q (w 0x34d60d783070581 0x2bb6576832d14dd 0x34de18281b30581 0x2262699c30d1a65) (w 0x249244cc0f50652 0xcac1ca492581ea 0x34ee1af82da9a73 0x2b5269ec1f50b61))) (q (q (w 0x6a40cd4ad58032 0x29402c419b835e 0x17e42c58c5a9a7f 0x34ee31a8d3a9a83) (w 0x13d628284f50e61 0x1a22282c5d90b41 0x109c32e4d438192 0x2ef626a8bbc9a8b)) (q (w 0x1752678c5f919e1 0x17e42d64d47884e 0xb426a4c6310b16 0x213c1ac4d4b8216) (w 0x8ae427822a86b3 0x1e321abc84f06ad 0x213c4cd478d909e 0x1d76427875c9337))))))))) (q (q (q (q (q (q (q (q (w 0x264a2f5c84f0bd5 0x213c4dd4993909e 0x26e642789b89377 0x26c218ec84f0639) (w 0x213c50c49b1909e 0x245e42789169433 0x29821b7c84f06dd 0x213c5324a61909e)) (q (w 0x261e427898694cb 0x295a53bc84f14ed 0x213c4044a57909e 0x2642780089013) (w 0x3a146c84f0519 0x213c009400f909e 0x2a164278a848027 0x2c9258fc84f163d))) (q (q (w 0x213c5914b25909e 0x2d764278b5c9647 0x28f259cc84f1671 0x213c52e4a3d909e) (w 0x27ee42789fa94bb 0x11d24d1c84f1345 0x213c5da4475909e 0x31ce4278c72976b)) (q (w 0x23c25bbc84f16ed 0x213c62648f1909e 0x319e4278c66989b 0x3052135c84f04d5) (w 0x213c5904c15909e 0x1c0642787009643 0x81a427c84f1941 0xd2c3724baf975e)))) (q (q (q (w 0x2400987349943 0xa442fe8a269a9b 0x6fc6234d4f83e2 0x354603681fa988f) (w 0x2e9a6a9c03f07f1 0xe2a5d3c6350236 0x2f026aac35711e2 0x355e4c38bc186e6)) (q (w 0x6326acc3730455 0x31be08c80ad18de 0xae40dc822f0701 0xbe418286e4845f) (w 0x68c0cf82c69ab7 0x355e6ab88be9abb 0x8aa6afc0a70175 0x8aa6b0c28b052e))) (q (q (w 0x5d40488d638296 0x8aa6b2c99302f2 0x9aa1b3c36d06ce 0x6cc15c426b8292) (w 0x3c6a64d67860a 0xd561aa822a9a9b 0x5d46aac14b1aa9 0x10ec14f809e9ad3)) (q (w 0xd5c6b481710716 0xd140c6429f9aaa 0x315c47882188877 0x1b460d4c578386) (w 0x9ae089826a9837 0xe3c1ca829306ad 0xc7c4788a608527 0xd52478c293065e))))) (q (q (q (q (w 0x135461b435586b6 0x30de1d28ce086b7 0x17d2135c01104d5 0x8dc15c45f584ba) (w 0xd9c37b822a99c3 0x35a6235860a9aab 0x266a6b5cb390721 0x1f5452b4d6d8236)) (q (w 0xb144c389f294af 0x44c08c883a9adf 0x3fc485829e9ae3 0x17f42d640ff8652) (w 0x242e28787c0853f 0x283e11585cb141d 0x1f0264bc197192d 0x1b441d4d738aa6))) (q (q (w 0x35de2ad87c09aeb 0x28826bcc32b0525 0x9840c64a21866e 0x35f608987349af7) (w 0x1c1a5f0cbe1058d 0x70c5f04d7f8226 0x3d44dd82ca97c3 0x360e2f685ac9b03)) (q (w 0x16742cd8037191d 0x323c30e863e991f 0xb1a5f0c1c317c2 0x361630e861f191e) (w 0x8aa6c3c2510455 0xb1416582a90376 0x96c3394d899376 0x36360a687c09b17)))) (q (q (q (w 0x31ca6c7c5af10e1 0x29da6c8c97f04da 0x147c4854a779652 0x176c1d785a09217) (w 0x35de2b18d769653 0xfaa6c9c4e10a59 0xfae20184070892 0x332a6cac5ed0b5d)) (q (w 0x1a841174ccb879e 0x4646be4d978e26 0x366650583989afb 0x150a0fdc25f03f5) (w 0x5f40ba4d9b860a 0x367622a840082fb 0x1bda68ecd1d0ba9 0x11bc3e046f786d6))) (q (q (w 0x19644548c0a9b3f 0x368623c87c09153 0x16242c18adf0a92 0x369623b86189b47) (w 0x17aa6d3c14d02e5 0xc741ca4da984da 0x36a61118da89b57 0x36b60cf81a10425)) (q (w 0xfda6cac3c71b29 0x36340c4401b8036 0x143428e87c09b1b 0x36c62f0822a9b5f) (w 0x8aa650c3471941 0x2ad443e4db3853e 0x270a6dac5350a7a 0x23cc4164db7833e)))))) (q (q (q (q (q (w 0x36ee49882309b73 0xaf455f86eb0752 0x66a6dec1af0dea 0xb7c105419b835a) (w 0x370602883e69b7f 0x36ea524c4671491 0x16443b587610dae 0x115c4c14dbb835e)) (q (w 0xd5a4c1c6470cf6 0x27e669c838f13f2 0x8aa69cc5fb0b5d 0x1fbc50c4dc38156) (w 0x371e3f789fa9b8b 0x27e26e4c4fd0f99 0x1bc41d49f98656 0x373619783569b97))) (q (q (w 0xebc590846b0c31 0x166c2cc86491672 0x176451a8b1d0c42 0x181e30387de9643) (w 0xe4a3efc7ef11e1 0xd643034dcf84da 0x1fb2303ca65065e 0xd5c6b547ed88fa)) (q (w 0x24007871a9ad7 0x17f4532471b8026 0x2c7459c4dd18c22 0x34e61eb8d389ba7) (w 0x8aa6eac109031d 0xa444fe4dd786d6 0x329e31c8ca693fb 0x5e40a6809d0f81)))) (q (q (q (w 0x1e46e54dd982ea 0x2b662fd8ad89b97 0x264c19c860116ed 0x376e2dc859096ef) (w 0x4da6eec6030c1d 0x35dc55a4cb19962 0x18746328a34956b 0x166a632c5d90c36)) (q (w 0x36526efcc610476 0xdac6ac4d9583a2 0x166c1f78cb29ab3 0x176451a86210b32) (w 0x37861b3818c87df 0x1e326dec5b91b79 0x1c2c1c04de386ce 0x10fc12886c09bcb))) (q (q (w 0x179429486629bcf 0x8ac2f4866a8bcb 0x6a415c45e99326 0x37ae03082089bd3) (w 0x32fa6f6c0671075 0x12ec6214cbf8aae 0x249e15389269bdf 0x26526bec11b1af9)) (q (w 0x6946db49958b72 0x2bde31c8af69b6f 0x1ce2542c5611509 0x16f468042338466) (w 0x283e4dd8a0e8e73 0x266a680cd5d1b11 0x2c637499b9aba 0x34362dc8d0c98df))))) (q (q (q (q (w 0x35ba576c36515d9 0x16e46dd4d5d9aba 0x8c60d782309adf 0x1912482c3371209) (w 0x16dc58744cb8996 0x31be20a8c6e961f 0xeaa135c0e704d5 0x187438b43ab866e)) (q (w 0x192c6d847178c7e 0x36264c986670cd6 0x36c649886d90461 0x36ee30d862305c1) (w 0x36226b9c5491ae5 0x1bc2024df19782 0xd9c5258d549be7 0x355659385a89497))) (q (q (w 0x8a26fac14d0311 0x271c52b42298646 0x295e3f782a7124e 0x26626fbc0730271) (w 0x35cc50d4d7b9af6 0x368c28e8daf1bf3 0x37ee0a481709b47 0xd342f88b3316cd)) (q (w 0xff421683c09667 0x187431282da87fb 0x162c6318ba49bfb 0x37fe0ab84ea98c7) (w 0x8aa680c0f51a01 0x6e2546c987151a 0x2fea0dcc21d05f2 0x2b344b94bfb835e)))) (q (q (q (w 0x108c56286750ce2 0x289a4b9c75f0f5a 0x353c6c44a278522 0x24643c94e018a4e) (w 0x275632489d49c07 0x227a5e8c52717a1 0xe423ffc6470ffe 0x227e1988d89051e)) (q (w 0x38160d181a105b9 0x6326f1c6391bc6 0x22cc0c24e078152 0x63422580c29167) (w 0x91c0e74e098152 0x1f02668c21319a2 0x8aa705c5110a46 0x25c6c34e0d84c2))) (q (q (w 0x5d40bc8d5b0296 0x25e00b81010d22 0x1b9262fc62b18bd 0x1b926c3c2fb0616) (w 0x19c217fc2ff0622 0xd944c143119b2a 0x274e07789d29307 0x112c1388d630315)) (q (w 0xc7c59c444d889a 0x188c58889ca9ac7 0x222c4538add0c42 0x2b76140820a9397) (w 0x10740078013072d 0x127a588c3bf0772 0x7c46c44b239646 0xe846654d958342))))))) (q (q (q (q (q (q (w 0x1e12665c3fb07f2 0x129c338882f088a 0x2dc354875e8f0b 0x19c412e8674816f) (w 0x82a3c2c78504bb 0x1a6c613482f9a16 0x1e1234dc53d069a 0x246a3c2c88b114e)) (q (w 0x1b5c4174d0b96ee 0x1aac072482f8e26 0x1aae00c86858d0a 0x35d2707c0a50179) (w 0x43454c4d7580ee 0x10741cb8c3c9533 0x11e400780090026 0x23e42c48adf0f1e))) (q (q (w 0x1e3228cc4cd0a32 0x17846b5458986aa 0x19ae333866b0c96 0xbfc06b80dd0d21) (w 0x1e3667e879485ff 0xbdc183887f0ccd 0x6d606e81b490ff 0x18c430389830871)) (q (w 0x37411846078fde 0x246436c87730f26 0x290247cc6f90dfa 0x260e5ab86471aee) (w 0x6324a3c081128d 0x180c05786150896 0x56261ece0b0cc2 0x2ac0c6818509d2)))) (q (q (q (w 0x253424d80eb072e 0x33bc4364cfd8932 0x35ae3f782731ba6 0x44c22581590315) (w 0x198461e80af0c2a 0x33f2057c5111c16 0x30f63f784a11ae2 0x332a631c5d918c5)) (q (w 0x15c41d383c909e6 0x1942338a4907f2 0x42467e4ccb8b7a 0x9c613881d105a6) (w 0x29c3dc81931995 0x1c9c3ad848b04e2 0x1bac37886f3111a 0x2104631886d0f2a))) (q (q (w 0x27ec40b80af187a 0x17f41ab87df0ff6 0xc7c53287cd1672 0xacc17b8331065e) (w 0x21f429e87ef10ea 0x9c6293866a815f 0x112c2248c6f19cd 0x199430a861b0c42)) (q (w 0xe441ab83610bc2 0x15c23efc5fb13f6 0x334216fc20b05be 0x15c638086110bb2) (w 0x38240c289670319 0x2ce41c94701814e 0x1fbc197831f06ae 0x1bf43b98a5a863f))))) (q (q (q (q (w 0x7641c8834510be 0xb7a1c8c5bb1ad6 0x119c03281af0b7a 0x374c3dc886d0326) (w 0x21c43ef8273054a 0x1f342768e0b0722 0x205c18f82710cd6 0x23c445c89fb0ff6)) (q (w 0x21f429e87ef0906 0x8ac1b58bda85bf 0x35dc6ab8bc11c16 0xc7e3f78b5715ca) (w 0x213a1b5c0fd0b8d 0x1efa1acc32f06b2 0x1e4a1c8c807060e 0x1dac36b86a115aa))) (q (q (w 0x16e40d78d6f1bb6 0x1a843ca45c783b2 0x285c3ca484f8ed6 0x1db44e849678b8e) (w 0x3554169476d93ea 0x296e0848dba942f 0x290256acbe30581 0x7644fa45478a8e)) (q (w 0x30f62b18bc097c7 0x164a631c4cd1b45 0x16f4665c1b1074e 0x9c6198827099cf) (w 0x16d267ec36517b5 0x7ce30481f307c6 0x375a1f1cc41100d 0x9a2dacbdb187a)))) (q (q (q (w 0x361a304c2230522 0x2b5c5468ccd04a2 0x117c27684f30e06 0x6542bb85730846) (w 0x2b5e6c38ccc951b 0x355623185010af1 0xd2c6b5c275070d 0x19456e4ad795ae)) (q (w 0x35be268849a95bb 0x368e70180d5093d 0x37ca6ddc0a9004d 0x149c6b74dd789a2) (w 0xd3c6b54df381ee 0x30412480269ad7 0x380e148822a804f 0x3846268807d080d))) (q (q (w 0x35b2709c0fd093d 0x19c09b4d6d81fa 0x2b364538acc9c2b 0xe22304c0a70c11) (w 0x19c270bc30b04f6 0x1c022fac6750bea 0x251c3ec42918522 0x8434249478342)) (q (w 0x329603d8ca49c33 0x21ba696c10b1a59 0x2daa70dc5c5161e 0x2c3c4fa86e104b6) (w 0x10b42cc425b9c36 0x122c34444318862 0x387607b849a96d7 0x163c1f98425155d)))))) (q (q (q (q (q (w 0x1a446968b689c3f 0x38861a38ca10dc6 0x388e23584770011 0x2012064c0c90d09) (w 0x389643688710b8e 0x2102713cc990ff5 0x32647124e299932 0x95417f4e259c4e)) (q (w 0x217c4cf87930f2a 0x1b7436b86a100c2 0x2f443bb876d0f9a 0x20a42dc8be303b2) (w 0x21b43fd8871100a 0x170c2e68e291932 0xbfc3ca4bd19c4a 0x371c40b42ff8f26))) (q (q (w 0x2f465e88c991052 0x21f4350864712cd 0x20145f189770eee 0x210443687fb10e2) (w 0x38965e88c9910d2 0x296a55acb571569 0x21fc25381d1068a 0x213c4458d09150e)) (q (w 0x36d41e685b90ec2 0x129c55e8b6a94b7 0x16e46d187490ede 0xd3c1194da3879a) (w 0x6544d38b350692 0x13b429387cd060e 0x376c1ce83a11b46 0x21f452d85931996)))) (q (q (q (w 0x205c3298db5156a 0x1fec43885b9035e 0x2af40318b6a94b7 0x2a1c1bc820b094e) (w 0x213c36b888b1262 0x16e40d7876b0ec2 0x2012105c53d079a 0x21a4420886d14b6)) (q (w 0xd241a7881c86f3 0x10fc4d58489166a 0x1efc6a680d5032a 0x149c291849d0722) (w 0x1e3c1ce8da309da 0x14f410585931996 0x204c40d85bb035e 0x20543fe87f51016))) (q (q (w 0x134c6208c9b1022 0x2f441bb8e2506f2 0xde645388e68417 0x1a3c37447f58dd6) (w 0x146410542838506 0xdae3f7836a8417 0x198459a86031971 0x65467184ed1c16)) (q (w 0x20e417b89110f9a 0x30fc568822b054e 0x140018c790452 0x25dc40b8b9b054e) (w 0x20a418f887d0a7a 0x389c43487ef06d6 0x21c2105cc990416 0x318c105c20b1932))))) (q (q (q (q (w 0x15da105c20b0996 0x119c0c980651b7e 0x1f7c13982a50f72 0x9c433587cd1c16) (w 0xb7c43e80af0a7a 0x6bc2de87ef0c0e 0x20ea057c7fb100a 0x274c04b8b2303e6)) (q (w 0x149c07b8d891236 0x186c31086490f9a 0x21d417b887f060e 0x1fd415c40978fde) (w 0x1a6c086810b012e 0x1eec3ab40978a7a 0x2a0464f897283e7 0xc1c29e81af03e6))) (q (q (w 0x7cc4e5887e84e3 0x289c3dc41f38eaa 0x17f40f9857708ce 0x1f342938d951b12) (w 0x14f43f785a304e2 0x20140d78097102e 0x1ee20f9c84110da 0x6540cb87cd1c02)) (q (w 0x21f404b881703e6 0x1fbc05788291306 0x20140d7820b1082 0x1d5204bc7fb10da) (w 0x1c4c4b940af86f2 0x6540578a8d1502 0x1f343f788750a7a 0x1fbc6b640af9222)))) (q (q (q (w 0x21f405788170c72 0x168c1b58829063e 0x210410580970ff6 0x353c6b2409790d2) (w 0x82c64e8096815f 0x6540cb87ae812f 0xe2446c879483e7 0x82a138c195060e)) (q (w 0x25c631809718be 0x82e1a88674812f 0x387c1d083a710ed 0x1ea43b88b0f0bde) (w 0x1c843b08d670cea 0x1a6c2448a870dd6 0x16dc1e6853d069a 0xc7e272852a85bf))) (q (q (w 0x5e40b8842f0afa 0xe8c55f436b818a 0x388a1bcc1af0b7a 0x248c2c743a196de) (w 0x29a2265c3a31776 0x4b4517452b8bf6 0x180e5a483968afb 0x3322303c5031711)) (q (w 0x88c20684770c16 0x75e0e981d68cd7 0x1cc427a84f70d09 0x65c2bb44f58d16) (w 0x12bc2af83e889ef 0x16ac02b81f68d0b 0xc6c59c46e98b5a 0x1eee1328a248f5f)))))))) (q (q (q (q (q (q (q (w 0xdd23efc50d0b05 0xcbc5c3437584da 0x20042418802865f 0x1ff61d1858e8feb) (w 0x1f72400c4530c29 0x204e3f087dd8906 0x206e57c84831895 0x318c4fd87911025)) (q (w 0x3c1f4479196f2 0x47409f48138892 0x3c0048083103b 0x2854286851d0982) (w 0x2cf46d0484f8982 0x160c2a28adf19a6 0x213e42788778982 0x15ec007811d19a9))) (q (q (w 0x143428e84c108e2 0x15ee2608a1c88e3 0x15ec43b8471109d 0xfa4522801288e3) (w 0x15c465a81070262 0x30742608519042e 0x25243dd82270446 0x11c4143839304da)) (q (w 0x4c623c8cd2820f 0x41e08385198a3a 0xb443968cdd0df1 0x1cd400a8787128a) (w 0x4ec5cc8109022e 0x30742608791020e 0xd141ca82f71292 0x41e23882870726)))) (q (q (q (w 0x1eec08380351955 0xd623884c1050e 0x23da083c5450fbd 0xd428c841d14ca) (w 0x28542608471020e 0x153c5de40358982 0x26fa01ac035050f 0xf7c62d43958a26)) (q (w 0x328459d441d8c0a 0x14661ae88da88e3 0x15c66a080571a91 0xcfa2bdc3131bd1) (w 0x9e4234460582a6 0x1cb60818bb688d3 0x20323c8c3990951 0xb123ddc80f0906))) (q (q (w 0xacc17b830f0f7a 0x213e04181368fbf 0x21de206842d198d 0xf640d081a50b61) (w 0x180a43fc7e10c6e 0x32b426283ff180a 0x2f8a1ffc3d90c6e 0x31fa301c85f164e)) (q (w 0x14f416f8a870612 0x288c6d687e304e6 0x1fa41a686030f9e 0x18bc6be8e0485bf) (w 0x3400380110e6a 0xb7c60487d88f9f 0xb1c2418c4e85bf 0x1f840cf800d0346))))) (q (q (q (q (w 0xb7c3e741a3967a 0x2cf43f0872f0fe6 0x1c00681a30f0e 0x278c3ee42df8022) (w 0x2cf43f082df0c52 0x1f9c46687ee85bf 0x16b42fd83e709b2 0xb7c3f3862b0b62)) (q (w 0x1fbc59e81a50342 0x31641f342df801a 0x18ac50085ad0bf6 0x16c60d281a1001a) (w 0x1c4f289e30781 0x67c2ce859b086a 0x784117462b834a 0x1a844ad8d4b10be))) (q (q (w 0x195c3d087130dba 0x18a43f987cf069a 0xc242d887370c56 0x166c2e685d90fe2) (w 0x6940cf82df0fca 0x1e1c59e87e10e5e 0x1c00687ef0346 0x13042c341a38022)) (q (w 0x48c3428dee845f 0x216fc4bb0c76 0x34c22d8c0db01c6 0x118c360462b81b6) (w 0x14cc22a81868d0b 0x2cf43f7472f8956 0x1c00680110e66 0x6940cf896a801b)))) (q (q (q (w 0x1f7464c87ee834b 0x11241f4400d801a 0x8be2a6822e8e6f 0x1e1e3758db10de1) (w 0x160a3e7c6f5040d 0x142c2c147d9885e 0x68c07a8b428fbb 0x146c396419f833e)) (q (w 0x1f8e0968a4a8e5b 0x1f9e260811d125d 0x127a3f4c5610965 0x1fc62768503122a) (w 0x9342cf82431419 0x154e2a98c6e849b 0x1cca2cfc0fb0939 0x1cca3f9c0e901f2))) (q (q (w 0xb12399c115023e 0x3d409b48cd81fa 0x10841e8889c91b7 0x23de1d183fb07ee) (w 0x197212cc25916c1 0x27c248ac70b111e 0x22146424923832e 0x21f464c8854925f)) (q (w 0x118c27f857892d7 0x260e1ef852a92e7 0x88c11d8247195d 0xb4e0ec82d28477) (w 0x248a4d4c3091351 0x285a4dfc46713ba 0x32824e5c1d9079a 0x326443e49dd84fe)))))) (q (q (q (q (q (w 0x14ec22f86ec93cb 0x13842288b1093e3 0x280631b8c51095e 0x115e22984570955) (w 0x75a506c517180d 0x5240b94a258602 0x5cc19d8178944f 0xc3c0c883888677)) (q (w 0x296e0d78abe945f 0x2c42534c5450959 0xed42cf4a8d8ab2 0x2b7e289849a8b3f) (w 0x16e44ca81d91265 0x24cc1d387869267 0x34bc3af4b238f2a 0x239c2238672966b))) (q (q (w 0x35c02188a709ea 0x2fcc28487090042 0x273c1c189a91356 0x13d6187834d12ba) (w 0x126a284c54f19a9 0x178c6d2451b8a36 0x2d0e08b84ae9677 0x2d8620684150a61)) (q (w 0x126a5b5c53d1359 0x123c27685030f7a 0x2ede1dc8bf89713 0x4e25dec4490955) (w 0x27fc0a24bd181e6 0x11b46ce89e093ff 0x1d6c3b4446d80f2 0x16941e384ae97f3)))) (q (q (q (w 0x128c64c87f48b4b 0x301e23d8b588feb 0x314409581270f21 0x169e3b885a68f23) (w 0x30763fa84c71005 0x1902107c885041d 0x1fd4401862d183a 0x15f631d857c8c83)) (q (w 0x26b23fac1a71909 0x262c2b748038a6a 0x2bb2625c4fb183b 0x20d46d54aed8ac2) (w 0x19cc2d387a8906b 0x1fae3f586748b4f 0x1d7450c828f0639 0x190632088048ebb))) (q (q (w 0x374a5c0c4771701 0x34a532c28f14ca 0x139c3134c4f8562 0x139e06680cf095a) (w 0x138c50080d10c4d 0x18dc273849b093a 0x18dc4c140d18b16 0x2c442ed8baa89c7)) (q (w 0x2dbc5ff83e889cf 0x4b431d84b29307 0x222622488889403 0x2dbe31684b90951) (w 0x10f25b4cabd16d1 0x25fa1d8c3b10132 0x17fc2ae897f8c66 0x19c422283f297ff))))) (q (q (q (q (w 0x383a62cc53f08be 0x1041e94c5b80ce 0x15ba1e9c3f307f6 0x2f3262fc53f08be) (w 0x4a416e4bcd87ca 0x1cc2631c63b055e 0x29aa4ecc5ef13b2 0x3341cc4a6b81f6)) (q (w 0x2dbe5b78c0117d2 0x369a5f4c15314f5 0x11ec7074c018a26 0x2bb63198aec98df) (w 0x31e63238d910cf9 0x12e44a68b6f1661 0x31fe1a68bf496df 0x32763af86a11791))) (q (q (w 0xf02655cc0d0935 0x383221bc033086e 0x360a11ec2e9047a 0x27bc0c24caf83a2) (w 0x96e2d1825a93df 0x2762640c1951901 0x129c1d38489157a 0x1d2c3b88b630b26)) (q (w 0x14f43d387a9110a 0x2af62db8d13079a 0x12244ec83a70035 0x2c3c2538b630086) (w 0xf3455e85b713ea 0x1d2c3d388850a7a 0x6e3d487710e4a 0x6a4ecc4831171)))) (q (q (q (w 0x1dc42d189d91c36 0x1df42e9401b8f52 0x114434145d38d1e 0x334528468387ce) (w 0x189c17682f31562 0xbb6153858b0c72 0x162c0f88ba10455 0xb72313c2ed0022)) (q (w 0x18e431382a7019a 0x166c12582c8819b 0x189c0668db3038e 0x162c31c801105da) (w 0x282c3eb4011854e 0xa9c2c5863903ea 0x33451c883a819b 0x34f2008c9270022))) (q (q (w 0xb22066c63907ca 0x1fe2176c1c7066a 0x27ac3e646278906 0x2144402887b0ee3) (w 0x201624188608faf 0xab448b49d990a2 0x282e1408a2e922f 0x294607580fb1075)) (q (w 0x2ac61cc83970805 0x197412a84250d81 0x2ae455d83890706 0x1034208856484ab) (w 0x2eac38a8c8a9573 0x46470a47158bb2 0x17541d383f2957b 0xe9e2e287030882))))))) (q (q (q (q (q (q (w 0xe9c2208d530d15 0x129c244848b0d82 0x1b8c2a087810ce2 0x229c44586e50dce) (w 0x110626b8cf6874f 0x150628585170f81 0xe04345c8c30cb1 0x62a461c34d061e)) (q (w 0x48c3994b0f8296 0x15f62a7857c8e67 0x23825f4c2b117d1 0x4b428c44c98992) (w 0x17a629485e88a33 0x2e3a3c8c6370f21 0x170c2e948e1823e 0x2bc62e28af08ba7))) (q (q (w 0xffa43bc43510ed 0xf244f841a18342 0x27c62dc8a5a87ff 0x272a10fc21f08d1) (w 0x2f9468344698b76 0x1136227844c9397 0x26fa227c4c50275 0x87c63849bf832e)) (q (w 0x169631d85a4843f 0x1ba212acab704a9 0x1ba630985ad04be 0x29ba2a3c64d0a8d) (w 0x16b252dc63506de 0x18c431085cb04be 0x16b62318d2284bf 0x10f604e85e30879)))) (q (q (q (w 0x2afa2e4c5c90409 0x81c3c3801d0032 0x6bc0ec86f50572 0x142c28b871a803b) (w 0x70c1fe86e88e37 0x162c31b85ab0392 0x28721fecbab174a 0x14222d5c54f0fb2)) (q (w 0x1f9c260813f009a 0x152c4184509823a 0x20c62ad8df48dd3 0x2f423eec5490fb9) (w 0x143c2754ab780f2 0x1c4c0ff450f829a 0xabc2fb41ff8dba 0x2afe0ec8d0c8bef))) (q (q (w 0x38821d4c3a90f0d 0xa044b24b8f96ce 0x19342ad867c97a3 0x24402580ba8cfb) (w 0xd9c0fc804f053a 0x162c6fe82dd1746 0x21da638c62f0c4a 0x9ac0628ad1146e)) (q (w 0x10b46ef859b04ce 0xf0421a84331572 0x18bc6388bcf086e 0x4d44cd42679752) (w 0x142c5e1442d8266 0x28de64c887a886b 0xa9c07c80e91b31 0x2fd63898bf49787))))) (q (q (q (q (w 0x30da306c60d1595 0x2b2e24a8485090e 0x31c609f854f172d 0x30d609084c51869) (w 0x294a4a1c2a71285 0x21ea529c4c1022e 0x214c2418863167a 0x23cc4324a37946e)) (q (w 0x1942de88e89973 0x216449084670746 0x24541c44cc7832e 0x245613d830d0ba2) (w 0x972664c47d1279 0xd945644ccb8a7a 0x2b3e1e48ace9593 0x380a669c2fd17e5))) (q (q (w 0x114c4d84cd5853a 0x230e28388c288a7 0x26c63d6871318fd 0x302a5facbf50ebd) (w 0xd3461749b19362 0x2d943ab85ac99bb 0x117c1e589bc96cb 0x1d1e0488746937b)) (q (w 0x34a2671c45f0aed 0x3cc6fb4d0788ce 0xc3c12a85789a1b 0x109432a42558a06) (w 0x1b82212c4ff0ade 0x65412a4d2389fe 0x346622a8d1884ab 0x1ebe1c787af0725)))) (q (q (q (w 0xa4a694c7e113f1 0x373c2f542938fc2 0x288c604820d17c2 0x26e419388610542) (w 0xa4e69487e10526 0x34be49387331101 0x74c36e86d70b91 0x15462a88a1a8b93)) (q (w 0x305a51eca3d0c81 0x26e43204c1781c2 0xc1c1bf82ba9373 0xcac320437f81c2) (w 0x34c62c58ba08657 0x35fa173c35105cd 0x15644354d3d8232 0x34f40c34d4b8abe))) (q (q (w 0x13405c845a9a9f 0x116e28989e88173 0x34f42698955162d 0x30a4f4c08b10da) (w 0x1c1c0248053089a 0x113607b89e880a7 0x27a60b48b8d0639 0x216422684831091)) (q (w 0x21aa5c6c0931a96 0x5340a4828d00a6 0x24c0c58b0f031a 0x2441ab8b8d0116) (w 0xac451640538fca 0x8ac18e87070ca2 0x2a405380a510d6 0x2443f2835700a6)))))) (q (q (q (q (q (w 0x28b2029c08b0126 0x19440a882b102de 0x294435822b0e0e 0x2443f280a9014e) (w 0x5465c6808b0126 0x1c1c095848310b1 0x5440c5818d0292 0x2e3422688490116)) (q (w 0x112469e805882a3 0x99413080b90186 0x35641b3822b06ea 0x34f44cc40598fca) (w 0x35641b38059044e 0x5346a740598fca 0x22c049805910d6 0x2440a88053171a))) (q (q (w 0x1c1c0a48d4e80a7 0x14e5c6808b00a6 0xbbc069816d09d5 0x21ac115870705e6) (w 0x2a405380a502fe 0x2e340a880530306 0x1f9404880930116 0x1a840ff82b880a7)) (q (w 0x2e61b0831c80b3 0x2f320a8c55d1515 0x193c320416d8242 0x60e0998a6a82ff) (w 0x26320ffc2a7187d 0x19d2130c4fb062a 0x120c49042b18036 0x2e4a177c645116e)))) (q (q (q (w 0x120c42942f380de 0xea44f8436190c6 0x40445743a98f26 0x15ec3778c748203) (w 0x18646b48610889b 0x143e2a4850e89d7 0x152631985570959 0x193e18a8507129d)) (q (w 0x1ad607481170d69 0x11660c484590309 0xb5a377c29b1675 0x378a024c04b0092) (w 0x1c1e1ae811b15d6 0x28ca3f2cb1f0c81 0x21ae1478b39063a 0x22de27d85030f85))) (q (q (w 0x343a014c0290825 0x1540c6494f89fe 0x325464f87ac945b 0xef61de80089467) (w 0x1caa545c48310ad 0x1940cb8a49105e 0x2c3e18686e695d7 0x1f0c58fc4830f89)) (q (w 0xbe41a4878c9677 0x2e4e0c98606971b 0x2f362fd83df0b5d 0x5c261fc92111f9) (w 0x32845f9431f863e 0x12e625c8498993f 0x334a687c3090575 0xf3c2534cd3868e))))) (q (q (q (q (w 0x13c460e43cf821a 0x16c602185b09a7b 0x1a84613895b057a 0x309a6a5c34d0dba) (w 0x19643d086dd0b62 0x353e184834d0836 0x16c616885b1059d 0x2a2c4234d538dba)) (q (w 0x9d43c685d49517 0x1c0c462877f0436 0x19cc26f8429088e 0x196443c865711ce) (w 0xc2402c87a10f5a 0x172454c82fe8437 0x9d60d786dd0d42 0x1c8a17fc3131449))) (q (q (w 0x2a82214ca49125e 0x243c3204447823a 0x36c07182fe89bf 0x86e1a6821a8f1b) (w 0x86a162c2c50c81 0xbdc635421b8ca6 0x270243cc4fb1302 0xdcc0c5490f832a)) (q (w 0x244507418b814e 0x1f124e0c18b02e2 0x282512c821061e 0x8fe06180bd047e) (w 0x3492550ccd515cd 0xd145d94d258e26 0x2c142b94bb38a6a 0x359e46a8aca960b)))) (q (q (q (w 0x2dca6b4c2f91355 0xc2415c86a10f42 0xc4c670865696e7 0x35b609384ac99c3) (w 0xfaa6bec34d1355 0x33545b643eb876a 0x360e2ac8dfe9aff 0x1902542ca850c81)) (q (w 0x8ec2cd43298652 0x272431f861d18c2 0x18fc316862698c3 0x189c64c87f68c4f) (w 0x1fde5df86408c4f 0x23d25dfc11d0275 0x1fc432048f581ee 0x20e641c86408fe3))) (q (q (w 0x111a6c4c5631c0d 0xe3a6c8c3d5098a 0x27a1c7c3931ac6 0x104422d8c01065a) (w 0x104623d80c4813f 0x1902396c72d0c81 0x11e449c41038206 0x1804612867a9273)) (q (w 0x29de2b08a76984b 0x19026b1c53b19c5 0xc2435140f581ea 0x10542ab89829b2b) (w 0xaae15586409307 0x22426ccc4f11359 0x2632232c5cf08ca 0xd145ed4d9d88c6)))))))))) (q (q (q (q (q (q (q (w 0x2bf657e8c2e9b43 0x19f26d1c3451655 0x2224117467d86e2 0x32a436181649113) (w 0xccc3204da58a0e 0x6ee0dd86408667 0x1902161c2c30c81 0x71432042c7858e)) (q (w 0x22064408640838b 0x190218dc31b0c81 0x3f43204327864e 0xb26164864081fb) (w 0x1902165c2cb0c81 0x3a432040ed81da 0x3c6078864081d3 0x190207cc0f90c81))) (q (q (w 0x7043204105820a 0xa9e15386408383 0x19021a0c2b30681 0xc8432042a98552) (w 0xc8e19186408643 0x19020e1c1c30c81 0x72432041c7838e 0x72e15981ca8393)) (q (w 0xcf20e7c2b3039d 0xcdc320433d8566 0xcd619a8640866f 0x1902460c8c10c81) (w 0x26dc320493f927e 0x266e4cd8640936f 0x19024ddc9bb0c81 0x281c320498f931e)))) (q (q (q (w 0x28c65188640940f 0x1902539ca730c81 0x29e43204a3b9476 0x271e4e3864094f3) (w 0x19024f9c9f30c81 0x284c3204987930e 0x28fe51f86409427 0x299a521ca430c81)) (q (w 0x29f43204a678566 0x26064c0864094fb 0x190256dcadb0c81 0x2a743204ae595ca) (w 0x2c6658c8640953b 0x1902134c2690c81 0x14843204b5d96ba 0x2b4e56986408a43))) (q (q (w 0x19025bacb750c81 0x2f143204a9f953e 0x307e60f8640978b 0x1902644cc890c81) (w 0x1a5c320479b8f36 0x31b663686408d2f 0x1902458c8b10c81 0x16cc3204c339866)) (q (w 0x23be47786408b67 0x1902626cc4d0c81 0x8343204c939926 0x330e6618640841b) (w 0x32d25c5cb8b0c81 0x34143204cb58566 0x2e6e5cd86409a0b 0x1902527ca4f0c81))))) (q (q (q (q (w 0x24943204927924e 0x226644c8640924b 0x19026abcd570c81 0x283c3204c5798ae) (w 0x35766ae8640941f 0x190207fc0ff0c81 0x36143204d819b02 0x288651086409b0b)) (q (w 0x19025f0cbe10c81 0xeac32049119222 0x241648286408757 0x190252bca570c81) (w 0xacc63242298452 0x33461598cd098cb 0x19026bccd790c81 0xacc5e747df8fbe))) (q (q (w 0x236e46d8640979f 0xcea466c8cd0c81 0x384c320433b8566 0x67e0cf86409b4f) (w 0x19025cecb9d0c81 0x443204907920e 0x1f5e15987d68023 0x19025d0cba10c81)) (q (w 0x10d432042ed85da 0xff61fe8640886b 0x99a4a1c9430c81 0x10b432042678566) (w 0x2f0e5e18640885b 0x1902697cd2f0c81 0x27e432041ff83fe 0x1ebe3d7864093f3)))) (q (q (q (w 0x1902694cd290c81 0xa4c32047f38fe6 0x340668086408527 0x190235ac6b50c81) (w 0x21e43204d319a62 0x19064e0864090f3 0x212a159c2b318c1 0x260a4e0c8511392)) (q (w 0x1bc3f94c618982 0x2e626d6c13b027e 0x33941fc4cb5996a 0x334445a4ce58412) (w 0x28be3858a2e99a3 0x36c615483210591 0x1f041478ae7109d 0x55411580a1067e))) (q (q (w 0x35c434b82eb0292 0x146a050c83b0fde 0xbf4587428f899a 0x19040c589ba8a37) (w 0x2d460783868c83 0x75c6f586908d2f 0x138421787c0909f 0x12de25b8a9089c3)) (q (w 0x12f44568a45001d 0x12641cb812107b6 0x12f425080eb001a 0xe5e25e849b0992) (w 0x142c00981271159 0xa2093c3970a2e 0xa624b8401172e 0xf5401488af0825)))))) (q (q (q (q (q (w 0xe5c25e88e50fde 0x152c25f847d024e 0xa61cb84bf0a82 0x222c2468311094d) (w 0x288c4284127914e 0x19342ab86788623 0x23cc42a43978c66 0x196c67343db90a2)) (q (w 0xb1a200c6f10f0e 0x35416344978c3e 0x12f644c87cc8943 0x84a264c5bd125d) (w 0x8ba28bc2191aa2 0x20ea117c54d0fb2 0x4fc0a0812101f2 0x4e22a0ccc31aea))) (q (q (w 0x19e603784c50242 0x1e1e07980e7081d 0x175c18c87050f01 0x365c18286ce8633) (w 0x2fca0dcc6a10372 0x76420d45d7860e 0x1d9439c88588837 0x19643da879d04ce)) (q (w 0x27ac27d87c5137e 0x3174606811b09b2 0x19b43f0863d187e 0x203c31785670612) (w 0x99e43087f90836 0x99c42d89c910c1 0xe3c6e68a1884cf 0x1e0651188608e0b)))) (q (q (q (w 0x1f6627d8d4f1b29 0x65c512868b0709 0xa8c14587b51a02 0x211244cc82104e6) (w 0x21843ec88ad9932 0x17aa457c78110ae 0x17b403d8611130a 0x1e9c64b86730f6a)) (q (w 0xe8c43c88990eae 0x2f8427d88590b6e 0x20fc4578c99108a 0x272442d834d1812) (w 0x215c410865310c2 0x23cc43048998f02 0x226644c8865115f 0x23dc0d3805b1841))) (q (q (w 0x1be462f85931836 0x16c4395875f0ed6 0x217406a80e31aa6 0x216c2db834d059a) (w 0x215c1d188611392 0x24745dd48e58f02 0x256a472c8e50576 0x1dac0e888f78dba)) (q (w 0x17346b087fd19a2 0x199c33187c5064a 0x186c3f084ed09fa 0x216c42c85b711f6) (w 0x2da456543259392 0x1dbc21f87430b62 0x1d8c40d87690df2 0x17342ef85150ffa))))) (q (q (q (q (w 0xc1c33286670f8a 0x217419288e505ee 0xd343c088570c36 0x216c2db863f11f6) (w 0x1c5c42c83a31392 0x1914490848f123e 0x1734265432590c2 0x186c477866501aa)) (q (w 0x117465244cb8b6e 0x199664b85790f6a 0x12540d380d5092d 0x19943ab88d5125e) (w 0x13f40ca84cb130e 0xe8c19283ab0f8a 0x247c38b88590b6e 0x1f8431f86451242))) (q (q (w 0x1e0442b89c910b6 0x218c410848f10c2 0xc9643088ad1132 0x203c265ca3910c1) (w 0x196c2c94325864a 0x36ac6d489408b27 0x308c28b46658542 0x1d0432d87f50a2f)) (q (w 0x19943e280e1092a 0xe8c2db82930542 0x1f8462e892109f6 0x194c192878110ae) (w 0x21844e4885b10b2 0x199631f88608527 0x1da619287e111e1 0x145c14981bf06ad)))) (q (q (q (w 0x1f8415086451282 0x199431783251392 0xa4e3b4886310c2 0x23e442c85d90565) (w 0x272442d8d2910be 0xc9643082930ff2 0x145e38b8c0d0c89 0x199643089211275)) (q (w 0x331a3b4c3091295 0x1dae4308c5d09fa 0x8f64d9823d0c21 0x3842b98bb31355) (w 0x264c3e28195166a 0x13b462e823d0c02 0x2ec42ec82f71276 0x1fd632387e1146a))) (q (q (w 0x1fd442c840112cd 0x219447d86470cca 0x215c43089c910b6 0x203c14987f90f02) (w 0x8c11844018996 0x2be2332c793132a 0x14540b7827315ce 0x197c3e283810bca)) (q (w 0x247c1f78cdf05ee 0x319431e89e318ba 0x1ed433288591762 0x1b643b9870918fe) (w 0x1bf44468919110a 0x10041a6895b0df2 0x216c265880f03b2 0x1e0442b88611392))))))) (q (q (q (q (q (w 0x31aa1c0c2930ff2 0x99c65c43ef8612 0x1e0442b838110c6 0x2eea133c8610526) (w 0x30bc06a870b11aa 0x1f1417b8b9d09fa 0xeac569834d1426 0x23f4321880f0c3e)) (q (w 0x20fc1498c99108a 0x218c604851710b2 0x1e0442b886104ce 0x7640ca895c8703) (w 0x203c3e282f70803 0x216c31783ab15a6 0x99c43087f91392 0xeae3c088570526))) (q (q (w 0x2eec250c1a70941 0x26da265c8d5125e 0x3144fe8681130e 0x132c3ab857908ba) (w 0x100440782a7085a 0x13f43b587b519aa 0x326442287e1032a 0x272442d87f90b76)) (q (w 0x215c149822910b2 0x145c43283ab0f02 0x21841338c09107e 0x24bc37c895a8757) (w 0x288440781a703b2 0x1fe42dd8267124a 0x21844e4885b0526 0x349c339440190b2)))) (q (q (q (w 0x355454087030a86 0xbec4c087570f4e 0xeac4de82f70616 0x10043e2819509fa) (w 0x215c42e88650702 0x216c3fc85bb0f02 0x145c42c83a31392 0x20fc1498c99108a)) (q (w 0x218413388631812 0x191c5ad87e48703 0x145c11483810c52 0xa4c3f088631812) (w 0x126a114c86104ce 0x13ec3de884518ba 0x1e0442b84ed0a06 0x2a8457c438190c2))) (q (q (w 0x14940b781830106 0x4ec0a08b990642 0x31743fb8adf0936 0x218414987e1108a) (w 0x76462a416f81ea 0xbdc4dd8ba3101e 0xa4c3fc87e1058a 0x272442d826701ea)) (q (w 0x60e3c0885710c2 0x69c2d6837d0409 0xb2c2a186d90eb6 0xbf429c86fd0dfe) (w 0x169c4ad82f7061a 0x7641a68c5512ea 0x21940c182a7101e 0x99c07a816f115e))))) (q (q (q (q (w 0xfb43c088570452 0x216c14987f90b76 0x32e20b7c8611392 0xa9c40781d912ba) (w 0x216c14987f904ce 0xddc51288611392 0x5bc3e281950452 0x32120c1c78110ae)) (q (w 0x2e6a186cbbb0942 0xc344228c5d1426 0x19643ce873f0eca 0x16ec133838110b2) (w 0x272442d82930ff2 0x2ec3da430d90c2 0x21452a82730502 0x31746548da5009e))) (q (q (w 0xb7406a81350fe6 0x1ccc1a289f30c86 0x18bc18689271a5e 0x194c43082930ff2) (w 0xddc51282670702 0x5bc3e281950452 0x13e0c1878110ae 0x219402789cf101d)) (q (w 0x1f145128195115e 0xddc3c0885702de 0x13e13382290702 0x24846d68b751155) (w 0x13e133804f107e 0x5be19b80f50589 0x13c41087e11431 0x1ebc3f083568307)))) (w 0x20840c183270fc2 0x114c04f0307 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,93694924139367853757349892),(4,119860593524869),(6,163),(7,119860593524871),(8,127008962437172),(9,119860593524883),(10,702641815212294172),(13,948327659004351385512732008535),(14,314468205850280745918492221481),(19,62871669742819887648219278),(20,123709488275657),(22,118760477474949),(26,139103322169537),(36,104465886683271),(39,14362001473),(41,1026907036435193956),(44,130868618329269356340879401),(53,972888033719361671),(63,1117003217700716560),(68,14315015698960621871108),(75,9335079439123485098071),(79,66196547806157397262729348),(80,343045836062282095851887954343984802857012),(87,626467483461876804168786804881),(91,106690655276233193636855816),(92,869299744127860893),(100,3099179117818564100100),(101,1270064574820999191),(102,1040455773166428295),(104,69823915677937673894011027),(116,10000425012),(118,86321663205428),(120,117107988783156),(122,10537312308),(124,10000310324),(126,14295408692),(127,7121204409859891691572),(128,972894630990553221),(129,117108525670452),(130,117107988668468),(131,1139534415481471191),(146,117110270566547),(147,124830113842981351662739478),(152,123709823836365),(162,13208364209366676987945),(168,1148554259388358860),(182,127008090284167),(183,139100167577652),(190,8117427683325660815508),(191,9408969986661927780404),(193,117653516058676),(197,1148539962515472529),(205,51510160965145973619431956719197110278),(206,10847144907794660253702),(207,10940031028),(208,1040449725382860967),(209,1573027),(210,125908377215139),(218,1387164214124322821),(219,10773132750418941878293),(220,4828255632155139736219979436293377957484969990),(221,95119098552372),(224,92919806599220),(225,125905424130100),(226,95118292983860),(227,125905692565556),(228,125905155432500),(229,774711505958502453),(230,1026915284316102788),(231,1026915284114505781),(234,262474420308376188456381071364),(235,262460819782225059435908317188),(239,69825901027375),(241,1648386740299874350),(249,702640713217089569),(251,819750800968704134),(252,1035923583082487942),(253,1035927981732978822),(255,117110270623796),(261,1720444882952609847),(262,1008923427472744500),(263,126043946483014287193899076),(269,38388006918185803495940137),(271,2150158271677774314972788417839153),(272,1769972931565568044),(276,14362001460),(277,102266259734690),(279,1148541614534877389),(280,886454532439467932373360123908),(281,4575283464424686755886),(285,139653413183653),(286,77078356160950272976724130),(287,62871669594184056575164548),(288,130305081458861),(294,69219342092158518741409940),(298,7708187255893969360900892949749789),(300,108210667240147475707060256),(301,7261414630130764430353781572075593),(302,210015244501039),(303,77078282337941328869294242),(304,37782510914157413711216669),(308,1139542110049198132),(309,122060555919507),(312,30528955906382802373124125),(314,8782545833105299738314094001070109),(321,32038674262801896899411984),(322,32038895664264827462058000),(323,15101255881),(326,869296994543485073),(327,123709353599124),(328,628941247698933842576762085512),(335,1108012517094187174),(339,12282388532),(340,12550823988),(341,12013690932),(344,4401597358545123315739618771132478),(345,9372067515509408858165),(353,103366039732276),(354,103366039601204),(355,97867541938228),(356,846774597487591476),(357,103365100077108),(361,1396172513025007638),(362,19647332212727234408218646),(363,104465886920854),(364,1040435979809603750),(367,8486470664937690030214),(371,15385156547615750807578),(374,9335083923479846879284),(375,2039880),(377,14497161351),(383,2535563662182935433296210846433284),(385,1711436584052023325),(392,15101231188),(395,37782769240638636215836701),(396,307042075775552169938994429980),(397,106115557187636),(398,869298643609600157),(399,5111721884058794669231065498026124),(401,139100906020916),(402,628950012411139510502987063325),(403,106115557072948),(404,106115556941876),(405,139101174472756),(407,139102986444973),(409,103915459944500),(410,139100905906228),(411,139100905775156),(413,623988277804234892915739033653),(414,1135012671898484789),(416,9298010295745312423989),(417,8302025743849005637831),(426,869299743725289634),(427,106115691282594),(428,9408979023550479835298),(429,123708548505735),(432,138552828133500),(435,105015642783906),(437,41875083675052245073436103541651505288),(439,1148522920622260386),(442,9372022455321329352886),(444,3726625148993387438100),(447,25692072022792769380810781),(455,139101174481058),(456,7084369465202650300469),(458,140202431127709),(459,140203706245335),(460,896305396087570564),(461,124804368744580),(464,77076990962261284754079877),(467,37728668508698045875800071332637619276925964238892),(468,31133566480215799031472148),(470,972894631259349128),(472,71334740861516989435453573),(478,1031444175261311109),(480,954875284611965060),(481,1026932878649892996),(482,68916741666347340694356100),(487,12617996332615961337863),(489,6653437518339196800118881595760708),(493,14228111444),(496,999917878962151559),(497,1121513418089037878),(499,963883583378350214),(500,1035941177416278150),(501,569517707961699957207395778693),(503,15385147560759206092853),(510,589330793846625478553500041268),(511,3579060206902842753046),(517,1837526928123871308),(519,923326993851793540),(520,923334690366128264),(521,932334193106534532),(523,1148556458747240655),(524,986377388634980484),(525,314474552710815711071929016361),(526,1148544913740849359),(528,1878058225996800077),(529,1585320401457225760),(530,14021110831814080708685),(532,2109620691987296771853490812387345),(533,126034501605920164077404172),(536,125909249695949),(538,123709756710964),(539,116561655931021),(540,9408979024651333779644),(541,122055858176063),(542,8117504253867792375965),(544,136904298651784),(545,871608923411475773052359835680),(547,118761685901510),(550,563000534513328169),(551,118210990096532),(553,9298185948227756982471),(555,1076479072627450006),(556,113812205420694),(557,986405429000249492),(562,309515538777373061912037949457),(564,3800421132487614603286),(566,65289632116567778966773893),(568,1000287590675154025591297376278),(570,1031448024156020871),(582,227052842434582),(587,135800693096500),(600,1148536666665328775),(603,1148536116775346377),(604,1121517267924459716),(606,74961813522302652555624476),(607,16711950551),(609,136905708200137),(612,15385039467770273931300),(623,7221379674950059629081201264328756),(624,1117015317967151310),(625,127008962699471),(627,8523427206229543993549),(629,9372008965413839175854),(634,314474552821352054828417941533),(635,12986944728737795022865),(642,139103590449316),(644,123709488218312),(647,137454054760605),(652,118210453495986),(653,15089999660526313381934),(656,1139548159778988084),(661,1108012517295775942),(663,1135030266232471708),(665,8191282194922742087814),(672,1117011469273473076),(673,38387490413869084560539692),(675,140203236532443),(676,1148538315999994006),(680,140202833805519),(681,123708950937735),(696,140203236565127),(701,1387177408263987241),(702,123709488275639),(703,9408852908468806017232),(706,123709957972125),(708,8523265057398753345686),(713,1914087023015657508),(714,309516445619311720526128717865),(719,118761551634565),(722,886430358055515659700877983847),(723,4685968447862754230310),(725,123709555400909),(727,130857387475110),(728,93694924242954495960981525),(729,125905423982644),(730,140201625485474),(739,3984960646211910934569),(740,15975348772433442447396),(741,1148555905367113890),(745,4575283477618826264620),(746,1639370194458083372),(747,19647332212729982784610326),(756,9334975841486903722141),(757,1135037963283333292),(762,14094960859603549274190),(763,136901949841555),(769,31133566489232894494957609),(770,76169411036720840517574803),(771,4612122919271846379549),(772,936860884424425617),(773,1144045712428351662),(774,8523413693781125963953),(787,16711483432),(789,1787975784867209222),(800,631416521395984781813470076980),(807,1391681010038906909),(813,3481957),(821,9371981930072179581093),(828,118210990080135),(830,140204243116215),(831,140203706269886),(833,631424986976031819071848169606),(834,2150175605558518093901743446671404),(835,999903581418209427),(836,243207025469734916),(837,176480005619772),(838,227053312335910),(839,1751958533056086060),(840,222652312633348),(841,3318039),(842,224851335888900),(843,53174637196499543283223798872560246792),(844,229252201357332),(845,4685909891719199383574),(846,31133308234815862091358230),(847,3514653),(848,3547445),(849,563000534983155732),(850,1148555359436914878),(851,3481873),(852,3547409),(853,3099179116718851170310),(854,3252501),(855,3350805),(856,3186967),(858,968384432145850420),(859,139104060145843),(860,3350807),(861,3318043),(862,3350811),(863,2629917),(864,32039854985043497118449708),(865,3547421),(867,3318049),(868,3350817),(871,262474118076930293647676858374),(872,3350823),(875,3547433),(876,3481897),(877,257515709381291302889053274120),(878,3547447),(879,1751958535203831884),(880,1769972933713313868),(881,1783483730447679532),(882,1819512527466643500),(883,1842030525603495980),(884,1013430876934693071),(886,29319919505397767626555414),(887,112713432309933),(890,89767428043307229095829545),(891,1148539963320803478),(893,3137847),(896,5152286701149666042906178862850184),(897,1824016129241759820),(898,16980123810),(899,127006546559159),(905,3547457),(906,9335092958719869878472),(907,1139547610292060360),(908,116561118158912),(909,8302030245798761529416),(914,3449161),(915,3481929),(916,1108005919353659542),(918,1013428127953821748),(919,67103352950410354069995654),(920,1783483732595425356),(921,100615448461398),(922,819735405523927094),(923,1035942826683719814),(924,13134536690777708732457),(926,1878051627853185044),(927,3449173),(929,3514709),(931,936843840786145422),(933,3449175),(935,3514711),(937,1008886589873487968),(941,3514721),(942,12953338013),(945,1878060425221546052),(946,3449189),(947,14496743557),(948,37781330218940160975093792),(950,255046176679795866753950859272),(952,1116978477884153909),(960,15101247574),(962,1022576859608056048778349821956),(963,923326994590113926),(966,2535563669436711720926666868187157),(967,1139531116745236680),(968,8523395679932774629508),(970,1387164214594281513),(972,229256563753020),(973,68916741616795097188433972),(977,38387453479834795660148768),(978,9076870067985174544455),(983,106115624091700),(989,117661972742198),(990,81919253839900),(992,136354073264332),(999,21103604058730494755186195042805252104),(1000,125909182521477),(1002,136351724003460),(1003,1135043459767566389),(1004,314474552489405253587300704309),(1005,1842018980395655174),(1006,123709756735701),(1007,6567603886377872629812),(1009,67103315912816914985099409),(1011,15101255878),(1012,1148553159339720854),(1013,572008833883758614),(1014,1139536614907257008),(1016,64382531621706973752041524),(1023,140204712886445),(1024,1062963875161890992),(1025,8227810860160369786912),(1026,16644751445),(1028,9408663734191759048854),(1033,8486484173537817460935),(1037,981902380739707084),(1038,14497276040),(1047,8782540869556344792471200375939080),(1048,1148538314254688406),(1049,1148541614803321039),(1050,1148524019664044189),(1051,2398346974700163596320),(1052,103366039478324),(1053,136349240836228),(1063,4516303814639266072807415864854003821848969220),(1071,1396172513494884393),(1077,8117436684477937197204),(1083,9371981930071911170222),(1084,1032479775533247790653549084724),(1087,127007083225174),(1088,1107989974219931700),(1089,779213455781740692),(1090,3416421),(1091,108313439240333),(1092,1148541614534877391),(1093,3383639),(1094,3383607),(1095,3416445),(1096,37782916796576829731733536),(1097,4612172460519766851664),(1098,4612172460519766794272),(1099,1396185707164590121),(1101,130857387319462),(1102,3911092592480805240836),(1103,9335043399330678718621),(1104,9371810785588281720979),(1105,1148539965267435670),(1106,17114530007),(1107,3383679),(1108,314474552489432276284576596023),(1110,136903559659604),(1112,968391031362986036),(1113,65893467756002448220799118),(1114,139104798736604),(1115,954848891298914397),(1116,14563311688),(1117,3416349),(1118,2892061),(1119,140204712886460),(1120,120960776314932),(1121,38388006841624609830600733),(1122,33551602663466231273193518),(1123,2892097),(1124,3137889),(1125,38387453493361538668937248),(1126,117110606282804),(1127,170978085085220),(1128,140200014823574),(1129,140200014921878),(1130,3416405),(1131,29319845709414273399390228),(1132,2629941),(1133,86321730224180),(1134,1040450275608436886),(1135,16510623959),(1136,118761685704839),(1137,140204713017532),(1139,1720444882952658999),(1140,257520848017045989605989679112),(1141,1040455773166313607),(1142,2629943),(1143,135802303709236),(1144,139101174309026),(1145,2089209),(1146,972894631259349149),(1147,1950128462002315302),(1150,16711876791),(1151,136349441753140),(1152,139103590645948),(1153,16711868617),(1154,139098758209588),(1155,117110606028852),(1156,7933005284632488460420),(1157,1117016417478754461),(1158,17114341552),(1159,29319587432472646057697300),(1160,139102516387892),(1161,1139529467276009620),(1162,37782658519626953905217568),(1163,860288146155643045),(1164,3416373),(1165,139101979771037),(1167,14564270166),(1168,14563328072),(1169,11806353092076122742801),(1170,139100503121972),(1171,125906363392052),(1172,106114214822024),(1173,139102985756733),(1174,1071983719337238694),(1175,15385052987366054633508),(1176,3383655),(1177,31133566412668951580811305),(1178,139104194699472),(1179,1139532766281162906),(1180,1139534415682797773),(1181,17114800344),(1182,140202833805520),(1183,869289847180820532),(1185,968374536339898420),(1186,1139534415280119956),(1187,106114214813768),(1188,139101174366365),(1190,120960776315013),(1191,314474553005990655443782287404),(1192,4612100382582011887636),(1193,1711436584387518493),(1194,972888030498160785),(1195,118760745910417),(1196,38388006873149807557795878),(1197,1396185707835744294),(1198,4685765761687045324832),(1199,4612068860134003310621),(1200,31435797822528365793714184),(1201,118757793005701),(1202,257511175503540295367743766536),(1204,76775054650753708889129102),(1205,17046683732),(1206,972890232944361608),(1207,563000534983155748),(1208,563003283292323869),(1209,12987070831176427577376),(1210,572008833883758630),(1211,38387195238940657437827113),(1212,2892105),(1213,257520848017045989606123896840),(1214,257520848090832965900962103304),(1215,1148557009174118615),(1216,1032498816114906718314271637556),(1217,77078097834465200302645448),(1219,1139514621251829812),(1220,3449129),(1221,194072191664188),(1222,4612122918174146920480),(1223,100616321007668),(1224,139102919516317),(1225,1139514621251829917),(1226,13134545706772720951337),(1227,194072325898302),(1228,76774980764688875326193806),(1229,1107986123714625588),(1230,1724931989905834064),(1231,89464348029142593159110694),(1232,1720444883154198590),(1233,106115154329757),(1234,1589806406750928928),(1235,29319919527907518889558048),(1236,4611978786491584512032),(1237,2398355985748044546068),(1238,4612122919274463854624),(1239,15973613741),(1240,38386973832963681350393873),(1242,1585381974309830688),(1243,103366375276596),(1244,869298643609600052),(1245,851275997957562420),(1246,257522661590296898781246423072),(1247,29319845655362830996938769),(1248,14227914836),(1249,139103590695076),(1250,229251731456020),(1251,97868145918004),(1252,2040039),(1253,74357424381469331073187988),(1254,1031448573777313925),(1255,38388006873149807557795872),(1256,89464237222577360865640456),(1257,990909028627619987),(1258,9335160511064878538899),(1259,801727055402270867),(1260,16644751572),(1261,1148553160883421371),(1262,122105418783589787157012497),(1263,29319845686888028522807328),(1264,936835043887792261),(1265,16712122581),(1266,17047396478),(1267,16711868599),(1268,477902286114187410320435323021),(1269,68725181423645),(1270,12986944728738600427593),(1271,7600914334117092573328),(1272,3800484180133484503060),(1274,13208332683068834390054),(1275,15973589168),(1276,139101174251572),(1277,139101174423714),(1278,114360954527880),(1279,38387453520386983515840553),(1280,122060220711095),(1281,196271215050812),(1282,118761685704852),(1283,12953428020),(1284,63473212927221098099327446317978206252),(1285,11806479192864413949969),(1286,123709555384525),(1287,9408623198495906701364),(1288,14496882823),(1290,123709555400911),(1291,3837386676579804168214),(1293,123709958062287),(1294,123709555400912),(1295,1013430327178879133),(1296,139099228053556),(1297,2040033),(1299,990878239617605772),(1300,16711680064),(1301,127005875388591),(1302,999908531435061383),(1303,15348254055017117622289),(1304,103363288014900),(1305,38387453493357689035989028),(1306,139105000005820),(1307,2064508),(1308,2039991),(1309,118761551593524),(1310,140200685879348),(1311,124807187562548),(1312,140204511650014),(1313,124805576818740),(1315,1040457422434017446),(1316,99135754568056224505733137),(1317,67102135271651103778979985),(1318,936845489248206983),(1319,1107986125392363572),(1320,136353737252998),(1321,140202833797267),(1323,9408956496205822722100),(1324,8117414159882394960005),(1325,1148539963052490914),(1326,1148544911525945506),(1327,792725353370058887),(1328,106114684649634),(1329,125909249663177),(1330,1139536612759576738),(1331,1135011021691519029),(1332,9076811514592278274198),(1333,118761551110277),(1334,14497013908),(1335,9408947485158747242658),(1336,1950094376940470304),(1337,17114259508),(1338,1130533264211607716),(1339,1148553159339507874),(1340,118211795779636),(1341,968371786755506323),(1342,118208037281844),(1343,4685909893919564873760),(1344,12987079838376621506589),(1345,58488607987598038720321357927275659296),(1346,1148557007630123060),(1347,227057674731582),(1348,4685909895569302077472),(1349,123159665344608),(1350,8449613206687674122437),(1351,13208337187766832390185),(1353,9335169512216416821431),(1354,136354408882380),(1355,7674638254518985359493),(1356,1396163716931985415),(1357,140200686092464),(1358,68916889244802979571408948),(1359,8117535783463565893684),(1361,9150580475938649784477),(1362,136353871487108),(1363,210015244132399),(1364,1720444882952527919),(1365,129756332163183),(1366,1148557008100319415),(1367,4575283472122610548780),(1368,65289410579971019784634500),(1369,9076798001594171465878),(1370,1148557009845133495),(1371,972888030967939205),(1372,1144037465621446861),(1373,1711436584052072507),(1374,9933299847),(1375,33249260523575288963399721),(1376,140203236393136),(1377,968378385771675814),(1378,210015244607582),(1379,14905446628855839596585),(1380,140203236507841),(1381,841831266642862133021270769670),(1382,15238595941778422620192),(1383,99135754568063921825587208),(1384,108312969494662),(1386,1607818055877165076),(1387,1000352269719158940293994381341),(1388,1108012517094449353),(1389,968378385771446324),(1390,89464347903048400192700433),(1391,986407079945412756),(1392,1148557009711014095),(1393,140204712624301),(1394,140204712501300),(1395,113811265822860),(1396,127008023109777),(1397,17281931519695260432695030251784413201),(1398,1148536115432800413),(1399,32947139744651717431099436),(1400,4095636594410358423596),(1401,76471494859125663271723153),(1402,314468809833471633321831620652),(1403,127008761110703),(1405,257520848090887012944982867976),(1406,38386973864488879211905053),(1407,9408947493957323702462),(1408,972895730502393991),(1409,4685896368825488080928),(1410,38387453493361539474243616),(1411,1139547059999326365),(1412,1139540462862303419),(1413,9150557956290641444996),(1414,31133566412661804285370376),(1416,1031444175731146949),(1417,8523368657784785150088),(1418,136354073288905),(1419,8412688192242478907524),(1420,8412688192242478899252),(1421,113809185407112),(1422,139103590383803),(1423,117658213851164),(1424,9335083936125573103778),(1425,255046176163273525740431646761),(1426,68916815471344631649206420),(1427,2941239),(1428,125907840344228),(1429,563003284097843229),(1430,14942434715138039472204),(1431,140202833797265),(1432,1121517267924459668),(1433,4685936917165254303791),(1435,12987070831177568362525),(1436,106115355779234),(1437,117661972529180),(1438,2040023),(1439,9297978721614351212598),(1440,4685909895568496771104),(1441,1108004270018969747),(1442,11438233373679492194322),(1443,986391683024453772),(1444,972891882211819653),(1445,13023869716791220813832),(1446,2576123542324171682469133957726216),(1447,4685968444013859799072),(1448,69823398966405338145874054),(1449,8117490733720443977873),(1450,1148555360443285679),(1451,140204712829133),(1452,114360954527884),(1454,7859114711802325475380),(1455,792713258406576263),(1456,1135030266232430748),(1457,13134644787616005333065),(1458,37782658542155949306093600),(1459,1396172513696210991),(1460,13209264929842041118727),(1461,38388006895682650913603616),(1462,936845489248256133),(1463,9187478468785342161058),(1464,881501563393400291938766487556),(1465,563009331411722276),(1466,118760745771060),(1467,9408978992213727133853),(1468,16711950519),(1469,139105000005852),(1470,1035941177416278153),(1471,125907840303268),(1472,125907840344240),(1473,17114800353),(1474,38388006895683748747452445),(1475,139102986404013),(1476,7969952775289143271476),(1477,118756987674676),(1478,38387121307833780555612201),(1479,51509735027125421779812903406557872132),(1480,75264118746180302954217619),(1481,4612122919271846354961),(1482,14496702599),(1484,14496727175),(1487,7674638263315883761800),(1488,125909249400884),(1490,129757876101284),(1491,17114579127),(1492,86321730297989),(1493,129757876101316),(1494,12618036868861838041110),(1495,732917933985560745725237952520),(1498,7121298999747663904913),(1499,8449622214436684669076),(1500,15200585535083281694728),(1501,12544240884268099248148),(1502,8191327264458080379030),(1503,14497276052),(1504,17114579119),(1505,9076694401207132921908),(1506,1031427680103465012),(1507,17114521813),(1508,1387155418501259293),(1509,257520848017014461657402974216),(1510,127008023109798),(1511,8449626707038175264821),(1512,257511175503508768520681955336),(1513,17114341545),(1514,824245053539123347),(1515,1031445275242299525),(1516,125908377215123),(1517,17114456254),(1518,9335178530960543547549),(1519,140204713099439),(1521,108202661339699891323461673),(1522,1108004270019043478),(1523,136904298381460),(1524,118210050556051),(1525,129756130836625),(1526,92918800089233),(1527,118761551667348),(1528,140202632405182),(1530,13023838200941087367185),(1531,15680200877151237996552),(1532,2924897),(1533,1950114167545733140),(1534,1148541614534877319),(1535,140204712845519),(1536,986405426919800972),(1537,1108012516826079367),(1538,1108004270018715783),(1539,112711687086220),(1540,2040009),(1541,14093884482798926438455),(1542,14564368470),(1544,139102718173341),(1545,139102651064477),(1546,869298093988085922),(1547,1387177410411536413),(1548,1013431976714764493),(1550,4612122919274464018492),(1551,118207835955252),(1554,9408965512754483560623),(1555,1396185707835744278),(1556,2695489),(1557,140204712960188),(1558,923334691171475592),(1559,11806353092076257116189),(1560,609136020754362200885793718406),(1561,120960709206068),(1562,14430052487),(1563,262470492295739760873408970758),(1564,140204712960220),(1565,1148524020133838998),(1566,17114456239),(1568,16711852215),(1569,122060287959223),(1570,68916741666347340694462600),(1571,125909249401001),(1572,11806479192865823432736),(1573,4612122919273994256444),(1574,9408636703796895031348),(1575,842257802781163667),(1576,1040453574210543766),(1577,8117490716677812420753),(1579,8449478073406662443060),(1580,945885326617180352030345601092),(1581,114358941220999),(1582,136903760986196),(1583,12987079838376689000521),(1584,77078097834468499038855368),(1585,118209782268051),(1587,76473265944715673285705885),(1588,136349979156614),(1589,1878069770600489020),(1590,959351393092788276),(1591,923317647600320647),(1592,1013428677843796103),(1593,9335178522162974015650),(1594,1711436584051974189),(1595,15053020599040051159118),(1596,9408979023552426246306),(1597,74961665921338909268279441),(1598,1878069770264682541),(1599,96718751479049957876768785),(1600,563003286044024861),(1601,1540340480276619286),(1603,140204712763580),(1604,1139534415213010996),(1605,139103724937380),(1606,140204712976574),(1607,8449626715836416032917),(1608,1860047126223708198),(1609,136903493189684),(1610,1720444884026662999),(1611,12986944727637813633041),(1612,2040021),(1613,17114800341),(1614,1589817401732931613),(1615,1000287590675154025591028842518),(1616,14905446628856175190060),(1617,842270996920696979),(1619,1071983717189468310),(1621,120960574455894),(1622,127008023060627),(1623,1108012517093662759),(1624,89466045341294594000994340),(1625,954875284611965093),(1626,972894078214660149),(1627,139101979811997),(1628,136903559987286),(1629,140200686092433),(1630,31133566489232894025056278),(1631,1148538315932745878),(1632,1396163716931960851),(1633,118761685409844),(1634,123709353427077),(1636,140202833805513),(1637,1720444883154165807),(1638,1000352269719158943043713048608),(1639,76473265962750964663812252),(1641,4611978784842451255318),(1642,102266460979345),(1643,968384430870790289),(1644,14610298741271156154444),(1645,1648378493358686257),(1646,96718751479049958212427805),(1647,1387155418836803613),(1648,1711537191580508205),(1649,12986944728737727979552),(1650,3657725147760045242221036917539506038908461064),(1652,1108016365720846471),(1653,1108003718115508390),(1654,118210252169382),(1655,38387195256937462955900969),(1656,140204511649982),(1657,118761551216787),(1658,118761685704840),(1659,14497013896),(1660,14429618312),(1661,15089914069593136472110),(1662,17114456257),(1663,309517049676330112222369390638),(1665,238048428613670),(1666,135802303840308),(1667,99135754568056224639950865),(1668,15237479035876024066086),(1669,9408979001009820156061),(1670,972863841242325125),(1671,1387177409069359124),(1672,14130701413602044862537),(1673,38387453524891685003911241),(1674,12987079838376689066064),(1675,118761551274134),(1676,126457260597391),(1677,1720444883556900943),(1678,32947139744644019507281964),(1679,262462935513112367475948830724),(1680,1711436585125765173),(1681,118781573940590636859867214),(1682,1950163646374445088),(1685,124825428261896389149515817),(1686,1787976884513071108),(1688,127008962355252),(1689,1711436584656052269),(1690,93091014645392451370721300),(1691,11363649248705133256724),(1692,127007486189734),(1693,1148524020133937302),(1694,4612122919274396909628),(1695,7305658333200229924999),(1696,140203236565190),(1697,243207025671061508),(1698,14020088496555383365692),(1699,1639370194458026028),(1700,140203236565158),(1701,1072094460589134904923127193636),(1702,981897982156128310),(1706,12986944719391476154397),(1707,9408979010358152020020),(1708,140200551743650),(1709,14905446628856040955950),(1710,58035486799474759088373812),(1711,792729751416569992),(1713,12986944724889437282336),(1714,76472675441733133644497041),(1715,1032474032692810695355735900166),(1716,2398355985198288732180),(1717,11806488200064071442464),(1718,1108007568621101203),(1719,120960574890132),(1720,16644235396),(1721,136354543165644),(1722,136350784438409),(1723,140204377366732),(1724,1139516819939541044),(1725,76774980764688875527520398),(1726,38385793119740276307656724),(1727,7674683293264038183045),(1728,783716505988866100),(1729,1126020867820282043),(1730,9113723013288842002484),(1731,14905446628856040898589),(1732,1148531717184864401),(1733,1720444880805027879),(1734,74961592098329422049026198),(1735,1117023562760503398),(1736,14430101705),(1737,8265145769249046364316),(1738,563000535318700052),(1740,4612122919274396745760),(1741,2576140873485644109581607389052981),(1742,37782510945680963177775136),(1743,1117016417277452492),(1744,17114456127),(1745,860256254814593053),(1746,37782068079683264107937804),(1747,120960574849076),(1751,1139547060267884750),(1752,842263300809064500),(1755,16980418723),(1756,136902083592256),(1757,62871780490838325389918353),(1758,314467903544966805623409025044),(1760,963883583378350223),(1761,837764099563708551),(1762,16644579516),(1763,139104865493175),(1764,1116978476005171285),(1765,136352931922057),(1768,76473265994265715688210594),(1770,999903581216817175),(1771,959381083329708167),(1772,74961518311344329976946836),(1773,13134568225872583925796),(1774,129756332417199),(1776,8191178622027722571918),(1778,1873533183275270192),(1779,62568368002913901759381548),(1782,1116972981668618372),(1783,122060220833975),(1784,9408979010358152020125),(1785,139102516748445),(1787,972859992817410181),(1788,1117016417143218380),(1789,846763051541749900),(1790,124807321936022),(1795,999912929481638033),(1796,7637807827212045525128),(1797,1139547059999383758),(1800,959381083329691793),(1803,11806208965891655467037),(1804,3099219652963989602310),(1806,120960776315037),(1812,14295826504)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753348,get4 s2753348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x169a133c8ad10c1 0xc54351429383b2 0xc92186c0e109fa 0x27ec1c7880f068a) (w 0x32e4336830d10c6 0x215c3f0822904ce 0x218402788210f02 0x20843f0875c8453)) (q (w 0x13e11487c5009e 0x2f3a114c2ab13ad 0xe641cd84030102 0xecc51d8bd9034a) (w 0x4fa0d2c4d10b3e 0x694037840300aa 0x2bfa02ac3b309a2 0x7646c7406f8c3a))) (q (q (w 0x37744c341a583a2 0x87e10f838884cf 0x24640af801f0581 0x229c64a415f9176) (w 0xc3631387fa8583 0x13da020c0410d29 0x22c573432188ce 0xf1c2594325989a)) (q (w 0xff21c0c63706fb 0x48409b438f8022 0xc1c6be439980ce 0xeae01e8aca8737) (w 0x4a631d81290965 0xece1a981dd059d 0x14bc21b8433063d 0x10063158aca863f)))) (q (q (q (w 0x177c48d8c251325 0x193c66f442d88ee 0x21045d688608867 0x12862a287c088ef) (w 0x2782265c84f0dc9 0x5242b2883b0896 0x13de0c2818d029a 0x25e03d807d012d)) (q (w 0x145e2f087ef0b69 0x27642a2c63314ed 0x17843f785171c16 0x16dc2c987408a2f) (w 0xc322c9cbbb0746 0xb3a2d6c5bd11d6 0xd4c44688a71b16 0x189e0328bd08bcb))) (q (q (w 0xfec1f980190081 0x10659f880c8033 0x272443d84fb1381 0x37244e043fb8b46) (w 0x2192314c5a31392 0x197e42a864f8906 0x5e2130c19304c1 0x64c2bc431f863e)) (q (w 0x241de8b7e8ccb 0x116622c89ee877b 0x1a063d984830f69 0x105620684150a59) (w 0x11e030804707ed 0x2efa26ac4d51991 0xc32296c0fd0976 0x3e45df46958432))))) (q (q (q (q (w 0x1dae26388688d47 0x2efa351c04f0d46 0x13c07c86a30982 0x330c25f883a8d47) (w 0x2cf443447738982 0x13c35187730f03 0xb1631282c48d47 0xc323b9c2a10619)) (q (w 0x1e0402747938386 0x13040908c708f6b 0x1a8e02786a30f6a 0x1ed607a83290595) (w 0x1f1607482ab058d 0x20723f0c87f1561 0xd5456d47e5898a 0x70448483c486ab))) (q (q (w 0x2044a3892918ae 0x1ad61f686b5098a 0x3fe0cf80f501fd 0x6ec1658135127d) (w 0x19920cfc7ef182a 0x3545f687b908ce 0x1d5c3ce873f1776 0x67c17b87990cb2)) (q (w 0x159c106885109fa 0x70c6ba8218833f 0x67c2a041c38b66 0x35e451b419f823a) (w 0x70c436819f0fde 0x2cf442080ff0f9a 0x83402782a10d6a 0x2a3a07fc6a30ace)))) (q (q (q (w 0x330c41d419f964e 0x19c20e1c4c5186a 0x14d423d85db1556 0x29c146818d0142) (w 0x20ec07481370106 0xcac4dc831b10fa 0xc9c3f783570386 0x6142ac81588107)) (q (w 0x20c00580ab031a 0x4743cb8357114e 0x26e418d83270cb2 0x28dc19487cd0a06) (w 0x2e3f782f70656 0x1ee40c984671319 0x20e2818cf900e6 0x24845ba40a181f2))) (q (q (w 0x1f3400580a11082 0xbdc1958329146e 0x1a8c027886d1b8a 0x13145df400b81fe) (w 0x2ae0918a4e8143 0x1f3405080831081 0x20e07c82f70652 0x20c050ca3119f1)) (q (w 0x20e07c86a3009e 0x20c51b832b0141 0x12ba041c04f01f2 0x1fbc42089211212) (w 0x235a050c83b0242 0x284106c3a308ce 0x35407484fd0326 0x1ed468282cb0f9a)))))) (q (q (q (q (q (w 0x13c29688510d46 0x13b427e84bc8143 0x16f41d184288433 0xc6c0e188408637) (w 0x214418680a1034e 0x2c02780830a5a 0x2863dc86a301fe 0x21042de83a31491)) (q (w 0x19643ce87250386 0x28417b832b146e 0x214410c830d0f72 0x163402780830a5a) (w 0x28635180ff0016 0x63436085350415 0x29c62c831716c6 0x1e9c242876506ae))) (q (q (w 0x31ac40b879d0e46 0x1f341aa82510cb2 0xca419389b9146e 0x1fbc43a82f70656) (w 0x305218bc3a30b7a 0x1d9426f4327854a 0x29441d43298e7e 0x33e406180e90657)) (q (w 0xe0422e83f700b6 0x2104552887107a6 0x26d21aac04f0386 0x150c18186130332) (w 0x1b84364871d06aa 0x19542e685cf0816 0x19d433985350bda 0x2cc43a8377146e)))) (q (q (q (w 0x1e743ab8c5f0e46 0x268414c822d0652 0xc9c1128bb5068a 0xc5c4c087a70fde) (w 0x86418685bd154a 0x70c42083a30b1a 0x14b442886a30142 0x3fc43e800b0106)) (q (w 0x2cf43f789f9009e 0x16b4438400b809e 0x28f2041c92f0b6e 0x13c0058b3d0fde) (w 0x4f402684ae8017 0x238a026c6330242 0x28651b88bf0a2e 0x20a026c04d009d))) (q (q (w 0xb2c162886d034e 0x11cc3e04083978a 0xa0403286968167 0x1c4c3548083061a) (w 0x119c64b875f0eae 0x13ec55e87b9032e 0x158409088290142 0x130443484bb10a2)) (q (w 0x2c027804d1242 0x31345cf8a0e8017 0x5444bf404d93fa 0x28602a886c8107) (w 0xd5a07fca3910a1 0x86600687af140e 0xc32036c06d0619 0x343ae429997a6))))) (q (q (q (q (w 0xc5e0ec86da8607 0x13a193c1af0635 0xd562418329967a 0x1d8407189310461) (w 0x8c639c8dbd0dea 0x2e42098c51f0261 0xe0626389c9022e 0x10a659e8c9906c1)) (q (w 0x8e421382750631 0x171c499877705c6 0xc345f18b230c06 0x212447885b7079a) (w 0x203417783ed0e2e 0x326442689c11472 0xddc59e804f0852 0x9d61aa800d0432))) (q (q (w 0x18442f583450481 0x6c29e85ed0cea 0xa8462e88471a26 0x194c1ed86451446) (w 0x270442485b704ea 0x132a120c2ef06aa 0xc0436b85c9050a 0x1ddc085806300ca)) (q (w 0x2f8c65e876d1646 0x6bc0ec85b7079a 0x90418685c70ba2 0x9d410c83770b1a) (w 0x28e440689c1109a 0x9061aa832905de 0xd44670894f0ca9 0x25d43cb86eb0b9a)))) (q (q (q (w 0x76469582b31a26 0x14f447981fd0b76 0xa840068a608567 0x211c159830d188e) (w 0x23cc30e88551446 0xca412088490c7e 0x270413a821905de 0x32641aa8a39101a)) (q (w 0x9d607b828e8483 0xa3e18a85030cb9 0x3a10ac2150619 0x1f82150c5230a22) (w 0xace26284a3195a 0x157420e86211481 0xbbe4e4886885c7 0x3d453e83991075))) (q (q (w 0x1b9a18cc11d1752 0xe0c1c4834904f6 0x93a194cd6b19f6 0x1304444429b8536) (w 0x32601080c886ab 0x563a981950029 0x18bc3e681910f71 0xa9c033804b05ba)) (q (w 0x201447f43db8236 0x14241ed81370882 0xd6e08d855306b6 0x104c20c8b790f81) (w 0x68c07c80e9081e 0x130426689d887b7 0xd9c5d7442789ae 0xa9c4c789c7034e))))))) (q (q (q (q (q (q (w 0xf6c2138a6c8853 0xd9a1adc37706b6 0xf6e1538049138e 0xac1b384971101) (w 0x2f541ed883b038a 0x68c08d8be711b6 0x7161ad80f506ee 0x7cc3db81910f8d)) (q (w 0xac24b8a4f1b02 0x68c07c813700e6 0xd6e08d81c506ee 0x4dc1ed8bd50ea5) (w 0x266a213c1a301ea 0x46c43484418c5e 0x1dac54544bd838a 0x3f40748015172a))) (q (q (w 0x1f1c0c887b7097a 0x46c0e28377084e 0x131c58f442786b6 0x7cc00a8b950f9a) (w 0x71407a80e90f7a 0x1f3200ac19506b6 0x109c00a8441032a 0x29c27b435b8236)) (q (w 0x2d743dc83db06da 0xddc0d182a70976 0x4ec09b8197038a 0x46c21380150882) (w 0x31ea1edc35b14e6 0xd6c1ed87b90632 0x109c0cb80150882 0x5d200ac11b038a)))) (q (q (q (w 0x24d2076c14901da 0x335405d41c588fa 0xe640c381670296 0x2ea439a8067014a) (w 0x59e08e87d304d6 0x31ba18cca750cd1 0x157c6a680670126 0x4745d4435b9322)) (q (w 0xf6c0a4873487b7 0x1f4c1ad878702e6 0x26442af8d4d0126 0x134c608416782ce) (w 0x59e0b387bb102e 0x68e0d182411075 0x10642098c990f81 0x1fa21adc1a3081e))) (q (q (w 0x1f021edc633023a 0x10641ad881b167a 0x68e0d18413081e 0xf821adc6511b05) (w 0x112c270440f8abe 0x109e31a867c8833 0x139a220cdb71641 0x18cc4c1440d881a)) (q (w 0x12f6268859e8897 0x2d52117c4c1045d 0xce4579436386c6 0x135e3198c608997) (w 0x347226fc0071afd 0xc243ef44e18b86 0x13de2dd8d2a89cf 0x2bba284c5c51189))))) (q (q (q (q (w 0x2e44f445178b86 0x57e06e815e8a3f 0x275a00ec5b90039 0x1c192452d9142) (w 0x99e3308266800f 0xc32192c28115d5 0xa5c1864295852a 0x6f60de830c852f)) (q (w 0xc320ddc1bb0619 0xa2c18642a38546 0xa26144830c8517 0xc3203dc07b0619) (w 0x1dc18640818102 0x1d603a830c80ef 0xc32034c0690619 0x704186407180e2))) (q (q (w 0x7960f2830c8383 0xc320f3c1e70619 0x7bc18641e983d2 0x7b60f6830c83df) (w 0xc320dfc1bf0619 0x84c18641eb83d6 0x846108830c8427 0x7da10bc2170619)) (q (w 0x7f40fc41f783fa 0x7360fe81cc83f3 0x91c0e5c1fd0395 0x100a0fec5990b3a) (w 0xc3626282478102 0x347a201c26503ed 0xa9c466454180c2 0x156618788a88aa7)))) (q (q (q (w 0x33aa2cec081042d 0x1d406245b38c76 0x68a03ac08d052a 0xa8c208429583d6) (w 0x21d44e4886e8823 0x15dc29f8c768b87 0x90441245c98af2 0xa5c34a45eb9392)) (q (w 0xa5c145822a8c5f 0x19760d784c88ca3 0x267a330c7ef015d 0x15062de89d10a82) (w 0x1cc421f8b070cc1 0x1ee407087cd01aa 0x21ec2de81af15ba 0x21c40eb88170612))) (q (q (w 0xc1436a854103aa 0x38c43a80db05f2 0xde4315848506f2 0x102423183d28c57) (w 0xe8c3ed871f0c56 0x15040ea87230b7a 0x36c17c83050daa 0x11c1bc80e310ea)) (q (w 0xe8c43a82f90a82 0xde407180db0b7a 0x1ce2023c7230daa 0x6bc15c86f10cb6) (w 0x2484023c65d008e 0x13044348c0d10a2 0x2c046344409809e 0x2042628123027a)))))) (q (q (q (q (q (w 0xc26883ea8c57 0x1976040840487d7 0x68a250c54b0941 0x26009800f0012) (w 0x202a007c0310395 0x4e4078815175a 0x68a330c0771989 0x68a024ccf70092)) (q (w 0x39c0d1466580da 0x48c502876711c2 0x1a5e036881c8cfb 0x1a8e0f5812f05ad) (w 0x68a354c07b027d 0x44c0d146b581d6 0x53c62741138232 0x1c0c69684708233))) (q (q (w 0x11c62b08aac829f 0xf761ee81ef0b5d 0x1272364c1c103fd 0x1b409f449d877e) (w 0x12ac68c818c8dab 0x67e0cf885e8db7 0x1942335c66b0395 0x1bd62d98217055a)) (q (w 0x29e238ec3af12d9 0x7041654735877e 0x69c108473981f2 0x9140e7475383a2) (w 0x14402b8211017e 0xc23f806b0546 0xaac3c982c680d7 0x1dc0a040bf9632)))) (q (q (q (w 0x1a540fd8214848b 0x134c241884683f7 0x245c10b475d8c8a 0x8aa3b0c2d705ba) (w 0xdbc15682d703ca 0xabc14a436f9012 0x68a3b2c8d311a2 0x6340a4814b1b86)) (q (w 0x4540d1476b8312 0x1e4c4c7411f823e 0x1d763ae88688edb 0x85a3d7c07b026d) (w 0x1bc3d247b583da 0x328416747a5868a 0x1a45af47b784f6 0x1d863b082148f77))) (q (q (w 0x19ca038c1eb00e2 0x16421a7c34f0be2 0x174450185d10366 0x112440045918626) (w 0x1ef63b989488893 0x30921acc63306b1 0x321c3318987085e 0xf72331c6470bbe)) (q (w 0x6ec34a43dd8bf2 0x79e0f3804b0456 0xd8c33d85f903f1 0x33b40918d3b0c46) (w 0x1c521b1c63306be 0x17646e889010882 0x1f1e04087e48cf7 0xa7a33dca650cf5))))) (q (q (q (q (w 0x1434004429f83d2 0xf7c3f3450d8a3a 0x1f4e5c38a5a8a3b 0xe3a3efc1e11595) (w 0x1e4c2d0438f8bb2 0x15345fe8c308fc3 0x11d40d147e58c66 0x26bc12f44758fa2)) (q (w 0x2212fc5f91582 0x8be117835509ae 0x161a0f3c1e70425 0x142c0044355899a) (w 0xd54506858308de 0x28540044355899a 0x11be25a85ab0fba 0x285450f81310011))) (q (q (w 0x179c0df859a8263 0x135e03b81a2896b 0x161e157850b80da 0x250a2f3c1bb136d) (w 0x179a097c1eb025e 0x3543d74335866a 0x1ebe3ae88568bcf 0x1f4606d84930031)) (q (w 0x223f4c1bb1b01 0xce42a247ef985a 0x35418f47f39236 0x10dc635849505ee) (w 0xc7e27d88d5073a 0xa2c0f384d70d29 0x1f1407a8d811b62 0x2b8428644d78f26)))) (q (q (q (w 0x2a4004450d98f2 0x1fde326850e8feb 0x1436319854d0a19 0x223f4c7e9141d) (w 0x191c5ff8991085a 0x14543e9442d8c66 0x342c5bb80090aae 0x3624004451597fe)) (q (w 0x6ec31747d39062 0x148632385208c5f 0x15e10a805703f5 0x20418683b70565) (w 0xc3652381ef07b2 0x16ca3fcc7151871 0xaca3fdc1ed1136 0x20426281a10742))) (q (q (w 0xf642fc892d07ba 0x142c32887b48343 0x329c16c811506d2 0x4562fc81ed1136) (w 0x1074159c4790011 0x1534520862104be 0xb8c004425f8a8e 0x2216cc5f9072e)) (q (w 0xb8e5ff8663072e 0x323c11582a9058d 0x162c6988793053e 0x7a410b4369801a) (w 0x27dc16c43978516 0x34fa16cc7730bf2 0xf940f780690256 0x4ae3c38b5280d3)))))))) (q (q (q (q (q (q (q (w 0x68a1d0c11d1bed 0x24c5d4828d14be 0x1263b38048851b 0xf762ad814d0c81) (w 0x22921f2c35f0725 0x48c440441d898a 0x198e0308c368c83 0x100e6a485710805)) (q (w 0x1ed61f783091bc9 0x19623feca5308e9 0x138432a48018602 0xb8c3008986900b) (w 0x1a92300c6331856 0x176c004864d0aae 0x17e4271840307fa 0x155e184896e87fb))) (q (q (w 0x52406280730345 0x27423d8cd5014a 0x1bdc0c68a4b0312 0x1f4a404c11b0fa6) (w 0x1cc3f7480b8236 0x6040b84007800e 0x16618480588303 0xd8a1d8c3b10395)) (q (w 0x144400443639602 0x346451683e88a23 0x203e049841087d3 0x1a94037829f0b95) (w 0x34822e5c00d0bf2 0x97a10ec21d0a2e 0x3ec0d1425f801a 0x12ec07e8bee9037)))) (q (q (q (w 0xeb604083ac9043 0x142c1fc83c70251 0x318c285412980b6 0x4da412c1ed0dea) (w 0x1fd406148318246 0x1ec15187f5985a 0x1c160068704907f 0x1fd4422c4730011)) (q (w 0x2644427c2a3185a 0x20640b387b090af 0x68c079883082cf 0x1a8c16d82af0a16) (w 0x52428540f38c76 0x4a441846a382ea 0x215e03d88568f63 0x6fc14d84370b41))) (q (q (w 0x12d4633429b8bba 0x216e0a5845890b3 0x157c0b48c070011 0xdb405387e3030a) (w 0x264409689930672 0x157c6f04169801a 0x4b423980a90e8e 0xca463b485d801a)) (q (w 0x219629f856b10c7 0x118c2b683290815 0x3c18c456d8a72 0x5e43108437049a) (w 0x198c1fc400f8cd2 0x316c3c3424d87e6 0xc66049847b16a6 0x10dc4c9878702f1))))) (q (q (q (q (w 0x162c5d58af7019a 0x2eaa066c00d0bbe 0x322c2ec80cd1966 0x15b41be824c819b) (w 0x48c31d85350a72 0x33638a80cc86fb 0x2462d85290255 0x21740b4899100a6)) (q (w 0x81a029c00d019a 0x2922095c06103b6 0xc6400444378922 0x344c8885d02d2) (w 0x5a4294800882d3 0x13820b4c99110ba 0x130a18cc57b0f2a 0x1daa248c62b0c76))) (q (q (w 0x3404580911ab2 0xe04285881c8987 0x1e8c23082828703 0xd3429f88cb1666) (w 0xe0c47685b08507 0x94c6814529869a 0x17cc33b87a30f5a 0x1722129c34d0a7e)) (q (w 0x1b04596845f132e 0xd346b48cfb1ab6 0x4422f9cd7d060a 0x162c42c4621890e) (w 0x1bf2315c00d0bb2 0xecc01f804517ee 0xe8c2518621007f 0xb4410786f8808b)))) (q (q (q (w 0xd3432983a3008a 0x114315886c808b 0x1ae43bf81df10e2 0x9441298c770e06) (w 0x13e459e88750be6 0x1722022c4ed09de 0x1b046a5845f0ebe 0x83e17c830519f6)) (q (w 0x1eb43e885691551 0x1bf436e82d50e4e 0x1f6c1d981dd007e 0xad4107825318ee) (w 0x128c02284930a52 0x13bc27c8b3d10ea 0x215c3dc403f869a 0x150c1414045832e))) (q (q (w 0x2c4c22e8b4083bb 0x1b0459681dd10e2 0x2041a688751ab6 0x13a42544283860a) (w 0x311458a803302ee 0xc345898247078a 0x5de040863707b2 0x1a844ad87530579)) (q (w 0x1e8c3d682730dba 0x77c6ad8b2d0cee 0xc140bb88710a86 0x21d46be8d6905ee) (w 0x21c2123c081069a 0xbe40bb828303be 0x2104123852905ee 0x128c022803f1242)))))) (q (q (q (q (q (w 0x13bc27c8b3d091e 0x1fcc3e0403f89da 0xfc43e8bff1322 0xfe0068b3d102e) (w 0x5de091834501e5 0x17b42a187fb10e1 0x1b04596845f1196 0x21d44d583051ab6)) (q (w 0x7ac37a42479ad2 0x14d409487b118d2 0x1c44392875b0aee 0x119c13c83870e1a) (w 0x340bb81690f72 0xb4600688248507 0x21f40bb8283048d 0x13e459e803f0a2a))) (q (q (w 0x1f42123c00d09de 0x5a439287b908ce 0x21d467d83830e1a 0x117c2f788ca861b) (w 0xa0c18643b38a7e 0x21c41d98c77048e 0x145443e817705a2 0x3459e8875007e)) (q (w 0xa0e3118668848f 0x7ac63486a31061 0x264c2f082830b66 0x48c079836d06ce) (w 0x91c42040f3801a 0x1fd43dc4247967a 0x1244123407f80fe 0xfe01f8b3d008a)))) (q (q (q (w 0x2c54139827900fd 0x17f4438407f9322 0x246c2db8993047a 0x264443687c10bbe) (w 0x343198c3917fe 0x2cb422f8b40847b 0x35a41828d5b0d82 0x91e1a688751afa)) (q (w 0x91c29482b5041d 0x336c538420f90ea 0x91e2bb88cb0ebe 0x1174233883f0f71) (w 0xe1c2f28708861b 0x142c42787b904f2 0xc34123853504d6 0x1c0c3c4899103be))) (q (q (w 0x13bc251820f04a6 0xd34022887509f2 0x13b401f823d10fa 0x13b4079420f902e) (w 0x14a46be420f841e 0x1dec0ee85c0847b 0x13e42778cfb0d82 0x8f417c830510ea)) (q (w 0x1fc1c341dd8946 0x17045b3888d0e12 0x77412987030ef2 0x205c216887d069a) (w 0x11443a84f909de 0x341078841007e 0x2cf410788410922 0x31e45ab8150807f))))) (q (q (q (q (w 0x2bc203fc00d0c66 0x304c42841dd84ae 0x317431e420f807e 0x83c316803f0946) (w 0x83e2518c0c807f 0x142c6be8cf5102d 0x3540ca830701d6 0x21f4107849b048f)) (q (w 0x1c2a107c7cd00fe 0x83c428425382be 0x3ac0b681a2841f 0x1f3427e820e84af) (w 0xfe59e803f09da 0x3872107cbc710a1 0x124625183d9981a 0x214428187cd09da))) (q (q (w 0xfe01f887b09f6 0xb6a1c0c4c70701 0x341b3822b055a 0xfc481838085b7) (w 0x138c20687c0807f 0x214424887cc8703 0x6bc56a8994881b 0xec621e83b08953)) (q (w 0x1f2221ec0f70f95 0x157c54644c781ee 0x10f425484c70a2b 0x12e4598839d01aa) (w 0x344e4830916de 0x106c49d88548973 0x12e44e080ff0082 0x13ec281840d18ba)))) (q (q (q (w 0xfc27684a30ca6 0x1036006842c8083 0xebe1d783b11651 0x310c40b81d912b9) (w 0x65403f887d0a2a 0xc1c1ce84a910da 0x21c443d8c130f9a 0x253424c80d504ae)) (q (w 0x128c4288c0d1956 0xec6020803f09da 0x10b655e8ba90345 0x35425184090275) (w 0xce40e54409823a 0x17645d5800f0072 0x21ec204886d1916 0x68a007c0d5091e))) (q (q (w 0x47419cc679156e 0x3540078cad098a 0x1f34020803f09da 0x205a204c3b109fa) (w 0xc843dc88e700a6 0x1d5c3d3843110ca 0xe44e283c10e16 0x17645d581a710fa)) (q (w 0x21b42c58c8b1872 0xfc276884106f2 0x123c020887b10ea 0x10241d884fd0f9a) (w 0x131408e88dc80a7 0x14e43880530813 0x9ac0a48c531529 0x47455e8ba90346))))))) (q (q (q (q (q (q (w 0x13b42dd83250f72 0x14c27e87cd007e 0xc961d8849301aa 0x3541928921177d) (w 0x1c4c43143258946 0xc844be875f0796 0x10c623380650b76 0x21943868725086d)) (q (w 0x21d40b487b90862 0x14c2dd84fd0f9a 0xde44368c3910fa 0x13b401f83250762) (w 0x366a218c04110f6 0xd341498d7d1ad2 0x13e42778431102e 0x30e443e80530b76))) (q (q (w 0xc941d8837910da 0x10443d84ed007e 0x7641a689748863 0x1ee40b48817086f) (w 0x21f421881970ad6 0x13b41bc886d1872 0x1f34020887b007e 0xc9402983b109fa)) (q (w 0x16945fd87768863 0x236419444938b72 0x17bc2a18c771a6e 0x2e3424984f909de) (w 0x5a43dc81970502 0xebc43683a9102e 0x364458a80090bbe 0x103443e8991023a)))) (q (q (q (w 0xc9421888411242 0x21d401f84ed0946 0x13f43e6804110f6 0xfe59e80530762) (w 0xb5c25a81e505b5 0x186c28740419bfa 0xd0c159805394d2 0x153c3f3811d0b02)) (q (w 0x1ec40742b38982 0xfc1598868864b 0x221a1cb3d09da 0xebe49c81070dd2) (w 0xeba1bfc27306fd 0x13b41d7c4c10a9e 0xec601f8b3d10d2 0x2cf401f854f10d1))) (q (q (w 0x160424087b8881b 0x37bc40b84f50322 0x130443a84ed081a 0x141c428803f10d2) (w 0xd0c3e683b110f6 0x151c2254343967a 0x20cc23e84790012 0x13041a1887d0afe)) (q (w 0x13b401f8b3d10d2 0xcbc1ab889e807f 0x1cdc05e4343801a 0xa246af40bd9a32) (w 0x171c495801c8513 0x103622484b28763 0x5244e9851f02e5 0x300a077c00d01de))))) (q (q (q (q (w 0x3457644318c6e 0x1b643938ce48893 0x253434b86b488f3 0x128c4288c0d1956) (w 0x11f627687bd1b92 0x12645888aa517c9 0x13f44288c0d129a 0xcc445a86490f9a)) (q (w 0x128c48085d916f6 0x21c2240c82909da 0x35412b839d13e2 0x3034655894d0932) (w 0x124e27684a310a2 0x2f9425684e90f81 0x13f41a187cc895b 0x11f4240886d0926))) (q (q (w 0xfc41484ed10f6 0xf643e6434390d2 0xd0c27d850310a2 0xd0e27684a310d2) (w 0x21ec283846f10a1 0xd0c01f8829006a 0x1f342608130807f 0xfe59e8343007e)) (q (w 0x592098c0ef0345 0x118c23386df0112 0x263429c853f0d86 0xc544a986070f42) (w 0x149428980088113 0xc0418986e282cb 0xf6657387c08687 0x1fe5ff8e0b00fd)))) (q (q (q (w 0x2acc43d85350c0d 0x4b631d812d1526 0x1e8422f87130ad9 0xc2432c898d135a) (w 0x12141cf851688fb 0x235444784950caa 0x124e39480088903 0x280225cc55d17e1)) (q (w 0x3411544c79a32 0xd5e00683568457 0xc72277c00d1375 0x344c3431d801a) (w 0x143e0068a6e89f3 0x2a12209c00d0825 0x345ae4513801a 0x147e0068b388a2f))) (q (q (w 0x31ca294c00d14b9 0x346264539801a 0x15760068c668a8f 0x355a2b4c00d1829) (w 0x341b3456b801a 0x15fe0068d8086cf 0x17a22c0c00d13f5 0x3452545a5801a)) (q (w 0x17060068b768b67 0x16222e4c00d1ac9 0x344d14589801a 0x2be00680ae8bbf) (w 0x1e422f0c00d0fc5 0x346ac45e9801a 0x18860068a648be7 0x3352315c00d14b5)))))) (q (q (q (q (q (w 0x345e1462d801a 0x198e006886a8c7b 0x151205cc00d0171 0x341334545801a) (w 0x19de006890884cf 0x13234bc00d1be1 0x342da404d801a 0x10a600684288b6b)) (q (w 0x135a351c00d0ed5 0x3408a44d7801a 0x1ad600687e8822b 0x20d2286c00d0a19) (w 0x3437a46b9801a 0x194600686508dbf 0xd620f3c00d03cd 0x3433d4359801a))) (q (q (w 0xdbe006836e8cf7 0xa32171c00d05c5 0x341ee428d801a 0x1806006860087bb) (w 0x21f2006c00d1011 0x3440d146e98892 0x2c944a682568deb 0x131e263818c84af)) (q (w 0x4fc5df80eb0a15 0x3ec24e4711823a 0xbcc3b381a2893b 0x15e23b5c4c5023a) (w 0x1c144144779993a 0x128c60687108eff 0x2c2c5b08b7c8e23 0x12745f78cab0272)))) (q (q (q (w 0x7415d886d01aa 0x1e84350811d0e22 0x1dfc43d831512a6 0x1f342518851181a) (w 0x1e1e438881710d2 0xfc403d82610f71 0x7841e885a90d2a 0x1cfc62f84951596)) (q (w 0x1e743ab876f034e 0xc544a98c6b12a2 0xfc3b9877f10f6 0x1f34070882910ea) (w 0xf2c44e426190d2 0xe941cf8b690b52 0x1dbc3798743092a 0x38434c8bc90df2))) (q (q (w 0x182c136838c874b 0x333c20a842f0c2a 0xe3631085d91202 0xbdc1c6831510f5) (w 0x7642dd886d074a 0x1e1c24782610462 0x1f3443a803f0cda 0x21c440b88291082)) (q (w 0xe365e3887c84c3 0xa6441443f184c2 0xc54615887a8533 0x16ec43683a505ee) (w 0x38414c83a903b2 0x98443e83f110a2 0x1f3443a803f10e2 0x63a130c8171082))))) (q (q (q (q (w 0x8ac0a98357152a 0x142c2ee85db0162 0x168401e81e900f6 0x30dc109869509c6) (w 0x121c242886d073a 0x2eec24a8c5f034e 0x1c4442880e112a2 0x1e7c39f875b023a)) (q (w 0x21ec18a89530f3a 0x1dcc16c887d0efe 0x20a43e68875007e 0x382c12b40b190d2) (w 0x111a0c7c4a3181a 0xe040c781e987be 0x128c4288c0d0f1e 0x95e1bc886c8427))) (q (q (w 0x84c24780e10cf6 0x84e41488410f9a 0x5b41c0849d0de9 0x25c214cc4a3181a) (w 0x1f3414c886d035e 0x214216cc87b10d2 0x21ec16c837993d6 0x1f3413080b10426)) (q (w 0x1dcc1c940b19082 0x92452f421386ba 0x299c1a087b903f2 0x21ec29a838b1726) (w 0x84c2c084c70a3e 0xd7428c8ced055a 0xcba0fcc1230f9a 0x3545df42139c16)))) (q (q (q (w 0x254c3d086a1057e 0xc542518c0d10d2 0x21b40d7821310f6 0x128c606829917ca) (w 0x1624168863b0f9a 0x84e091886903f2 0x2e9443681af12a1 0x21ec17b824b0486)) (q (w 0x214407085810e0e 0x7e416885890426 0xfc43480b10246 0x2142058c8290f9a) (w 0xd443d846f0ee2 0xe6a01ac8290162 0x37400040b1832a 0x2234058800181ae))) (q (q (w 0x33744ae870903c2 0x128c03f887d069a 0x2c63e68195060e 0x21d406ec4f50719) (w 0x2c443d41f9832a 0x1512058c7cd03f2 0x21f42ec85a1037e 0xc1c34c870b19ba)) (q (w 0x2eec4368495073a 0x210466f86f30e86 0x2c442880e1007e 0xe920fcc7cd006a) (w 0x1f5c0fc81d90b76 0x21d401f80b110a2 0xd43e683071082 0x1a840008d0e83f3))))))))) (q (q (q (q (q (q (q (q (w 0x25643d081e10dba 0x6183834d0cb2 0x13041d78a151b5d 0x153450d87e483c3) (w 0x78443d800110fa 0xd43e6803f0946 0x21c40fc88690982 0x1454254886c8003)) (q (w 0x126406a839d048e 0x1fc150887d1956 0x30343e68035060e 0x22cc56141f98946) (w 0x1f345c28729068a 0x14d42578051180a 0x30345f281f910f6 0x37bc31d81230946))) (q (q (w 0x21c4000881705be 0x163a028c869071a 0x196c3ab84631506 0x1d0446a88d7137a) (w 0x2eec1d185b70366 0x21dc1e041b38b26 0x6fc34a85a100ee 0x1041b68367052e)) (q (w 0x1c2c2b641bf8bb2 0x1a643bc857318be 0x3840ca8307193a 0x6fc0d9886c83f3) (w 0x214443888410ca6 0x7c04441b390fa 0x21ec6d28951046a 0x21d443e81f90366)))) (q (q (q (w 0x21440708195060e 0x18ec09184711082 0x21a401f8001102e 0x7e3e68051006a) (w 0x7c044c9eb10f5 0x7e3e6805110a2 0x32d4397405183c2 0x1b0c0b081430a9e)) (q (w 0xc1c01f86590f42 0x3843dc81910982 0x21ec2be87cd10a2 0x48c01a86a900a2) (w 0x7c2608001102e 0x2f34394818e8427 0x74408e84bb0532 0x21f411e895d10a2))) (q (q (w 0x27da11ac6370946 0x2144041834506fe 0x8d403f85f9191a 0x21a40ca801f060e) (w 0x21ea041c0350f9a 0x21a40ca887501ba 0xd404187d70f9a 0x20c16888168107)) (q (w 0x11440c740dd803e 0x37bc14c84af0e52 0x21f40fc88510976 0xd44208875007e) (w 0x7c31b88690f9a 0x20c40b812301ba 0x1fe407082568107 0x1f34041807f10a2))))) (q (q (q (q (w 0x7e06e801f1082 0x210443a803f08f9 0xd406e87cd032a 0xe3400f887b10d2) (w 0x1f3400f887b06f2 0x84c31b88de803f 0x15f400f407f803e 0x214402880888107)) (q (w 0x1f3400088170106 0xebc28e8dae8003 0x2142028c001003e 0x86c40b80830866) (w 0x168c01a807f0f9a 0xd6028887b0002 0x401a825f10f9 0x7e3e38001803e))) (q (q (w 0x21b41d88d911c15 0xd640b800100aa 0x13946c98dd505a5 0x19243758b7b111a) (w 0x2c54137826d1792 0x18442758b8105ee 0x18842ec84410c32 0x21440708dbd10da)) (q (w 0x20a400087cd006a 0x7c40b887110fa 0x1545e48850806b 0x743d0886d0d42) (w 0xd443d831512a6 0x21c400087cd102e 0x7643e8869003e 0x14643b580cf177d)))) (q (q (q (w 0x20a400084c5003a 0xd61ac8440803b 0x2ca438e802b0395 0x12e42a487c10dde) (w 0x217c16983450212 0x21ec60b86eb111a 0x3841d4886d006a 0xd8c40b8bc710a2)) (q (w 0x1f34414801f003a 0x764388001098a 0x128c058823d10a1 0x21f43e68195060e) (w 0x178c14b8612803f 0x1b7c0f282db0c16 0x18ec6c8811d0102 0x6540968000806b))) (q (q (w 0x1e433540518f9a 0x8ca03fc71d1652 0x30bc1c482e50cb2 0x1e8412c8ddb02c2) (w 0x24c432d869f0e16 0x1bc437989190d42 0x6bc2dc8d350dd6 0x2144070807f10da)) (q (w 0x1f0420f803500a2 0x205c31d8729162a 0xfc08e8d91003e 0xc1c4388001098a) (w 0x7420e87cd032a 0x420488690002 0x61a000c001050e 0x4740a484b31a32)))))) (q (q (q (q (q (w 0x33e44eb850a803b 0x31a200fc61f023a 0xd643a80d50756 0x4fc09d80e70a15) (w 0x2a94285896280a3 0x21b2028c051022e 0xbdc2e785690536 0x200432a8c750a86)) (q (w 0x1e7c33989a10cb2 0x1dcc39d8743114e 0x346c4648c5e8107 0x119c4ce86748113) (w 0x1ec00e87b90a6a 0xd467c801f0a16 0x22425d88510106 0x210400087bd10f6))) (q (q (w 0x312a041c03f10e2 0x1ee429a80b188ce 0x7c285807b003a 0x1e7439f803519f2) (w 0xd141c582f70cb2 0x12ec42887730106 0x43de887b0112 0x7e01f88711082)) (q (w 0x21f2028c0510001 0x1dcc028801f0d72 0x103200fc8290002 0x28d454a87c10c36) (w 0x32dc4c886210bb2 0x4ac20040838662 0x1b6432c82b50686 0x1bf446a888f0902)))) (q (q (q (w 0x1c82067c5bb0df2 0x2cb41cf8a491922 0x224a06ec5bb0cde 0x119c06e8afb1a8e) (w 0x363206ec5bb00ca 0x14d435140e1952a 0xe2c17b832d135a 0x1ee40cc82a51752)) (q (w 0x1a3c362877d01ba 0xd141a882210dca 0x11340ef80cf10be 0x56c43a81d90462) (w 0x20a4382887b0112 0x1ee417b80b08257 0x2a5428f828d0716 0x131c15682af0a6a))) (q (q (w 0x205c1ae851919da 0x474382887b0256 0x20a44208871007e 0x12ec428801f0002) (w 0x4ae07b8bbe8163 0x2a5444a841f0ba9 0x3740cc86db0a6a 0x1b9434786c50efa)) (q (w 0x217c1a283510442 0x11340ef8089019e 0xfc08e808310f6 0x21b40ec815b10ea) (w 0x21c409588510462 0x2c433e8817003e 0x1ba442088290002 0x1f7a00fc0011052))))) (q (q (q (q (w 0xd344ad83b30b62 0x20c42db81288163 0x2c1c06a886d0abe 0x18ec07981b3037e) (w 0x235439280b1102e 0x1d7c3ab87590dba 0x1144c8830d0af2 0x21c443a803f0946)) (q (w 0x214400f887d1082 0x33e08e80010976 0x14d4418801d0a15 0x229c39f8675006a) (w 0x1e5c3ce863b02ee 0x1f6432c8089102e 0x128c067887b0612 0x7c4208001007e))) (q (q (w 0x12ec428887110fa 0x2a5420f8a08819f 0x8ac05381870a6a 0x69c08c81490996) (w 0x81c41d827304f6 0x16c03380730412 0x325c4d081370f72 0x1b643ad87ad006a)) (q (w 0x1b742f785f111aa 0xa4c37c86fd0dfe 0x40ec834d12b6 0xfc43a887d023a) (w 0x20bc6b340358b76 0x1d7c3ab83d10796 0xa040cb8c9712f6 0x3762dd806508ce)))) (q (q (q (w 0x401a8169102d 0xfc43a80dd0f72 0x8240308400806b 0xdec2bd81d50dc6) (w 0xd3c1be86750692 0x1a84453873f0e4a 0x1e5c3ce87130dae 0x205c06d80e30f42)) (q (w 0x365423e86590112 0xd443d83090fb2 0x12ec42880cf0b76 0x210443a803f0946) (w 0x226438887d003e 0x2c2067c12b0001 0x1d7c3ab86dd11aa 0x1144c8830d0af2))) (q (q (w 0x19f440b87d910f6 0xfc25180cf10a2 0x2c6420800110ea 0x474071c63b1395) (w 0x3dc43d841b102e 0x3ce43880011826 0x365440b80d501c5 0xd443d811d0fb2)) (q (w 0x22405880f310a2 0x21c401f84a310fa 0x1f0201ac01f1082 0x2ffc4c88bdf0b4a) (w 0xc244c540898c66 0x32fc3dd80bc8163 0x1bdc328884f0986 0x31ac3ab40bd8ac2))))))) (q (q (q (q (q (q (w 0xc2405e87b9192e 0x74285808910f6 0xfc08e85610dee 0x18cc00f88410002) (w 0x2f625d8851006a 0x38e55e8ba91075 0x365406e80d50f72 0x1bdc00e808910f6)) (q (w 0x21d401f811d0ac2 0x18cc42088710002 0x12ec428801d806a 0x365205ec01f017a) (w 0x142c43d813901aa 0x158437b8d6d0112 0x18cc000803f023a 0x2f401a801f0113))) (q (q (w 0xd61078034817b 0xd400f801d0179 0x1fc436401d90d2 0x214433b8dbd1616) (w 0x2adc06a80f701ce 0x19f440b887d023a 0x1314000887100a2 0x16e43e7401f803a)) (q (w 0x2a54531886d035e 0x52453d85330c4a 0x19e409c883b00b6 0x364455b801f12aa) (w 0x205c0ec887d023a 0x131402880010cfa 0x197200fc871003a 0xd6262846b07aa)))) (q (q (q (w 0x4742588c69089d 0x7c00e84c50002 0xf846348bbe803b 0x1304159890b0a96) (w 0x85a00ec001003a 0x7e09a8c6903de 0x5c40c3809d1529 0xa7c18e822b16a2)) (q (w 0x4640a48a7b0c4a 0x4dc285806d00f6 0x20a43b9801f0c6e 0x474000801d00a2) (w 0x2a9c02186ce803f 0x229c1c38c2712b6 0x1d7c3aa87130dba 0xc1417c830d0af2))) (q (q (w 0x11411a899100a3 0x21f41a687d910f6 0x443a803f0946 0x205c420801f0b46) (w 0x12ec428801d05a2 0x2760588c9680ff 0x36541f786f90b61 0x1ee419287d3068a)) (q (w 0x15844bf887b013a 0xfc251807f0bf2 0x2104434801f0002 0x214400e82d1102e) (w 0x14411a407f8976 0x1f6443d8729008a 0x21f41a680cf10a2 0x443a803f0946))))) (q (q (q (q (w 0x210400f86370b46 0x22400e82d1102e 0x474434801f00fe 0x6bc18d87b8803f) (w 0x20c3e0886d15d2 0x740008cb71322 0x7743394045823a 0x14fc36c87ad0406)) (q (w 0x16c44ba86fd0dba 0x16840d382bd0f1a 0x196440086550b9a 0x113448c888f063e) (w 0xb3c657867280a3 0x162c02886f90f4e 0x47407040518b46 0x1384596889280ff))) (q (q (w 0xd44372807f083e 0x138c028834506a6 0x194233832710da 0x7431b88750946) (w 0x214400088691082 0xfc43d801f089a 0x2446348b4680a3 0x1fc05c83570862)) (q (w 0x37ea041ca950f82 0x4d45ac80e3063a 0x20c616847b0126 0x22608e8ae9054a) (w 0x162c3838af70639 0x2740288816813b 0x2243dc832710da 0x7425d8851008a)))) (q (q (q (w 0x21f400f88691082 0x2142044c0010892 0x1160008c13008a 0x1ca42488be51545) (w 0xc740c0409d8c6e 0x19c5ac80c118d2 0x3144616847b0126 0x47457482a50106)) (q (w 0x20c02887b88107 0x19f440b8045013a 0x4224887d0112 0x7c4348841003a) (w 0x3c24a4045823a 0x2eac6a5839d0e8a 0x176440b81a710fa 0x1c540668c8b0ff2))) (q (q (w 0x7401f84a310da 0x194c0228829003e 0x3e0008c1310a2 0x210400f84a3008d) (w 0x2144007804790d2 0x11441480011826 0x47425d809c801f 0x1584201868680a3)) (q (w 0xb3410d887d01c6 0x474000801d0b46 0x8041fa40839052 0xf1c1ce845d049a) (w 0x220c25985a10c32 0x16cc26e814d0bba 0x9cc43a8a950f82 0x2242ed8bea8113)))))) (q (q (q (q (q (w 0x14d4338408984e6 0x183c14e85ed0bc2 0x1fc2ed847b0c32 0x317c04487b5068a) (w 0x138c06d811d0c6e 0xfbc3d387570e46 0x26fc3dc8083102e 0x20a46ca80d50612)) (q (w 0x144428803f10d2 0x1fe00e887b0002 0x21f42b083710019 0x1ee4041881700fe) (w 0x36544df886d01aa 0xc240288851008e 0x114414800f10f6 0x210400e8001007e))) (q (q (w 0x242a006c01f10d2 0x415987e707be 0x72000c00d003a 0x2032000c0010812) (w 0x4845f2400d9472 0x16ac409400f8826 0x21ca00ec7e7143a 0x200fc8150436)) (q (w 0xc741c54001967a 0x2d5c6bb8696807f 0x11e2e088be808b 0x108c5668a81043d) (w 0x24643ad870b0aee 0xd2415d86eb0de6 0x112028c3071356 0x11546e040458a4e)))) (q (q (q (w 0x3ec6b8407f92d2 0x73a041c13f0282 0x76450b40898476 0x2c63bf887a813b) (w 0x97422289ed0a11 0x1d6c23b84a70912 0x1e7c44588a70582 0x210428189530f2e)) (q (w 0x4430887d0a7a 0x30624580e4817b 0x102c11b86af057e 0x195c33a8d1b15ea) (w 0x1d3c350888f0f56 0x21d423b87510e92 0x33600088610a7a 0xe5c34a831d14b1))) (q (q (w 0x13c427f80cd10e2 0x5c247887d09da 0x4dc08d88171ae2 0x243405e87cd01ee) (w 0x11dc3c240cd8ee6 0x33432c87971116 0x210409b8d71002e 0x21f400088610a7a)) (q (w 0x243405e87cd01ee 0xcb444340cd8ee6 0x5244e9849f02e6 0x33c2768c1c819f) (w 0x142c03d87b908ce 0x14f442080f7019a 0x1f3443e800110c2 0x3363b9890d017a))))) (q (q (q (q (w 0x33406dc48310a1 0x1ae2066c00110c2 0x22e404140dd8ee6 0x39624180e190a2) (w 0x334073c3ed0102 0x2c4414800110c2 0x3ce04e8816819b 0x214445c8d170f99)) (q (w 0x21f4241853d1726 0x21f2094c00110c2 0x4ae29a853d1592 0x1d5432b84250631) (w 0x1132096c7970dd6 0x11142848af109fe 0x222c1608489094e 0x1fac1a98351025a))) (q (q (w 0x16ec5d380f2826b 0x4ac43e8871079a 0x443085350a7a 0x4d634e813481e7) (w 0x3dc09b811b102e 0x2f424187cd10a2 0x4430884110fa 0x140c0c989ac82c3)) (q (w 0xc0c15287cd0f72 0x3cc0b08169921a 0xa941f241619082 0x5dc68387b882ef) (w 0x2743a688170e4e 0x21041e685bb08ee 0x2ee204ec00110c2 0x6061e685bb1a12)))) (q (q (q (w 0x147c01f81f110e2 0x11643dc814b08ce 0x49416b80e303a2 0x4d440b811b06ba) (w 0x120c3e6885101ee 0x58402d887d017a 0x2104000886101e6 0x2742948870817b)) (q (w 0x210407980bd121a 0x2afc0508850813b 0x1f3440b827313d6 0x2741818ba7121a) (w 0x19fc2f6812b10e2 0x14f443e853506ca 0x4a2050c00110c2 0x1f403c87b91ae2))) (q (q (w 0x4430848301c2 0x28404e816907da 0x35c4679883a813b 0x20c17980790143) (w 0x2c404e80cc8107 0x294409b409d9052 0x3362858136817b 0x4dc285807b019d)) (q (w 0x140c42887cd01ee 0x1ee2067c4ed09f6 0x15bc23382bb0bce 0x1e843cf86a10eb6) (w 0x243443e853d0cb2 0x443088410ee6 0x27408480b1019e 0x1ec05e40b19052)))))))) (q (q (q (q (q (q (w 0x39443040bd8f72 0x2c404083ed0002 0x38638085c88163 0x3961e685bb033d) (w 0x19d406582e70f4d 0x102c57a86c10d7a 0x16ec27b8bb881e7 0x4a62338065079a)) (q (w 0x15ec32b820b09c1 0x1a8444788a70bca 0xfe439587230e42 0x2b3c079412b894a) (w 0x1bc413e82770e4e 0x194095879512c2 0x14f42338d3d1726 0xd4c2848a328257))) (q (q (w 0x6946968975035a 0x21d421f85fb0e62 0x21c400088610a7a 0x7f404f8b10826b) (w 0x61204fc58b17ae 0x68c58880a5029a 0x1fc09a8bd703fa 0x214407b85670212)) (q (w 0x4430887d0906 0x586438858b102e 0x82c32b85d1074d 0x229c2f287270f42) (w 0x1e5437586f10d42 0x21d4252816110da 0x218429e8841102e 0x4b20b0c87d0002)))) (q (q (q (w 0x13dc07281df06a2 0x82c0cd41698a7a 0x1b7435088a70572 0x63e32c87a10f2e) (w 0x12c5eb8131013d 0x16f409a85af10da 0x3dc0b488710212 0x2184420848310a2)) (q (w 0x3bc0b0404b8002 0x17f4025812b0f72 0xb3443a807f007e 0x13c42b3816910e2) (w 0x4dc276866309fe 0x21ec28187cd01ee 0x21f424188510e0a 0x443081091082))) (q (q (w 0x74c21f80f28097 0x2e44ba822d1bb2 0x3dc025834506ae 0x13c427f85030f9a) (w 0x21ec29e887509da 0x21f424188510e0a 0x14f40c7800110c2 0x434085887510fa)) (q (w 0x4430870510f6 0x1ee409488708097 0x2434152809f8a52 0x443088410096) (w 0xf342dd897c8097 0x20a46e3887a8173 0x3ce233818081df 0x7440f887b910e2))))) (q (q (q (q (w 0x198c16b803f01c6 0x4dc02d835d024a 0x140c42887cd01ee 0x205c07784ed09f6) (w 0x2c442088290096 0x4430809d0212 0x4ae2dd8d08807f 0x74409584890a11)) (q (w 0x317c1a2846305ae 0x19d4338825d1a2a 0x1e5c3cf88a70eb6 0x14f4077803f0cb2) (w 0x2184420810910fa 0x2c402588170002 0x3ca01fc829013a 0x33c43dc887100ca))) (q (q (w 0xd7c0bb862303a2 0x205c01f8d3b1876 0x443088410096 0x2c404e81091052) (w 0x276445c8082807f 0x443083ed0906 0x36c26880828097 0xfe025803e8107)) (q (w 0x264025cd710d45 0x10fc2b28dd90f82 0x21f443a834515ea 0x8c1fa409982f2) (w 0x6b415e83c908be 0x1a8439286c100c6 0x1eb43d481d305fe 0x1fac33a89750216)))) (q (q (q (w 0x13b427884ff0132 0xc4c180853d10ea 0xc543e680f708b6 0x2104241885105ee) (w 0x4430887d0ace 0x345409387548047 0x2d3a04cc53d08ce 0x2640cc83ff15e2)) (q (w 0x21c41a986e50d8e 0x210443a869d0fd6 0x17d204cc87d0a7a 0x119c0948d151192) (w 0x1bec44b409d8a7a 0x5f406740b19996 0x116c1868d1509da 0x214418a87cd01ee))) (q (q (w 0xd1433a87ab0eb6 0xbdc41487730716 0x1dfc43d853d007e 0x218443e88410906) (w 0x10fc04e40cf8002 0x38c2b487b91bb2 0x214407b89d30cc6 0x15a2079c8410906)) (q (w 0x1ee41528ae70122 0x3cc0b2843f013a 0x26437381090f16 0xc4c01180b10f9a) (w 0x1c1443d83150602 0x20a443a848310a2 0x21f4420803f05ee 0x8e067800110c2)))))) (q (q (q (q (w 0xe2c152885b0a3d 0x1f341ae811b05ae 0x8c40b80ef062a 0x8e01f82f71052) (w 0x21ec4ec8cfd0871 0xfc17b88290002 0x32ec04f40998046 0x3742ef88171536)) (q (w 0x8c04c83150f9a 0x20a400088611082 0xcaa011c03f05ee 0x25540c680eb01f6) (w 0x21840418022807f 0xc1c58140238002 0xd3429e8083832a 0x65c4d283208133))) (q (q (w 0xadc35583f4813b 0xf3454386eb0e42 0x233c4ad409f869a 0xfcc0dc872a819f) (w 0x674368877b0b7e 0x21c42d783c7019e 0x163410881a7013e 0x117424f839d0786)) (q (w 0x27f41ba82650116 0x38411382510512 0xa8c2e4832500f6 0xb3429e809d0f72) (w 0x42c0848483069a 0x3dc293869b021a 0x2643e6887b13b2 0x21842b388751082)))) (q (q (q (w 0x21f401183770002 0x1ee44cb8320813b 0x274c22d850b109e 0xd3429e809d05ee) (w 0x21ec4ec80f70a4e 0x218442080990f9a 0x27643e80230002 0x25c11181cb1915)) (q (w 0x4dc29385c91752 0x2fd4190409f81ee 0x25dc438809f0f72 0x42404c87cd013a) (w 0x218429e88410d36 0x276443e8023069a 0x20a04ec00110f6 0x37cc3e64083869a))) (w 0x21ec4ec809d0106 0x218443e853d0046 0x838002 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1761333),(3,77077064573568603063885876),(4,14631420108),(5,77078171432251272691630132),(6,136903425425462),(7,9076770979996004139140),(8,127008962437172),(9,846820508001935232743575568406),(10,100609676443681),(12,1012734087889932559898323886098),(13,948327659004351385512732008535),(14,8486515703683816808648),(15,623991299749646355789112582185),(17,136345951928373),(19,62871669742819887648219278),(20,123709488275657),(22,118760477474949),(26,118211393167400),(31,614085362838490045345988526225),(32,76473634920138340954193960),(34,1148557009845133469),(35,1148557007965839517),(36,972881985398816914),(37,9150584964142362501252),(38,9408776312635759067188),(39,1753174),(40,21103644608692306594161502335782854676),(41,8302021240249377857686),(42,15369674953),(43,8486398590298805567528),(44,130870831952070099880812585),(52,1040449721154461736),(53,564565947324636809682494070824),(54,9195020328),(55,1148548762098712766),(56,9076703408405582241832),(58,936843839980740648),(59,9195003944),(61,9731907624),(63,76775054650754259249250454),(64,13490004008),(65,9372062950328271036469),(68,9371981942714147045429),(75,9335079439119793856599),(76,38386973832963681350492189),(80,1117011469138968708),(85,1108003718115483700),(87,76473081477279882985767057),(88,4685909891718528229417),(89,1117012568382734481),(91,106690655276233193636855816),(92,2089328377956710272180613495914504),(94,9150544409752932515856),(95,65289853472966674903105576),(96,10182994588036621312004),(100,3099219652964123844614),(101,1270064574820999191),(102,82473305391144),(104,69823915677937673894011027),(109,16644735063),(113,9150292208174740160657),(114,3800421132488084480041),(115,136352931438632),(116,10000425012),(118,990895282651815988),(120,117107988783156),(122,10537312308),(124,10000310324),(126,14295408692),(127,14228578388),(128,972894630990553221),(129,117108525670452),(130,117107988668468),(131,1139534415481471191),(137,1237124),(138,140203236188200),(140,842259452048605331),(143,12282159236),(146,117110270566547),(148,31133418915280304348667921),(149,15237474523479363887142),(150,8356662271034228943523474229805097),(151,968374534258720808),(162,13208364209366676987945),(167,4426842216587482886860787930887940305932615684),(168,1148554259388358860),(175,126032730542822310992363525),(178,121510330744989),(179,8117387133884368863248),(182,127008090284167),(183,139100167577652),(191,9408969986661927780404),(193,117653516058676),(197,1148539962515472529),(208,1148544913002537000),(209,9798992004),(218,1387164214124322821),(219,10773132750418941878293),(221,95118829191208),(222,95118829854760),(224,90718635196456),(225,1117010918577831988),(226,1139541562978214089),(227,125905692565556),(228,125905155432500),(229,774709854475821097),(230,1026915284114505769),(235,262460819782225059435908317188),(240,139104865755351),(241,1648386740299874350),(242,100617059360808),(243,6862981519123384008744),(244,127008090284239),(245,100616522227752),(246,127005875298344),(247,127004801294376),(249,702640713217089569),(251,819750800901324841),(253,8486322019207656554536),(255,117110270623796),(262,250093207781356225952315768849),(266,91270472073256),(267,96768164429864),(268,1581108),(270,940872212478506147679471886389),(272,1769972931565568044),(276,707147614802567220),(277,12483674284),(279,1148544363917926600),(285,139653413183653),(287,62871669594184056575164548),(288,2040001),(290,118757189001256),(297,97018510872071210799415301),(298,7708187255893969360900892949749789),(301,7261414630130764430353781572075593),(303,140203236532439),(307,9335047911177784369204),(308,1139542110049198132),(309,122060555919507),(312,30528955906382802373124125),(314,15101239453),(321,1139540462862303411),(322,32038895664264827462058000),(325,11879702568),(327,14020088505352818434077),(328,628941247698933842576762085512),(330,824250550828695592),(332,1117019716550582485),(335,1108012517094187048),(337,11879456808),(339,12282388532),(340,12550823988),(341,12013690932),(344,4401597358545123315739618771132478),(353,103366039732276),(354,124807187431476),(355,97867541938228),(356,846774597487591476),(357,103365100077108),(360,127008022913064),(362,19647332212727234408218646),(363,104465886920854),(365,1107986125325435030),(369,9408979023553499947060),(371,15385156547615750807578),(374,9335083923479846879284),(375,15503982688),(377,14497161351),(390,74961444303641619443818536),(392,15101231188),(395,2109625638609076444636702149255176),(397,30528955996465789567008785),(400,12986944728737325260817),(401,139100906020916),(404,1012731670886960647221872500768),(409,103915459944500),(410,1139511322648936488),(411,139100905775156),(412,65289927264451517373120658),(413,623988277804234892915739033653),(414,1135012671898484789),(426,15101313237),(429,120960977658043),(432,138552828133500),(435,12819292332),(436,74357461333502624379863080),(437,41875083675052245073436103541651505288),(439,1148518521837371432),(455,76473339781261803480842292),(456,7084369465202650300469),(458,140202431127709),(459,127005338173480),(460,118207433285767),(464,972895726945312901),(470,972894631259349032),(473,38387195238936259928244256),(478,1031444175261040773),(482,68916741666347340694356100),(487,12617996332615961337863),(489,6653437518339196800118881595760708),(492,9150566957440702750860),(493,17114521798),(494,9408825852231861542964),(497,1121513418089037878),(499,963883583378350214),(500,8486502186286791057598),(501,8486466161338129383557),(509,1135034113918247005),(510,631419243951203861272698716201),(511,3579060206902842753046),(513,9408879935012694573097),(516,15503909065),(517,1837526928123871308),(519,118761685901447),(520,923317647600320552),(523,1148556458747240655),(524,136354408931537),(526,17114521801),(528,1878058225996800077),(530,14021110831814080708685),(531,17114554551),(532,732915817147882304060835307528),(533,126034501605920164077404172),(534,707147614802559121),(538,123709756710964),(539,4685936917165254303785),(541,122055858176063),(542,1035945022283628572),(545,871608923411475773052359835680),(549,9408875425917187055816),(550,563000534513328169),(553,9298185948227756982471),(555,1076479072627450006),(562,309515538777373061912037949457),(564,3800421132487614603286),(566,65289632116567778966773893),(570,1031448024156020882),(571,103372308125991632708026390),(572,578520902354251256326222122609544324784136),(582,227052842434582),(585,9076770979995937505430),(587,135800693096500),(592,1117016417613045964),(598,74962477587087004634669206),(602,1139536614974136360),(603,1148536116775346377),(606,14295834757),(607,16711950551),(609,9408839363030877872269),(612,15385039467770273931300),(618,17114603721),(619,125904617898024),(623,936850986806395013),(625,127008962699471),(627,801709458786361405),(631,103915527053364),(635,15237474523479364001833),(636,139100905914420),(642,139103590449316),(646,140204712927447),(647,1148553159809417388),(648,1139532216055480524),(649,140204712845364),(651,959364588843016244),(653,15089999660526313381934),(656,1148557008301170740),(661,1108012517295775942),(662,628931575443754630663082508435),(663,1135030266232471708),(668,1139548159443722414),(672,402911936754039419737690518745167115206660),(673,38387490413869084560539692),(675,1148515222295814196),(680,140202833805519),(681,117110606323764),(683,563000535318700068),(684,314474552489432276284576555037),(686,9335115471767049961629),(693,1148557008100360244),(696,140203236565127),(701,1387177408263987241),(703,95668518756404),(706,123709957972125),(707,100617327550504),(712,563007134804385837),(714,309516445619311720526128717865),(718,110512731111464),(719,118761551634565),(723,4685968447862754230310),(726,69823804979414295523401801),(727,130857387475110),(730,17114456236),(737,876646),(739,3984960646211910934569),(740,9335043388883103547537),(741,77078097838970447452274728),(745,4575283477618826264620),(747,19647332212729982784610326),(756,1040453574210543748),(757,16710942784),(761,17114325164),(762,14094960859603549274190),(763,136901949841555),(768,1148557008570081332),(769,31133566489232894494957609),(770,76169411036720840517574803),(771,4612122919271846379549),(772,936860884424425617),(774,8523413693781125963953),(787,257513593465923039463133675537),(788,1040448072624906333),(789,140202632208556),(790,12483698833),(791,95116883034152),(798,1107994922022248500),(800,1108003718585311284),(807,139652339056725),(808,12483698728),(815,139652339761278),(816,123709353402408),(818,80273543823400),(827,968384434159108228),(832,117661972430864),(833,631424986976031819071848169606),(834,2150175605558518093901743446671404),(836,243207025469734916),(837,176480005619772),(838,227053312335910),(840,222652312633348),(841,3318039),(842,96768030212136),(844,229252201357332),(845,4685909891719199383574),(848,3547445),(850,1148555359436914878),(851,3481873),(854,3252501),(856,3186967),(858,1148513573027610664),(859,139104060145843),(861,3318043),(862,3350811),(863,2629917),(864,32039854985043497118449708),(865,3547421),(868,959367334869762088),(874,118757323235368),(875,3547433),(878,3547447),(880,1769972933713313868),(886,29319919505397767626555414),(891,1148539963320803478),(896,5152286701149666042906178862850184),(897,1824016129241759820),(905,3547457),(906,9335092958719869878472),(907,1139547610292060360),(908,116561118158912),(909,8302030245798761529416),(916,1108005919353659542),(918,1013428127953821748),(921,100615448461398),(922,1031442526463107124),(923,1035942826683719814),(924,103363018915880),(926,1878051627853185044),(931,936843840786145422),(933,3449175),(937,792708303892570149),(941,3514721),(942,15033172055),(944,9076622334266440745000),(945,1878060425221546052),(946,1148518520360828968),(947,14496743557),(948,37781330218940160975093792),(950,1031424929914322984),(960,15034146912),(962,1022576859608056048778349821956),(969,125905154768936),(970,1387164214594281513),(972,229256563753020),(973,68916741616795097188433972),(978,631423777755140872549398274111),(983,15034138720),(987,1000349247404609903721594560550),(989,792713258406567976),(992,136354073264332),(994,11007057972),(1002,136351724003460),(1006,123709756735701),(1008,1062975419294580776),(1011,15101255878),(1013,572008833883758614),(1014,1139536614907257008),(1015,8043708254428163350664),(1016,64382531621706973752041524),(1019,140202833830045),(1022,1148543814162112713),(1023,140204712886445),(1025,8227810860160369786912),(1026,940872212478515153778006933548),(1029,9408758316381741752465),(1033,8486484173537817460935),(1037,117107988775046),(1040,118211795853364),(1051,2398346974700163596320),(1052,103366039478324),(1053,136349240836228),(1058,119860794851473),(1063,981871040161447976),(1084,1032479775533247790653549084724),(1090,3416421),(1093,3383639),(1094,3383607),(1095,3416445),(1096,37782916796576829731733536),(1102,3911092592480805240836),(1105,1148539965267435670),(1106,17114530007),(1107,3383679),(1112,968391031362986036),(1115,954848891298914397),(1116,14563311688),(1118,2892061),(1119,140204712886460),(1120,120960776314932),(1121,38388006841624609830600733),(1123,2892097),(1129,140200014921878),(1130,3416405),(1139,1720444882952658999),(1140,257520848017045989605989679112),(1143,135802303709236),(1145,2089209),(1146,972894631259349149),(1147,1950128462002315302),(1150,16711876791),(1151,136349441753140),(1154,139098758209588),(1155,117110606028852),(1157,1117016417478754461),(1159,29319587432472646057697300),(1160,139102516387892),(1161,1139529467276009620),(1162,37782658519626953905217568),(1164,3416373),(1167,14564270166),(1168,14563328072),(1169,11806353092076122742801),(1170,139100503121972),(1171,125906363392052),(1175,15385052987366054633508),(1176,3383655),(1179,1139532766281162906),(1181,17114800344),(1182,140202833805520),(1186,1139534415280119956),(1191,314474553005990655443782287404),(1194,972888030498160785),(1195,118760745910417),(1196,38388006873149807557795878),(1197,1396185707835744294),(1198,4685765761687045324832),(1199,4612068860134003310621),(1202,257511175503540295367743766536),(1205,17046683732),(1209,12987070831176427577376),(1210,572008833883758630),(1211,38387195238940657437827113),(1212,2892105),(1213,257520848017045989606123896840),(1220,3449129),(1222,4612122918174146920480),(1224,139102919516317),(1228,76774980764688875326193806),(1229,1107986123714625588),(1235,29319919527907518889558048),(1236,4611978786491584512032),(1238,4612122919274463854624),(1239,15973613741),(1240,38386973832963681350393873),(1243,103366375276596),(1247,29319845655362830996938769),(1248,14227914836),(1249,139103590695076),(1251,97868145918004),(1252,2040039),(1254,1031448573777313925),(1255,38388006873149807557795872),(1256,89464237222577360865640456),(1257,990909028627619987),(1258,9335160511064878538899),(1260,16644751572),(1261,1148553160883421371),(1262,122105418783589787157012497),(1263,29319845686888028522807328),(1264,936835043887792261),(1265,16712122581),(1266,17047396478),(1267,16711868599),(1274,13208332683068834390054),(1278,114360954527880),(1279,38387453520386983515840553),(1284,63473212927221098099327446317978206252),(1285,11806479192864413949969),(1286,123709555384525),(1288,14496882823),(1296,139099228053556),(1297,2040033),(1299,990878239617605772),(1300,16711680064),(1301,127005875388591),(1303,15348254055017117622289),(1307,2064508),(1308,2039991),(1311,124807187562548),(1312,140204511650014),(1313,124805576818740),(1316,99135754568056224505733137),(1318,936845489248206983),(1323,9408956496205822722100),(1333,118761551110277),(1334,14497013908),(1337,17114259508),(1340,118211795779636),(1342,118208037281844),(1343,4685909893919564873760),(1344,12987079838376621506589),(1347,227057674731582),(1348,4685909895569302077472),(1355,7674638254518985359493),(1356,1396163716931985415),(1358,68916889244802979571408948),(1359,8117535783463565893684),(1362,136353871487108),(1367,4575283472122610548780),(1370,1148557009845133495),(1372,1144037465621446861),(1373,1711436584052072507),(1374,9933299847),(1378,210015244607582),(1379,14905446628855839596585),(1384,108312969494662),(1387,1000352269719158940293994381341),(1388,1108012517094449353),(1391,986407079945412756),(1393,140204712624301),(1394,140204712501300),(1395,113811265822860),(1400,4095636594410358423596),(1406,38386973864488879211905053),(1409,4685896368825488080928),(1410,38387453493361539474243616),(1411,1139547059999326365),(1412,1139540462862303419),(1413,9150557956290641444996),(1414,31133566412661804285370376),(1416,1031444175731146949),(1417,8523368657784785150088),(1418,136354073288905),(1419,8412688192242478907524),(1420,8412688192242478899252),(1421,113809185407112),(1422,139103590383803),(1425,255046176163273525740431646761),(1428,125907840344228),(1429,563003284097843229),(1430,14942434715138039472204),(1431,140202833797265),(1435,12987070831177568362525),(1437,117661972529180),(1438,2040023),(1441,1108004270018969747),(1442,11438233373679492194322),(1444,972891882211819653),(1445,13023869716791220813832),(1446,2576123542324171682469133957726216),(1449,8117490733720443977873),(1451,140204712829133),(1457,13134644787616005333065),(1458,37782658542155949306093600),(1461,38388006895682650913603616),(1462,936845489248256133),(1464,881501563393400291938766487556),(1465,563009331411722276),(1466,118760745771060),(1473,17114800353),(1474,38388006895683748747452445),(1476,7969952775289143271476),(1477,118756987674676),(1479,51509735027125421779812903406557872132),(1482,14496702599),(1484,14496727175),(1488,125909249400884),(1491,17114579127),(1492,86321730297989),(1493,129757876101316),(1499,8449622214436684669076),(1502,8191327264458080379030),(1504,17114579119),(1507,17114521813),(1509,257520848017014461657402974216),(1515,1031445275242299525),(1517,17114456254),(1518,9335178530960543547549),(1521,108202661339699891323461673),(1522,1108004270019043478),(1524,118210050556051),(1532,2924897),(1536,986405426919800972),(1540,2040009),(1541,14093884482798926438455),(1542,14564368470),(1545,139102651064477),(1548,1013431976714764493),(1551,118207835955252),(1556,2695489),(1557,140204712960188),(1558,923334691171475592),(1559,11806353092076257116189),(1561,120960709206068),(1564,140204712960220),(1566,17114456239),(1568,16711852215),(1570,68916741666347340694462600),(1572,11806479192865823432736),(1582,136903760986196),(1590,959351393092788276),(1598,1878069770264682541),(1599,96718751479049957876768785),(1600,563003286044024861),(1601,1540340480276619286),(1604,1139534415213010996),(1605,139103724937380),(1609,136903493189684),(1611,12986944727637813633041),(1612,2040021),(1613,17114800341),(1615,1000287590675154025591028842518),(1616,14905446628856175190060),(1617,842270996920696979),(1624,89466045341294594000994340),(1632,1396163716931960851),(1633,118761685409844),(1638,1000352269719158943043713048608),(1641,4611978784842451255318),(1643,968384430870790289),(1644,14610298741271156154444),(1646,96718751479049958212427805),(1649,12986944728737727979552),(1652,1108016365720846471),(1655,38387195256937462955900969),(1659,14497013896),(1663,309517049676330112222369390638),(1668,15237479035876024066086),(1670,972863841242325125),(1671,1387177409069359124),(1672,14130701413602044862537),(1673,38387453524891685003911241),(1676,126457260597391),(1681,118781573940590636859867214),(1682,1950163646374445088),(1686,1787976884513071108),(1688,127008962355252),(1689,1711436584656052269),(1692,127007486189734),(1695,7305658333200229924999),(1696,140203236565190),(1697,243207025671061508),(1698,14020088496555383365692),(1706,12986944719391476154397),(1710,58035486799474759088373812),(1713,12986944724889437282336),(1715,1032474032692810695355735900166),(1717,11806488200064071442464),(1719,120960574890132),(1720,16644235396),(1721,136354543165644),(1723,140204377366732),(1725,76774980764688875527520398),(1730,9113723013288842002484),(1731,14905446628856040898589),(1732,1148531717184864401),(1736,14430101705),(1738,563000535318700052),(1740,4612122919274396745760),(1742,37782510945680963177775136),(1743,1117016417277452492),(1744,17114456127),(1745,860256254814593053),(1747,120960574849076),(1752,842263300809064500),(1756,136902083592256),(1757,62871780490838325389918353),(1765,136352931922057),(1771,959381083329708167),(1779,62568368002913901759381548),(1782,1116972981668618372),(1788,1117016417143218380),(1790,124807321936022),(1795,999912929481638033),(1796,7637807827212045525128),(1797,1139547059999383758),(1800,959381083329691793),(1803,11806208965891655467037),(1804,3099219652963989602310),(1812,14295826504)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753348 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x343c15c810d0191 0x1eb424186a10d36 0x20c1848c0b170a 0x21f429e8023069a) (w 0x2bf2041c00110c2 0x161c3b0409d8a7a 0x27e31c81ed05ba 0x294067c0eb1035)) (q (w 0x1ec061813701bb 0x15dc13987b908ba 0x1c243aa83850642 0x210443e853d150e) (w 0x2b440758ca281c3 0x270c2cc861f0456 0x21b42ec8041096a 0x7446fe893113ea))) (q (q (w 0x46c16b81e503d6 0x1d5419080bc8083 0xd1416b81eb0082 0x46c04f887101c2) (w 0x120c303885110f6 0x14f40118195060e 0x4430884110fa 0x332020c083102e)) (q (w 0x27e07b811b024a 0x4430848310a2 0x1043e68083102e 0x19423380b88083) (w 0x13a4059823e8173 0x2940c681851572 0x2f607580fb1076 0x1a4c0d68ac7106d)))) (q (q (q (w 0x76c245810f0d12 0x222c684847701c3 0x654041853d10ea 0xc1c04e83490b76) (w 0x443088410082 0x102a075c87d0046 0xca46aa8a811ac6 0x3be0ca87090eaa)) (q (w 0x3ce19088c71245 0x358c37087830be9 0x65429e8d551502 0xaea093c0ef114e) (w 0x2f5c43641319a86 0x4c4030804313a2 0x1a8436b80170f0a 0x3824705815b017a))) (q (q (w 0x205c08d8c2f068a 0x1d7c389838904e6 0x20c07780eb024e 0xc1c07987b910ea) (w 0x120c42888410082 0x8c0ca860710f6 0x218443e853d0ace 0x7d469f40438002)) (q (w 0x2c442a0886c8263 0x50c0aa81d102be 0xabc069849f05c2 0x10c09881a3018e) (w 0x56c05e8e091c16 0x120c303887b10a2 0x1b5c3ab88710c72 0x6541c482730692))))) (q (q (q (q (w 0x1c4c617834500fe 0x3bc07581270ebe 0x20c40b811b10ea 0x10418380f30f72) (w 0x8c430853d1082 0x10e000856710fa 0x14ac58889d50345 0x19c2ec8bab0b16)) (q (w 0x1fc021809700e6 0x1d7c3898c2f068a 0x18e407987b9024e 0x46c07780eb10e2) (w 0x120c303885110f6 0x14f443a8195060e 0x2104041881710fa 0x1042b3800110c2))) (q (q (w 0x1cc6f640438046 0x2f658d816480ff 0xcec14e8c2d07b1 0xa42075c0f71802) (w 0x149c2e4412786da 0xddc05e80ea8263 0x52c0c240bd8046 0x20ec1b3822b014a)) (q (w 0x4c405e808b0122 0x3dc092807f024e 0x1ee408d848310a2 0x205c43e853d01e6) (w 0x443088410106 0x1f3401180410ace 0xa0405b40918086 0x19423381970642)))) (q (q (q (w 0x2bc0bc87b9010a 0x20c40b887d0a7a 0x218417b80411082 0x21ec4ec80f70a4e) (w 0x401180910612 0x2e2057c0430f9a 0xdb438040b7832e 0x52c098807f0c5a)) (q (w 0x149c08d89d302ea 0x2dc3dc89d901ee 0xc2443d80af10e2 0x10c3e6809105ee) (w 0x8c2b388410082 0x4430887d0a7a 0x33da020c083102e 0x443084831172))) (q (q (w 0x205c020808107da 0xa0413840438106 0x255406a80508123 0x15443680910f72) (w 0x65424188511172 0x218443e853d10ea 0x10c02083ed0002 0x20c40b811b0046)) (q (w 0x1466e581388087 0x214445c812501ee 0x120c048c11b07da 0x443080430f9a) (w 0x1060208083102e 0x8ac3e082eb126d 0x22fc29c87ff17b6 0x10e5e08b570c8e)))))) (q (q (q (q (q (w 0x325c5ed8d250ebd 0x20e02184ed1c16 0x8c18381950082 0x2632057c8410a6a) (w 0x654057887b0a06 0x21042338023060e 0x9e0138ae2815f 0x382c2da84730152)) (q (w 0x1041518b570086 0x2bc3dc853502b6 0x4430848310a2 0x49e047841081d7) (w 0x117412785cd1121 0x1d603a808d037a 0x1f0405381570455 0x236703818d0312))) (q (q (w 0x58a098c4731b75 0x11740428579117a 0x50c0bd8b6d0176 0x4d630f850e8177) (w 0x2ec0c5822b05ea 0x23409887c10c9a 0x56c09380750be6 0xa8c43d850300f6)) (q (w 0x58c35f838280eb 0x61c04283450286 0x21605287bb031a 0x8ac3e080950821) (w 0x624053815302aa 0x23603d8e07031a 0xd144d487530ed1 0x35c404281a3011a)))) (q (q (q (w 0xcf428182a300ea 0x1ee403d80eb10f6 0x1041bb8535015e 0x2144183819502b6) (w 0x218401188170906 0x36844d340858002 0x35dc02184ed1c16 0x140c4d6408d96ae)) (q (w 0x214046c08d10f6 0x214418381950082 0x443080230906 0x2a414e8026810b) (w 0x1ee470585b508e6 0x21445ab80830086 0x26342268684804f 0x21d42eb8cd30696))) (q (q (w 0x8c18381951082 0x2b5a041c87b0a06 0x33643818d2d04a6 0x1fc0aa87c1083e) (w 0x2940a180cf026e 0x21d4703818d0312 0x14d40118307032a 0x4430853b0a6e)) (q (w 0x1ee40418da30212 0x9c43d8503137e 0x10429a85370a76 0x2144183819502b6) (w 0x218442088170906 0x23401180850002 0x2184020848310a2 0x8c18381950002))))) (q (q (q (q (w 0x3ec1dd803a8107 0x35dc241809b10a2 0xdbc03b81bd174e 0x562042c11b0eca) (w 0x143158225084e 0x161b8811b0312 0x140d182af11a5 0x26fc3dc818d014a)) (q (w 0x56c013887b0a06 0x120c08d8371032a 0x1041838083010a 0x443088410046) (w 0x1429a808c800b 0x2184020848310a2 0x8c18381950002 0x9e0398d70800b))) (q (q (w 0xe22041c04513b1 0x2161848c4913ba 0x343c15c80210181 0x1ab4042870b1232) (w 0x14dc1848cd90e06 0x13fc6ce40218a76 0x1ec427408d8612 0x122c1e78e18812b)) (q (w 0x1a844458d0f0572 0x842bb875f0eaa 0xc3404680950f72 0x10443a848f072a) (w 0xc2400287cd1082 0x36c011800110c2 0x3362010c00110c2 0x13fc0d481ad029e)))) (q (q (q (w 0xc2414089bf106e 0x327a046c53b0a6e 0x15ec68782b90192 0x1c2c44689191532) (w 0x26e1848ccd0e12 0x27843a383450095 0x1d7c23980a900b2 0x1c0c20f89730f82)) (q (w 0x14dc29d808d0f72 0x26c1ca88410a6a 0x20c43d8021091e 0x1440b80410f9a) (w 0x21d400088610046 0x24c51380e28097 0xffc3e081650212 0x26b202cc0f7087e))) (q (q (w 0x1ee402c870309fe 0x26c02580f31b32 0x210443a848f072a 0x20c43d80210612) (w 0x10443080050f9a 0x12e01188170002 0x1ee40a080270275 0x13ec6ca89bf01aa)) (q (w 0x84025885109b6 0x104041887b0612 0x143e685671082 0x8601188170002) (w 0x9ac3168ae702c9 0x3dc26180e30dee 0x1cc04580bc804f 0x8c02281970f72))))))) (q (q (q (q (q (q (w 0x11602080050f9a 0x35dc049852502e5 0x35c441d80270292 0x10407b8abd008a) (w 0x65c3dc80050f9a 0x36c0118021004f 0x11a010c00110c2 0x27c01040458a4e)) (q (w 0x2d2023c0050f9a 0x1c3c0c686a70146 0xa0407989230a6a 0x2f2025c06508ce) (w 0x1ee4405807f0126 0xdc408d81250096 0x11443d83091082 0x10400287cd0042))) (q (q (w 0x218406d8023008e 0x36c01180270002 0x16d2002c00110c2 0x382c2ff846b135e) (w 0x328459540218086 0x34b42eb40278e06 0x246463e81b51942 0x336438180850e16)) (q (w 0x14dc281830708ca 0x33c09d40438a76 0x1d403580a0808b 0x218443a80430f72) (w 0x1544368001102e 0x21ec0408023060e 0x13441d68d770042 0x51a021c041000a)))) (q (q (q (w 0x1b0c15d816301ae 0x1aec14787a10d42 0x9c65085cf010e 0x28ba013c503060e) (w 0x9c023cc7d04fe 0xcc6b840278a06 0x11fc01f80c51c22 0x1f32019c7b90546)) (q (w 0x8443d80231656 0x1426883ad1aee 0x1224430403f8082 0x35c5c740598002) (w 0x1a8434c8871036a 0x1d7c3ab86a50dba 0x11843e085750c9a 0x21d402c8027087e))) (q (q (w 0x21b400088610082 0x13441d6830700aa 0xd1443d8503000a 0x11c0118817068e) (w 0xcc43d85030046 0xcf4021803f068a 0x2041d68d770042 0x1344020802306ee)) (q (w 0x502010c7cd000a 0x1ee403e8b95019e 0x1f3401082710502 0x15443684d10046) (w 0xed42034021800a 0x4ec58a8d7100f2 0x10401080f7072a 0x11b2010c00509a2))))) (q (q (q (q (w 0x4ec3e08d71076a 0x1f3407b88f5072a 0x840cb81950f72 0x14020802309a2) (w 0x86000886101b6 0x1f5409e8071019d 0x4040811507d6 0x134402080210c6a)) (q (w 0x3740614027800a 0x3842019c11b0272 0xca01fc47f076a 0x1ee4139807d08fe) (w 0x1e643858a0b0712 0x1f340ca83070a06 0x14013802309a2 0x1040108ab510f6))) (q (q (w 0x84002848f0122 0x16000886101b6 0x13346b886d50089 0x35c2010c8690cc2) (w 0x367a011c13b00ee 0x133449e8a0d0fba 0xce1e68316804f 0x13345068d7306a9)) (q (w 0x218406d800510d2 0x16ec01940058002 0x10612088268067 0x20aa021c2411059) (w 0x90441140458482 0x166120881e808f 0x2b12035c8c7192d 0x162038c5c51a22)))) (q (q (q (w 0xae203ac0051932 0x1203cc2bb1c32 0x1bac03c407d9932 0x1a6c543810b021a) (w 0x14f46408309069a 0x1a5203cc001009e 0x1ec5d482a30112 0x1d5438b83210f66)) (q (w 0x2a1c08487c310a6 0xd3434d809900f2 0x1f442a800d0a7a 0x402789c900ea) (w 0xa1203ac00507da 0x33bc11c835106a6 0x2c8c09485c70c06 0x142f583cd0082))) (q (q (w 0x9041f18001009e 0xefc0e54041800a 0x18742cd85990476 0x272402289e30bb2) (w 0x253c4024045800a 0x394058842506a2 0x1d540228d130af6 0x201c27b87970dd6)) (q (w 0x134c020804711fa 0x14f42f585bb0482 0x402780050086 0xd142fb80488083) (w 0x162021c11b170a 0x10603a80050082 0x1bac27888a71411 0x2dcc3ca85570b9e)))))) (q (q (q (q (q (w 0xc24000804f0a7a 0x17bc2f88591035e 0x13c410e812c808b 0x223c3aa8659084a) (w 0x14f425387491116 0x1142f785f10612 0x402783cd1a26 0x348c2ab40478b76)) (q (w 0x1a2408781ad0d66 0x4b4212821c8093 0x76c09587970eaa 0x14f4244848b0092) (w 0x17bc2f8830912ee 0x40278d13008a 0x244a022c0470b76 0x205404c87cb087a))) (q (q (w 0x402780411472 0x11e00289c909a6 0x21cc021843d14d9 0x1d44e48047003e) (w 0x4027853d0082 0x59a00fc00509a6 0x4a021c8190a4e 0xd24445812b01c2)) (q (w 0xe440ca809d01de 0x144e480430f7e 0x2dc4bb837707da 0x13c29e85bb00e2) (w 0x1140028c410002 0x1d400f85bb00e2 0x4027853d0082 0x212c4bb800c8027)))) (q (q (q (w 0x14009801f9392 0x4027804100ea 0x23cc002401392d6 0x191400240138026) (w 0x1eba009c0131172 0x400280131446 0x6000804f0906 0x1c7a002c483009d)) (q (w 0x1942009c3d30032 0x1c0a00cc00906b6 0x35545408b2d19c6 0x35141f94041832a) (w 0x1442021c46309fe 0x41c00e40458a46 0x11e1ca8094803b 0x131408e8d910925))) (q (q (w 0x154438d85828093 0x22038c4cd0aaa 0x13343ee8a0d0aa2 0x1e603381a280eb) (w 0x43c98a431385 0x20e304899880fb 0x1e4c05f8497001d 0x1cd425d805501fa)) (q (w 0x2d0c0d1400f8002 0x21631b816d07be 0x442043c1231335 0x9cc16a8b4d00c2) (w 0x7646c386930c26 0x9444ae834d0b76 0x20ec0638be90456 0x654585840f0e6e))))) (q (q (q (q (w 0x21040ec88750946 0x187c176882910e2 0x2a9440b8be508ae 0x180459e87cd10fa) (w 0x15410c80fd0bb2 0x2140078c131042 0x12ec39a8c33008a 0x2cf464488690002)) (q (w 0x2a945f2863b0002 0x30cc39a8045167a 0x3e0008a370976 0x226000833717b9) (w 0x1f600080fd00f9 0x186c2fe8ce915a1 0x149c19b855d01da 0x35aa044c0010112))) (q (q (w 0xbec3af8af10e26 0x2c142b9843f0616 0x6542768045134e 0x14f417b8b02811b) (w 0x379a048c195069a 0x1404279830b05f6 0x2a2458187c10456 0x24433486490c96)) (q (w 0x2243e68195011a 0x34c46458bab0772 0x176429e88710b16 0x1f44bb85c3069a) (w 0x16c21440898002 0x74468481370da6 0x1f5404e834505ae 0x4443885bb124e)))) (q (q (q (w 0x1f3417b808d8002 0x22440b89250aa6 0x15407e8e291932 0x11203ec00100fa) (w 0x30ac61c84f9187a 0x403e8c9910fa 0x13344a2407d809e 0x407e807d0f5e)) (q (w 0x1f4514882880fb 0x410c8a37001e 0x41918b1c801f 0x135c5d0833e80fb) (w 0xb2c16382a90002 0x3c32980fd1486 0x410c80010f26 0x65c03f87b88113))) (q (q (w 0x5ac4e7813901a6 0x2f9430f82c905ee 0x2e2461980fd02ca 0x273a048c0010976) (w 0x2ef2049c30f032a 0x2442cb860f0832 0x17b404987cd02ca 0x21c40ec85bb0b4e)) (q (w 0x1544208aa50532 0x1cd453c8c33069a 0x400784bb1712 0x2464148089009e) (w 0x68c06880851621 0x1cd453c84bb02da 0x20c3dc40858002 0x346418789cf0322)))))))) (q (q (q (q (q (q (q (w 0x10d425587cd1026 0x21a42508aa50e5a 0x208439a84ed010a 0x19b416684bb1866) (w 0x13c000800f00aa 0x8a2041c8290122 0x30b405940858002 0x26646bd814d13fa)) (q (w 0x2140714091830e 0x2cdc3e6800101fa 0x1eac3dc81090eb6 0xd3460589b10fd6) (w 0x20a400780938a7a 0x10d46fc8008812b 0x1d7426680fd176e 0x2240418001012a))) (q (q (w 0x2112041c0010432 0x19c0268095985a 0x1c08980850346 0x41ca80fd0a8e) (w 0x54455288a2800f 0x13c60688210e6a 0xa0401940998002 0x1c22019c46700ca)) (q (w 0x26e0ec8c2f0d1a 0x1c8470b80430d81 0xd1c27b87090f2e 0x122429d809b0696) (w 0x1f3418781951902 0xf3401987b9000e 0x20a443e88750b76 0x2732021c0010432)))) (q (q (q (w 0x5fa04dc0010392 0x26c6b8883b010a 0x15c420186310d06 0x10c438858b1a82) (w 0x86407e82cd001e 0x128c3d7887d1082 0x264013800100aa 0x3e041808910fa)) (q (w 0x415580f1058d 0x18ec07e8086804f 0x21421640838002 0x23405b87cd0f72) (w 0x21c402a88410a7a 0x1db449387d50022 0x21842a982f710fa 0x20a407e8a570106))) (q (q (w 0x400788170432 0x1ebc2668a6c8023 0x205c07e80830022 0x1914007c001001e) (w 0xfda007c00f09a6 0x1b4c0318207004a 0x3a40d140118e42 0xc8c01b828b03ce)) (q (w 0x1f8451f8a4309f2 0x43c985d91386 0x2ca400c8694804b 0x43c980350102) (w 0xbdc40184b28033 0x19440f982a90586 0x48434a80570546 0x36141b488b700da))))) (q (q (q (q (w 0x135c29780190f26 0xde000800f0ace 0x1560d1807703f5 0x646c28369006e) (w 0x3c26b87c50a5e 0x28dc00085670f26 0xce200cc04f004a 0x47426280f514fa)) (q (w 0x10456b40258002 0x21144fe4037832a 0xcdc07a85c916a6 0x2c2411540578002) (w 0x12bc60f867680c7 0x18741db8aa5095a 0x13144e18b290a0a 0x1adc16440878002))) (q (q (w 0x42ec80f5066e 0x2362ec86b68113 0x266389875b006d 0x1c0c3ab839f0e79) (w 0x29fc27e8ad7006e 0x1c2a04dc34d032a 0x68c01e809b1ace 0x13f406a80f901d2)) (q (w 0x234164403d8002 0xbdc4ae408d8002 0x6541d9803d011a 0xd3443a80890f9a) (w 0x21040ec800f10a2 0xe7c231842a8113 0x1c0c2e9875702ba 0xdc6b5809b05f6)))) (q (q (q (w 0x13f466e8ad71c2e 0x2361a6819514fe 0x1941408b4b192d 0x1fc57387ee8137) (w 0x47453e83dd0986 0x3d46d8862d0ac2 0x13e4031409d8002 0x943e640638bfa)) (q (w 0x107443e834d1656 0x21c0e481c2804b 0x960008025146e 0x38c3dc806b18fd) (w 0x1f3407a8a7d023a 0x1ae000834d1656 0x7241cc8a7d0345 0x1ac43e80f5013a))) (q (q (w 0x13ec420809b0f72 0x21e000800f10a2 0x4746c483e907b5 0x1f3459583450ac2) (w 0x16ec04d87b9010e 0x21f41fe887103b2 0x210451b84fb00d6 0x644288817004a)) (q (w 0x1ee2035c001001e 0x7642dd809b0732 0x68c276871510e2 0x5bc48281c90506) (w 0x210407a8a21066e 0x21e00085d9001e 0x2a9438689891961 0x69c0e4808d007a)))))) (q (q (q (q (q (w 0x7642dd80890766 0x194c42088750b1a 0x2144300887d069a 0x21c3e68195001e) (w 0x34c4031403d8002 0xf44388715071e 0x205c012806b0bb2 0x21840008019001e)) (q (w 0x9600081828033 0x4e24a80d90025 0x400c82191051 0x6400780da8033) (w 0xf6000804c8033 0x302451b800f0e2d 0x32043e1404d8032 0x215400f853d09ae))) (q (q (w 0x2cf4027800f00b2 0x134241800111e6 0x6600c8b3d009e 0x3d45cc8b8b0345) (w 0xc44423404d8002 0xcca02cc019001e 0x416340638002 0x21e00082c880d7)) (q (w 0x40a044c0010595 0x4074408d8002 0x27e00080f8813b 0xaaa050c0010209) (w 0x415340a38002 0x2c600082a8815f 0x722059c001038d 0x419b40b58002)))) (q (q (q (w 0x2ee00088c0816f 0x26da05ec00111fd 0x44cd40bf8002 0x31e00084ee8183) (w 0x29e2064c00114e5 0x44e340cf8002 0x34e00084f881a3 0x29f206bc0011485)) (q (w 0x457240dd8002 0x38e000851281c3 0x2c62072c0011539 0x413440e98002) (w 0x3b6000851681d7 0x20e2077c00116e9 0x454f40f18002 0x3de0008c1e81e7))) (q (q (w 0x31b207cc0010f35 0x445840fb8002 0x4160008c328207 0x324a083c0010a8d) (w 0x4661410f8002 0x45600089268223 0x357208dc0010ad5 0x447741258002)) (q (w 0x4a6000857e824f 0x2412095c0011441 0x46d3412d8002 0x50e00087f08263) (w 0x2dc20a3c001120d 0x417641498002 0x3f600080fc829b 0x7fa0a7c0010c79))))) (q (q (q (q (w 0x448841518002 0x556000887882a7 0x5ba07ac00101e9 0x413341578002) (w 0x56e000849682b3 0x8620aec0010f25 0x4162415f8002 0x58e00081c082c3)) (q (w 0x52005c0010015 0x40dd40158002 0x2ae00080aa82cf 0x154a0b4c0010f89) (w 0x439c416b8002 0x5be00086b482db 0x18ba0b9c0010669 0x40db41758002))) (q (q (w 0x4be000812e82ef 0xb8a0bcc0010d91 0x41ee417b8002 0x5fe000882082fb) (w 0x19020c0c0010a41 0x53411540018002 0x1f413180a3013a 0x21a43f681c508ea)) (q (w 0x130400e407d967a 0x2cf42d1807d10d2 0x6402c8483009e 0x1e043d7401d946e) (w 0x8542608a1080fb 0x5740b4805500da 0x168c00c807d000a 0x6403e414d80b2)))) (q (q (q (w 0xa0466b87b880fb 0x21f406e87cd1186 0x11d404e81171052 0x57659e815f0ffa) (w 0x3d409c8d0d00f1 0x1b4c446895a80f3 0x16c3dc82810412 0x47406e813900f2)) (q (w 0x2cf441484c101ea 0xc3c4ac416982be 0x7640b487cd0a0e 0x21042dd815f1052) (w 0x21f20b4cb3d02ba 0x2cf40ae8169045e 0x764346415d8b46 0x1f40ae800482d3))) (q (q (w 0x7602c801d029a 0x44c0d1809d0275 0x219a03ec2f301de 0x3be00e801905de) (w 0x1ca42f480b50779 0x138c260811d0a9e 0x1425f88710c6e 0x76077801d00b2)) (q (w 0x744088a23102d 0x1343dc40198032 0x136058822a803b 0x68a02cc0a30345) (w 0x27c1d040b5813a 0x2cc16d40ef8bd2 0x1ccc05580d3017e 0x6431d84a3022a))))))) (q (q (q (q (q (q (w 0x18ec31f88508167 0x21ea05fc00f0032 0x257c3e640b38166 0x3041a280f5029b) (w 0x5408a87d50002 0x6405980bf0c76 0x2fe1a280008167 0x218400c89e70165)) (q (w 0x3fa059c0191472 0x21f2007c019001e 0x120c00740ff8192 0x57c40f400f8166) (w 0x4560af88288167 0x3e00c8a39001e 0x50200cc47302b1 0x3f401a8b1714d6))) (q (q (w 0x3c08281650976 0x12430f80f8806b 0x12ec08e802d162e 0x3c07e80cf02fe) (w 0x58c3328136805b 0x47409580dd01ea 0xb601688508093 0x13a067c4d100f9)) (q (w 0x149c072402d805a 0x68a095c00f016e 0x1aa078c14701e2 0x3c2050c0a102c6) (w 0xb5c0f281eb01a6 0x3c6057817306ce 0x157c05489fd1331 0x19dc622415d88e6)))) (q (q (q (w 0x20409e809d013e 0x1b2a0b9c00f098a 0x8dc0bb8b450d62 0x12543b1892f090e) (w 0x5220bbc3a311aa 0x183458941498d9a 0x58c02a869501ae 0x48408b8aa5013e)) (q (w 0x156262808102e6 0x205c63f89570f71 0x1c2206bc11d098a 0x102443880d702d2) (w 0x1544348817069a 0xfec54440d7891e 0x16c27d8bca822f 0x10b409b8a370f72))) (q (q (w 0xe8c06e80f50092 0x126007811d10da 0x1d7c3ab86dd02ed 0x29401780b48243) (w 0x1ec06180c5026e 0x325c22e87b90546 0x1f3427e81210af2 0x3c08e886d0092)) (q (w 0x37407a842c805f 0x6540cb87cd0f72 0x205c1a6811d005e 0x26445838056805f) (w 0x273a024c0dd00fe 0x28dc27d8b6519fe 0x1ee403f815d0092 0x7641d985f10c4e))))) (q (q (q (q (w 0x29fc436887513fe 0x37408e8817069a 0x292202bc00f0cda 0x2272061cc7f1852) (w 0x68c4b2801700c2 0x2b1c28d80a503a6 0x1c0c20582fd0122 0x2d944e785350a7e)) (q (w 0x12451b811707f6 0x15c03f887102ba 0x29fc43a848f01ba 0x30c3dc811d069a) (w 0x19b440b886d0746 0x23dc3af4017801e 0x361c4ae40418082 0x27fc0ec85f10082))) (q (q (w 0x25e40094041869a 0x6ac55784211aaa 0xe8c46a84c90ec6 0x1d5c01b401389fa) (w 0x2cac00940378e16 0x104544853f006e 0x29fc00b87cd09fa 0x21b440b834d10ea)) (q (w 0x25d2009c00f005e 0x2aec0d8848703ae 0x239c3d3888f0992 0x52c3164017869a) (w 0x68c045817106d6 0x24405380a5018e 0x13ec2ca80170a6a 0x1e40ae8049146e)))) (q (q (q (w 0x37407a811d00fe 0x1ee400981950f9a 0x205c247802f0186 0x21b41d1866d10ea) (w 0x16b40d14013801e 0x4b40b68161002f 0xbe07a85bd016e 0x5b40b080dd002d)) (q (w 0x3d42de89cf05ee 0x21c401783fb146e 0x5e007886d0b6e 0x1ee408e80dd0859) (w 0x3d400b802f832e 0x361c3498b44802f 0x1b741c3838304f2 0x8343af80d90e26))) (q (q (w 0x2d201bc195192e 0x1a434a813702c6 0xdc3dc82a300f6 0x5c3e68629023a) (w 0x4c2de85b710e2 0x205c1a68875091e 0x35c420800f10da 0xba009c869005a)) (q (w 0x1a440a4401781ea 0x37c06c805f110a 0x325c10688e90eae 0xe8c0ca84fd08ce) (w 0x68c22e8a4c805f 0x35404e809f121e 0xde151807b026e 0x68a009c0131051)))))) (q (q (q (q (q (w 0x20409e809d013e 0x1060978123098a 0x22417881670455 0x5b40d1809d01ee) (w 0x3040a784b28093 0x14b40d140578c76 0x48c07a8ba90732 0x17e31d80ab0002)) (q (w 0x1f3401780370f71 0x210406383a30b6e 0xb44020804910e2 0x48c4368829025e) (w 0x3c31d80ab0002 0x21044908050805f 0x69c3dc852d0636 0x21b407a812900be))) (q (q (w 0x18ec05580010246 0x2a22017c00f005e 0xd1409180570a6a 0x1f3427e863b0002) (w 0x19b44148015005e 0xbe31d80be8003 0xb4009800110d1 0x58c044400190c2)) (q (w 0x4e0a380fd0346 0xb65b18bf912e5 0x13c59e815f0001 0x106007886c8003) (w 0x2af44fe80d30025 0xc8422e87b9012e 0x210454387550aee 0x20a40ca834d019e)))) (q (q (q (w 0x14f407e81530f9a 0x120c428800f0002 0x2202bc001146e 0xeb458a840508a6) (w 0x7202fc00f0102 0x17c42080e90642 0x7600780fd15be 0x17e3e685030ab1)) (q (w 0x1eac00d875b003a 0x194c000853d1816 0x15c414848310a2 0x3b200dc0010082) (w 0x1361cb8175009a 0x1ec45c83210f71 0x17c247804d003a 0x21c447387ab0eb6))) (q (q (w 0x194c000853d1052 0x17e24189c0803b 0x6c02b8001003a 0x5e408f80f08037) (w 0x28dc2418851102e 0x2c5a00ec01b0002 0xb5c2ce83450562 0x5e429e81e50516)) (q (w 0xa5202bc00f01fa 0x49417582d701f6 0x47c02b822b01da 0x3f40bc816b01a2) (w 0x205c43680db015e 0x1dc10a4057801e 0x18e416e87d502c6 0x2bc02b887103da))))) (q (q (q (q (w 0x6c000801d102e 0x199a00ecc990037 0x117430b821701d6 0x15dc151807b09da) (w 0xc840ca86810ae6 0x2a1c0ab87551676 0xd3430d861f1172 0xd8440f863f0c8a)) (q (w 0x6c002853d003a 0x3202bc0010946 0x128c00280571932 0xf1202bc0010036) (w 0x3e40b181091906 0x187c04080f502b6 0x120c3e14061801e 0x1364030864280d3))) (q (q (w 0xb9c35e80ca80c3 0x150c253840b05fa 0xf342448d330bde 0x212442685b71a26) (w 0x184241883d1382 0x1d2c3ad842500d2 0x1e9c3d487ab111e 0x3c29e88e71902)) (q (w 0x6c00e80010e32 0x120c006405780ae 0x6c02b801d0002 0x21c11181cc8037) (w 0x766eb815903ee 0x11469c83d708d6 0x3c30f849b0b3e 0x18945a4801c80af)))) (q (q (q (w 0x34e41eb8ad908d6 0x3c02b80bb008a 0xb34268843710e2 0x1eb404c87aa803b) (w 0x210409587cd11ce 0x2f443a853d003a 0x11200ec0010906 0x2e43dc81310032)) (q (w 0x21c200cc84102d6 0xe425e80191456 0x54406880d3039a 0x205c057801502d6) (w 0x28dc41480bd003a 0x4241801b0a7a 0x42418851001e 0xc01c81428033))) (q (q (w 0x34427381cd16d6 0x205c057801502a2 0x123c00080bd0126 0x6400d8829001e) (w 0x6406d80008033 0x7606881cc8033 0x278a01ccc990031 0x167c0e64057824e)) (q (w 0x133c08780570486 0x7a02bc00f01fa 0x6401c84a3000a 0xe438c80010036) (w 0x200cc15f0002 0x288c000c0190eba 0x6e007886d0033 0x7e09f87670cc9))))))))) (q (q (q (q (q (q (w 0x4260811d0222 0x186552813c8073 0x451b84bf03c1 0x242c60c800880d3) (w 0xa04586887103d2 0x4e403c805b0f72 0x130407a805301ba 0xf1c08e854f167a)) (q (w 0x29ac58b40538fce 0x2f4014813900b7 0xa600784c110a2 0x1e5c0b480ef10e1) (w 0x141c14086590f72 0x1f3418780291186 0x2cf42a7811d00a6 0x6c03480010982))) (q (q (w 0x4ea00dc34d0072 0xbc428814d01ea 0x205c00a80830246 0x6c59e80010982) (w 0x20a200ac04f00d2 0x54012815f167a 0x34430280fa802b 0x28400980fd0346)) (q (w 0x50403e805a8027 0x400784cd01fa 0x1aa000c01501b6 0x200ac00f003a) (w 0x8c0a040018032 0x2a9404f82448033 0x35c200dc111003e 0x204268813d097a)))) (q (q (q (w 0x21f200ec48f017a 0x156c08d401f81c6 0x3842da80450012 0x7c43d402396ae) (w 0x21f200fc00110c2 0x425189d90046 0x18200fc87b003e 0x247c02a80fd0206)) (q (w 0x14c2012c8610102 0x5fc01a81050896 0x2a5c5524029981a 0x3d42bc813708ba) (w 0x47401b4017802e 0xa8c03d80170f9a 0x5543ab8c970f72 0xa442884fb0746))) (q (q (w 0x159c01288410b6e 0x10400f86530b46 0x5e000886110fa 0x5c43484c10035) (w 0x594079401790c2 0x9629d8c808037 0x332014c0e7002d 0x4d2017c0f5010a)) (q (w 0x1ee40cb86ed0a6a 0xdcc1118047061a 0x443e839502de 0xbc0848d710142) (w 0x159c00c84db1082 0xa442083cd0946 0x36a00cc0f5002e 0x5c00c886904ea))))) (q (q (q (q (w 0x223c3ad82548033 0x1ddc3b787750e26 0x9429b802d04b6 0x42db8c81032a) (w 0x210400c87cd0042 0x10400f80170052 0x407f801701b6 0x2c5c099802e802f)) (q (w 0x4a00cc04d00ee 0x1b408981a30146 0x464115401380ee 0x2a940d18167053e) (w 0x2c0b6808902c2 0x3d4430887d0c62 0x325c3dc400b8002 0x1e641cb875700f6))) (q (q (w 0xfec00582f7018e 0x21ec0d08841006a 0x21a431885f902f6 0x21c443e886104be) (w 0x122005c001002e 0x8ac2e581ef05d2 0xa8c1cb8175042e 0x15cc3dc853500f6)) (q (w 0x140c3cc8757192e 0x2c3e6830f032a 0x21a4420817b10f6 0x18c412f81a10bf2) (w 0x218443e801710e2 0x12dc00d400b8002 0x7407e80188037 0x66007801710e2)))) (q (q (q (w 0x2c40508d71026d 0x4c1cb81750456 0x21c443e80fd0046 0x400c8377002e) (w 0x2e00b800b00be 0x2cf432f800113c9 0x2c47980010016 0x4e000887c8017)) (q (w 0x2c6dc800b0229 0x21f2005c15f0002 0x210c42a801780ae 0x28da00cc00b0002) (w 0x20f200ec0190046 0x210200fc8511812 0x1a4200dc8610036 0x82466081b100ba))) (q (q (w 0x1ddc36986dd040a 0x1e0c0f18145091a 0x13b448a8ca10442 0xb54669834b1ade) (w 0x21d40ec85b9011a 0x86000800b0502 0x234084808500a1 0x860cb8020804b)) (q (w 0x9401080070f71 0x2b7c47a8009087e 0x23408a88b91082 0x6e00f80410036) (w 0x40456c86250029 0x2b7c47a86310012 0x6c45c884110e2 0x6e005801f011a)))))) (q (q (q (q (q (w 0x864aa803f0225 0x140c187868b1415 0x843dc40258016 0x22e442087cd004a) (w 0x7c43480fd022a 0x6400f801d0036 0x24ea00dc81710d2 0x32400c801b1172)) (q (w 0x5c42140198032 0x6200bc00b0002 0x64038801709aa 0xf200bc01f002e) (w 0x25aa00cc107012a 0x9c0d1401b8002 0x5200ec07300ce 0x2c039806700b2))) (q (q (w 0x3f40898136802b 0xea00ec01d003f 0x2902010c3bb011e 0x96004855b0c9a) (w 0x158c05489db09bd 0x1cc010802508e6 0x17e431880fd003a 0x3f400a801e803b)) (q (w 0x27f40fb85ae802b 0x17e41f3802508f6 0xc458d800b0006 0xe00e80150056) (w 0xbdc03185f30095 0x39200ac00b032e 0x2b421d401d801e 0x14940b289df1aee)))) (q (q (q (w 0x68c00a801d09da 0x2341f68d71010a 0x2c0cb828108ce 0x241dd849e802b) (w 0x7e1ca808d02ca 0x25ec4ef81d10f49 0xa0423380650136 0x860058631032e)) (q (w 0x17cc387806f08f1 0x7417b80631246 0x7c2b1802109da 0x21c431885f9002a) (w 0x119c14085bd0066 0x21b440b804f00ca 0x326c5e387b910d2 0x3c00583ed000e))) (q (q (w 0x21c400187b8800f 0x140c1878043137e 0x21a440b87cd009e 0x28dc1f68c9b178e) (w 0x1c000800b0046 0x6c064801b002e 0x6c64d81148007 0x2e3c16740038006)) (q (w 0x1a443db82050356 0x24c436e86d70022 0xf34085810d0eee 0x24ec62e846917c6) (w 0x16dc426885510a2 0x2c4e081d91092 0x34059800f0002 0xe00b800310a2))))) (q (q (q (w 0x6c03a8b8310a1 0x229400940038006 0xa003c8611242 0x2f2a003c0070906) (w 0x62006c00b00ca 0x4607a817d00fe 0x443dc81970019 0x38c06e887b09f6)) (q (w 0x21b42de83a31052 0x2c00780030026 0x110c2428702801b 0x1c2c391875715ae) (w 0x21ec1878b650f32 0x1f3427e819501c6 0x205c43a8829001a 0x4c43685bd0746))) (q (q (w 0x2184007800b0006 0xc241800710d2 0x22003c0130192 0x6043fb8585082e) (w 0x3c00980070a9a 0x36286887a8013 0x1a2c5058b2f0f71 0x243e6830f0a0e)) (q (w 0x4c003800d1052 0xc00280030016 0x43278b3d000b 0x57c00288f30006) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h12 h15 h28 h41 h44 h58 h59 h64 h76 h79 h80 h92 h116 h120 h122 h128 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u105 := (R u41 Z2064 41)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u41 Z2924 41) 57)
  have u49 := (R u57 (R u41 Z2926 41) 57)
  have u25 := (R u57 (R u41 Z2928 41) 57)
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u33 := (R u41 (R u37 (R u1 Z1677 1) 37) 41)
  have good : Claims4 f s2753348 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z4039,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,Z1008,Z1866,(R u120 Z2841 120)⟩,⟨(R u76 Z187 76),Z1199,(R u120 Z2057 120),(R Z3262 u128 128)⟩,⟨Z503,Z1507,Z2344,Z3579⟩,⟨(R u79 Z765 79),(R (R Z1628 u28 28) u64 64),(R Z2483 u80 80),Z3817⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4069,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1906 37),(R u121 Z2939 121)⟩,⟨(R Z298 u69 69),(R u120 Z1226 120),(R Z2169 u122 122),Z3339⟩,⟨(R u76 Z547 76),Z1532,Z2371,Z3652⟩,⟨(R u85 (R u65 Z868 65) 85),Z1724,(R (R Z2593 u116 116) u122 122),Z3879⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4111 u60 60),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1106 85),(R u37 Z1961 37),(R (R (R Z3101 u92 92) u122 122) u128 128)⟩,⟨(R Z403 u80 80),(R (R Z1314 u28 28) u58 58),(R u76 Z2256 76),Z3456⟩,⟨(R (R (R u76 Z617 76) u80 80) u92 92),Z1551,Z2394,Z3712⟩,⟨Z923,Z1760,(R (R Z2672 u56 56) u60 60),Z3948⟩⟩,⟨⟨⟨Z151,(R Z4130 u60 60),Z151,Z151⟩,(R u85 Z1157 85),Z2020,Z3204⟩,⟨Z478,Z1393,(R u101 Z2304 101),Z3519⟩,⟨Z694,(R u79 Z1587 79),(R u79 Z2427 79),Z3775⟩,⟨Z956,Z1809,(R u120 Z2794 120),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4052,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1014 u28 28),(R u37 Z1873 37),Z2851⟩,⟨(R Z270 u5 5),Z1214,(R u57 (R u41 Z2076 41) 57),Z3319⟩,⟨Z512,Z1513,Z2349,Z3614⟩,⟨(R (R u79 Z773 79) u80 80),(R (R Z1632 u28 28) u64 64),(R (R Z2487 u80 80) u128 128),Z3824⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4076 u60 60),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1069 85),(R u37 Z1913 37),(R u121 Z3026 121)⟩,⟨(R u79 Z335 79),(R u121 Z1268 121),(R Z2217 u105 105),Z3399⟩,⟨Z554,Z1538,Z2375,Z3658⟩,⟨Z894,Z1732,(R (R Z2618 u49 49) u59 59),Z3883⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4116,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1110 85),(R u101 Z1985 101),(R u121 Z3137 121)⟩,⟨(R u1 Z408 1),(R Z1339 u122 122),Z2260,Z3475⟩,⟨(R u79 Z645 79),Z1557,(R u79 Z2412 79),Z3718⟩,⟨Z929,Z1770,(R u101 (R u85 Z2742 85) 101),Z3953⟩⟩,⟨⟨⟨Z173,(R Z4138 u60 60),Z173,Z173⟩,(R u85 Z1168 85),(R Z2034 u56 56),(R Z3209 u122 122)⟩,⟨(R u76 Z488 76),(R u85 Z1475 85),(R u101 Z2317 101),Z3545⟩,⟨Z705,Z1592,Z2437,Z3782⟩,⟨Z969,Z1814,Z2799,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4056,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1036 u92 92),(R u101 Z1891 101),(R (R u120 (R Z2907 u116 116) 120) u128 128)⟩,⟨Z287,(R u120 Z1218 120),(R u41 Z2122 41),Z3325⟩,⟨(R (R Z534 u12 12) u15 15),Z1517,Z2361,Z3618⟩,⟨Z791,(R (R Z1656 u80 80) u128 128),(R (R Z2563 u49 49) u58 58),Z3861⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4082,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1078 21),(R u101 Z1934 101),(R u121 Z3036 121)⟩,⟨(R Z349 u69 69),(R u121 Z1280 121),Z2221,Z3422⟩,⟨(R u76 Z593 76),Z1542,Z2379,Z3665⟩,⟨Z899,Z1751,(R Z2644 u116 116),Z3902⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4121 u60 60),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1129,(R u101 Z1995 101),(R u121 Z3150 121)⟩,⟨(R u65 Z446 65),(R (R (R Z1364 u25 25) u28 28) u59 59),(R u76 Z2264 76),Z3506⟩,⟨Z651,Z1566,Z2416,Z3724⟩,⟨Z936,Z1775,Z2771,Z3984⟩⟩,⟨⟨⟨Z177,(R Z4151 u60 60),Z177,Z177⟩,Z1180,Z2046,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨Z495,(R u85 Z1487 85),Z2332,Z3568⟩,⟨(R Z718 u80 80),(R u79 Z1598 79),(R Z2457 u44 44),Z3787⟩,⟨Z980,Z1830,Z2824,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4063,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z1041 u92 92) u116 116),(R u101 Z1898 101),(R (R u120 (R Z2911 u116 116) 120) u128 128)⟩,⟨Z291,Z1222,(R (R Z2164 u105 105) u122 122),Z3331⟩,⟨(R u79 (R u76 Z543 76) 79),Z1524,Z2367,Z3635⟩,⟨(R (R Z798 u12 12) u15 15),(R u101 (R u65 Z1698 65) 101),(R (R Z2588 u116 116) u122 122),Z3874⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4090,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1085 21),(R u101 Z1939 101),(R u121 Z3040 121)⟩,⟨Z392,(R (R (R Z1310 u25 25) u28 28) u58 58),Z2252,Z3430⟩,⟨(R (R u76 Z613 76) u80 80),Z1546,Z2385,Z3689⟩,⟨Z906,Z1755,Z2651,(R Z3915 u60 60)⟩⟩,⟨⟨⟨Z139,Z4125,Z139,Z139⟩,(R u21 Z1140 21),(R u101 Z1999 101),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨Z466,(R Z1389 u92 92),(R u76 Z2269 76),Z3512⟩,⟨(R Z669 u69 69),Z1583,(R u79 Z2421 79),Z3760⟩,⟨Z945,Z1799,(R u120 Z2790 120),Z3994⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4158,(R u76 Z182 76),(R u76 Z182 76)⟩,Z1190,(R u120 Z2051 120),(R Z3258 u128 128)⟩,⟨(R u76 Z499 76),Z1501,Z2340,Z3574⟩,⟨(R Z723 u80 80),Z1608,(R (R Z2461 u44 44) u64 64),Z3799⟩,⟨Z985,(R Z1843 u44 44),(R u120 Z2837 120),Z4024⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4040,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1010 u28 28),(R Z1868 u116 116),(R u120 Z2842 120)⟩,⟨Z190,(R Z1205 u56 56),(R u57 (R u41 Z2067 41) 57),Z3263⟩,⟨Z504,Z1510,Z2345,Z3591⟩,⟨(R u79 Z767 79),(R (R Z1629 u28 28) u64 64),(R (R Z2484 u80 80) u128 128),Z3820⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4071,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1060 85),(R u37 Z1907 37),(R u121 Z2941 121)⟩,⟨Z300,(R u120 Z1227 120),Z2170,Z3341⟩,⟨(R u76 Z548 76),Z1533,Z2372,Z3653⟩,⟨(R u85 (R u65 Z873 65) 85),Z1726,Z2594,Z3880⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4113,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1107 85),(R u37 Z1969 37),(R (R (R Z3102 u92 92) u116 116) u122 122)⟩,⟨(R Z404 u80 80),(R (R Z1336 u92 92) u122 122),Z2257,Z3458⟩,⟨Z618,Z1552,Z2399,Z3713⟩,⟨Z924,Z1761,(R u37 (R u21 Z2710 21) 37),Z3950⟩⟩,⟨⟨⟨Z157,Z4131,Z157,Z157⟩,(R u85 Z1159 85),Z2022,(R (R Z3205 u122 122) u128 128)⟩,⟨Z479,(R u21 Z1449 21),(R u101 Z2310 101),Z3521⟩,⟨Z695,Z1588,(R u79 Z2428 79),Z3776⟩,⟨Z959,Z1810,(R u120 Z2795 120),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4053,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1015 u28 28),(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2858⟩,⟨Z284,(R u120 Z1215 120),(R u57 (R u41 Z2080 41) 57),Z3321⟩,⟨Z528,Z1514,Z2356,Z3615⟩,⟨(R (R u79 Z774 79) u80 80),(R (R Z1653 u80 80) u92 92),(R u121 Z2516 121),Z3825⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4077,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 (R Z1075 u69 69) 85),Z1931,(R u121 Z3027 121)⟩,⟨(R u79 Z343 79),(R u121 Z1271 121),(R Z2218 u105 105),Z3412⟩,⟨(R u79 Z556 79),Z1539,Z2376,Z3660⟩,⟨Z896,(R Z1734 u33 33),(R Z2641 u116 116),Z3885⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4117,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1111 85),(R u101 Z1986 101),(R u121 Z3138 121)⟩,⟨(R u1 Z417 1),(R (R Z1340 u92 92) u122 122),Z2261,Z3488⟩,⟨(R u79 Z647 79),Z1558,Z2413,Z3719⟩,⟨Z930,Z1771,(R u101 (R u85 Z2746 85) 101),Z3954⟩⟩,⟨⟨⟨Z174,Z4143,Z174,Z174⟩,(R u85 Z1169 85),(R u120 Z2043 120),(R (R Z3210 u122 122) u128 128)⟩,⟨(R u76 Z489 76),(R u85 Z1481 85),(R Z2325 u105 105),Z3563⟩,⟨Z707,(R u79 Z1595 79),Z2439,Z3783⟩,⟨Z970,Z1817,Z2804,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4057,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1037 u92 92) u116 116),(R u101 Z1894 101),(R u120 (R Z2908 u116 116) 120)⟩,⟨Z288,Z1219,Z2135,Z3326⟩,⟨(R u79 (R u76 Z539 76) 79),Z1518,Z2362,Z3619⟩,⟨Z792,(R (R (R Z1657 u80 80) u92 92) u128 128),(R (R Z2565 u49 49) u58 58),Z3866⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4084,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1080 21),(R u101 Z1936 101),(R u121 Z3037 121)⟩,⟨Z353,Z1288,(R Z2222 u105 105),Z3424⟩,⟨(R u76 Z600 76),Z1543,Z2381,Z3668⟩,⟨Z901,Z1752,(R Z2645 u116 116),Z3907⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4122,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1130 21),(R u101 Z1996 101),Z3158⟩,⟨(R Z455 u105 105),(R (R (R Z1365 u25 25) u28 28) u59 59),(R u76 Z2265 76),Z3508⟩,⟨(R u79 Z656 79),Z1571,(R u79 Z2417 79),Z3756⟩,⟨Z941,(R Z1791 u33 33),(R Z2775 u56 56),Z3986⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4152,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1182,(R u120 Z2047 120),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R u76 Z496 76),(R u85 Z1488 85),Z2333,Z3569⟩,⟨(R Z719 u80 80),(R u79 Z1599 79),(R (R Z2458 u44 44) u64 64),Z3789⟩,⟨Z981,(R Z1839 u44 44),Z2826,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4064,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1044 21),(R u101 Z1901 101),(R u121 Z2935 121)⟩,⟨Z292,(R u120 Z1223 120),(R (R Z2166 u105 105) u122 122),Z3333⟩,⟨(R u79 (R u76 Z544 76) 79),Z1527,Z2368,Z3639⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1704 65) 101),(R (R Z2589 u116 116) u122 122),Z3875⟩⟩,⟨⟨⟨Z87,(R Z4098 u60 60),Z87,Z87⟩,(R u85 Z1103 85),(R u101 Z1940 101),(R u121 Z3041 121)⟩,⟨(R Z400 u80 80),(R (R (R Z1311 u25 25) u28 28) u58 58),(R u76 Z2253 76),Z3447⟩,⟨(R (R (R u76 Z614 76) u80 80) u92 92),Z1548,Z2387,Z3707⟩,⟨Z920,Z1756,Z2657,Z3942⟩⟩,⟨⟨⟨Z141,Z4126,Z141,Z141⟩,(R u21 Z1142 21),Z2009,(R (R Z3183 u58 58) u61 61)⟩,⟨Z469,(R Z1390 u92 92),Z2270,Z3514⟩,⟨Z671,Z1584,(R u79 Z2424 79),Z3762⟩,⟨Z946,Z1800,(R u120 Z2791 120),Z3995⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z4165 u60 60),(R u76 Z184 76),(R u76 Z184 76)⟩,Z1193,(R u120 Z2053 120),(R Z3259 u128 128)⟩,⟨(R u76 Z500 76),Z1503,Z2341,Z3575⟩,⟨(R u79 Z761 79),Z1614,Z2463,Z3800⟩,⟨Z988,(R Z1844 u44 44),(R u120 Z2838 120),(R Z4031 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4047 u60 60),(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1011 u28 28),(R Z1869 u116 116),Z2849⟩,⟨Z247,(R Z1206 u56 56),(R u57 (R u41 Z2070 41) 57),Z3317⟩,⟨Z505,Z1511,Z2346,Z3604⟩,⟨(R (R u79 Z771 79) u80 80),(R Z1630 u64 64),(R (R Z2485 u80 80) u128 128),Z3821⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4072,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1062 85),(R u37 Z1908 37),(R u121 Z2943 121)⟩,⟨(R u79 Z331 79),(R u120 Z1228 120),(R u41 Z2185 41),Z3372⟩,⟨(R u79 Z550 79),Z1536,Z2373,Z3654⟩,⟨(R u85 (R u65 Z875 65) 85),Z1727,(R (R Z2615 u49 49) u59 59),Z3881⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4114,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1108 85),(R u37 Z1970 37),(R (R (R (R Z3104 u92 92) u116 116) u122 122) u128 128)⟩,⟨(R Z405 u80 80),(R (R Z1337 u92 92) u122 122),(R u76 Z2258 76),Z3470⟩,⟨(R (R Z640 u5 5) u15 15),Z1553,Z2409,Z3715⟩,⟨Z926,Z1763,(R u37 (R u21 Z2716 21) 37),Z3951⟩⟩,⟨⟨⟨Z160,Z4132,Z160,Z160⟩,(R u85 Z1166 85),Z2026,(R (R Z3206 u122 122) u128 128)⟩,⟨(R Z481 u12 12),(R u21 Z1461 21),(R u101 Z2311 101),Z3524⟩,⟨Z697,(R u79 Z1589 79),Z2429,Z3778⟩,⟨Z967,Z1811,Z2796,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4054,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1018,(R u101 Z1889 101),(R u120 Z2895 120)⟩,⟨Z285,Z1216,(R u57 (R u41 Z2083 41) 57),Z3322⟩,⟨Z532,Z1515,Z2358,Z3616⟩,⟨(R (R u79 Z775 79) u80 80),(R (R Z1654 u92 92) u128 128),Z2541,Z3830⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4078,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1076,(R u101 Z1932 101),(R u121 Z3028 121)⟩,⟨(R u79 Z344 79),(R u121 Z1274 121),(R Z2219 u105 105),Z3415⟩,⟨(R u79 Z557 79),Z1540,Z2377,Z3661⟩,⟨Z897,Z1749,(R Z2642 u116 116),Z3886⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4118,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1112 85),(R u101 Z1987 101),(R u121 Z3143 121)⟩,⟨(R u65 Z434 65),Z1341,(R u76 Z2262 76),Z3495⟩,⟨(R u79 Z648 79),Z1560,Z2414,Z3721⟩,⟨Z932,Z1773,Z2753,(R Z3958 u60 60)⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z4145 u60 60),(R u76 Z175 76),(R u76 Z175 76)⟩,(R u85 Z1170 85),Z2044,Z3211⟩,⟨Z491,(R u85 Z1482 85),Z2329,Z3564⟩,⟨Z715,(R u79 Z1596 79),Z2444,Z3784⟩,⟨Z971,Z1818,Z2806,(R Z4011 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4058,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R Z1039 u92 92) u116 116),(R u101 Z1895 101),(R (R u120 Z2909 120) u128 128)⟩,⟨Z289,Z1220,(R (R Z2143 u44 44) u58 58),Z3327⟩,⟨(R u76 Z541 76),Z1519,Z2365,Z3620⟩,⟨Z793,(R (R (R Z1658 u80 80) u92 92) u128 128),(R Z2567 u58 58),Z3868⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4086,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1082 21),(R u101 Z1937 101),(R u121 Z3038 121)⟩,⟨Z378,Z1305,Z2250,Z3427⟩,⟨(R u76 Z606 76),Z1544,Z2382,Z3670⟩,⟨Z903,Z1753,Z2646,Z3908⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4123,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1131 21),(R u101 Z1997 101),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨Z459,(R (R Z1366 u28 28) u59 59),(R u76 Z2267 76),Z3509⟩,⟨(R u79 Z657 79),Z1580,(R u79 Z2418 79),Z3758⟩,⟨Z943,Z1796,(R Z2776 u56 56),Z3988⟩⟩,⟨⟨⟨Z179,(R Z4156 u60 60),Z179,Z179⟩,Z1187,Z2048,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R u76 Z497 76),Z1496,Z2335,Z3570⟩,⟨(R Z720 u80 80),Z1601,(R Z2459 u64 64),Z3791⟩,⟨Z982,(R Z1840 u44 44),(R Z2829 u56 56),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4066,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1046 21),(R u101 (R Z1904 u69 69) 101),(R u121 Z2936 121)⟩,⟨Z293,(R u120 Z1224 120),(R (R Z2167 u105 105) u122 122),Z3335⟩,⟨(R u79 (R u76 Z545 76) 79),Z1529,Z2369,Z3644⟩,⟨(R u21 (R u1 Z842 1) 21),Z1712,(R (R Z2591 u116 116) u122 122),Z3876⟩⟩,⟨⟨⟨Z88,Z4103,Z88,Z88⟩,(R u85 Z1104 85),Z1957,(R (R (R Z3099 u116 116) u122 122) u128 128)⟩,⟨(R Z401 u80 80),(R (R (R Z1312 u25 25) u28 28) u58 58),Z2254,Z3449⟩,⟨(R (R u76 Z615 76) u92 92),Z1549,Z2388,Z3708⟩,⟨Z921,Z1757,Z2663,Z3944⟩⟩,⟨⟨⟨Z147,Z4127,Z147,Z147⟩,(R u21 Z1144 21),Z2011,(R (R Z3184 u58 58) u64 64)⟩,⟨Z476,(R Z1391 u92 92),Z2276,Z3515⟩,⟨Z688,(R u79 Z1585 79),Z2425,Z3763⟩,⟨Z953,Z1801,(R u120 Z2792 120),Z3996⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4166 u60 60),(R u76 Z185 76),(R u76 Z185 76)⟩,Z1194,(R u120 Z2054 120),(R Z3260 u128 128)⟩,⟨(R u76 Z501 76),Z1504,Z2342,Z3577⟩,⟨(R u79 Z762 79),Z1620,Z2472,Z3810⟩,⟨Z989,Z1845,(R u120 Z2839 120),Z4034⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4050,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1013 u28 28),(R Z1870 u116 116),Z2850⟩,⟨Z262,Z1213,(R u57 (R u41 Z2074 41) 57),Z3318⟩,⟨Z510,Z1512,Z2348,Z3613⟩,⟨(R (R u79 Z772 79) u80 80),(R (R Z1631 u28 28) u64 64),(R (R Z2486 u80 80) u128 128),Z3823⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4073,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1066 85),(R u37 Z1911 37),(R (R u121 (R Z2945 u105 105) 121) u122 122)⟩,⟨(R u79 Z334 79),(R u121 Z1265 121),(R (R Z2195 u44 44) u59 59),Z3395⟩,⟨(R u79 Z551 79),Z1537,Z2374,Z3656⟩,⟨Z883,Z1728,(R (R Z2616 u49 49) u59 59),Z3882⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4115,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1109 85),(R u37 Z1972 37),(R u121 Z3132 121)⟩,⟨Z406,(R (R Z1338 u92 92) u122 122),(R u76 Z2259 76),Z3473⟩,⟨(R (R Z644 u5 5) u15 15),Z1554,Z2411,Z3716⟩,⟨Z927,Z1765,(R u101 (R u85 Z2736 85) 101),Z3952⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4134,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u85 Z1167 85),Z2029,(R (R Z3207 u122 122) u128 128)⟩,⟨(R u76 Z486 76),(R (R Z1470 u25 25) u61 61),(R u101 Z2316 101),Z3525⟩,⟨Z702,(R u79 Z1591 79),Z2435,Z3780⟩,⟨Z968,Z1813,Z2797,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4055,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1027,(R u101 Z1890 101),(R (R u120 (R Z2906 u116 116) 120) u128 128)⟩,⟨Z286,(R u120 Z1217 120),Z2117,Z3323⟩,⟨(R (R Z533 u12 12) u15 15),Z1516,Z2359,Z3617⟩,⟨(R u79 Z776 79),(R (R (R Z1655 u80 80) u92 92) u128 128),(R (R Z2562 u49 49) u58 58),Z3854⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4080,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1077 21),(R u101 Z1933 101),(R u121 Z3029 121)⟩,⟨(R u79 Z346 79),(R u121 Z1277 121),(R Z2220 u105 105),Z3420⟩,⟨Z558,Z1541,Z2378,Z3663⟩,⟨Z898,Z1750,(R Z2643 u116 116),Z3896⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4119,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1128,(R u101 Z1988 101),(R u121 Z3144 121)⟩,⟨(R u65 Z440 65),(R (R (R Z1363 u25 25) u28 28) u59 59),Z2263,Z3500⟩,⟨Z650,Z1562,(R u79 Z2415 79),Z3722⟩,⟨Z934,Z1774,Z2770,Z3982⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4148,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u85 Z1171 85),(R u120 Z2045 120),Z3231⟩,⟨Z492,(R u85 Z1484 85),Z2330,Z3566⟩,⟨Z717,Z1597,(R (R Z2456 u44 44) u64 64),Z3786⟩,⟨Z972,Z1822,Z2823,(R Z4012 u60 60)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4062 u60 60),Z35,Z35⟩,(R (R Z1040 u92 92) u116 116),(R u101 Z1896 101),(R (R u120 (R Z2910 u116 116) 120) u128 128)⟩,⟨Z290,(R u120 Z1221 120),Z2161,Z3328⟩,⟨(R u76 Z542 76),Z1520,Z2366,Z3632⟩,⟨Z797,(R u101 (R u65 Z1692 65) 101),Z2586,Z3873⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4088,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1083 21),(R u101 Z1938 101),(R u121 Z3039 121)⟩,⟨Z379,(R (R Z1309 u25 25) u28 28),Z2251,Z3428⟩,⟨(R (R (R u76 Z612 76) u80 80) u92 92),Z1545,Z2383,Z3672⟩,⟨Z904,Z1754,Z2650,Z3909⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4124,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1133 21),(R u101 Z1998 101),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨Z465,(R Z1388 u92 92),(R u76 Z2268 76),Z3510⟩,⟨(R u79 Z660 79),(R u79 Z1582 79),Z2420,Z3759⟩,⟨Z944,Z1797,(R Z2777 u56 56),Z3992⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4157 u60 60),(R u76 Z181 76),(R u76 Z181 76)⟩,Z1188,(R u120 Z2049 120),(R (R Z3236 u59 59) u64 64)⟩,⟨(R u76 Z498 76),Z1500,Z2339,Z3572⟩,⟨Z722,Z1606,(R (R Z2460 u44 44) u64 64),Z3792⟩,⟨Z983,(R Z1842 u44 44),(R Z2830 u56 56),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4068,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 Z1052 21),Z1905,(R u121 Z2938 121)⟩,⟨(R Z296 u69 69),Z1225,(R (R Z2168 u105 105) u122 122),Z3337⟩,⟨(R u76 Z546 76),Z1530,Z2370,Z3651⟩,⟨(R u85 (R u65 Z862 65) 85),Z1723,(R Z2592 u122 122),Z3878⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4104,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1105 85),Z1958,(R (R (R (R Z3100 u92 92) u116 116) u122 122) u128 128)⟩,⟨Z402,(R (R Z1313 u25 25) u58 58),Z2255,Z3452⟩,⟨(R (R (R u76 Z616 76) u80 80) u92 92),Z1550,Z2390,Z3710⟩,⟨Z922,Z1758,(R (R Z2669 u56 56) u60 60),Z3945⟩⟩,⟨⟨⟨Z148,Z4128,Z148,Z148⟩,(R u85 Z1156 85),Z2016,Z3194⟩,⟨Z477,(R Z1392 u92 92),(R u37 Z2278 37),Z3517⟩,⟨Z692,Z1586,(R u79 Z2426 79),Z3764⟩,⟨Z954,Z1808,(R u120 Z2793 120),Z3997⟩⟩,⟨⟨Z186,Z1196,(R u120 Z2056 120),(R Z3261 u128 128)⟩,⟨Z502,Z1506,Z2343,Z3578⟩,⟨(R u79 Z764 79),(R Z1627 u28 28),(R Z2482 u128 128),Z3816⟩,⟨Z990,(R Z1865 u116 116),(R u120 Z2840 120),Z4037⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
