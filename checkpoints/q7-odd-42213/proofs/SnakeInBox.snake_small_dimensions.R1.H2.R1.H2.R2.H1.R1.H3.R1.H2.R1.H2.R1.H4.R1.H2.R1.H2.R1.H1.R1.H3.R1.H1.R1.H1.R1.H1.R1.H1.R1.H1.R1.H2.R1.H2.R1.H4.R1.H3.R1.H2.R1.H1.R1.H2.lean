import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s2727481 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244399) (lf 57349) (lf 57349)) (lf 125905424130181) (lf 8486466157489704943750) (lf 131407143526599)) (node (node (lf 84122371432581) (lf 1597603) (lf 84122371432581) (lf 84122371432581)) (lf 1532077) (lf 16040730831) (lf 16040911023)) (node (node (lf 47830433718291) (lf 15772336214) (lf 47830433718291) (lf 47830433718291)) (lf 3959857203) (lf 9076798001593970114710) (lf 16980599003)) (node (lf 10805764239) (lf 139100906021021) (lf 17114603743) (lf 3326223))) (node (node (node (lf 1089541) (lf 9664225296) (lf 1089541) (lf 1089541)) (lf 6912598055) (lf 630851) (lf 136904835916005)) (node (node (lf 112710479126669) (lf 16912769148) (lf 112710479126669) (lf 112710479126669)) (lf 12685025453) (lf 15101206735) (lf 17248690353)) (node (node (lf 18143619768341) (lf 139653278580836) (lf 18143619768341) (lf 18143619768341)) (lf 101167217918116) (lf 14967070875) (lf 141304224522429)) (node (lf 1318945) (lf 8523341883) (lf 141302345490653) (lf 3309863))) (node (node (node (lf 882795696314450053) (lf 13087473688) (lf 882795696314450053) (lf 882795696314450053)) (lf 468400752277372964) (lf 1053962173398220994) (lf 16712016041)) (node (node (lf 2951623176328392572936) (lf 13087703092) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 4228243471) (lf 12470404365078690807826) (lf 2023635)) (node (lf 101165808427144) (lf 136351858458776) (lf 16980353243) (lf 9445881521099733975230)) (node (lf 15100813465) (lf 565315) (lf 1876069) (lf 3293509))) (node (node (node (lf 11208417415) (lf 117658213859356) (lf 11208417415) (lf 11208417415)) (lf 101716705222793) (lf 15906611405) (lf 16980484325)) (node (node (lf 12013756563) (lf 15435874371) (lf 12013756563) (lf 12013756563)) (lf 3288719377) (lf 48934106587159) (lf 141303956299961)) (node (lf 2213753419977885646860) (lf 4094124061) (lf 69825498701915) (lf 3187075)) (node (lf 1351717) (lf 13758931077) (lf 1044961022799544484) (lf 3342673)))) (node (node (node (node (lf 286727) (lf 3162491) (lf 286727) (lf 286727)) (lf 125906229436549) (lf 15638077639) (lf 9076870068535266394310)) (node (node (lf 11342520453) (lf 15033720928) (lf 11342520453) (lf 11342520453)) (lf 1925295) (lf 13893165199) (lf 140203773452495)) (node (node (lf 5838659603) (lf 125359358771296) (lf 5838659603) (lf 5838659603)) (lf 12550840499) (lf 66526963769369) (lf 9372081034554964132026)) (node (lf 12819062935) (lf 139100905906333) (lf 140202699579599) (lf 3293461))) (node (node (node (lf 4630585349) (lf 125353990062096) (lf 4630585349) (lf 4630585349)) (lf 127005338443943) (lf 745551) (lf 15638257833)) (node (node (lf 918828892453732493) (lf 11274838056) (lf 918828892453732493) (lf 918828892453732493)) (lf 11611185293) (lf 1712333) (lf 1153052362329948336)) (node (node (lf 396334361072549908) (lf 138553901154406) (lf 396334361072549908) (lf 396334361072549908)) (lf 3422871575) (lf 68725987057755) (lf 1153060609606779068)) (node (lf 2214830097) (lf 139650796044462) (lf 123709890896033) (lf 3244331))) (node (node (node (lf 4764803079) (lf 126454038577176) (lf 4764803079) (lf 4764803079)) (lf 97318121824421) (lf 7315529805) (lf 876643)) (node (node (lf 97317584773257) (lf 126455917625396) (lf 97317584773257) (lf 97317584773257)) (lf 12819243183) (lf 14698602707) (lf 2056371)) (node (lf 10537361555) (lf 4094124083) (lf 16980386013) (lf 141304359002361)) (node (lf 123705863938193) (lf 1614019) (lf 59930162274341) (lf 3293511))) (node (node (node (lf 13745036271623) (lf 10469859356) (lf 13745036271623) (lf 13745036271623)) (lf 8560118005452542083208) (lf 1695823) (lf 16980484269)) (node (node (lf 29138736029715) (lf 1597547) (lf 29138736029715) (lf 29138736029715)) (lf 3288670225) (lf 52232641470487) (lf 1153058410315186360)) (node (lf 121506840682651) (lf 4094074925) (lf 69825364451415) (lf 3260675)) (node (lf 55528894308389) (lf 56630151012359) (lf 61029942616103) (lf 3178845)))) (node (node (node (node (lf 1335429) (lf 3309947) (lf 1335429) (lf 1335429)) (lf 8412526037914533249156) (lf 15637979273) (lf 9076870068535266164902)) (node (node (lf 11342651529) (lf 15436374118) (lf 11342651529) (lf 11342651529)) (lf 1417261) (lf 8781650092566125265038) (lf 17248936173)) (node (node (lf 118207768879251) (lf 136354475212896) (lf 118207768879251) (lf 118207768879251)) (lf 32988906012692) (lf 8255152219) (lf 68726792364093)) (node (lf 14966513807) (lf 1135011022429847708) (lf 9371954918371161194702) (lf 3293467))) (node (node (node (lf 4630814725) (lf 138548129792016) (lf 4630814725) (lf 4630814725)) (lf 8486285992611741450374) (lf 1679555) (lf 16712016101)) (node (node (lf 11745239183) (lf 125355600674856) (lf 11745239183) (lf 11745239183)) (lf 15906218125) (lf 14027432081) (lf 1007699)) (node (node (lf 101715631349911) (lf 16912449643) (lf 101715631349911) (lf 101715631349911)) (lf 3355754518) (lf 53332555702301) (lf 69827243532351)) (node (lf 53328528744465) (lf 4094042145) (lf 1153045214564941984) (lf 3178801))) (node (node (node (lf 4765048839) (lf 138548666662936) (lf 4765048839) (lf 4765048839)) (lf 97318121824393) (lf 6241755149) (lf 1925347)) (node (node (lf 7674638256168252850316) (lf 138550545711156) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16040452263) (lf 14765670596) (lf 1126035161941164210)) (node (lf 12550627475) (lf 12819341499) (lf 139103322218653) (lf 141304358969569)) (node (lf 303139) (lf 1613893) (lf 486444291670442020) (lf 3244363))) (node (node (node (lf 22541666230281) (lf 139648446742556) (lf 22541666230281) (lf 22541666230281)) (lf 876589) (lf 6375989319) (lf 9298226494919463764140)) (node (node (lf 29138736029701) (lf 16912449603) (lf 29138736029701) (lf 29138736029701)) (lf 11879702673) (lf 396364601467912214) (lf 2056315)) (node (lf 846764701413228684) (lf 8389107757) (lf 123710025195735) (lf 3178761)) (node (lf 55528894275589) (lf 14430101703) (lf 61029808136231) (lf 3211615)))) (node (node (node (node (lf 1597575) (lf 9663963152) (lf 1597575) (lf 1597575)) (lf 56628003282983) (lf 127556637982856) (lf 57731273498665)) (node (node (lf 9887797121270329483268) (lf 1925283) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 4094009381) (lf 1513254010252525584) (lf 17248919785)) (node (node (lf 14429642899) (lf 15301697636) (lf 14429642899) (lf 14429642899)) (lf 103915996995749) (lf 14967087323) (lf 68726725247036)) (node (lf 999903581619568790) (lf 8523341883) (lf 436900847076180000) (lf 3227941))) (node (node (node (lf 13221568645) (lf 10939990040) (lf 13221568645) (lf 13221568645)) (lf 26940786663461) (lf 1794255) (lf 15638241449)) (node (node (lf 927837190414786694) (lf 136350717116456) (lf 927837190414786694) (lf 927837190414786694)) (lf 7449485359) (lf 15101206673) (lf 679987)) (node (node (lf 87971199107208) (lf 138555109113976) (lf 87971199107208) (lf 87971199107208)) (lf 136901614280857) (lf 12839492372788972978204) (lf 69827176415294)) (node (lf 10805813401) (lf 34088887386144) (lf 1859683) (lf 3350935))) (node (node (node (lf 13355786375) (lf 92369446043676) (lf 13355786375) (lf 13355786375)) (lf 97318121808009) (lf 15906513101) (lf 68726792429613)) (node (node (lf 1543675923) (lf 15033172035) (lf 1543675923) (lf 1543675923)) (lf 8781505959783715618958) (lf 1802436) (lf 17114783975)) (node (lf 51129505521691) (lf 16845856923) (lf 139103053652125) (lf 17249050849)) (node (lf 1351843) (lf 1876165) (lf 125909316706469) (lf 3178833))) (node (node (node (lf 9731907719) (lf 12080930868) (lf 9731907719) (lf 9731907719)) (lf 876603) (lf 7449731087) (lf 13503516619794991923246)) (node (node (lf 10182836929063844724740) (lf 123159664394326) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 11879653521) (lf 999917328870719638) (lf 8523833435)) (node (lf 990895282853224588) (lf 68723570810909) (lf 140202833862871) (lf 3293449)) (node (lf 95119098552453) (lf 14430036103) (lf 495453140528185382) (lf 3195245))))) (node (node (node (node (node (lf 286725) (lf 3285391) (lf 286725) (lf 286725)) (lf 99517413499013) (lf 14027382981) (lf 127008828350631)) (node (node (lf 9731907717) (lf 14362001443) (lf 9731907717) (lf 9731907717)) (lf 1925293) (lf 14027448463) (lf 17114718415)) (node (node (lf 1677910023) (lf 136353804124246) (lf 1677910023) (lf 1677910023)) (lf 3557187603) (lf 66526963769431) (lf 16980598971)) (node (lf 12819112087) (lf 103915996946589) (lf 140202699612375) (lf 3178773))) (node (node (node (lf 872488965) (lf 13087408144) (lf 872488965) (lf 872488965)) (lf 6912532487) (lf 745549) (lf 15638257893)) (node (node (lf 95118293049477) (lf 17046683683) (lf 95118293049477) (lf 95118293049477)) (lf 11879686285) (lf 123709085573265) (lf 1153052362330144976)) (node (node (lf 48930482233367) (lf 15435915366) (lf 48930482233367) (lf 48930482233367)) (lf 103366241173668) (lf 14698569883) (lf 139104127525053)) (node (lf 18143888220177) (lf 8523341871) (lf 123710025212065) (lf 3326247))) (node (node (node (lf 1105927) (lf 117657945423896) (lf 1105927) (lf 1105927)) (lf 468396903785332744) (lf 1679437) (lf 1925227)) (node (node (lf 2951695242168969052168) (lf 117659824472116) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 7449600047) (lf 1761491) (lf 2023603)) (node (lf 1269787) (lf 136351858360472) (lf 14832853149) (lf 9445881521099197104318)) (node (lf 15100813457) (lf 581699) (lf 59930162520101) (lf 3342661))) (node (node (node (lf 13355901063) (lf 123155772080156) (lf 13355901063) (lf 13355901063)) (lf 6789194545579406164104) (lf 14832738445) (lf 15906676941)) (node (node (lf 14161240211) (lf 15436636262) (lf 14161240211) (lf 14161240211)) (lf 3288703017) (lf 52232775720983) (lf 136905775456441)) (node (lf 3394345040695296950284) (lf 8389107771) (lf 53332690001999) (lf 3195139)) (node (lf 29140078370853) (lf 15369543813) (lf 1062975421309026468) (lf 3162451)))) (node (node (node (node (lf 548883) (lf 3187075) (lf 548883) (lf 548883)) (lf 6641602578041397330052) (lf 14027382921) (lf 9076870068535266394278)) (node (node (lf 92919001391241) (lf 15301640227) (lf 92919001391241) (lf 92919001391241)) (lf 1532067) (lf 16040845519) (lf 140203773452463)) (node (node (lf 5838659591) (lf 126458870415456) (lf 5838659591) (lf 5838659591)) (lf 12148170899) (lf 1794139) (lf 2072701)) (node (lf 14966546583) (lf 851282596235411612) (lf 14967038159) (lf 3227927))) (node (node (node (lf 1409392645) (lf 126453501706256) (lf 1409392645) (lf 1409392645)) (lf 127004935774343) (lf 745539) (lf 16712016103)) (node (node (lf 918828892453707908) (lf 13087604776) (lf 918828892453707908) (lf 918828892453707908)) (lf 15906218149) (lf 14027432081) (lf 1153052362061512880)) (node (node (lf 396330512580509704) (lf 139653412798566) (lf 396330512580509704) (lf 396330512580509704)) (lf 4228177943) (lf 53332555816989) (lf 1139548160517701820)) (node (lf 53328528777233) (lf 4228358193) (lf 141302345474209) (lf 3260715))) (node (node (node (lf 2617368583) (lf 10201423896) (lf 2617368583) (lf 2617368583)) (lf 101716168335525) (lf 6241755205) (lf 1007723)) (node (node (lf 6493974569610265067656) (lf 12080472116) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16040468655) (lf 14430134419) (lf 1859795)) (node (lf 12550643867) (lf 8254890043) (lf 15101304989) (lf 17249067261)) (node (lf 123705863905425) (lf 1630403) (lf 486445941139456068) (lf 3342663))) (node (node (node (lf 22541666164743) (lf 15771861020) (lf 22541666164743) (lf 22541666164743)) (lf 8560118009301034123400) (lf 5436465223) (lf 15906480301)) (node (node (lf 29139004465171) (lf 1925315) (lf 29139004465171) (lf 29139004465171)) (lf 11215841098488869093392) (lf 52232641372183) (lf 140754200477880)) (node (lf 121508719730843) (lf 4094074909) (lf 69825364418639) (lf 3293443)) (node (lf 55528088969221) (lf 56630687883271) (lf 57731273252903) (lf 3277149)))) (node (node (node (node (lf 1597573) (lf 3342715) (lf 1597573) (lf 1597573)) (lf 8412526040113556504708) (lf 127557309087940) (lf 9076870067985174806694)) (node (node (lf 6198790635083801870468) (lf 876579) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3288703013) (lf 1712209) (lf 17248936169)) (node (node (lf 10268893319) (lf 138553498501216) (lf 10268893319) (lf 10268893319)) (lf 29140413874196) (lf 6376087635) (lf 68727664902236)) (node (lf 14966841495) (lf 1135011022027194524) (lf 1843297) (lf 3178785))) (node (node (node (lf 2508919334607006007301) (lf 139647641436176) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 1035920284480454790) (lf 1794253) (lf 1908965)) (node (node (lf 13892722831) (lf 126455112319016) (lf 13892722831) (lf 13892722831)) (lf 1433647) (lf 1843409) (lf 1007667)) (node (node (lf 101715094462601) (lf 16913358972) (lf 101715094462601) (lf 101715094462601)) (lf 4161060886) (lf 68725987057693) (lf 69826438225983)) (node (lf 6509830169) (lf 34088887386144) (lf 9445746397716005126304) (lf 3211569))) (node (node (node (lf 9597689991) (lf 139648178307096) (lf 9597689991) (lf 9597689991)) (lf 128104984289447) (lf 7315496973) (lf 2056427)) (node (node (lf 7674638256168252850312) (lf 139650057355316) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12819226767) (lf 1802450) (lf 17114800375)) (node (lf 14698111123) (lf 12685107355) (lf 16980353229) (lf 17249067233)) (node (lf 319523) (lf 1459208065340948484) (lf 486445941139210276) (lf 3260747))) (node (node (node (lf 9739988966106397196292) (lf 11274616867) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 385059) (lf 7449731143) (lf 1957999)) (node (node (lf 29139004465157) (lf 16913031292) (lf 29139004465157) (lf 29139004465157)) (lf 97318390276241) (lf 423386749323493398) (lf 8523849851)) (node (lf 990879889489084556) (lf 8389107741) (lf 140202833862875) (lf 3211529)) (node (lf 88253503491431971867082756) (lf 15503843527) (lf 495453140528414790) (lf 3293535)))) (node (node (node (node (lf 1335443) (lf 10939924496) (lf 1335443) (lf 1335443)) (lf 2751782919) (lf 127557309087880) (lf 66527500754985)) (node (node (lf 86321394720901) (lf 16643981347) (lf 86321394720901) (lf 86321394720901)) (lf 7315234853) (lf 15101206735) (lf 17248919761)) (node (node (lf 14429642887) (lf 15772450916) (lf 14429642887) (lf 14429642887)) (lf 103916265447589) (lf 14832853203) (lf 141304224768221)) (node (lf 999903581619568782) (lf 516143) (lf 436900847076114464) (lf 3309861))) (node (node (node (lf 11074117765) (lf 92369177608216) (lf 11074117765) (lf 11074117765)) (lf 22542605918217) (lf 1925327) (lf 2040041)) (node (node (lf 1187857) (lf 138549740404776) (lf 1187857) (lf 1187857)) (lf 4228243495) (lf 1728595) (lf 67076786634802)) (node (node (lf 101165808427158) (lf 139654620758136) (lf 101165808427158) (lf 101165808427158)) (lf 136901614182553) (lf 15101305051) (lf 69826371108926)) (node (lf 10805813393) (lf 4161142816) (lf 6913040483) (lf 3178821))) (node (node (node (lf 10134610055) (lf 98966515908636) (lf 10134610055) (lf 10134610055)) (lf 128104984289445) (lf 14832738501) (lf 59930162339885)) (node (node (lf 5570207763) (lf 15033983072) (lf 5570207763) (lf 5570207763)) (lf 1450033) (lf 1761367) (lf 17114783959)) (node (lf 51129505521685) (lf 9224227824150620029082) (lf 9298167940976811278492) (lf 17249018081)) (node (lf 1368227) (lf 1613957) (lf 128108474179749) (lf 3211601))) (node (node (node (lf 92919001325703) (lf 548899) (lf 92919001325703) (lf 92919001325703)) (lf 10994736881380318609442) (lf 4058707078566841466894) (lf 13503584176538449985582)) (node (node (lf 10182836931262867980292) (lf 125358687682646) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 797232803100295312) (lf 1108007568553951382) (lf 8523833403)) (node (lf 10805797007) (lf 95509714816837451367415836) (lf 15101321431) (lf 3326217)) (node (lf 125905692598437) (lf 15503777927) (lf 495452590436827174) (lf 3244397))))) (node (node (node (node (node (lf 548869) (lf 3342703) (lf 548869) (lf 548869)) (lf 125906229502117) (lf 15637995717) (lf 131407143297191)) (node (node (lf 92919001325701) (lf 14362632278) (lf 92919001325701) (lf 92919001325701)) (lf 1433763) (lf 14966972615) (lf 17114718383)) (node (node (lf 47830433718279) (lf 138552827412566) (lf 47830433718279) (lf 47830433718279)) (lf 483379) (lf 53332287348761) (lf 17114816731)) (node (lf 14966595735) (lf 139100905971885) (lf 14967070935) (lf 3227925))) (node (node (node (lf 1409359877) (lf 117657408552976) (lf 1409359877) (lf 1409359877)) (lf 88859811084653856798556166) (lf 876621) (lf 16712016103)) (node (node (lf 112711552966797) (lf 17046986878) (lf 112711552966797) (lf 112711552966797)) (lf 15906250925) (lf 14027448465) (lf 1153052362330144944)) (node (node (lf 48930482233365) (lf 15772467302) (lf 48930482233365) (lf 48930482233365)) (lf 103366442524836) (lf 9224371956933029675162) (lf 1153060609606910172)) (node (lf 2214830105) (lf 17114325179) (lf 123710025113761) (lf 3162411))) (node (node (node (lf 1543577607) (lf 123155503644696) (lf 1543577607) (lf 1543577607)) (lf 468400752277372936) (lf 5436448837) (lf 893035)) (node (node (lf 2951695242168969035784) (lf 123157382692916) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 4058562945784431820814) (lf 1794259) (lf 2056419)) (node (lf 1270046982634954770) (lf 1531963) (lf 139103053766813) (lf 9445881518900173848766)) (node (lf 88521223381137) (lf 680003) (lf 59930430971973) (lf 3211591))) (node (node (node (lf 13356032135) (lf 125354795368476) (lf 13356032135) (lf 13356032135)) (lf 8560118009301034123428) (lf 15906480269) (lf 15906676909)) (node (node (lf 945853788618670227) (lf 876611) (lf 945853788618670227) (lf 945853788618670227)) (lf 26941055115281) (lf 48934106488855) (lf 141303956185273)) (node (lf 3394471143134332141580) (lf 68723570860085) (lf 69825498701911) (lf 3227907)) (node (lf 55528357437477) (lf 1630279) (lf 1062977070777794724) (lf 3277139)))) (node (node (node (node (lf 9518817198302440767492) (lf 3219847) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8412526040113757855906) (lf 15637995657) (lf 8781695141208057757862)) (node (node (lf 10268844169) (lf 15302156388) (lf 10268844169) (lf 10268844169)) (lf 1925307) (lf 14966972559) (lf 140203773255855)) (node (node (lf 10256777027746147745798) (lf 15033262176) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 1482805) (lf 6376104027) (lf 68727732019293)) (node (lf 14966546575) (lf 1135011022429913260) (lf 17114587351) (lf 3277079))) (node (node (node (lf 2483200005) (lf 15771762704) (lf 2483200005) (lf 2483200005)) (lf 783718705347707014) (lf 12175328519692063703106) (lf 136904835915945)) (node (node (lf 1216014783430647814) (lf 117659019165736) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 12684992653) (lf 15101206733) (lf 1153051262549885104)) (node (node (lf 396334361072549896) (lf 16643981419) (lf 396334361072549896) (lf 396334361072549896)) (lf 4161159206) (lf 68725718605853) (lf 1153060608667254972)) (node (lf 6509830173) (lf 4228358177) (lf 1153045214564942032) (lf 3309867))) (node (node (node (lf 2617434119) (lf 15771828248) (lf 2617434119) (lf 2617434119)) (lf 92919941079177) (lf 7315497029) (lf 1941739)) (node (node (lf 7674566190327676371080) (lf 15772057652) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12819226791) (lf 14698569875) (lf 1859763)) (node (lf 14698127515) (lf 8254906427) (lf 139103322218701) (lf 141304359002337)) (node (lf 1008894837687255184) (lf 1728707) (lf 486445941139456036) (lf 3162443))) (node (node (node (lf 13745036271621) (lf 136349911810076) (lf 13745036271621) (lf 13745036271621)) (lf 8560118009301034107016) (lf 6376005711) (lf 139104127590605)) (node (node (lf 15944596496389) (lf 16643981379) (lf 15944596496389) (lf 15944596496389)) (lf 97318524493969) (lf 423386749323591750) (lf 136905708339384)) (node (lf 121508719763613) (lf 8389107765) (lf 12913288357932669026382) (lf 3326211)) (node (lf 55528894341157) (lf 12027664488512300269574) (lf 61029808365639) (lf 3342685)))) (node (node (node (node (lf 1204359) (lf 83572547584016) (lf 1204359) (lf 1204359)) (lf 1368103) (lf 114362498449544) (lf 1908841)) (node (node (lf 24740957921293) (lf 1925155) (lf 24740957921293) (lf 24740957921293)) (lf 4094042157) (lf 53331750412305) (lf 16040927441)) (node (node (lf 14429659287) (lf 139653010145376) (lf 14429659287) (lf 14429659287)) (lf 32988905898004) (lf 8255168603) (lf 68727664902204)) (node (lf 855771900466610318) (lf 1564735) (lf 53332690051105) (lf 3326241))) (node (node (node (lf 9463472261) (lf 85772107743256) (lf 9463472261) (lf 9463472261)) (lf 1035923583015338118) (lf 1925325) (lf 15638241449)) (node (node (lf 13892706439) (lf 11275165736) (lf 13892706439) (lf 13892706439)) (lf 3288719399) (lf 15101206673) (lf 811091)) (node (node (lf 101715631349897) (lf 17046683755) (lf 101715631349897) (lf 101715631349897)) (lf 101716973658265) (lf 68725718491165) (lf 69827176546398)) (node (lf 6509830161) (lf 4161241136) (lf 1153045214564843680) (lf 3178813))) (node (node (node (lf 10134560903) (lf 10469269532) (lf 10134560903) (lf 10134560903)) (lf 101716168335497) (lf 14027432133) (lf 1941613)) (node (node (lf 7674638256168252833928) (lf 14362001475) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040583343) (lf 1720516) (lf 16712130791)) (node (lf 981886983818403986) (lf 12819325083) (lf 14832738461) (lf 17249050873)) (node (lf 417827) (lf 1679557) (lf 130307766132963) (lf 3293515))) (node (node (node (lf 9740061023700435124228) (lf 11275624488) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 483375) (lf 5302181903) (lf 69826438291535)) (node (node (lf 10182728842672787832836) (lf 17046683715) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 11879686313) (lf 423386199232135190) (lf 8389615707)) (node (lf 990895282853224602) (lf 33538661785629) (lf 15101321435) (lf 3227913)) (node (lf 88255274378863047984037892) (lf 13893165191) (lf 495453140528414758) (lf 3318163)))) (node (node (node (node (lf 1597587) (lf 92368640737296) (lf 1597587) (lf 1597587)) (lf 6912548903) (lf 127557309071496) (lf 66527500738601)) (node (node (lf 112709673787525) (lf 16644333688) (lf 112709673787525) (lf 112709673787525)) (lf 7315365933) (lf 1712335) (lf 17248886961)) (node (node (lf 963853893275631750) (lf 136354743648356) (lf 963853893275631750) (lf 963853893275631750)) (lf 846777897163571364) (lf 16846135515) (lf 141304224653533)) (node (lf 999903581619536014) (lf 1040447) (lf 436900846807679008) (lf 3211559))) (node (node (node (lf 13221601413) (lf 98966247473176) (lf 13221601413) (lf 13221601413)) (lf 26940786663433) (lf 1794243) (lf 16712016041)) (node (node (lf 44533509398541) (lf 139649252048936) (lf 44533509398541) (lf 44533509398541)) (lf 3154436111) (lf 6107619411) (lf 2056439)) (node (node (lf 101165338640520) (lf 139654889193596) (lf 101165338640520) (lf 101165338640520)) (lf 101716906541208) (lf 139103322218715) (lf 9445881521099734106334)) (node (lf 15100813469) (lf 4026925088) (lf 15504023779) (lf 3195205))) (node (node (node (lf 11208351879) (lf 10469531676) (lf 11208351879) (lf 11208351879)) (lf 101716168319113) (lf 15906480325) (lf 13429720636300764741676)) (node (node (lf 10403111059) (lf 15301640259) (lf 10403111059) (lf 10403111059)) (lf 3288719401) (lf 52232775721043) (lf 16577781975)) (node (lf 51131384602653) (lf 1548349) (lf 1826911) (lf 1157564759124410592)) (node (lf 1466531) (lf 15369543813) (lf 1062977070778040516) (lf 3260753))) (node (node (node (lf 10268778631) (lf 1597475) (lf 10268778631) (lf 10268778631)) (lf 1433773) (lf 14027448519) (lf 17114718439)) (node (node (lf 1237015) (lf 126458199326806) (lf 1237015) (lf 1237015)) (lf 1466419) (lf 1108003719927611542) (lf 114248139091603012690067514)) (node (lf 12819112091) (lf 103916399665309) (lf 140202833862863) (lf 3178765)) (node (lf 99517145063557) (lf 127008023109831) (lf 131407277777063) (lf 3342701))))) (node (node (node (node (node (lf 155655) (lf 3252619) (lf 155655) (lf 155655)) (lf 125905692565637) (lf 13356277897) (lf 135805189808295)) (node (node (lf 10268778629) (lf 15033172003) (lf 10268778629) (lf 10268778629)) (lf 1532079) (lf 16040714439) (lf 16040714415)) (node (node (lf 5838675991) (lf 139652339056726) (lf 5838675991) (lf 5838675991)) (lf 417811) (lf 66526426882073) (lf 17114816699)) (node (lf 12819112079) (lf 139100905971869) (lf 17114587355) (lf 3277077))) (node (node (node (lf 2483101701) (lf 123154966773776) (lf 2483101701) (lf 2483101701)) (lf 96218610196615) (lf 647235) (lf 1908967)) (node (node (lf 918828891648401540) (lf 98967321215016) (lf 918828891648401540) (lf 918828891648401540)) (lf 12684992677) (lf 15101206733) (lf 1071986469257216176)) (node (node (lf 144128933447761928) (lf 136354877866086) (lf 144128933447761928) (lf 144128933447761928)) (lf 4228276247) (lf 1810525) (lf 1153060609606910140)) (node (lf 53328528777241) (lf 17114325167) (lf 141302345474257) (lf 3195179))) (node (node (node (lf 2617319431) (lf 125354526933016) (lf 2617319431) (lf 2617319431)) (lf 468400752277356552) (lf 6241787981) (lf 909419)) (node (node (lf 114908697059465) (lf 125356405981236) (lf 114908697059465) (lf 114908697059465)) (lf 11879702695) (lf 1728659) (lf 2056403)) (node (lf 1270064576834265106) (lf 4228358203) (lf 15101305037) (lf 9408965512754617893054)) (node (lf 123705863938201) (lf 811075) (lf 59930430971941) (lf 3227975))) (node (node (node (lf 1122313) (lf 126454307012636) (lf 1122313) (lf 1122313)) (lf 8560081976655523119240) (lf 8707854109071898083468) (lf 16980484301)) (node (node (lf 15944596496403) (lf 1925187) (lf 15944596496403) (lf 15944596496403)) (lf 3288702993) (lf 52232641470535) (lf 140754200477928)) (node (lf 3394471143134332092428) (lf 68723570860061) (lf 69825498701903) (lf 3252619)) (node (lf 29139809902597) (lf 56630687948871) (lf 1892455) (lf 3342675)))) (node (node (node (node (lf 1106053) (lf 3277179) (lf 1106053) (lf 1106053)) (lf 8412490009117514285188) (lf 14027366537) (lf 9076843046387410583718)) (node (node (lf 11342585993) (lf 15435874339) (lf 11342585993) (lf 11342585993)) (lf 1053944579064430754) (lf 16040714383) (lf 9372022478413690945710)) (node (node (lf 10268893331) (lf 15772418144) (lf 10268893331) (lf 10268893331)) (lf 32988906012708) (lf 6241869907) (lf 68727731888189)) (node (lf 12819030159) (lf 1135011022429913244) (lf 17114587343) (lf 3326231))) (node (node (node (lf 4630683653) (lf 136349106503696) (lf 4630683653) (lf 4630683653)) (lf 1035923583082487970) (lf 1695949) (lf 15638257833)) (node (node (lf 9731956871) (lf 123156577386536) (lf 9731956871) (lf 9731956871)) (lf 15906349229) (lf 123709085556881) (lf 1007715)) (node (node (lf 396334361072533512) (lf 16644923512) (lf 396334361072533512) (lf 396334361072533512)) (lf 4161159190) (lf 68725987057741) (lf 2089087)) (node (lf 2214797329) (lf 4228259873) (lf 1013431976714698912) (lf 3326251))) (node (node (node (lf 4764917767) (lf 136349643374616) (lf 4764917767) (lf 4764917767)) (lf 101716705222823) (lf 7315628109) (lf 1958123)) (node (node (lf 7674638247921714299016) (lf 136351522422836) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11745419407) (lf 14832787653) (lf 1728691)) (node (lf 120407060603027) (lf 4501284810151336230938) (lf 123709890863261) (lf 17249067257)) (node (lf 1335331) (lf 1859779) (lf 468429893160960036) (lf 3195211))) (node (node (node (lf 22541666164741) (lf 138548935098396) (lf 22541666164741) (lf 22541666164741)) (lf 483373) (lf 7449747535) (lf 139104127590573)) (node (node (lf 29139004497941) (lf 16644595832) (lf 29139004497941) (lf 29139004497941)) (lf 11879702697) (lf 423386749323591702) (lf 140754200363192)) (node (lf 121508719730829) (lf 4094009373) (lf 12913288357382577635406) (lf 3350935)) (node (lf 55528357404677) (lf 12027736546106338197510) (lf 56631493189671) (lf 3162463)))) (node (node (node (node (lf 1335431) (lf 85771570872336) (lf 1335431) (lf 1335431)) (lf 3154452519) (lf 1044949476048404616) (lf 66527500755045)) (node (node (lf 42333143965709) (lf 1335403) (lf 42333143965709) (lf 42333143965709)) (lf 7315267629) (lf 53331750395921) (lf 17248936145)) (node (node (lf 118207768879239) (lf 126459138850916) (lf 118207768879239) (lf 118207768879239)) (lf 101716973740197) (lf 4501428942933745877018) (lf 68727664771132)) (node (lf 999887088542466190) (lf 516155) (lf 436900847076180048) (lf 3178789))) (node (node (node (lf 11074084997) (lf 10200834072) (lf 11074084997) (lf 11074084997)) (lf 1384489) (lf 1695939) (lf 16712016101)) (node (node (lf 13892968591) (lf 15771959336) (lf 13892968591) (lf 13892968591)) (lf 4228259887) (lf 1712273) (lf 811059)) (node (node (lf 828750302635278472) (lf 17047576702) (lf 828750302635278472) (lf 828750302635278472)) (lf 136901614280873) (lf 12839366271999406604316) (lf 69827176546366)) (node (lf 10625756950164750401552) (lf 4161241120) (lf 1153045214430625952) (lf 3277117))) (node (node (node (lf 11208302727) (lf 10940022812) (lf 11208302727) (lf 11208302727)) (lf 101716705222821) (lf 14832771277) (lf 68726792429645)) (node (node (lf 1204243) (lf 14362894422) (lf 1204243) (lf 1204243)) (lf 16040452239) (lf 14765670596) (lf 16712130775)) (node (lf 1286173) (lf 12550824091) (lf 16980353181) (lf 141304224751841)) (node (lf 811043) (lf 15369609413) (lf 128108474425541) (lf 3342667))) (node (node (node (lf 84122371432583) (lf 12080021539) (lf 84122371432583) (lf 84122371432583)) (lf 876591) (lf 7449862223) (lf 69826438291503)) (node (node (lf 10182836931263069331474) (lf 17047249022) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 11879686289) (lf 1108007568553951430) (lf 8389615675)) (node (lf 990895282651873420) (lf 68723570810925) (lf 123710025162959) (lf 3260681)) (node (lf 99517413531813) (lf 15503909063) (lf 468430992672604198) (lf 3178861)))) (node (node (node (node (lf 873787397950718084) (lf 98965710602256) (lf 873787397950718084) (lf 873787397950718084)) (lf 56627600613383) (lf 647245) (lf 15638257893)) (node (node (lf 95118293082253) (lf 16912449571) (lf 95118293082253) (lf 95118293082253)) (lf 11879686309) (lf 14027448465) (lf 15638077617)) (node (node (lf 1253401) (lf 138553766936676) (lf 1253401) (lf 1253401)) (lf 103366442524850) (lf 14832853147) (lf 141304224653501)) (node (lf 999903581216882830) (lf 8523341871) (lf 436899747296051232) (lf 3227943))) (node (node (node (lf 13221798021) (lf 10201096216) (lf 13221798021) (lf 13221798021)) (lf 26940786647049) (lf 1925339) (lf 1908905)) (node (node (lf 44533509398537) (lf 12080144436) (lf 44533509398537) (lf 44533509398537)) (lf 7449468967) (lf 5839151123) (lf 2023651)) (node (lf 828750302635278472) (lf 136351858458792) (lf 123709890977949) (lf 9445881521099734106302)) (node (lf 10805780625) (lf 1597507) (lf 8634112179769926238370) (lf 3227973))) (node (node (node (lf 13355835527) (lf 13087506460) (lf 13355835527) (lf 13355835527)) (lf 128105521160357) (lf 13758931085) (lf 13429788191944845393964)) (node (node (lf 12013723795) (lf 15302418532) (lf 12013723795) (lf 12013723795)) (lf 26941189333009) (lf 48934106587207) (lf 2039929)) (node (lf 51131384569877) (lf 4094124085) (lf 53332690034775) (lf 3162371)) (node (lf 1859747) (lf 15369609413) (lf 1062977070778040484) (lf 3293521))) (node (node (node (lf 11342520455) (lf 1335363) (lf 11342520455) (lf 11342520455)) (lf 1417379) (lf 14966989007) (lf 16040911055)) (node (node (lf 1677910035) (lf 14362173526) (lf 1677910035) (lf 1677910035)) (lf 434227) (lf 1108007568553853078) (lf 17114833147)) (node (lf 14966595739) (lf 139100906021045) (lf 15101321423) (lf 3293453)) (node (lf 125906229469349) (lf 127008023044231) (lf 128108608413863) (lf 3211631))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc9237ec64b0df9 0x1bcc39c493f83fa 0x250e35887389283 0x251603e8087003d) (w 0x13da4a3c45f014d 0xcc24a4c6db0b12 0x16624a5c5f70d6e 0x1bc006494d8a5e)) (q (w 0x85c196494f80d6 0x1ea40fa827b0746 0x1d943b087670f2e 0x2e24a8c00d0ebe) (w 0x1b34305495385ae 0x1b1c39e49558d86 0x1acc19749578d82 0x15fc2ba844092b3))) (q (q (w 0x257635c84ee92b7 0x1c944afc6c709a5 0x258e17f832e92c3 0x13ea4b2c6ff0e49) (w 0x25a608a89678db6 0xc7a4b5c6f30e2d 0x7a4b6c32304ba 0x13fa4b7c10f0226)) (q (w 0xfc427cc4f90d82 0xf6c26a44ff8aee 0x25ce077831092e3 0x1984463497586d6) (w 0x16ec2f9497791a2 0x25ee31d86ee92f3 0x16b24bec80d0f9d 0x1bfc394497f8966)))) (q (q (q (w 0x18ac36a86ec9303 0xcd419c88b89307 0x261e281859c930b 0x1b9a4c4c3a7051d) (w 0x1904377498b8e92 0x263e33085dc931b 0xfdc27e499187b2 0x265635887349327)) (q (w 0xf54268499789da 0x229c19d88ce9333 0x1bfc3934985930a 0x7fc48d828e9337) (w 0x13e24cec1d903ee 0xe7439c499f87f2 0x268e19b898c9343 0x26024d2c227051d))) (q (q (w 0x185c48449a78e9a 0x26ae0dc81949353 0xcb24d6c6c3063d 0x136215ec2c1057a) (w 0x6e40cb42c187aa 0x26c625985b6935f 0x17724d9c2ff0625 0x195439549b58e3a)) (q (w 0x1b4c36b8906936f 0x26ee330872c9373 0x10b43d687f50fa9 0xc2c18f49bd84f6) (w 0x11d423c8996937f 0x11e632086ec88eb 0x1eba4cbc3f9003d 0x134a3d7c27b0ede))))) (q (q (q (q (w 0x250c27649c18986 0x271635b85ce9387 0x25a24e3c3870e51 0xcd446149698b1a) (w 0x6e409c49c9915a 0x1e2e403878a9397 0x11024e6c55709a5 0x106a4e7c5430aaa)) (q (w 0x1e3a4e8c41908aa 0x23bc00f478f8ede 0xfe427e48ef913a 0xf542aa84d893a7) (w 0x275e2b2898693ab 0xf6419186cf09ad 0xcdc37449d983fe 0x265e1e5899693b7))) (q (q (w 0x27760ec81db04d1 0x13e24efc1c70271 0x1be439c49e18af6 0x2796380852493c7) (w 0x9ea4f3c63f13b9 0x16042da47ad8f5a 0x24424f5c1c113d3 0x1a8a4f6c8af0676)) (q (w 0x116c220445d88ba 0x53c29249ef8a32 0x250c277414f899a 0x221446b896e93e3) (w 0x140c279496f822a 0x14cc1bc871693e7 0x273e4e784d293eb 0xc524fbc2ff0621)))) (q (q (q (w 0xdac4fb49f983d2 0x27f646189fb81de 0xe4420e80370645 0xf5426c855308ae) (w 0x13142638441003e 0x147436849ff8d9e 0x7c220830b1403 0x135426983db07aa)) (q (w 0x9f414389ff93fe 0x55c4fe8337045a 0x1b54376890103b6 0x13144ea844093fb) (w 0x27f443089cf939e 0xf2c1f983f71202 0x27f630185ff00ca 0x280e20e845709b1))) (q (q (w 0x11044a28a0587aa 0x1a9a4a2c4c5098e 0x100c22085410ce2 0x135426983d507b2) (w 0x4e24a2c3cb128a 0xb1c4a24a07811a 0x1bb419d822d04fa 0x17fc03281db0daa)) (q (w 0x210c504c3f30c0a 0x27f61fb890113fa 0x282e24980670839 0x134a506c3e309a9) (w 0xcb24f7c4d513de 0x1c6c2694a0f873a 0xfcc4a2471b8da2 0xb1c30285ff03b6)))))) (q (q (q (q (q (w 0xcec116827d0512 0x1b54376806503b6 0x202c3d249458bfe 0x3d413d87831423) (w 0x285650788529427 0x1b9c10a82ff0e9e 0x14144a285ff0daa 0xf642f04a1793fa)) (q (w 0x7840f488471433 0x9ec508877c9437 0x8dc116477d8132 0xbfc1964a1183b6) (w 0xa1c4e789fe943b 0x27fe19b822d04fa 0x76c1e58a17107a 0x1b54376860300ca))) (q (q (w 0x25141f9884d0bfe 0xc3a4a2c9fd0a0a 0x20f417f8a1b06f2 0x20ec12a8a0493fb) (w 0x1d2450a49fd93fa 0x85417f89fd10a2 0x1acc38b49fd907a 0x1b9c4fe86ec942b)) (q (w 0x1bb40ed89fe93fb 0x1c044fa885093ff 0xe541964a178de2 0x25ac42987471437) (w 0x149c2a0885106f2 0x20f442689ef09a6 0x285c26286d105fa 0x27fc41e89fd0882)))) (q (q (q (w 0xf2c1f989cf106a 0x17fc03282150daa 0x181642686030c0a 0x25f6216897d0ffd) (w 0x1acc4d049ef8cf2 0x159450bca0f13fb 0x288637f873c943f 0x1ea4511c8070ec9)) (q (w 0xe141474a25801a 0x288c3e84a2786fe 0x1c5a511c42d001a 0xbfc1874a2986e6) (w 0x28b640387d09457 0x13b2517c6af0b99 0x15142924a318aca 0x19b42ee4a33829a))) (q (q (w 0xe041c4828e8cdb 0x177a1c4c1790703 0xd541d44a3583fe 0x1db251bc19d032e) (w 0xc2c072476d8ede 0x28e60f482408edf 0x1b4251dc39d1439 0x19ac2204a3d8e02)) (q (w 0xf2c35586a508fa 0x1aac15286a2947f 0x29063518671054b 0x290e163824f0459) (w 0xef2522c707051d 0x41c2794a4786da 0x1b543734a498aca 0x167a526c5ff1497))))) (q (q (q (q (w 0x1d940064a4f8926 0x52c0cc4a518ece 0x2956038812c94a7 0x1c4a52bc7af1009) (w 0x8a41474a59889a 0x2896512827a94b7 0xcb23d4c7a904f5 0x1abc2e54a5d8d6e)) (q (w 0x1f463e8842c94bf 0x29861c1837d051d 0x24f2531c74f126d 0x299e3a78a658eaa) (w 0x161c534c14d0a49 0xa9c18f4a6b8e0a 0x29be0d9859c94db 0xc8a538c09b02f1))) (q (q (w 0x1d944a74a7385fa 0x19bc2ef47658ece 0x1d9e35987388cdf 0x1d7e3b0875f0019) (w 0x13c23b0c1a70b31 0x194c522494f820e 0x1c142c38746948b 0x29de2ae859894eb)) (q (w 0x1cfa53cc1030259 0x76c5214a7b8dfe 0x19e41cc8a569487 0x29f639a87390586) (w 0x134a53fc2ff0661 0xfcc4ff4a818a4e 0x2a0e3858a6693ff 0x19436a83cb13fd)))) (q (q (q (w 0x1bb2301c6030bfe 0x27fe2ff86d5066e 0x2a1627886b90661 0x13c2543c3e30bc1) (w 0xa243014a898d72 0x1940ed89ff045a 0x27fe078812e8c07 0x28ea545c14902e9)) (q (w 0xf2c4e74a8d842a 0x2a3e04f80d0939f 0x273a548ca150621 0x273e54683f314c6) (w 0x273c546874f10e1 0x181417f836d12e6 0x13624b9ca8d14ce 0x159445e49cf87c6))) (q (q (w 0x5240724a8d915a 0x2a561d287469527 0x2a1254bc74f11a5 0x25cc4618a99820e) (w 0x18144a283e5042a 0x1b541fb86e70c06 0x20406646038bfe 0x251604580d28c0b)) (q (w 0x1b9a4b9c7550d55 0x6840a04a9b8eaa 0x2a7e0dc813a953b 0x1f7e3fa87df0931) (w 0x8b4550c33b0dd9 0x130c27d4aa38512 0x28265048602954b 0xd661ac83570da1))))))) (q (q (q (q (q (q (w 0x1b540ed8aa31411 0x17fe30185ff00ca 0xe32301c09b0c09 0x18160b982a106a6) (w 0x2e2504c7071529 0x2440a04a95859e 0x2a9e07e84f09547 0x13b2554c2e90779)) (q (w 0xce43764aab8d62 0x251617c8944955b 0xe3e1c782810725 0x17fc1c9c75b1229) (w 0xf4426c4aaf949a 0x152c4384ab18b96 0x2ad626184d49567 0x2ade1b981a50779))) (q (q (w 0x2936526874f155d 0x1a92557c6b70b99 0x230a55cc6ab08b2 0x1ad42f94abb89ee) (w 0x2c40694abd89e2 0x18842de860e957f 0x27c0bc4ac18daa 0x2b16345828e9587)) (q (w 0x13da563c57709ed 0x1ab2564c4c90ae2 0x1d022fec6a90bfa 0x20343de4acb8b02) (w 0x5e2566c7db0f7b 0x19dc4de4acf8552 0x1ad42fb4ad18cea 0x2b5631586ec95a7)))) (q (q (q (w 0x2b5e0a080370641 0x16da56cc6b909e9 0x2b762a68adb894e 0x256a56fc6550e4d) (w 0x16d24adc8c1119a 0x21c0a04ae18942 0x2b9629384d895c7 0x2b9e3ad86250ddd)) (q (w 0xd6a569cad309e1 0xdc192435b8296 0x2bae330872695d3 0x1cfa576c0590c1d) (w 0x1b341904aef8d8a 0x2bce36e861295e3 0x182a3b6c76d0019 0x15e427c4af58db2))) (q (q (w 0x2be6143839095ef 0xc8257dc5bb0be9 0x15e44b34a6d94da 0x2bfe2d5814095fb) (w 0x1242580c5bb0bed 0xf641074b038166 0x106a582c32109aa 0x134a583c4b30c4e)) (q (w 0xe426a4b098a92 0x2c3637987369617 0x2912587c3fb160d 0x2c463a287410d0a) (w 0x28b62168a2d0f7d 0x19f450489891621 0xe943a049898db2 0x1d12589ca45051e))))) (q (q (q (q (w 0x83a3a1c7430d7a 0x254a3a2c03b0552 0xf44a3448f891e 0x254e02e8a94928f) (w 0x8ca3a2c1d90e89 0x76c117423383b6 0x1c263298708845f 0x1002347c64f0d1d)) (q (w 0xf3c2df44018796 0x8b60ed822c8b7f 0x8c211ac1db0469 0x1934338423183b6) (w 0x83e0ec820e8ce3 0x842105c1d90415 0x764109421183b2 0x8360ec820c8427))) (q (q (w 0x1bb254ac6d70dcd 0x1d6c4bd4b158dae 0x197e322865e962f 0x89232ec6450cb9) (w 0xf14260422583a6 0xfb61e183ec8983 0x7ca1f7c3c307dd 0x191c33d41f383a2)) (q (w 0xf4e1e083d28cf7 0x7d233cc6470cf1 0x71430141f583a2 0x28fe1418a3e8c07) (w 0x2b4223ac56b08e9 0x7444a84ad18c8e 0x1dae3b5800c92a3 0x323b1c7630019)))) (q (q (q (w 0x1e9413d400d8ed2 0x1e963d3827a8ed3 0x10b213dc7ab04f5 0x1f3c21647a78f9a) (w 0x1f363e9842c8f57 0x10b23e7c7d50859 0x1f94260442d8fae 0x1f563f384c08fa7)) (q (w 0x1bf2260c7e30981 0x204c37e47d7901e 0x1f9640886fc8fc7 0x1fba37ec8090df9) (w 0x202c3b447e79016 0x1e9e40587a68ed3 0x1bf2260c80b0981 0x20343fc46fd9016))) (q (q (w 0x1d8e40687628fdf 0x1eaa3d2c80d0f49 0x201c3ba47ab901a 0x1e1640387848eeb) (w 0x1e7a3ccc8070f31 0x201c3df479f900e 0x1f1e40387c68f7f 0x1f723bbc8030eed)) (q (w 0x200c00647dd9006 0x9ee401827a801b 0x1de23e6c8030f99 0x1fd43bf47798fea) (w 0x1e263fa87888eff 0x1f023c8c7f50f21 0x1fd43e447c18fea 0x1fce3fa87f28f93)))))) (q (q (q (q (q (w 0x1f3a3b5c7f50ed5 0x1ee43c047cf8fea 0x1e8e3dc87a28f03 0x1e523bdc7b90ef5) (w 0x23ac00f47958f72 0x10de21b801e8f73 0x7a1e6c3cd003d 0x21f400f43c98792)) (q (w 0x1fe6474801e8feb 0x7a1dfc3bf003d 0xf3c00f43cb8796 0x10c6218801e879f) (w 0x7a21ec43d003d 0x237c00f48039156 0x2026479801e900f 0x7a405c8f7003d))) (q (q (w 0x238c00f480d91ae 0x2046420801e901f 0x7a409c8db003d 0x208c00f48419182) (w 0x7e42f801e9047 0x110200ec01d0881 0x4c220485f9102 0x6600c84408027)) (q (w 0x1ee2220c89910bd 0x77c2df47b99132 0x1fd60e787f48b7f 0xefa3fcc8970ff1) (w 0x77c1e743bf90fe 0x200e43a8802879f 0x2022403c88d100d 0x229440548099142)))) (q (q (q (w 0x2036442880c9017 0x2042407c891101d 0x222440948119072 0x210643c88409027) (w 0x7a40dc81b1045 0x4c1e6401f90ae 0x255c34188238032 0x19542f1485f898e)) (q (w 0x135429386cb0e32 0x7a42e9487d89b2 0x7a44e2830e9103 0x217c2be88229157) (w 0x131c262864d0cce 0x208e2a484d312c2 0xf3242fc07d161d 0x134c26c84c707b6))) (q (q (w 0xdb443748c18a92 0xc0451248d786d6 0xc440f388db8606 0xf6420e48df862a) (w 0x23a625988e38c66 0xc845368037041d 0x6400e88ee91d7 0x1072479c92f0026)) (q (w 0x23de31984b307ba 0x25862b9857d0031 0xc7a4e2c2af0e51 0x1b243838a6d0722) (w 0x2c6e18583209633 0xdac1de4b1d83fe 0x12cc31f841a963f 0x2c8e0fe83209643))))) (q (q (q (q (w 0x2c961b6837310b5 0x15f4593c4a10b59 0x134c26383c89653 0xf442e54b2b89b2) (w 0x2cbe1e884d6965b 0x1c4a598c74502f1 0x2892599c5cd0d5e 0x1d0210cc219043e)) (q (w 0x1b2418f4b358dfe 0x3fc5284b378e52 0x278e2b089e29673 0x2bea59dc0ed025d) (w 0xc241ad4b3d843a 0x4b4195824486b7 0x74c0e88240967f 0x16142648a329683))) (q (q (w 0x4640724a338e02 0x52418584cb1687 0x2d1e1fb8612968b 0x3fc5a4c307065d) (w 0x2d362b085989697 0x2d3e36d858d1669 0x23ca5a8c6db1669 0x1ae41974b538b06)) (q (w 0x2d5e0f0832296ab 0x1eda5acc7030e51 0x1e1a5adc37b04f6 0x14ac5a64b5d801a) (w 0x117e22f80aa969b 0x172c2e681eb07a5 0x2d8626189cc96bf 0x2d8e07f80e70251)))) (q (q (q (w 0xe6c59f87650f51 0xef41b783bb072e 0x2d6a3b2cb631682 0x8742fb4b63853a) (w 0x1ca25b3c5bb16cb 0xfc44a44b6988c2 0x2dae2a989989293 0x2db62c5858511e5)) (q (w 0xcb25b7c0e70ed5 0x86c1984b718d66 0x4c00c880a96e7 0x20c06a4b75926e) (w 0x17344904b778136 0x75c2e6888a96f3 0x40c59c4b7b83a2 0x2df608d899e9673))) (q (q (w 0x1c544984b7f91de 0x1c4a5c0c6450c96 0x46c4e94b838c96 0x2e1e18286ba970b) (w 0x645c4c58b09f1 0xf6c403811b07f2 0x134c26a85430aaa 0x1c5a5c5c91b0986)) (q (w 0xd9e1b38b8d8dee 0x23ba5c7c6db0e8d 0x1cda5c8c1190236 0x1aa25c9c2b70572) (w 0xd0c1924b958ce6 0x1e9c3fb865e972f 0x191414b84491733 0x2e663228b989737)))))))) (q (q (q (q (q (q (q (w 0x2dc45c94b9d852e 0x1ec25b8c2b7056a 0xbc2e94b9f8ed2 0x12643d387d89743) (w 0x2e961d0832c9747 0x1ef43d583c716bd 0x13da5d3c4990fb6 0x197a5d4c6dd07ee)) (q (w 0xc145d24bab852e 0x1fdc2e787690472 0x197c43d83c1078e 0x1f0a5d2c6451732) (w 0xf0401783d30eda 0xf1c0f58a22975b 0x2eb42e585d30c92 0x3640818ba516f6))) (q (q (w 0x19245af4a238ac2 0x1ef43f78bab174e 0x283a5d2c4990fb6 0x172c2e986b70472) (w 0x2e942228449174f 0x4bc511812c975f 0x1c417282df092e 0x11b42848561175e)) (q (w 0xb963a58a2085bf 0x288e096823d0661 0x1bc2e9802f025d 0x3fc081876303d6) (w 0x2dec5af86b71446 0x10ac3de87ef1756 0x1ef624c8ba50fb6 0x40c3b187f10add)))) (q (q (q (w 0x1adc0f58a2301fe 0x11242e585d316f6 0x1ef42108423088a 0xb7c174846d0a12) (w 0x14240d985990b3e 0x1ef60f08a7285bf 0x2d423f7c6490b99 0x1adc2fb4b518e96)) (q (w 0xadc15a8332975f 0x2e0e3228b829763 0xeac3ae8b950e6d 0x1bcc397870b05b6) (w 0x74c0e88242972b 0x1c4c32a8b949767 0x124c2c986f312d6 0x1c625cac5090b3e))) (q (q (w 0x2ede32c8bb5852a 0x1a9a5c6c3631719 0x297c3894bb98c4e 0x1eb25ddc657088a) (w 0x2eec2368b830fbe 0x2ef62848b8d0b3e 0xf4c566cacd0931 0xc0e881d70b9e)) (q (w 0x11b45db82dd177a 0x14240d9859f1776 0x170e2e186ba976f 0x2a925aecb5d01f5) (w 0xba45db4bbf8dba 0x7845cb42df85be 0x2f060d98598976f 0x17da16fc50905be))))) (q (q (q (q (w 0xad457d4bc3809e 0x16ec2e64bc58572 0x11c423b85f2978f 0x2f0e0268bc29793) (w 0x2f2e0f5802f0b9d 0x1aaa5e6c44507a5 0x16ec2e54bcf8cfa 0x2e860f58ba097a3)) (q (w 0x10a621484230931 0x2f4e225844f0ba5 0x29443f580e70a71 0x1ca25eac7d10f9a) (w 0x2e725ebc3230d92 0x1ebc3fe4bd9889e 0x1cd25d5c6451756 0x3ea5edc64b0c8e))) (q (q (w 0x1abc39a4bdd8a56 0x2f744de846f16be 0x9ec3d787870f86 0xd741db83991756) (w 0x4b409780d9172e 0x7840e8823f03d6 0xb7411b830d023e 0x6cc2ce844705c6)) (q (w 0x278a3c3c50917b6 0x2f665d58bd90732 0x17345e386af14f9 0x17325eccbdb17b2) (w 0x1cd41cc86af1756 0x111c5ec846f0e76 0x2f763e083d297b3 0x1cdc33c85bb16bd)))) (q (q (q (w 0x1ffc3df83990df6 0x2d7e3d587d1137a 0xe645efc6fb0e71 0x16743c38bd897c3) (w 0x2f6633e87428f0f 0x2f8e31384b70d4d 0x27025f2c3f70c11 0x16ec5e14be78a4e)) (q (w 0x2fae26184d697d3 0x105a16fcbe705bd 0xd741db4bed896e 0x1674237873497df) (w 0x19143f74bf18ace 0x2fce1cc83b68fdf 0x1c52386c70d0b85 0x3645ae4a5f94be))) (q (q (w 0x2fde03284f897eb 0x29e25fcc03f0791 0xb41214a7980d6 0x245c097821d17f7) (w 0x2a943b586dd00de 0x237444580fd01fe 0x1bc3b54bfd94f2 0x2ff4511812d060e)) (q (w 0x237444589190f5a 0x2d844324a2394f2 0xedc1b18361123e 0xb740d98a23072e) (w 0x16642ae850905c6 0x201a511c5090366 0x2ff6009801d0032 0x69c4328b451715)))))) (q (q (q (q (q (w 0xb7c5f38a229717 0x288e14b8bb485bf 0x9025dac67d0e8d 0x91a5ffc2bb176e) (w 0xcc2600c1eb00de 0x2edc123423b8476 0x2cc65988b969807 0x300a5fcc1d917f1)) (q (w 0x1aa2601c237023e 0x159c39c4c0585ee 0xdc45ff87a4980f 0xef41dd8b8d06ba) (w 0x2e0c5a08237023e 0x2eec24c87db05be 0x2f9c2cf859908da 0xdcc1de4c098a12))) (q (q (w 0x30260388c089817 0x2cfe2848b3f0775 0x2b32604c2df1812 0x2d8a566cbcd088a) (w 0x9043f785d30576 0x2d6a5b1c3471682 0x12642b78425073e 0x1edc3f387dd0852)) (q (w 0x2d8c0f2837b0f6a 0xdee1a3846d1682 0x1fbc2e783c70ec9 0x1c4566837b176e) (w 0xef41dd835d1806 0x300411b830d023e 0x14242cf859908da 0x30245f382df06f7)))) (q (q (q (w 0x191432485ca884b 0x15be37d87368853 0x1d9626a845b0ab5 0x266a3dac6831441) (w 0x30123dbc3850cd2 0x6cc21247dd8ce6 0x1f9e1e484d4884b 0x2b3605984a501a1)) (q (w 0x2d8e40b85571061 0xf2a4c0c74b1301 0x13dc00c8bb7803a 0x150c2aa89711292) (w 0x223460588650986 0x16642ae86db1236 0x14240d989c10a4e 0x300c5a8891e9807))) (q (q (w 0x270429385990aba 0x6cc28483bb072a 0x24825a8c42505be 0x6cc1dd8b51073a) (w 0x19e216fc42505be 0x29dc27b4425900a 0x14244e085270986 0x186c48b83f70dba)) (q (w 0x18745c582df0c3a 0x2cb426b42df85be 0x1da22dcc6cb0b72 0x1abc3dd871506c6) (w 0x8fc2e985cd07a6 0x29de17182dd00de 0x4bc5d0810317e9 0x1a9c32a8a77025a))))) (q (q (q (q (w 0x220c18686270cfa 0x12dc16d88ff11aa 0x173a53bc2e9104a 0x2fd45d68b2d83d6) (w 0x4b40978bc301b2 0x11cc5164b518b76 0x173c5808afb07a6 0x2d44037823f047a)) (q (w 0xc3453b88fd0b76 0x187447f88d51106 0x189c33e860a847f 0x2f1c12088fd042a) (w 0x1c445cb85b903c2 0x14a411f83bd06ba 0x8dc08f85330a5e 0x29ea11fc5090c3a))) (q (q (w 0xd7434283b7072a 0x24144c0874b144e 0x8fe4428901047e 0x19ec16e82c30775) (w 0x11cc1f687c71002 0x29e410e8b3d1602 0x1cbc30e86d911fa 0x28843428a268b73)) (q (w 0x2ef2516c9810e96 0x166417482dd05c6 0x2ef253bc5090c3a 0xd741b8807117fe) (w 0x29dc1de83bb167e 0x1574516890514ef 0x47c2dc823f0b32 0x220c4428901046e)))) (q (q (q (w 0x2fca11fc5090c3a 0xb8c3d64a2d86c6 0xe7c4de4b3f85ba 0x2e2e1dd837116a3) (w 0x1f3c5168b3f077a 0x1bcc297852917e2 0x142430e8786977b 0x2d7a3c3c2e305ba)) (q (w 0xb8c16e861d173a 0x2fce1c38b9696bf 0x14c45e9886103c2 0x14342b38b5e97eb) (w 0x1e1e2848bbd0f0e 0x1e1c5afc39d0775 0x47c5de890517ea 0x23fc46a8883046e))) (q (q (w 0xeea3c3c5090c3a 0x2e545c54bbd873e 0x220c4b58b8d1776 0x167c23688ff11aa) (w 0x23ec30e85990ac2 0x2e9a5c5c50905be 0xba45cd8ba5088a 0x11b42b08b8b06f6)) (q (w 0x241c3c385990b3e 0x23ec30e88d5047e 0x29da11fc50905be 0x16644418237023e) (w 0x23f23c3c5090c3a 0x2884339867d167a 0x24142dc874b0c3a 0x149c2cc855d0f0e))))))) (q (q (q (q (q (q (w 0x142416f88fb047e 0x1e1e3a587b68b73 0x2e5c39187210d59 0x7842dd88fd0c4e) (w 0x2e9422285d30b96 0x47c16d82e91736 0x124c23688d5046e 0x149c2cc85610b3e)) (q (w 0xdec48285090c3a 0x241c5c5861d0a4e 0x23ec11f85270b72 0x64406423f85be) (w 0xb7e480801d0026 0x8fa1bdc6cf09a5 0x1b2c304423f8366 0x189c1fb867d0a02))) (q (q (w 0xd8c1cb83b68b73 0x26f432b87128f6f 0x15841dd82dd05c6 0x2e341ce86f30ace) (w 0x1b143a34a779342 0xc2c5368b049717 0xd0c5bf8b9592e2 0x130c4b8889d0aba)) (q (w 0x12a41ea841496ff 0x13f42c1805511e6 0x130c36d894909ee 0x1bcc4d04b9b87f2) (w 0x23bc5cd893b174b 0x25c45bf8343172a 0x227411b811f0986 0x26f25bfc23f1206)))) (q (q (q (w 0x2db427c4ba797c2 0x27f41974b919722 0x23bc1fc8b9093fb 0x25c45b58343172a) (w 0x47c5bf89390986 0x8fc481889d046e 0x2dfe2dd85ce847f 0x17da5fac49d0921)) (q (w 0x16ec30c8b3d08e6 0xf5426a4bff843a 0x30162618ba89807 0x33e06a8181019d) (w 0x189c0c0c3f70835 0x127425488f29813 0x156c0dd80cc9817 0x303621c80b3094a))) (q (q (w 0x2e8a607c7030e4d 0x1842608c52b0a62 0x19a43934c138d02 0x2fe260ac28f144e) (w 0x1b143044c178032 0xe9c5884c198e7a 0xe0e1c18a611837 0x1842514c5331451)) (q (w 0x2dd260ec67f07e6 0x2a525bac937003a 0x1bcc5144c1f8e9e 0x308e339873a9843) (w 0x2d9a612c58d11e9 0x1d244cd4c278c32 0x30ae24b859e9853 0xc72616c5330b31))))) (q (q (q (q (w 0x1402617c1dd03b2 0x1b2c3074c3187ca 0x1bcc53b4c338a02 0xfc41fc8bb694ef) (w 0x30d61b983b6976f 0x13da61bc4c312e1 0x2eda61cc3f10b16 0x2a9427e852107aa)) (q (w 0xc2c08c80e509aa 0xf2261dcc370986 0x46426a83d50882 0x30dc27b84fd0b0a) (w 0x110261ec4c31872 0x30fe00f83cb0a86 0x6c5a2886b1875 0x27041ea8c3e9883))) (q (q (w 0x30e461b8c3d09aa 0x30f636b8c410986 0x202c4fec39d13f9 0x13f42ae80fd0232) (w 0x202261fc6d709ee 0x156a620c80b1842 0x27045528521086a 0xc2c08c80e51876)) (q (w 0x30dc2c98c410036 0x130c5c28c3d02ae 0x28f42204c3d8dae 0x28f61e783cb03ba) (w 0xc2c61d86510e35 0x30f45b58a3d0036 0x30dc61c8b85187e 0x8b251ec6d70986)))) (q (q (q (w 0xb46307860905a2 0x30ee03c84b70835 0x104a61ec6510b7d 0x28f261fc41b0072) (w 0x1bb251ec23f0e9e 0x310e36b8c418c76 0x31160f0821d0481 0x311e261840509a9)) (q (w 0x2b7a624cb691851 0x18ec3734adf86ba 0x8fc36b8a3d1897 0x1c2628e8708947b) (w 0x1cd2626c4cb0799 0xe9439f4c4f8de6 0xbdc1788a45051e 0x314e3418a4098a3))) (q (q (w 0x3156333855312c9 0x315e17880b101a1 0x316634283a70e7d 0x1aaa62dca61063d) (w 0x1d3c3734c5198a2 0x317e11f8c5d8da6 0xb7a630c6cf0645 0x131c26283cd07ea)) (q (w 0x309c47e4c63910a 0x1f1402b83ed183a 0x11a424e87ab0836 0x203416f8c630086) (w 0x131c26283d507b6 0x14a426984d90d82 0x23fc46a85270a5e 0x23fc46a888314ee)))))) (q (q (q (q (q (w 0x241c51e81b311f6 0x18ec51e890518be 0x1b042694043847e 0xc8a613c6e714ef) (w 0x19a43918c5f841e 0x25c43618c270d5a 0x12743aa86e70d82 0x31961f2841a98c7)) (q (w 0x318c633c2db0775 0xe745b5854105be 0x1b9c48386c1184e 0x28f40d9823718ba) (w 0x18ec11f80430eaa 0x295c33d423f847e 0x2f141dd4a3d8442 0x1e640f94a578736))) (q (q (w 0x8ac1334c27805a 0x2f265e4859c98c7 0xbaa634c05107d9 0x8841964b9f973e) (w 0x88c1984c6b8736 0x1ea43b58b3918db 0x11ac2f94c6f8f5a 0x2f265e48c7188de)) (q (w 0x18a4639c67d0d4d 0x31de17383bc98eb 0xfa61f482230bed 0x7ca63cc58309ed) (w 0x189c3044c7b8536 0x1ac438b4c7d8cfa 0x1824526860a98ff 0x1c52640c6d30e5e)))) (q (q (q (w 0xf641074c8386da 0x321e0858224990b 0x34406980350155 0x32262bf8ae0806b) (w 0x6640cb82d30171 0x323624484009917 0x200a647c4850801 0x1ce2648c10f0226)) (q (w 0x1d643924c938aba 0x325e2ae84ec992b 0x1c9264cc54909b1 0x15c5764c9b8cc2) (w 0x327601b8a8695db 0x1bba64fc0810281 0x1f41e64ca18e9e 0x329631b86ec9947))) (q (q (w 0x43c08980811005 0x32a6089813e994f 0x176e01f85db041d 0x502655c1170279) (w 0x3212656c13b00aa 0x29b41074c8587b6 0x27c06a4caf8642 0x32ce26284d69963)) (q (w 0x17fe30485ff0c15 0x13f265ac5bd0bbd 0x321426c4cb78986 0x18842de85fe9973) (w 0x11d423d4cbb8daa 0x11ee53685da88eb 0xc8265ec3d909a1 0x15243964cbf9972))))) (q (q (q (q (w 0x330e25986ac9983 0x3316294855f0b31 0x331e1b88a230779 0xcb2664c4b30b69) (w 0x253a665c1d303aa 0x1342666c3c50786 0xe7447a4ccf87b6 0x334e0d3859e99a3)) (q (w 0xc9418f830b17f1 0x335e077812899ab 0x6cc0944cd9834e 0x147c29184d299b7) (w 0x337634287428a47 0x1362666c5071999 0x9ec3eb4cdf87b6 0xe6c1ce83970526))) (q (q (w 0x6b41db830f077a 0x10ac472887b06d6 0x33441db4ce185fe 0x1cac392835d0e96) (w 0x338e3ac897e99a3 0x23d4672c6f30d75 0xf1c1e285ad0ea6 0xf6c1df4ce785fe)) (q (w 0xef405e877c99d3 0xdcc2cf8165198e 0x239443d8533035a 0x2ed205ec421000a) (w 0x17ec47081658db2 0xf1c21383c30cf6 0x1df63d7880511ea 0xe54472887b198e)))) (q (q (q (w 0x2ed61cb839d0736 0x15541f084b108cd 0x26c05986550026 0x6d41d688210e32) (w 0x6e40ce88e7176a 0x2c44104bb5872a 0x21fc14882e7051e 0x1c3c1de877d11ce)) (q (w 0x6741df8bb50b2a 0x21740a581b90292 0x157435d86f1017a 0x13b407e83270656) (w 0x21ec1e283c309e2 0x140c0a183c711ca 0xe5c1ce839b072a 0x26c0588388976b))) (q (q (w 0x1d0a1c4c8e710fe 0xe242474ceb8e96 0x33b4553819c99db 0x5242ab83bf19d6) (w 0x140c1e283c30372 0x33b61ce88f5072a 0x2a9e1e283c3154d 0x3e404a836f02c1)) (q (w 0x1bf43eb878304f6 0x13c419386bb19c2 0x239443d83c50786 0x10ac1e3800b000a) (w 0xe6c2818143012b 0x252193c397073a 0xe5c1ce839b0a06 0x21ec173877c812b))))))))) (q (q (q (q (q (q (q (q (w 0x337460a442b91ca 0x1bfc473887f0e96 0x1df61f986088dfb 0xc9a677c6d90d12) (w 0x23c4676885d023e 0x2dac00e4327976a 0x1ca2678c8e701c6 0x4c1a985530e96)) (q (w 0x2cc67883bf02aa 0xc9c41081bf033a 0x23d437f839511ce 0x23c46768aa7073a) (w 0x21740d68503176a 0xc9e5da88f119da 0x155c1c38a71077d 0x6d442e88210292))) (q (q (w 0x325c1934bb5835a 0xc9e28183c50786 0x58a64bc61d0b9d 0x1dfc3c4809901f2) (w 0x239443d8b3f05d2 0x266210800b000a 0xc7c184830b02a9 0x22fc04c88a9066a)) (q (w 0x155c42e836b06c2 0xd7414a89810a4e 0x47c0a183b70776 0xcd40ff83248133) (w 0x1b6433e873c81f3 0xf141e18a3082c7 0x23d2676c5030eff 0x2661938ced0132)))) (q (q (q (w 0x5e419f82ed0701 0xe2404d81370196 0x258c1df80fd0102 0x208445f81490aae) (w 0x6b40da8bb510ba 0x239c43f80990342 0x26629183270dbe 0x165451182b51425)) (q (w 0xed418886f7035a 0xdb450e86bb076e 0x239443d83c505fe 0x2e1e3800b000a) (w 0xefc1c4c0810271 0x6d442e88210292 0x4a509c1a1035a 0x32c06a80b30962))) (q (q (w 0xba441080810136 0x288e0dc82db11ce 0x288c4548335127d 0xdcc42e8149077e) (w 0x284c1dd83b706ba 0x13b407e800b117e 0xc9c04c88f109e2 0x47c29183c50786)) (q (w 0xd2c5c340998a06 0x24fe1e383c5064f 0x1aea4b4c4c312d1 0x284e1e383c505fe) (w 0x4e423f84111481 0x740b484f90916 0xefc2ad8bb701ba 0x13544b8845b07b2))))) (q (q (q (q (w 0x239c43f870b0eba 0x288e4b484c30dbe 0x172c5c3c2951755 0x2f841db83bb14ae) (w 0xf1c1e0887b0c2e 0x23825d5c39d0842 0x13e42ae8bab0dba 0xefc5db80dd09fa)) (q (w 0xf641ed81ad11ba 0x155c2a984d510ba 0x239c43f8a2311e2 0x23644b488f50986) (w 0x26446a84c309a6 0x16ba04cc52311b2 0x1b745f24a238936 0x4ec048833e9757))) (q (q (w 0xf6c5954bb58272 0x182a5f2c4d910fe 0x15f43a14cf18492 0x4c1df4cf38d06) (w 0x33de2508cf5803a 0x27aa67cc8e708ae 0xdcc4b54cfb8ea6 0x23c467fc85d19fb)) (q (w 0x23d429385490a96 0x2645f28cf919f6 0x7a45bf40998a46 0x33e636e84fc97cb) (w 0xf1c1e081e9192d 0x34061ec84d4992f 0x21f2681c2ab0415 0x24409e4d0587b2)))) (q (q (q (w 0x34260a4885c9a0f 0x2d924c9c6dd1325 0x33da685c3c70786 0x321426a4cf7895a) (w 0x343e61b88d49a1b 0x13fc26985470039 0x340426188d49a23 0xfdc20c4d138a0e)) (q (w 0x1a0c2c787429a2b 0x34662ab872a9a2f 0xc4268dc6f10d75 0x343a68ec0ef06f2) (w 0x343e04c883f199a 0x333446a88e71a21 0x2f2688c0dd01c6 0x14cc1db8b8d0736))) (q (q (w 0x14240a4885d06e6 0xefc68888d90366 0x20fc29181431a1e 0x2e1a687c8f10132) (w 0xeec1db85d1127e 0x10841e383c110f6 0x24fe07189cc8843 0x10825c3cccd11a9)) (q (w 0x7fc14788dd0566 0xc8c1a181e103ee 0x21fc1db835d063e 0x1bf2210c6df11ce) (w 0xe541ce88f5184a 0x1c2c66688d50842 0x2862210c83f034a 0x54421046fd8b7a)))))) (q (q (q (q (q (w 0x343c04c893f10ba 0x3384684415181c2 0xbfc1e383c50d76 0x38c2a884d28843) (w 0x24fc4ba885c927f 0x22fc21088d905fe 0x1c2c04c883f02a2 0x7f41a141519a1e)) (q (w 0x22fa210c31f0646 0xd5c1a9842113f6 0x1b7c291815702aa 0x2640a883bf107e) (w 0x134c2618b8682a3 0x343c0a8885d0aae 0x4a04cc099107e 0xd4c5898c490b1e))) (q (q (w 0x21fc0aa8281050e 0x1bfc3a486d311ce 0x1ca462c838082a3 0x1d2437f81510aae) (w 0xefc473887f0da6 0xff450685be86af 0x4c1ac858b09ee 0x333c2ab855302aa)) (q (w 0x1dfc46a86d70986 0xd5c47a83bf11ce 0x2dac61c801286af 0x141446a86d70986) (w 0xd5e1df88e706ae 0x337a1acc87f1181 0x2a402044218aae 0xce419d81bf041a)))) (q (q (q (w 0x13d2106c13d0272 0x16fe1e283c301fa 0x83431b89b50dcd 0x23542b280870b7e) (w 0x1b0436584c30aa6 0x23d467484d509b2 0x10840aa81510502 0xd6446c8357107e)) (q (w 0xcec23c4151877e 0xd5e37f8c58841b 0x264476852302a1 0xd661f884fc82a3) (w 0x11e61e283c309e1 0x23622dfc6d709f5 0x155c42e493f8a92 0x239c1ac801c92eb))) (q (q (w 0x26d636b80dd01c6 0x26d4624c5531381 0x33a60df8a06936b 0xc7a687c36b076d) (w 0x163c3a04d118672 0xe7447a86d30e92 0x18ec62e4d1f872a 0x344468788be9a43)) (q (w 0x20fc2ab885d035a 0x1a2461e4d238a0a 0x1b44373873d0baa 0x23d436987491852) (w 0xf0c2cc8a310aba 0x6b468445d5878a 0x3840718d230baa 0x134c49f85271a3e))))) (q (q (q (q (w 0x23545b5801d01c6 0x175607188e7136a 0x16fa49fc0e31611 0x30a61ce88d51926) (w 0x236461485650e71 0x374071839d127e 0x41c27a493f91ea 0x1bc437f893e9853)) (q (w 0x22c09b45d58baa 0x1044377493f837e 0x4f426984d50e42 0x292a06ec0dd01c6) (w 0x8744708c938c56 0x38c2698721141e 0x22fc17f833b1152 0x18ac61e4d098672))) (q (q (w 0x1b4437384d50bae 0x23d436987490dfe 0x38407180dd1a12 0x14144a740dd8baa) (w 0xf0c58488d901c3 0x38c4da88d5078a 0xf141e180e08bab 0x3742ea883e8baf)) (q (w 0x264476852302a2 0x54617f8d1c81bb 0x175626187651381 0x23523b2c76509a5) (w 0x175646c85d50bae 0x4e22ebc6810d4d 0x1d3c3a0818b02fe 0x284c37988f5010e)))) (q (q (q (w 0xd4c1aa8d11117e 0x1b3c07183cd02aa 0x20fc3b286c10d8e 0x38e478887f0baa) (w 0x1d3c0c581890e81 0x22fc50986f311ea 0x6e40a081390672 0xefc06e88f1010e)) (q (w 0x1b1c360809911da 0xbaa0c4c3bf12e2 0x25c41df418b8f66 0x238468588a886ab) (w 0x130c07088d48bab 0x20fc1e283c306aa 0x23b406e80e30312 0x52446c85230132))) (q (q (w 0x264476852301c6 0xba41dd40e181ba 0xfdc31589d081c7 0xd564738cf68313) (w 0x284a4daca13117d 0x1d6c3774cf78de6 0x34465d288f49a13 0x33fa68fc55d0b02)) (q (w 0x16d42d681690a4e 0xd5468f81698eb6 0x292e3108a4a99ff 0x33fa68fc3f711a9) (w 0x38404c88ed0a46 0x30a206ec0dd11e2 0x2352614c3c50786 0x33fe2ae8c290af6))))))) (q (q (q (q (q (q (w 0x348e3a886d30dcd 0x23b407080dd11ea 0x264476863b0132 0x3760e185b48133) (w 0x38627b806309f5 0x26426186d71709 0x1b5c26180e09a4b 0x15745d28c249a4f)) (q (w 0x34a636b8a9a984b 0x13e423f84c90031 0x1b5c20d89d109fa 0x1b9a695c05700c2) (w 0x34be36b8d2d8eb6 0x183a698c6610bbd 0x18427e4d2b9a56 0x34d63128c5c9a67))) (q (q (w 0x6840dc8d0f10b9 0x34e60d68d0e9a6f 0x22fc1ce8d370271 0x20fc07e8aad00fa) (w 0x15943128c2909ea 0x30a636a83c50786 0x23d4614875b11b1 0x34de0de85b09853)) (q (w 0x26469a8c291925 0x23c2614cd2511aa 0x2c2269dc755174a 0x34fe3738d3d8d82) (w 0x13d26a0c4ad0031 0x20fc08381690aba 0xf0c2598b170672 0x5a637989b5078a)))) (q (q (q (w 0x5a4478863b1a7d 0x349446a88d90eb6 0x13d63698c4a82d3 0x23643ad816911ea) (w 0x26d662e88f482d3 0x17726a1c5050efd 0x87451d4d4587b2 0xcec45f88a91a8f)) (q (w 0x23d46a1883f0672 0x350e37786e70da6 0x238469288d50c76 0x1aaa614c1691852) (w 0x15945d24d4985f2 0x34ee2b28d3a9a97 0x353618781e110f9 0x30a469d874f11e9))) (q (q (w 0x5a669288d502d2 0x13643678721063d 0xdcc04a4c2989aa 0x25666683bd0776) (w 0x23c429983670179 0x217404a82e10e96 0x33a40d081b91042 0x3f467688f50272)) (q (w 0x333441f850308f2 0x34961b58310817b 0x5a447681430179 0x1f44a7883e817b) (w 0xf141e18503017a 0x2f60b488ed0132 0x149c2cc855d16f9 0x23c269dc4c309a6))))) (q (q (q (q (w 0x6cc69d4d4f984a 0x2f446a80991a77 0x20fc0b488ed0a12 0x14842c580189aa3) (w 0x14861fc8c4909f2 0x14826a9c1170eba 0x239c6a94521822e 0x274a6a9c8d50b26)) (q (w 0x354c36d81170986 0x26405e88d51aa2 0x127420e40bd82d2 0x157436d8d1093a7) (w 0x148427c84fd11e2 0x130c08b88e707f2 0x44c09c45218132 0x7fc1b588be9aa3))) (q (q (w 0xcac46e8267076e 0x17ec30a8617042a 0x22a433e88e10be6 0x19cc04a82db05d2) (w 0x6fc3a1885d1042 0x35440d0817d0372 0x1f423c8143078e 0x13b42ae8a3111ea)) (q (w 0x235428183c50786 0x5a447680990a42 0x333411f4095817a 0x33345f588d4817b) (w 0x50e28485990a4e 0x2352290c58b16f9 0x142404c8ccd1a76 0x5a44768095107e)))) (q (q (q (w 0x1af41fc8500812b 0x236269dc11b0d8e 0x12cc2d74d538eb2 0x355e0d283b69aab) (w 0x23546acc57b16f9 0x1f46a84d5b999a 0x23b46ad883f0382 0x2640b4809511b2)) (q (w 0x26623c88d4812b 0x104c26380590799 0xf6465e8a19006e 0x5a643f84b311d2) (w 0x23c26a8c4c31979 0x15743ac87531a22 0xd52688c5af0b6e 0xf6426c43558032))) (q (q (w 0x5a43658cbc9ab7 0x18fc2ea41698c66 0x7046884d5d8c4e 0x4f40318b2a9abf) (w 0x132c0724d6187b6 0x357a6b1c1110616 0x270446a4d658966 0x359441f85071acf)) (q (w 0x253c0e0883e9acb 0x34446b4c3c50786 0xd141474d6b8966 0x1e5c17a82ef0ed2) (w 0x19cc15f81f30d4e 0x17cc2fb86550536 0x22a431f85cf0b96 0x302447086171a16)))))) (q (q (q (q (q (w 0x21fc1e18d6b11aa 0x14472887b11ce 0x12cc18683c70782 0xd1626384d2800b) (w 0xe403f8d6b877e 0x5a446e8d65000a 0x35be26189929adb 0x4b44a780fd11aa)) (q (w 0x342c6af88e1107e 0x19c6b688a90c3a 0x23741e283c3000a 0x12cc68881a102d2) (w 0x253c68f40059aca 0x189c0e08413107e 0x22a430e8d0b11c2 0x347e25983c50786))) (q (q (w 0x107403f80891ad5 0x34440028d1f0c7e 0x35940b488dd0966 0x1bc436d8aca800b) (w 0x25ac38b839511ea 0x16ac0d08373076e 0x35a446a854b10ba 0x5a6293854911e2)) (q (w 0x2352565cc0511c1 0x5a40024d1f980a 0x33d600c8cf482d3 0x185430f86350ba9) (w 0x303e3308c0e8bab 0xd5625088e706a9 0xdcc42e4d5f88ae 0x23d437987170a96)))) (q (q (q (w 0x35963ac875311e2 0x353c46a4d698a4e 0xf141e184ed0a92 0x357c6b485b50aba) (w 0x5a600281690a76 0x16d267ac8e719e9 0x14ec6af8cf50afe 0x35a616486a89a9f)) (q (w 0x70441f85071a3d 0x18742d18d0b11c2 0x353a68fc8dd1152 0x151c2938d1f1aca) (w 0x23d268fc169000a 0x130c4a48d4f99fa 0x35ae19a81409acb 0x141c41f8d6d8122))) (q (q (w 0x33d442e8d6511aa 0x14ec2a5854711e2 0x353a6b2c5270a92 0x290467a885d0d06) (w 0x14ec2a5854711e2 0x18fc29388e70a92 0x347c6b285ab0b52 0xf32002c00502d2)) (q (w 0x340441f84c7010e 0xf6420980591a26 0x18cc259887f11d2 0x23de04388f68b53) (w 0x160b485a90009 0x34020b4c0fd0271 0x15fc2d745a9898e 0x347e03381389a27))))) (q (q (q (q (w 0x26608a80fd0131 0x353e256854f1a21 0x23526b2c39d0769 0x15742b88d7189da) (w 0xf0c50986f10a4a 0xd542628095078a 0x6f46a7854b1a22 0x1d0a1aac005117e)) (q (w 0x33d2688c47f0902 0x35c26a7c57f0aea 0xf141e1855d0af6 0x120c0638c8a9ae3) (w 0x2640cb813900a6 0x20fc0e08d710b5e 0x2541b5831101de 0x22fc1aa885d05fe))) (q (q (w 0x1d4c2da4099800a 0x15f441f81c11abe 0x1bcc18888f501de 0x151c4788cf506f2) (w 0x284c04c85490a76 0x22fc17f835510ba 0xfcc2094099800a 0xf1c1e28ce4818f)) (q (w 0xe5407e832e86ab 0x130c2bb874315fa 0x141c4f5883e8907 0x1d4c341848311aa) (w 0x23c467a835511ea 0xbfc2a4853b0a8e 0x120c29d8d5e8907 0xd546a988f08907)))) (q (q (q (w 0x2354261894911ea 0x16bc0e0883f0a0e 0x128417f85930b5a 0x322e2bf88bf0906) (w 0x120c2ba82c119e9 0x2640028c8b117e 0x1344363872499cb 0x279222cc45508b2)) (q (w 0x14926a9ccf5098a 0xf1c1e284c51a36 0x33d42568ce69abf 0x120c6458ce51abe) (w 0x1445f82ff0132 0x7042d74ce7812a 0x120c283883f094e 0x357c62488d49abf))) (q (q (w 0x339467388f11aa6 0x26424180951916 0x16da002c005117e 0x2662a3875b0382) (w 0x1d6c2a38cff0b59 0x144768099107e 0x120e1ce832e8133 0x160406e4c8b85fe)) (q (w 0xdcc0de885c81bb 0x23d469f88f112d6 0x23d2672c63b18ba 0x149c6724ce799ee) (w 0x2646a785ad0b6a 0x23b43ad800511da 0x13240704005800a 0x1625980048133)))))))) (q (q (q (q (q (q (q (w 0xc3a672c62d0dd9 0x132c4c94cf786da 0x1b5c69582d099ff 0x16f4695c62b07ee) (w 0x354e2618d009a9f 0x20fc19b88a9047e 0x1446c8aad0dda 0x357e36b84db0c76)) (q (w 0x1d54478874f19cd 0x18ec6af88bf152a 0x146a588d899cf 0x339c46a863b136a) (w 0x23ae04888ea936b 0x1b9c6a186d511c1 0x235431d800511b2 0x26d4478875519ce))) (q (q (w 0x12c405080d4936b 0x350e24e86aa99cf 0x2e7a1abc74b06ad 0x2d0a5cfc8e510f6) (w 0x25461b83bf0616 0x146400c4b438986 0x8ac2698c03183a 0x185c47086dd180a)) (q (w 0x7fc46e85cf0c2a 0x23b41e383c111ce 0x30760f084c3136a 0x30744548d010179) (w 0x1446c89b511da 0x149260ecb430986 0x33d4293855d1a76 0x124c24e859f0b3a)))) (q (q (q (w 0x18fc03f89d10836 0x1446c809507f2 0x26d447685090986 0x2d0c00288d90366) (w 0x1afc2ae80e09a77 0x17541ec8a190286 0x307469d88a9017a 0x23640d989b511da)) (q (w 0x2e1c5a184c3000a 0x334205ec9b511da 0x1c2c3308ce112ea 0x50e378800511b2) (w 0x9945cf82150855 0xe6c16d81e10526 0xedc1de830f072a 0xdb437986f7184a))) (q (q (w 0x6cc2ea814311e2 0x284c378811f0682 0x1446c8ccd11aa 0x23b405e88bf05fe) (w 0x9920a1c237136a 0x1d1c2158693042a 0x7b436d8b9f0e82 0xe541cd82db03c2)) (q (w 0xedc1de830f11ea 0xdb437986f7184a 0x175611b86f105fe 0x33d430b858b1595) (w 0x334432a86670b96 0x338442e85571466 0x50c46e85d511e2 0xd040d983c70782))))) (q (q (q (q (w 0x235450986f1023e 0x22fc00288d9199a 0x50e4da88ed017a 0x22a464b8d0111b9) (w 0x333446a84c30286 0x26d447680bd117e 0x50e2ab84d0817b 0x18cc2eac3d90825)) (q (w 0x1a924bac3f1093a 0x25d467a4acb8d0e 0xefa5a1c5530a82 0x325c45f8c3f1ac6) (w 0x106c03e80911152 0x20fc04a83f1093a 0x2e1e4da88ed017a 0x2e1c5cfc6151ab9))) (q (q (w 0x150467a8b4311ba 0x1a0c3514b438aa6 0x1b2c6804b878e96 0xf64612c5dd183b) (w 0x33361f9841a992f 0x185c45488e10122 0x20fc4da88ed0c3a 0x198464b4cd1817a)) (q (w 0x19545c388f4992f 0x237466885cb1462 0xf0c5cf849d192e 0x23641e383c1078a) (w 0x6b41db4b87800a 0x2352668c395192f 0x150467a8b43170e 0x1f421b4b438aa6)))) (q (q (q (w 0x11fc361841b01ca 0x2e1e1f884f909fa 0x34ee08b8111077d 0x13545cf83db170e) (w 0x2d0c28188d50986 0x21fc2a0855319ea 0x23b400288d9012a 0x2d0e05e883f136a)) (q (w 0x68416d8b250779 0x4f409c8267066a 0x22a467a80910a86 0x342c0f08b87042a) (w 0x185c2e78b9f1602 0xf6c69d899311c2 0x340426a8c0311ba 0xf1c1e0887f0786))) (q (q (w 0x23c405e883f012a 0x140c46a84c31686 0x26d4476800511b2 0x17cc0f68a3c970f) (w 0x1aec2e786f71602 0x109c1e1861706aa 0xf04472887b078a 0xbfc4da88ed078e)) (q (w 0x28f61ca800a86ab 0x1446c855d0e8e 0x19f436c86f1017a 0x1bcc47a835511c2) (w 0x25a446a43559426 0xf0c1aa8d5d89da 0x23d405e883f078a 0x23c45c38a130de6)))))) (q (q (q (q (q (w 0xf0c6ae43559686 0x2e1c05e883f078a 0x13ec5068d3a9abb 0x2362506c4c30db6) (w 0x28f605e8005147a 0x2384005832b0bf5 0xf0c3a386730cfa 0x2f400288d9078e)) (q (w 0x1b04680400b8aba 0x235423c8a3d0016 0x20fc6ae855d141a 0x1bcc47a86f1017a) (w 0x2d0c4788b871426 0x4e2005c35511ba 0xd5605e883f022a 0xd5401c807d077d))) (q (q (w 0x23540d08d63156a 0xf141e184ed0b32 0x20fc00288d9012a 0x6fc41f4355817a) (w 0x267c1df4a0d817a 0x130c6b189711a76 0x157405e883f012a 0xcac215499f86aa)) (q (w 0xedc1de86f10736 0xd9c1b9871719a2 0x28340dc882110ba 0x11e405e883f0342) (w 0xf0c00288d91462 0x131c3b74367878a 0x14c04383bf0857 0x3f41b381970272)))) (q (q (q (w 0x2544cf88d508f2 0xd542ae80bd107e 0x2e1c00588bf032f 0x2e5a188f10a4e) (w 0xd5603d8085077d 0x2522410cd110d51 0x8ac134499f8986 0x9b458e8354941b)) (q (w 0x33d25a1c33503fe 0x1314304841b0902 0x35841ea86c10d96 0x238404884d909a6) (w 0x26d4476887f0c2e 0x20fc19a86150016 0x26941df4b87817a 0xd54543830904d2))) (q (q (w 0x2c7457883210542 0x23740ff80f91686 0x239c43f8335170e 0x3e630a80bd107e) (w 0x22a430e8d5b11b9 0x2c4da88ed01f2 0xd56116860a81f3 0x18224d2c00b1ab5)) (q (w 0x131c1df8b1d87f6 0x134c1ed86c10d96 0x23843408b9f09b2 0x298419a88a91a16) (w 0xbf442e83230642 0x7840cb870d0a66 0x239c43f85cf0b96 0x2c1e383c1078a))))) (q (q (q (q (w 0x2f441f800511b2 0x23c407c89a511ba 0x3e42818d6681f3 0x26d4476800511b2) (w 0x2c26940f98016 0x14cc42e41978986 0x28f40cc83670372 0x11e427680fd0aba)) (q (w 0x22fc0cb88d50a06 0xf141e188f101f2 0x23b400288d9012a 0x3e605e883f136a) (w 0x6641d3838102e9 0x254473887f0372 0x3e400580bd107e 0x11e407e8a3111ea))) (q (q (w 0x140c1e184ed0aba 0x26d4476800511b2 0x338442e40bd878a 0x3e43858a13017a) (w 0x260205ec00511b2 0x33ac16b8367944e 0x2c07c88e710fe 0xd9a04ac095033e)) (q (w 0x13b42ae8095074e 0xf14473887f0786 0x1446c85030016 0x2f445f89b511da) (w 0x23642818aa701f2 0x2e4da88ed000a 0x23640058ced11e9 0x164da88ed000a)))) (q (q (q (w 0x16002819711a9 0x13ea005c4c909f5 0x177204ac4c90b0a 0x2f636585e11a06) (w 0x2c7a07cc4b30839 0x152c4d34197835a 0xd9e0e0813a85af 0x1c921e3c5470581)) (q (w 0x11e637f86610e96 0x1baa41fc2bf0cf5 0x1d54374485d8e92 0x2356048841c8dd3) (w 0x25924d2c54909a1 0x16ba4d3c5490e9a 0x23ac09e49b58aba 0x1ed62be87b491d7))) (q (q (w 0x1052509c36d076d 0x12846294a3d8106 0xcc2553c753085e 0xe941ad4b4392ba) (w 0xa3c5228a6106b7 0x31325c3c2f705e2 0x1b7427c84fb07fe 0xe5c06c8a24973f)) (q (w 0x31361968c6b0662 0x314e11482ef04d5 0x1002374c6d50dd1 0x104c20e848700b2) (w 0x33ae36c860899c3 0x33b6227850d0859 0x33d633e86d90c21 0x82a5a8c3a116a1))))))) (q (q (q (q (q (q (w 0xb1c1344d03807e 0x127c5814d0b84da 0x6400e88109607 0x3502688c84d0026) (w 0x25741974d3b8936 0xa3a6aec1071a83 0x1c941578d5f86a2 0x140c2cc4d618e52)) (q (w 0x236e46d83109ac7 0x31e636d84c918f1 0x1c5a6b3c1131395 0x151c4cc4d7186ee) (w 0x42c5b981f49333 0x1eb43d4876b0f32 0x1f8e28a87e29ae7 0xddc187829b0e31))) (q (q (w 0x9f4143838c9aeb 0xcc402884f09aef 0x11ac1f74d798216 0xe742b289f09af7) (w 0x35f6083833093e3 0x33da6bfca0f1145 0x360643b81d103aa 0x25aa6c1c3e509e5)) (q (w 0x12ec2694d858a4e 0x36262ae84ee9b0f 0x4a26c5c4b30d4d 0x19542e64d8d8a0e) (w 0x36463e388009b1f 0x364e25c81cb01a5 0x2cd24cac99509dd 0x228c1ca86db0af2)))) (q (q (q (w 0x7540e98a0f1996 0x365e36783209b2b 0x36660ea81d30661 0xd9e6cc80fd06cd) (w 0x7fc3308af10bbd 0x743fa4d999116 0x118c28c80130032 0x3542da85b7091a)) (q (w 0x20640e584b91b26 0x2d0403382db05d2 0x1fd63ac88951766 0x8143408c0f051d) (w 0x19842ef86a30636 0x223c44584b30b7a 0x1fd430a861b0c3a 0xcd444d88730eb2))) (q (q (w 0x22540e783670672 0xcc40838882839f 0x1d640ea81d31b2a 0x35f20e7c1cf106e) (w 0x20dc1b3c1d503a6 0x225637783390feb 0x18ec44a8a951105 0x2ece1ce8cca912b)) (q (w 0x228c6658395169d 0x20dc6be88831766 0x29ea6cac1d503a6 0x1ca6cdc67d0db2) (w 0x19ec17488050ef6 0x17dc1f382431682 0x223c5a0c61b0bea 0x228c5a788831b36))))) (q (q (q (q (w 0x21cc6658a0f072a 0x74c6ca811f066a 0x744004800303aa 0x225444d827303ae) (w 0xc0e98b409b2b 0x9cc0eb81d10012 0x261c0da88188007 0x2dea004c493096e)) (q (w 0x2435186550cc2 0x17dc33984eb0c7e 0x260eb81d30bea 0x2430a86171b31) (w 0x220c083800310e6 0x36540e78887169e 0x226c19883951146 0x332c0ea81d3112a))) (q (q (w 0x366c1ca8cca8013 0x2ecc4518009111e 0x73e3e687d28013 0x243a58bb31145) (w 0x9ce3ad8c4a8013 0x1d3c6bf48958dae 0x1b5c0ea81d30dce 0x136c00480430c6e)) (q (w 0xce441b8895110e 0x1d0a021c33710e6 0x1b1c27d4b418aba 0x10e0218c42969f) (w 0x220c19c8d7d106d 0x7540e98b170086 0x1bb4361832096f7 0x1bcc2b287349afb)))) (q (q (q (w 0x36562b289a09aff 0x220c62e8d4b1145 0x2dec443863b0086 0x1d1a021c009113e) (w 0x7542ae84e91a36 0x149c6b14b7b83ae 0x1aec25d84e909a6 0x7540e9833103ae)) (q (w 0x21ca274c0431136 0x6e417481390122 0x11ac42a83bd1746 0x13b429785330e1e) (w 0x20dc449887b1ac6 0x75419880fd06ce 0x10c44d81d30a06 0x227c27486f50d62))) (q (q (w 0x17ec44740098012 0x13ac5bd86730cfa 0xcc40eb800909d3 0x2ecc45181d503a6) (w 0x1672004cccb072a 0xcc40eb800909d2 0x2ecc45181d503a6 0x226c2818ccb072a)) (q (w 0x33a440c40098086 0xd9c41b8009036a 0x74c0ea833101fa 0x13a619a893e8013) (w 0x1b6444783670005 0x226c5d988a30012 0x7fc475470f8086 0x75419880fd0642)))))) (q (q (q (q (w 0xcd400486c303a6 0xd9c41b870f10e6 0xcd40e08aa28013 0x223a1b3c009110e) (w 0xc2c0875317b2 0x2ecc66588a3072a 0x226c08f836710e6 0x1fd400488870086)) (q (w 0x1b1c61885fa8007 0x1b6c2dc40098ce6 0x3f400188830b1a 0x228c0ea81d30662) (w 0x243a043679766 0x1b6c0eb81d30e86 0x222c3658a348013 0x186c30b850110e6))) (q (q (w 0x1a4c2fd85f507ca 0x75c0e986730d22 0x1d1a021c0431136 0x1b6c0048043169e) (w 0xe5400188830b1a 0x74c19880fd1996 0xe5d988a303aa 0xe0018367111d)) (q (w 0x130c004c54b09a5 0x74e1148c128087 0x4ba1b3c4c71729 0xc6c045018346) (w 0x17ee3418d428b73 0x1a4e11583fb0c1d 0x2152387c67d1901 0xd741b587290aae)))) (q (q (q (w 0x206636384d68feb 0x21da41bc5570e51 0x2afa3fac0030fea 0x1744445487385da) (w 0x1cb44dd83d10caa 0x2154363855709ae 0x75c0e8836b0fea 0x227c1ae800310ee)) (q (w 0x7440ea830f0b72 0x16da001c00310ee 0x15942cc41d188fe 0x75e223853883ab) (w 0x1fd62b281b31ac5 0xef242ac493130d 0x189438748778366 0x21ee31d8a948e1f))) (q (q (w 0x1a3a441c11119fd 0x221e35286ad0902 0x2c22445c3951669 0x16e444f488f8986) (w 0x228c3a580028b73 0x16fa001c5b91766 0x1d2c6cd45b98986 0x2176369885c8b7f)) (q (w 0x2c02449c7531651 0x185c5f4489b8c2e 0x17fe36a85fe913f 0x314a22cc45708b1) (w 0x18ac37448a38c52 0x28d63228cec8dd3 0x580c3391af9 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,35),(2,67),(4,15101214877),(5,1108007568822427798),(6,14794586003383372529668),(9,1053962173398220933),(12,1053962173398220935),(14,1053962173398220947),(15,702641815212294172),(26,515044718053547161499015979150),(33,15101255837),(74,135254628819094),(76,1108007568822427783),(94,70126147096801536703266948),(99,1044962121103302852),(103,7674638251220450508936),(110,1153061707440586897),(112,1108007568553951367),(113,34087612186641),(124,127558449922184),(161,139102315380893),(167,9224371956933029240979),(168,68723033743385),(177,1153061709118496990),(178,1148555359436914878),(180,87971198992407),(192,1044962121573073032),(196,1121523315238346888),(197,14462468055461750177808),(203,53329871110173),(231,262470492332655769768214151186),(232,9445746398265760932000),(233,9076843046385531347113),(234,4685909894469522219040),(235,12839492372788973019164),(249,10773132750418941878276),(250,10773348923201055662084),(261,810742502202318980),(262,136905707823257),(263,1026915284316102788),(264,1026919682362613892),(265,1026919682631049348),(268,17614360195764927671581866039235985412),(274,10847144907794660253702),(278,95668787273862),(279,126455515512999),(280,1035923583082487942),(281,126455112851590),(282,126455515504774),(285,225202523840102409),(287,8412530502476195242009),(313,16712122593),(317,14794766160564486242338),(338,1153052362061512877),(350,3355828239),(352,1802445),(360,74357498236005667501834374),(363,1148557008301424797),(367,981902380337037398),(370,1148557009711120606),(403,53881573187643),(418,1802387),(426,609138438975003871657910927494),(427,140204713099439),(428,1108003719927685270),(429,9408965480865357799581),(435,828761848514101395),(445,1802419),(448,9335106447525364908189),(449,5192928282312435154899918470267037),(452,720660063086321797),(455,138551150149788),(457,1157564758922084448),(479,80273342496835),(483,1843405),(484,887298196832829572),(485,896305396087570564),(486,950348591616016516),(487,124804368744580),(489,178125984538628),(500,468430992672677895),(502,1468220762757849094),(503,1468229558850871302),(512,1035945575865442438),(528,16979828869),(530,1837529677708247086),(532,58830852235332),(533,99516138307731),(534,15053020595190753755202),(536,923326993851793540),(539,932334193106534532),(542,986377388634980484),(544,119860593524899),(556,140754468610253),(558,9445804950007913750725),(559,887303695062114436),(570,314470018906910242585411444806),(572,140204712960220),(573,70427197838479040175210661),(577,8523235350),(583,131401304367238),(608,1751949738842415122),(628,815244451555491985),(634,17181958393),(636,122060220711062),(639,123709488226454),(640,3246757575107312492552),(656,14430101639),(657,1794203),(695,69826370846779),(724,1876115),(732,136904097587350),(735,140204712976574),(737,4501496501875354517541),(746,127558718456006),(747,8707908164912011411631),(749,1049447026616762533),(765,1153061707910340784),(766,9445795942258902958247),(767,9187550532977523703905),(769,7674552683927042113669),(770,623988277693590468266422411404),(814,1639370194458083372),(815,1639378441399271468),(822,9335097462319832735940),(823,9335097462319832473764),(824,1135037413527748780),(828,1648378493358686254),(829,1648386740299874350),(839,1144045712428351662),(841,9076843046387410346119),(884,139104932913336),(894,127558852845732),(900,1144052860663341242),(902,37782953708079925550268453),(903,140204444541154),(909,9482765999847532806322),(929,1153061708313116862),(930,125355601207437),(943,14351864145614343290884),(944,3579091739248066535449),(945,14499438098204019703812),(946,1135030266031128732),(947,69825297104947),(948,14352044302795457003554),(949,14942159955973048942596),(950,15089733908562725355524),(951,945855437886111891),(954,3252489),(955,3285257),(956,3318025),(957,3350793),(958,9076870068535266394319),(959,572010484896292931),(960,3350799),(962,3252501),(963,140204712566957),(964,3318037),(965,3252503),(967,3350807),(968,3318043),(970,3350817),(972,3252517),(975,3252519),(977,3350823),(978,14499618255385133416482),(979,14352044320389790793794),(980,14610298719827390726178),(981,14499618272979467206722),(982,14905446625006743552034),(983,15089914065743839068194),(986,9445881522749001441487),(987,8389091360),(988,129202415255684),(990,103366240133157),(991,3252549),(992,3318085),(995,3252551),(996,3318087),(998,14794766178158820032578),(999,14942340130748496445506),(1000,14610298737421724516418),(1001,1801489334743490578),(1002,1837518131762454546),(1003,14757962780698666025018),(1006,9445795929612170174575),(1007,1824002384541089808),(1009,15053110685878018891834),(1010,14905536733288342437946),(1011,945844991988646020),(1015,58830852235300),(1017,3318111),(1018,4686017983609626615833),(1020,80273342496875),(1025,756685010740740136),(1027,1026900988382969956),(1028,1134987379439861884),(1029,1143994578694602878),(1030,963850593599782998),(1031,1035908187637710950),(1032,684627416702812184),(1033,1008886589873487968),(1036,16846127300),(1037,657604719426961424),(1040,77380661366800326631866544),(1041,1153061709319774370),(1051,1153060609606516893),(1055,1648386740299874343),(1056,810728206269186100),(1066,7711284011698127298592),(1070,140204713124024),(1071,127008693756039),(1081,7674633757517434462344),(1083,53330340872217),(1085,17181909207),(1086,1031432077814243388),(1088,3984965149812410720297),(1089,127008022667411),(1091,77380624464302782478155950),(1093,9445881522749001416767),(1095,16980386007),(1097,140202833838287),(1098,16711950551),(1101,544992186539229222),(1103,544992186538844167),(1105,1040432680737775752),(1109,3837377668281373466665),(1120,139103321735302),(1130,1044949475913965721),(1131,138548934582325),(1133,17613609731752801004877582749682155524),(1135,17613609731752801004877586598912491526),(1137,15369633928),(1140,15369773192),(1141,8412544059460740653206),(1143,1116972980930379896),(1145,1117012568181407864),(1147,125909182128261),(1183,828755250437603473),(1184,69827377741886),(1185,69825297276990),(1186,7674606730971398152334),(1187,108313439240333),(1188,140202162667727),(1189,468430990793293846),(1190,4612122919274195558432),(1191,396364601467912217),(1192,172881056695185275556332245608118544809988),(1193,113260906021007),(1194,1071984270166614182),(1195,1153061708313116883),(1196,8254898198),(1197,1013432525396541492),(1198,423386749323337750),(1199,2056412),(1200,9408893443614701092999),(1201,4161183766),(1202,1153061709319864540),(1203,1148539965200285846),(1204,17114521753),(1205,69827377725500),(1206,846776247694729353),(1207,84122774044758),(1208,1720453),(1209,9335174028461703037104),(1210,15369691343),(1211,1067452076055625780),(1212,495453140528439366),(1213,17181909176),(1214,13540387581146570522690),(1215,140752589668572),(1216,140204712886460),(1217,16711999672),(1218,833250051756556328),(1219,4464548966684452061216),(1220,77380661348783180349800610),(1221,1148557009912512744),(1222,140754199969961),(1223,1139538264443338948),(1224,139103792046306),(1225,127008023134358),(1226,4685968442364189663254),(1227,968383332164452484),(1228,15101214925),(1229,1153061709319864508),(1230,6863004042621361627236),(1231,17114521807),(1232,8523825246),(1233,140754199945385),(1234,139103322128580),(1235,140204713017569),(1236,8412724170455587283040),(1237,7010469897823791005838),(1238,135802304004277),(1239,8191061518541202309262),(1240,140752589652128),(1241,3557064724),(1242,1013430876397371487),(1243,1139548159443697773),(1244,136905774579798),(1245,1153060608197492924),(1246,2150158270771006118241827568320546),(1247,103366442524819),(1248,1802455),(1249,4685896381471549603902),(1250,9445872513899875238061),(1251,9445872513898734067869),(1252,7896039713597162946600),(1253,86321931665544),(1254,16980263069),(1255,15369732229),(1256,127557107761288),(1257,127557241962632),(1258,1679517),(1259,4686017983609291014176),(1260,1031445273564848297),(1261,9445854497302006636713),(1262,1044936279962443912),(1263,1013396238090027144),(1264,123709488152726),(1265,69825498669118),(1266,9335052421375286984858),(1267,101166412488840),(1268,1153061707440586912),(1269,1153061707440586905),(1270,8264974595073636040744),(1271,274854729019115366590001463342),(1272,572010484896292886),(1273,4464548966684451979286),(1274,563017030140600349),(1275,4026966036),(1276,454896551270359060),(1277,3557007385),(1278,8523595798),(1279,3246865665346995552261),(1280,9076816019291618558130),(1281,127557107744904),(1282,15570935944),(1283,87971199107217),(1284,1148553160883421371),(1285,127556502822921),(1286,70126220762165797121491079),(1287,8523235366),(1288,95668719894569),(1289,68723637919776),(1290,68725651243059),(1291,8523595814),(1292,127558718603428),(1293,12818202662),(1294,4161183782),(1295,69825498636326),(1296,9445881522749001547998),(1297,1013431976714690720),(1298,2150098843603384418178676142686212),(1299,9335106447525834768546),(1300,68727664812061),(1301,4026966052),(1302,69827377455136),(1303,554002134774620196),(1304,4685909892270431813702),(1305,139102919516317),(1306,15053034108739421585474),(1307,9371945884229978734734),(1308,3837377660034230853670),(1309,8523259942),(1310,936857587298738309),(1311,77380034150470326601253037),(1312,633901471222454571343560704204),(1313,101716705206406),(1314,1148555905367113890),(1315,68723033899040),(1316,4685909892270431715353),(1317,140754200355045),(1318,1121523314164293758),(1319,941305654609117216),(1320,14647012050793696116740),(1321,8191210155471317213334),(1322,3246811622151467221009),(1323,468430992873742368),(1324,563017029805252677),(1325,70730683680981960566825122),(1326,6644285478),(1327,4612172464368527114300),(1328,8633927506343123763357),(1329,141303956201598),(1330,1157564758922084476),(1331,141303955308668),(1332,9224371956933029675165),(1333,1148538865957093533),(1334,101167217918125),(1335,436900846807679001),(1336,8117414157133615865989),(1337,103366241058867),(1338,1148553160883396798),(1339,2023644),(1340,396339309344661511),(1341,9445881522749001547966),(1342,314473646127153998484904181794),(1343,3557081110),(1344,1720413),(1345,141304224751742),(1346,396364600662343702),(1347,1044961022799282309),(1348,396364600662450198),(1349,990895282853224595),(1350,9371909852130196578344),(1351,62870636653085369849487502),(1352,563000534983155732),(1353,945853788819996819),(1354,140754200363223),(1355,1157562005512503348),(1356,396364600662343705),(1357,139104933036264),(1358,101165338525729),(1359,101165607100566),(1360,1121531562716111001),(1361,101166412464281),(1362,135254830145686),(1363,77078319213415630957715663),(1364,32988100558865),(1365,553994437119369286),(1366,1121531562716209305),(1367,486445941139071012),(1368,990851298629558370),(1369,1144038015242321948),(1370,1761476),(1371,68722698199065),(1372,1153052362061488304),(1373,74357129206533206764601396),(1374,33249297426088779860983830),(1375,7674638264415596716168),(1376,1121523316177813670),(1377,8117414164280642871441),(1378,77077839598069161934553250),(1379,9076811512392852299974),(1380,1108009218089869510),(1381,9445795942808591663279),(1382,932341890627543180),(1383,8117414164280978440349),(1384,2576140873485644109582156943425570),(1385,31435871735624143372337174),(1386,136905708331192),(1387,6789217068524942598277),(1388,423386198426673174),(1389,1153045214430601376),(1390,1153060607928934560),(1391,1153060609605869629),(1392,1153045214564835488),(1393,101165808427141),(1394,1605725),(1395,136904701649080),(1396,846777897163235461),(1397,1153060609606852796),(1398,9076843046387410083975),(1399,9445881518900173889726),(1400,124806919266468),(1401,8781690634858913120422),(1402,9408911461862038323366),(1403,1148541614467629206),(1404,1135011021691650204),(1405,495453140528439334),(1406,1148541614467727510),(1407,9482639885311252045960),(1408,1121523862712123545),(1409,1071978770998018193),(1410,519990433766085078385473896580),(1411,127008694124680),(1412,16980386002),(1413,14093983877),(1414,69827377872958),(1415,127008693616775),(1416,77380661402821425928437922),(1417,633902378211967181993612247202),(1418,136904768676024),(1419,16711950520),(1420,9408974522699027488924),(1421,101167217803411),(1422,9076870068535266394247),(1423,29140279623709),(1424,123708347064456),(1425,828761849185247365),(1426,98966516506685),(1427,1153045214564942031),(1429,120957151789188),(1430,3837377684774584655877),(1431,14765670469),(1432,5030602148861385268364493989322904),(1433,4612172464368527310884),(1434,9445881522749001416894),(1435,9445872497403912192181),(1436,14647012050794166018052),(1437,3246771088105553330181),(1438,495453140528439337),(1439,14905446625006944854050),(1440,1153061708312854623),(1441,423386749323231254),(1442,118209647976595),(1443,9076870067985174945958),(1444,4160929811),(1445,4160954387),(1446,4685909893919765954589),(1448,2576128490155799620174094440693794),(1449,77078171589914098054824056),(1450,5570543638),(1451,103366241173541),(1452,1153060607593251003),(1453,2515281252579394438835855339831324),(1454,163423802475829895813851561988),(1455,8523218976),(1456,16980304029),(1457,995374690807808016),(1458,468430992672604201),(1459,468430992873930793),(1460,9445872513899875115196),(1461,16980263117),(1462,1117015317564457080),(1463,1002751380351690879196421210116),(1464,8523227183),(1465,27490542338055),(1466,1144034165945630846),(1467,7674638256169058181253),(1468,76775201828339497806086180),(1470,14899929223),(1471,468430992873914404),(1472,16912310332),(1473,8389484636),(1474,135254360342663),(1475,77077654891907956163715217),(1476,118211393142934),(1477,9408947493957323702462),(1478,8389361723),(1479,9408965508355497582782),(1480,9150553446643296927864),(1481,69827176046639),(1483,9150431836806961201304),(1484,37480722203628425615786028),(1485,1148554258850832504),(1486,37480722203628425615786033),(1487,8523395679379461947524),(1488,3984965149810598518789),(1489,32039854998555396720312336),(1490,8523849822),(1491,21103644601263457654040081685394325538),(1492,127008492937426),(1493,1071984270166999255),(1494,2804215866271247515654),(1495,468430990793400358),(1496,3288719382),(1498,1116991674373054614),(1499,70730204196258027511496836),(1500,1071986469190107312),(1501,4612154448320146317389),(1502,69822209974304),(1503,127008492937366),(1504,436900847076179993),(1505,468430992672219143),(1506,468430992873758767),(1507,486445941273698340),(1508,31435871780665638412476448),(1509,3837377684772772552709),(1510,178126320082948),(1511,9445881511203122577584),(1512,486445941273698372),(1513,468429892825489444),(1514,1382790497486574173689316830798016512346079236),(1515,9445872497403912167588),(1517,8523702366),(1518,222656205463556),(1519,69825297104955),(1520,8523595835),(1521,1071986469189845137),(1522,3837386693623106936873),(1523,1761373),(1524,468430992873545735),(1525,14765711556),(1526,1044943978355630216),(1527,12684083232),(1528,4686022487208985485344),(1529,76473708490929757775700120),(1530,1071978770998018190),(1531,999917325984645255),(1532,108312969494662),(1533,3837107435808439205893),(1534,8634103167071704154212),(1535,56631627472937),(1536,3837377657284981891077),(1537,1720525),(1538,15503966423),(1539,572024229395554366),(1540,127008023117960),(1541,136354073288824),(1542,623989487800123315645347627144),(1543,1153060608197230779),(1544,262472608211085505201277476880),(1546,633901773896631307477961785506),(1547,70730204155725630730969234),(1548,633902378211985201893505482950),(1549,77380661402821424921804962),(1550,1876195),(1551,140204444549335),(1552,69827377766429),(1553,131400163115070),(1554,129757943210180),(1555,14646949005897947717653),(1556,1157564205609975989),(1557,3579082729849050365969),(1558,4612122919274195189789),(1559,103366442524835),(1561,609136625549340423124380074134),(1562,68723637747741),(1563,1761413),(1564,135254360342735),(1565,127556637565063),(1566,15436906723),(1567,127557309087877),(1568,16712122552),(1569,16711868600),(1570,743151120033382441),(1571,15638126791),(1572,16980304077),(1573,17181909238),(1574,17614360195762509819929123232352878596),(1575,69827377872990),(1576,5192928282312582782919344987062417),(1578,140754603188429),(1579,936844940499099788),(1580,1153061709118619823),(1581,70728949664524332602507421),(1582,17114800360),(1583,68915708509054978382692484),(1584,116011094679716),(1585,70126220726137000102527111),(1586,127557308579911),(1587,11878776864),(1588,1468220762757849127),(1589,6912622639),(1590,56628204453895),(1591,144296838723706289299171865974100656799748),(1592,468430992672694351),(1593,9408902454662783434928),(1594,9408902454111483855017),(1595,32988368994321),(1596,140202431144134),(1597,10773389459995748507652),(1598,1148553160413692102),(1599,68725651431484),(1601,68727664902197),(1602,108313439436965),(1603,88859811269304740122779671),(1604,140752589545632),(1605,8523259926),(1606,1035945575395221638),(1607,1035950524204638342),(1608,756688860172288040),(1609,17181909223),(1610,1139548160517742812),(1611,53330475188253),(1612,16980385988),(1613,1153060609606852828),(1614,1044961022799061125),(1615,828750302635237509),(1616,140204444549304),(1617,7785255666367503343748),(1618,136905708314808),(1619,6198795142532256833576),(1620,828750302635163783),(1621,968375085223182471),(1622,101165808427143),(1623,8412544059460740776068),(1624,62870636653085369849487496),(1625,14765744324),(1626,1062977070912282788),(1627,135254360244374),(1628,120957823156389),(1629,1121527164602982497),(1630,15369732306),(1631,8117396154281387983016),(1632,1153060608667295932),(1633,1153051262550024368),(1634,4612122917624928198688),(1635,68725651120160),(1636,140752589668512),(1638,1044962121103302792),(1639,14765670533),(1640,105009870503965),(1641,3579082729849251667993),(1642,887312493034512518),(1643,3246865665347264126998),(1644,3579064696205866115094),(1645,436897544044462100),(1646,1153061707239112879),(1647,1802373),(1648,8818588628804915822788),(1649,139103322226908),(1650,1121531562649125033),(1651,7563957791726800871560),(1652,10268885137),(1653,9408911461862038323398),(1655,1148545463832297679),(1656,609138438975003871658112262309),(1657,1153061707440578750),(1658,1148545463832068262),(1659,68723033915428),(1660,1040449725517054102),(1661,140202833739929),(1662,69827377725469),(1664,1876178),(1665,887308094182588581),(1666,125905088258108),(1667,101166412406934),(1668,136904768757944),(1669,8560118008751278293128),(1670,115460265017509),(1671,34088417493021),(1672,981897982155882520),(1673,1013430876397756576),(1674,1044962121572974728),(1675,140754602811582),(1676,1139548160517439645),(1678,562979093835128857),(1679,87971199107081),(1680,2089209),(1681,140204444549345),(1682,29140413816852),(1683,136904097587335),(1684,139104932921559),(1685,9187532518028922773672),(1686,136905708339425),(1687,136904768757975),(1688,1139538264443338916),(1689,9076766473646993891463),(1690,17114800359),(1691,1153045214564941981),(1692,53330475130909),(1693,1053966022494265479),(1694,16980566241),(1695,1153060609539768545),(1696,423386749323427862),(1698,129757943210210),(1699,69825901010985),(1700,9445804950007913455761),(1701,69827377766487),(1702,8449491560009442959410),(1703,9187532518029124100264),(1704,15369732311),(1705,1876183),(1706,123709958095008),(1707,34088887230489),(1708,15101255815),(1709,1876188),(1710,423386749323427865),(1711,8633936517940425097378),(1712,633901773896631326170330546338),(1713,4464548966684787662880),(1714,8523317296),(1715,86321931550855),(1716,9445804952206936891567),(1717,815244452025278600),(1718,99517145022617),(1719,15503909014),(1720,563017029805056045),(1721,1182075622925584638697737373518146427347419140),(1722,563000534513369133),(1723,138551150149807),(1724,396364601467748359),(1725,1468229559052197894),(1727,572025879535558743),(1729,896268008799526934),(1730,121504558719036),(1731,1802323),(1732,1004351101254385686),(1733,1071986469257355440),(1734,4464503896599156670484),(1735,1067410293070250020),(1736,3006791),(1737,8301827550826086908040),(1738,69827176439895),(1739,116010826244260)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2727481,get4 s2727481 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2727481 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c620e9c62903a5 0x185c5e34b198dfe 0xd9e00d83669653 0x208a553c43b154d) (w 0x6bc07148238ea6 0x2cf630c8b3c969f 0x30325bdc61916fd 0x15942ce4b95885e)) (q (w 0x2f665368cbe9767 0x183630686bf0c21 0x245a308c4471775 0x20ba5ddc61b0c3a) (w 0x20aa606c8b9011e 0x26ca609c8290c2e 0x3b45b74c3183d2 0x7460b4b6f8006))) (q (q (w 0x155c4af89c6982f 0x314e30b8be4938f 0xd1c06c8bc31449 0x904189830f056e) (w 0x87417f8a1d0662 0xa541874a258006 0x87417f8a250482 0x28940128312944b)) (q (w 0xf4a512c00505fe 0x90a640c029089a 0x87430c8a25944a 0x191c65fc1e90b76) (w 0x1efc1e94ccb967a 0x7c41894ced8fa2 0x346e3a68a2099ff 0x350e33482f70d59)))) (q (q (q (w 0xc826bec21d0661 0x1b0436184d508f6 0x16da23dc3390dd6 0xce43774d81896a) (w 0x12fc08084f09b33 0xd1c1a4832c9b37 0xadc52e85f48693 0x41c0954a5d8572)) (q (w 0x2ff648d8bfc9b3b 0xe1633483850e59 0x2eb26cfc335063d 0xc097812d01b2) (w 0x368e08084ee9b43 0x369608b81111015 0x15b26d3c61d1179 0xcc26d4c7ab0fe2))) (q (q (w 0x4ea6d5c109060e 0x41c5a14dad8222 0x36c636789709b5f 0x36ce089810f1025) (w 0x1b64309864f1589 0x172c14d865e8c27 0x16c2562c6b50b9e 0x1d2451041d183a2)) (q (w 0x36de2a8872a9b6b 0x12b6256854f0b65 0x31da2a7c5130fa5 0xab46af4db9835e) (w 0x26bc0b9817505a6 0x13408642d38332 0x2fda6afc32f065a 0x16427c4bf780c2))))) (q (q (q (q (w 0xfdc5644dbb80aa 0xf6c51e4ac98dba 0x1be42b48734947b 0x36fe4ac87369b7b) (w 0x26f26e0c7cb07dd 0x370e00185690ad6 0x16626e2c6cb09ad 0x29f2223c59d088e)) (q (w 0xc5684a7d8006 0x237e00188de95a3 0x1d7a10cc0030431 0xc006475f8006) (w 0x1d8e0018762801b 0x29423b6c0030ed9 0xc3b54a518006 0x1eb600187ac8ed7))) (q (q (w 0x1ea23d7c0030f5d 0xc3b447a98006 0x1e9600187a48ed3 0x2e9a13dc00304f5) (w 0xc4de4ba78006 0x2cfe0018b3e937b 0x2eb25adc00316b5 0xc5ea4bad8006)) (q (w 0x2d760018b5c97ab 0x31ba59cc0031671 0xc6264c6f8006 0x2d460018b50989b) (w 0x35ca46dc00311b5 0x124c35640038006 0xb9c24c4d7385b6 0x1f6e3d589bd0fb6)))) (q (q (q (w 0x10626e3cb6110cd 0x1e841124dc987b6 0x1f343f54dcb8ed6 0x23ec37e88fc8fd7) (w 0x37363198a188dfb 0x20026e7c76b0f59 0x374633c880194a2 0x2f942e6844d0cbd)) (q (w 0x1a9a6e9c1e90b76 0x1dc26eac2ab053e 0x375e03a87718ebe 0x37660fa876b0f35) (w 0x24aa6dac6d31b69 0x204a6edc6d30daa 0x243c00e80130032 0x377e3b6842c9bbb))) (q (q (w 0x15662ac85451a21 0xedc1de8397167d 0x30b60d68c2c9bc3 0x17d26f1c5031461) (w 0x5e26f2c3310d6e 0x26f20bfc17702fe 0x1c6437b86f50cae 0x76c52d4de78e2e)) (q (w 0x45c6dd813894b7 0x1e9c3f485369b77 0xc440168dd89bd3 0xa1c1c54dd9861e) (w 0x157c3e84deb84fa 0xae433c4ded8ac6 0xbfc083832e9bdf 0x193c25986a29be3)))))) (q (q (q (q (q (w 0x194c3934df38c9a 0x188c6a24df58c9a 0x37de48d86510c9a 0x33c26fcc61f0c15) (w 0x96e328864f04b6 0x2c76328864f1639 0x33c63e887c707dd 0x37ee17f821d0659)) (q (w 0x37f6328864d1a89 0x1bba6ffc21d0489 0x87451c4e018c62 0x381603882449c07) (w 0x32ba703c7330665 0x189c5d54e0992e2 0x10d4327850705be 0x10d6328843f0876))) (q (q (w 0x2332705c3e50c19 0x1db46e04e0d847e 0x383e37987129b83 0x21aa5a3c6dd168d) (w 0x253a708c9331a32 0x2a62709c3310d72 0x182c304821507ca 0x19445d589011c2b)) (q (w 0x17fc6ee4e178c9e 0x177c68185dc9c33 0x194432682831a07 0x387625f86ba9c37) (w 0x183270fc10909dd 0x1841164e218c4e 0x38960e081409c47 0x4f2713c503121e)))) (q (q (q (w 0xfdc4804e298222 0x2134128824f1c4e 0x189c304860b086a 0x2c7411686510c9e) (w 0xa2432786270c16 0xd741914e2b8ca2 0x389c642833f076a 0xbec25a808d083a)) (q (w 0x213416d82890506 0x24dc1ce86c3086a 0x189c281890f0db2 0x24bc71586dd1202) (w 0x23341b68d649c5b 0x389c3ac83351266 0x140c48782db1be6 0x189c36c89370122))) (q (q (w 0x240421a884d1c5a 0x10d64978e2b0dba 0x17fc1278ae7121d 0x1944327862d0c16) (w 0x1a8a573c4350daa 0x17fc487875b0972 0x10d457382fb0c4a 0x1934144864f0506)) (q (w 0x152c2d744358ca2 0x37ce1ae831e95cf 0x8b26c3cd8709d9 0x21aa58ec60b163a) (w 0xdcc2d78e278a96 0xeec1da855d0342 0x24cc16d839d174a 0x1a8c3a989370eb2))))) (q (q (q (q (w 0xbec327864d0972 0x28da715c2890506 0x552716c06300be 0x1740ce819f0376) (w 0x8b42c8801500c2 0x183467586dd0752 0x10ec146864f0c12 0xbec7158651087e)) (q (w 0x2d7a02ec2890506 0x1594279419f8366 0x38c607e8ce89c5f 0xb6c0cf884d1c5e) (w 0xbec715890f086a 0x24dc02e83e50506 0xffc1aa4e2b8512 0x193c71589010dba))) (q (q (w 0x17602e86510512 0x2c721aac1c50271 0x1944327805d0db2 0x13ea02ec6270512) (w 0x213448084c3022a 0x38ae2ae81b30aca 0x159471586dd1201 0x182c1278aa29c57)) (q (w 0x189c71589370db2 0x193c0d081b3109a 0x319a715c05d0ca2 0x194c36c8747072a) (w 0x319e4878e2b0c9e 0x24dc2b28c051201 0x3462633c90f18ce 0x194c3924e2b86ba)))) (q (q (q (w 0x26742ef4e338c9a 0x193414682891236 0x3f41aa499d8ca2 0x1b741f289011c5e) (w 0x6b4435860b0c1a 0x20b40d9884d0116 0x24dc1ce83bb036a 0x10d4328864f0c4e)) (q (w 0xd5602e890f05b6 0x85471ac7670659 0x319c49b839d06aa 0xd7419288cc86ab) (w 0x85412783b5143a 0x1d1c12d860b072a 0x194c31383550db2 0x17416d86510c9e))) (q (q (w 0xed41ae832484b7 0x1b643a3839506ab 0x93c16d864f0ca6 0xc72633c05d0492) (w 0x3594507835d05fa 0x93c1248c67126e 0x319e02e82db042a 0x2d560838b55129d)) (q (w 0x6845aa8d6d1099 0x24dc480839d0776 0x183436c86dd07ca 0x19443278c670c16) (w 0x319e02e843505b6 0xdac4998db710d5 0x194c1da835d06da 0x1d1a71bc2db0c9a))))))) (q (q (q (q (q (q (w 0xe541ce89370db2 0x233271cc64f0ca6 0x38e412d8c671c6e 0x270a12dc05d0c5e) (w 0x270e36c8937073a 0x24da633c64f1c41 0x8541298ceb142e 0x174328864f18ce)) (q (w 0x4f250bc25b0aba 0x385c4268b4301fa 0x181c12889010aba 0x96c1fb8215049e) (w 0x17450b8627086a 0x1744e1860a80bb 0xf9431383f71202 0x10d412d855d142e))) (q (q (w 0x20b202ec6510c9e 0x243c0da825b85f2 0x24cc1b688cc886b 0x21ac4268db71b3e) (w 0xbe441681a9035e 0x35941dd835d086a 0xb6c3268653073a 0x6bc12d44358d86)) (q (w 0xc7c12b832284b7 0x43c3dc460786ba 0x2c8c12c81370226 0x96c42683350642) (w 0xb6c30383bd0342 0xdb470849c38d86 0x1934329835d06d6 0x15b42ca8de6942f)))) (q (q (q (w 0x1aec1f385150fae 0x294425f84f109de 0x16ec47383310446 0x1e943f8827b0f52) (w 0xcac62645158c86 0x7b40f885150216 0xef41878311072e 0xb6c4738643076a)) (q (w 0x17449282ff18d6 0x285c1874515942e 0x145448d85df03c2 0x24044e188cd05fe) (w 0x193421a89370db6 0x78451544358ca2 0x270e03184008fe3 0x193450b87f10bbd))) (q (q (w 0x4443dc47f18ca2 0x16343a34c67822e 0x193c329839d126e 0x359449b4d9f872a) (w 0x285c6cf83b49b6f 0x1cfa708c43505b6 0x285c1da4e218ea6 0x145271dc2db1c6f)) (q (w 0x38444808e3b073a 0x1ee228ac7f11236 0x9a4089810f03fa 0x6d4416808b09d2) (w 0x1fc616d8335077a 0x243c3f888771099 0x194c3a382db0b02 0x145446684350c9e))))) (q (q (q (q (w 0x1fc41ca83b48fe3 0x1fc616d8db705b6 0x226c6dbc4eb0665 0x96e12d83ba9c23) (w 0x4a271dc02d03e5 0xe5c1d687a9184e 0xcd44268107065e 0x190c0f0829904d2)) (q (w 0x243a613c8cd046e 0x1d1c2ae8581130e 0xe541ce83ad126e 0x4da71ec64f0ca6) (w 0x3f4083884d066a 0xb6c1dd832f0342 0x24043f8860705fa 0x13b271fc515119a))) (q (q (w 0x1f3c2ae83e5097a 0x124c6388747082e 0xe7471e87ad126e 0xa7471f8395072e) (w 0x173c2e683d1089a 0x190c3278653184e 0xbf463585bb11ce 0x267430b87f10c0e)) (q (w 0x1454466805d124a 0x1ee24cec901086a 0x26741308ae900fe 0x1fc41ae86070616) (w 0x1732303c515119a 0x4da3f8c299053a 0x6bc4268335022a 0xeec0d082f9105a)))) (q (q (q (w 0x10d446682db1b3e 0xd524cec6070a2a 0x267413082591b3e 0x10d428a88cd0c0e) (w 0x1b6c49b435585b6 0xb6c6cf8d65086b 0x141c048884c8a2b 0x1ec6d687b88c0f)) (q (w 0x6bc047882c933b 0x2134042899c984f 0x181c48081a1184e 0x1ee4185831c933b) (w 0xef403f808906ba 0xb6c1308259133a 0x367c1ce8434933b 0x309e16d83bb086b))) (q (q (w 0x309c0d2804310d5 0x141c2848901121e 0x38a465587b88087 0x4f44e18b20984f) (w 0x309c4808503121e 0x213419a826903fa 0x17421d899d0086 0x37243dc499d86aa)) (q (w 0x4e4089810f0802 0x213450b83bd0342 0x10ec48085070c0e 0x23341aa805d05b6) (w 0x14541da4355933a 0x185c6fe891a8a2b 0xb6c50b85148c0f 0xd561aa899d119a)))))) (q (q (q (q (q (w 0x14561aa8c5d125d 0xb6c4cece371199 0x1d6c48749c3873a 0x1bbc655c19f18e3) (w 0x24dc16d89c3066e 0x270e1aa892f0a2a 0xc7c390816d0721 0x2c0426982590282)) (q (w 0x1b04377828d0506 0x267419d86ed0d86 0x9a24cec2db073a 0x21326cfc08503fa) (w 0xd5449789c3133a 0x35921aac515126e 0xeea28ac2db142e 0x1b0c582499d835e))) (q (q (w 0xa0c44c86ed0d82 0x177c2ee803f1c36 0x243a4e1c6510c9a 0x240435185050972) (w 0x193432786d70dc2 0x36b62618900960b 0x2c14655ccab0dcd 0x386c4e18339109a)) (q (w 0xa2414182fb05b6 0xb6c655884c9387 0x380e30c8e029c6f 0xce44268b051c6d) (w 0x2334144828305f6 0x22dc4e1891b1c06 0x2c1616d805d124a 0x14144268d0d1601)))) (q (q (q (w 0x1b0436b890f1202 0x2c1437786ed0eb6 0x270c48d8e03119a 0xa0c02e892505b6) (w 0x23420d49c3916e 0x243c50f8900960b 0x1bbc376875b0dae 0x243c2b28a6e9c7f)) (q (w 0x240435184930972 0x38dc537c6d70dc2 0x233471f8339109a 0x1934327891b1c06) (w 0xa2414182fb05b6 0x22dc02e8925043a 0x193c5374e379386 0xce44268cab0c9a))) (q (q (w 0x270c71b8e1b1c7e 0x17449282db043a 0xa2414182fb116e 0x12dc35149c386aa) (w 0x8745d78a0e94df 0xfb43b687ca975f 0x9c18384eb08e6 0x9041998737008a)) (q (w 0x2e946ff8a0f175e 0x186c379821d073a 0x12e435187591266 0x239c326864f121e) (w 0xa2414182fb05b6 0x1744928355116e 0x2132655c9c3125e 0x186c5d74e1b940e))))) (q (q (q (q (w 0x24bc02e8925116e 0x21324e1c3551386 0x270c1f28b05033e 0xa0c17d82db096e) (w 0x67e65583550512 0x193c25c87530d45 0x3f470d49c38c9a 0xeec19981a10366)) (q (w 0x1ca582c2db086a 0x6cc08580738ee2 0x2b4a3b8c3bb0666 0xef2569c3eb0216) (w 0x1cc3d481b30532 0xe5c1cd8ad314a2 0x24042818dab0ee2 0xb6c4738643160a))) (q (q (w 0x9c02e89250176 0x32ae5f38900960b 0xb6c1208b050489 0x17449288b70c36) (w 0x67c49b89c3121e 0xa24141835505f6 0x22dc02e8925043a 0x1d3c53749c386aa)) (q (w 0x67c49b89c3125e 0x193c141835505f6 0xeea0cfc64d0512 0x2c1412043558366) (w 0x18ec497821d1bfe 0xa24141823705f6 0x185402e892505b6 0x18fc0cf42fb833e)))) (q (q (q (w 0xbee17d88b71387 0x1ea249fc10f127d 0xe547104a6f8f32 0x386e34e819e960b) (w 0x38861ca85810e85 0x389c4d84e378c9e 0xb6c1dd81a1034a 0x27ac4264e279c6e)) (q (w 0x386c0cf869f1c4e 0x287a17dc2fb121e 0x45427c469f843a 0x18541f28bae93d7) (w 0x24dc02e8925033e 0xc7250fc8b705f6 0x287c27c431d8d86 0x157471a4a1f9386))) (q (q (w 0x22dc10e8a1f1c37 0xe7402e89251386 0xcca50fc2fb126e 0x96c45b4e27843a) (w 0x3f408a884d1c4e 0x17449282db143e 0x96e17d8937073a 0xe745d78db71c69)) (q (w 0x18cc48d4a1f843a 0x270c50f88b69b6f 0x174492819f0c2a 0x96c48082fb126e) (w 0x174144822e833f 0x25c4613425b833e 0x19420042fb8986 0x2404281890f1642)))))))) (q (q (q (q (q (q (q (w 0x96c128805d0876 0x94412782fb033e 0x67c021884d04b6 0x15c12882308087) (w 0xbee0328d3284a3 0x193412982490bbd 0x2c824e1c19f0ca2 0x94410a889b07ca)) (q (w 0x174492819f0512 0x309e12d89c31236 0x19ec699c7af1009 0xd1c3f882c31c7f) (w 0x20b40da83bd0776 0x11cc2dd82db0c86 0x309c487889b15f6 0x270c48d82530c0e))) (q (q (w 0x85402e892504b6 0x309e12d82f9033e 0x2b445cc83630771 0xa6c286844f0e66) (w 0x173c2e5859f0b3a 0x106420d83d10926 0x94416d88e7036a 0x19d42dd80430512)) (q (w 0xbe4416889b07ca 0x854129860715f6 0x309c4e1891b033e 0x10e12d805d124a) (w 0xf940218b21121d 0x96c4e1891b1136 0xa240cf8251042a 0xef2021c05d124a)))) (q (q (q (w 0x283c531425185b6 0x1b0c4ed82fd042a 0x94c124824f0642 0x96e021892f033e) (w 0x1bb43698515126d 0x93c1298043125e 0x8bc12d88cd033e 0x10e02e819f0512)) (q (w 0x176328864d0bbd 0x1a920cfc6f30e29 0x8be021864d0c9e 0x1594129c39d0e75) (w 0xee63aa822e84b7 0x24cc58a8d4b1201 0x145662e89370772 0x233410e8a3b14c5))) (q (q (w 0x145419d8339116e 0x194432785ff124a 0x14561178c71045e 0x1b5c4808d9518e1) (w 0x317449b86f30dda 0x1cce1dc8933045e 0xcdc45b8d95047d 0x1bcc3998515109a)) (q (w 0x317449b83b91266 0x6cc2828bb29387 0x124c49b8515109a 0x193c0218c5d0d4e) (w 0x2a044b545158c9a 0x298e2948ad093b7 0x276a5d9c1e9061d 0xdb428a89010986))))) (q (q (q (q (w 0x24cc2e089c3119a 0x145662e83b9126e 0xc5c3688d951b59 0x8bc39986e10ca6) (w 0x24dc1dc89330de6 0x246c02e865118ba 0xdb451547338a2a 0x78439988cd1387)) (q (w 0x24cc28a891b00ba 0x18ec1178c710772 0x8be2b2859680bb 0x1a921dcc3d115c9) (w 0x12cc48745158c7e 0x41c4f089008e67 0x3a463749e181fa 0x1ea2613c0f115cb))) (q (q (w 0x3fc0944c719672 0x173c63d85ca9b5b 0x35c05787b89c83 0x3916180830e9c87) (w 0x391e2b386750e69 0x39260f282e3048d 0x173c2e580e918f5 0x9403483d30eda)) (q (w 0x2404083812d0252 0x1f443cd87bf1382 0x16ec5e487cf085a 0x14bc3038dfd1236) (w 0x190c2cf85270a52 0x24bc28481b311ce 0x1b6470b47bf80ba 0x20b428487bf124a)))) (q (q (q (w 0x12cc25b890f0eba 0x8dc31f86a70926 0x1c2c021864d0c9e 0x37fa3dfc05d125e) (w 0x31ee30d82e900e2 0x227c5d68b2d0ed9 0x239c096812f01b2 0x16ec02e892f0c36)) (q (w 0x34c721876c965b 0x239c033806f00d6 0x2cb448d4dfd8086 0x1a9c5bb8dfd0c66) (w 0x31ec41684b70376 0x27044808563085a 0x14a4297853310d6 0x193c2cf859d0a4e))) (q (q (w 0x10c473864d0c86 0x17449785090366 0x227c6d08c52965b 0x31ee28481b3025a) (w 0x31ec4668107047d 0x24bc28481b3025a 0x383263dc91b00ba 0x166438b855f06da)) (q (w 0x1c45d186f50a52 0x16ec3088bc918f6 0x124c35386331236 0x190c327861b165a) (w 0x6cc02188e70c9a 0x31ee02e892f0a12 0x249436c86271639 0x193c2c9875d18f6)))))) (q (q (q (q (q (w 0x17438586510512 0x91258ec7bf116e 0x190c3b58219167e 0x227c06c8bcb11ce) (w 0x24bc096812f1c92 0xeda10cc5bb00ba 0xfac44d4bcb873a 0xf944f0421f843e)) (q (w 0x8741ce8baf0666 0x24dc30a8627124a 0x243c25987530d4e 0x193c3df88b7163a) (w 0x1efe42680430c9a 0x6bc48784b91059 0x2cb448749e18366 0x1a9431384b3124a))) (q (q (w 0x193432786a90926 0x14243994b1d8086 0x22da399c05d125e 0x1efc3528b1d0c7e) (w 0x2134021864d0c9e 0x6ec5bb8dfc8f7f 0x304424c886b0fc2 0x111c10c8071105a)) (q (w 0x15943fa8be10b3a 0x16ec5e488e70c86 0x249428486331236 0x193c02186a70c4e) (w 0x6cc02e892f0c9a 0x233450b8bca8433 0x1a9c3198219047e 0x22dc021864d0c9e)))) (q (q (q (w 0x243c0d9874b126e 0x21343df89330eb2 0xac2288bd48433 0x314122812f0096) (w 0x159c17480710186 0x167c2ce882d0a1a 0x190c10c8493096e 0x1d2c49b88b711ce)) (q (w 0x1d6448785090366 0x17449787bf1266 0x275c480404b909a 0x1a9c49284931756) (w 0x193c02586150c36 0x22dc02186510c9a 0x243c0d9874b126e 0x24bc3df89330eb2))) (q (q (w 0x1aa2025c84d00ba 0x1934327804b0966 0x149c71940c38086 0x1ccc061890f0b3e) (w 0x12c354849313c2 0x2134021864d0c9e 0x32aa025c7bf1266 0x124c2cf859d0aca)) (q (w 0x1934327863f0d4e 0x17449785090086 0x3163b187b28187 0x6cc3a580c3126d) (w 0x14544998759121e 0x193432787bf0096 0x15ba025c84d0086 0xafc3d740c38732))))) (q (q (q (q (w 0x114625a85ae8433 0x159e3d4821b14a1 0x15be37a850d0e25 0x1cce08081050ed9) (w 0x1efe37b83650e29 0x38ca3f0c3950e85 0x6cc509484d8a92 0x2786299876093af)) (q (w 0x41c02480471c25 0x2cb63d2879c963b 0x892608c395076d 0xe643d64b2d965a) (w 0xeda655c39f18f7 0x21326fec82d0352 0x2942706c9330eb2 0x904122810b004e))) (q (q (w 0xafc1998e139b56 0x1eac3ff86791bde 0x385e47386430fa2 0x4e4029808d0171) (w 0x28dc025843b0512 0x38ce02581c10512 0x85c10d80211ba1 0xcbc19987b9060e)) (q (w 0x38cc07e810f0226 0x157439788e7143e 0x12c379873708ee 0x86e706839d174a) (w 0x13a409b807b0171 0x12c19a843b0512 0x98a09bc289146e 0x1ee410a808503fa)))) (q (q (q (w 0x3f408781130666 0x86c45b8335026e 0x1cbc02580430382 0x38345d2855d073a) (w 0x4e40408b9e8437 0x38b45d780b9124a 0x4dc27c88b707ca 0x226408a81c1146e)) (q (w 0x1574397843b0512 0x86c4808e0d174a 0xe40a041378096 0x3746706890e8437) (w 0x37a2706c03909b1 0xedc23b850d02b6 0xe745d289f70e6e 0xdb438a896b089e))) (q (q (w 0x239c3218dd10de6 0x4de4878137119a 0x1ee46e8c0771acd 0x5e40a4803d128e) (w 0xa0c2a584d902ea 0x12e42fe4e2d8096 0x8c4174882d0ea6 0xa240338057048a)) (q (w 0x22dc10a80430c9a 0x17f610a83328463 0x182a426c74d1099 0x37fc4928613081a) (w 0xa0c046882d05d2 0x194414688990c9e 0x90a206c0670096 0x152c10e839116ae))))))) (q (q (q (q (q (q (w 0x1b0c36c84d3124a 0x19c118840d0d82 0x22dc426828d0506 0x10360e0804a8463) (w 0x103402582310271 0x2d5e313860a8463 0xcca719c6510c9e 0x38cc492821d160a)) (q (w 0x2c1607e864f0ca6 0x21ac19883731429 0x2494293854b043a 0x2c1436086d909a6) (w 0x22dc11880fd1c46 0x24dc42689330512 0x10346b6890f026e 0x37f2118c90f0096))) (q (q (w 0x1d4c35484b91c6e 0xdb42068e2d10d6 0xa0c4268933071a 0x10c326828d0c9e) (w 0x233409b8937121e 0x193c6c541378462 0x185448780430c9a 0xa4c1874137826e)) (q (w 0x20b2206cdd90463 0x124c25b8987036a 0x213609b805d125e 0x8405781490f71) (w 0x28dc0cc886b105a 0x6840d681b50ec6 0x385c33c84470ffe 0x278c10b8a3108e6)))) (q (q (q (w 0x42471a89430e76 0x27f41ce80fd0216 0xa3414483a9143e 0x10ec2c9859111ce) (w 0x140c2b284db087e 0x1744978137126e 0x2134353443b916e 0x10c326864f0c7e)) (q (w 0x10ec09b8565087f 0x7a46fb443b926e 0x36aa487c2ff061e 0x2c164928003043a) (w 0x243c01681e903c6 0x239c32189f7061e 0x1e1407a490f85fe 0x311449247858f52))) (q (q (w 0x311636186d90646 0x149c43581ad0b3d 0x37d43928493070e 0x193c329874b0d52) (w 0x233421d80430c9a 0x4dc02e892f0a06 0x3116622843a9b17 0x1934327884d1771)) (q (w 0x360c309484d8086 0x226414182150656 0x4dc2818651051a 0x177a146c05d125e) (w 0x1eb40f2891b0c3e 0x42c0f080270ed6 0x36ac5a18241048a 0x19443268643051a))))) (q (q (q (q (w 0x24bc281843b11ce 0xe6c1cb813700ba 0x9040138072851b 0x8745698dff1b56) (w 0x6d41d7828d124a 0x140c025811f11ce 0x1ce09b805d125e 0x11ac4f9808d02d1)) (q (w 0xba4294882d0f9e 0x37842cc859d088e 0x21ac0dc8073077a 0x12c4738643185a) (w 0x4dc02e892f0a06 0x9c14d8dce80e7 0x16546ff82410e32 0x4dc4738643075e))) (q (q (w 0x249410e839b072e 0x1c620b4c55d1c72 0x1f3c297859f0892 0x2b4c6d581691bc2) (w 0x157c71c8925043a 0x190c039855d0ac6 0x24bc09b850311ce 0x38c4199407380ba)) (q (w 0x12c4268925043a 0x1cc1da82e9105a 0xcc3b54169916e 0x42407b8239047a) (w 0x114c3c4832d1af2 0x26f43598959089a 0x31fc38b8719167e 0x158c2af8595171a)))) (q (q (q (w 0x12c08f88e70c86 0xb741718d8b1266 0x140c1db81ad076a 0x5a409b805d125e) (w 0x22dc6c5893300e6 0x20b404680d28067 0x26f40ba8495031a 0x166422385270a52)) (q (w 0x38f43a384930aba 0xe6c1d583ad188a 0x190c3278653072a 0x140c21d804311ce) (w 0xd7409b805d125e 0x21ac0dc837106c6 0x1dc2039c04b06e6 0x37fc6d58241004e))) (q (q (w 0xec44268925043a 0x1cc09b88e7036a 0x1ad45e440f7916e 0x11ac42684ed124a) (w 0x111c16e8529137a 0x3dc1dd859d0b32 0x4dc28188e70c86 0xdc41b1805d125e)) (q (w 0x2f8a07bc8b700e6 0x5a6021864d0c9e 0x87419687bd0481 0xec44168169124a) (w 0x1cc1ae8137036a 0x1a9a11ec933116e 0x167c24986111b6e 0xeec16e89bd0a5e)))))) (q (q (q (q (q (w 0x3dc2b1855f047a 0xcc1b1837100e6 0x239c32686430c9e 0x4dc28188cd0086) (w 0x24bc45b8d8b1266 0x157c4de403380ba 0x193c3a5851480e7 0x8d207bc0430c9a)) (q (w 0x8f613682630c52 0x24fc08987b903fa 0x20b4146c08b09d2 0x4dc0218289036a) (w 0xa321d6c04b066a 0x12c19a80430512 0xa362978c2a8513 0xadc17383971379))) (q (q (w 0x239c32183bd076e 0xb841cd83ba875f 0xebc1b183710f5e 0x158c2af828d085a) (w 0xeb4144882d087e 0x190c01980f71266 0x24bc09b850311ce 0xce466843b00ba)) (q (w 0xed41cb839b121d 0xe545a040f78066 0xeb60858a508513 0x1ea21d7cdab1686) (w 0xebc50e8453872e 0x79c0f182dd0472 0x239c321830f01ee 0x24bc281803305fe)))) (q (q (q (w 0x22dc50b813700ba 0x38e458240f78066 0x239c32183970736 0xed411c8a1c875f) (w 0x79c0f481e3075e 0x1c9a1d7c2ff061e 0xd741b689330e96 0x22dc07b855d075e)) (q (w 0xcc21d864d0ca6 0x2b4a1d7c43f01ef 0x379c0fa443f8446 0x26f43d4852f0f32) (w 0x145609b88e70c86 0xa4c6ba85950779 0x1d0c3a589330a2a 0x193c1ca83970736))) (q (q (w 0x145609b855d05fe 0x42c08480c505d5 0xcbc15a8293036a 0x14541da83b7143a) (w 0x239c188830f005a 0x8dc01982ff0876 0xebc2af856301ee 0xce0198a17026e)) (q (w 0x31615d82c30be9 0xed450e8239061d 0x357c006878c81ef 0x20b408a8ce8875f) (w 0x12c21a83b7036a 0x10ee0198901026e 0x85410e8b471249 0x29ca28ac6510c9e))))) (q (q (q (q (w 0x145455a832d190a 0x240421a88b70506 0x233421d835d0066 0x7f46338d068507) (w 0xd740198901064a 0x233414183350876 0xce21d8a170096 0x12e0f485bb1449)) (q (w 0x1362141c1b501c5 0x167c67585270806 0x20b42b281b5126e 0x1a9c0b4884d0926) (w 0x10c328864d0c9e 0xcc30a8607124a 0x17449781370a06 0x181c4928bab1202))) (q (q (w 0x17449780330c2a 0x912019c64f0ca2 0x10e1f7804900a2 0x1aea02ec36f1955) (w 0x11cc62741378a22 0x22f20b4c56b09da 0x196438a44358ea6 0x145603882468877)) (q (w 0x1c52303c0510485 0x17bc35d46438dee 0x193e2f883328c9b 0x17c451c46519b7e) (w 0x7a41b583148ca7 0xda40f683148ee3 0x10ee1b8843a8f1b 0x189c3dcc4b30825)))) (q (q (q (w 0x20b603e88088f7b 0x1832426c6330d59 0xd8c321486b9846 0x22660128bfa8c87) (w 0x22de32586490d75 0x2542466c62719e9 0x239e0f482ff03c6 0x240637d83470e71)) (q (w 0x187c33e85bd19d5 0x246e0e389b0921f 0x249633086330bc9 0x207a497c3651c89) (w 0x1c8c2f149339b26 0x24de1cd87a88bc7 0xcb449fc34d0d75 0x285e359871292a3))) (q (q (w 0x234c463847911a1 0x28e64668928944b 0x181a48dc5511235 0x11412146078092) (w 0x181e30384f1009a 0xc523fdca510ff5 0x37e21bac1e306ea 0x29ce36c85bd0cfa)) (q (w 0x23122fcc21d0bf1 0x1b142ee4ad38eb2 0x1b643458d1a960b 0x2d1e30f85dc9683) (w 0x90a5a4c1091691 0x36ac3b680310052 0x2eae10e83ee8063 0x2ee60af815b076d))))))))) (q (q (q (q (q (q (q (q (w 0xa3a5a3c5bd168d 0xcc1c0428f8066 0x29860198a608703 0x2622520c0331481) (w 0xcc51349898066 0x2c4e0198b12944f 0x62009c0330025 0xcc00e40198066)) (q (w 0x25860198960803b 0xe0a5f1c0331829 0xcc62d43838066 0x30560198c5097f7) (w 0x35825dbc033176d 0xcc6954c238066 0x31160198d4e9857 0x34ea5c3c033170d))) (q (q (w 0xcc1694c518066 0x305e0198c1685a7 0x2542019c03314b5 0x2e0c4984951860a) (w 0x316e087880894b7 0x2102633ccad0276 0xe6c3d64d2b8026 0x353e5a88da89a77)) (q (w 0x4c6afc01d1011 0x3586253849b18a2 0x203a6c1c3871301 0x362e009801d0032) (w 0x87433987e11c21 0x18bc20947e1967a 0x379e17f8d789b6f 0x37d600e80191a55)))) (q (q (q (w 0x18d40fd86650bc9 0x107c211856c8ccb 0x4c00e88028847 0x37de62c8b128adb) (w 0x289c66ec3a719b9 0x37dc361831f1bf3 0xa3a6fbc6ff0f0e 0xd5c5894dfd874e)) (q (w 0xc7c19286c303ee 0x38b61b687189c2f 0x20ca718c6b3061d 0x646af4e33836a) (w 0xa4c1da4d5f8026 0x1eb271bc30f1bb2 0x216271cc35f06d2 0x38c438b4e3d86e6))) (q (q (w 0x18d433085e49c87 0x39263a58df69c8b 0x392e0ee81d90641 0x7044314df79bee) (w 0x6fc40b4e4d8372 0x1b343074e4f8372 0x394e31f8cc29ca3 0x260272ac1b910b1)) (q (w 0x32a6fcc74b1bf2 0x1a40964e578162 0xbbc17a828e9cb3 0x397631f82671cb7) (w 0x5d404f814b051d 0x7d272fc38102f2 0x1a143544e618f2e 0x115c1bf8a271cb6))))) (q (q (q (q (w 0x1bfc33387250e4e 0x7400c801e9cc7 0x161c2c78e658026 0x215c3a58e631bf2) (w 0xb4e0a482d29ccf 0x398c2c3858f1bb9 0x37de444874b1bee 0x398e259863f0d55)) (q (w 0x39a61b481ed061d 0x8922b6c0190ad9 0x36ac5a48e6b8576 0x32a603d8ca89cdb) (w 0xb4e00d810f05a5 0x39be39b8def0769 0xed2738c4a10b65 0x19845824e739726))) (q (q (w 0x3442582cc9b0c6a 0xbfc45b4e758aea 0x19be0fd866e9cef 0x39e6087811311dd) (w 0xd6a73dc6810c15 0x342a1adc28f148a 0x89c1354d0b8c7e 0x41c0944e7d85de)) (q (w 0x3a062bf88f29cff 0x1c8c17786870d51 0x161c4794e83944e 0x3a1e2c387429d0b) (w 0x177a744c7591935 0x2832745c6610c6a 0x18f46844a0d8c5e 0x3a3e53083249d1b)))) (q (q (q (w 0x1bba748c1a9104d 0x3a5631e8e938eaa 0x2832672c6d519c9 0xacc1474a0d80fe) (w 0xc240fb828e9d2f 0x13ca74cc31f064a 0x43c4204e9b87ce 0x3a7e32c8dc29d3b)) (q (w 0x1cdc02885f11b81 0x154469b4ea1929e 0x306e60d8b129d47 0x346e34486d91a35) (w 0x179633183d70bc9 0x3a962b9857d11e5 0x1d0a742c58f1d09 0x396c342826b059a))) (q (q (w 0xcd470b837f144e 0x3a9e1d28e5a9c2f 0x316a739c39f1ce5 0x11f42004c5b8226) (w 0x1832754c419083a 0x43c4054eab8ce6 0xb1c11a4ead8226 0x3ac613682691d5f)) (q (w 0x1052759c2150661 0xe945294eb58912 0x3ade25088f294a7 0x34da75cc33b1d19) (w 0x5340b94d378b02 0x3af63cf8dec9d77 0x377e1f583e71bbd 0x3aaa75fc2231b9d)))))) (q (q (q (q (q (w 0x2cc0694eab87ca 0x29be53781f49d83 0x29ea69dc3971a75 0x3b0e36c868b074e) (w 0x392762c0270629 0xe043944ec78d86 0x19a42c78b129d93 0xe0439487270ab2)) (q (w 0x156641c86ff18b2 0x239a765c1d91d15 0xfcc30748e783ce 0x16ec0f485cc9d9b) (w 0x1cfc2458b349d9f 0x6c452a4ed18dfe 0xdd61ba88de9da7 0x21ca76ac67f0c19))) (q (q (w 0x2c5c4624873811e 0x3b6633f86aa9daf 0x178276dc0fd09dd 0x183a1eec3dd0412) (w 0x18744844edd80c2 0x34c44464edf915e 0x7640ef88750c3a 0x369c4904d318c2a)) (q (w 0x277604889dc9b4f 0x229a345c68b0c15 0x1832770c8c70c3a 0xfcc76a4ee387e6) (w 0xa3c019868a9dab 0xf5c33640338db2 0x1a2e24e8ed88cdb 0x2dd276cc0210ec5)))) (q (q (q (w 0xa3a772c67d0cfe 0xe941474ee78cd2 0x3bae1788abe9dd3 0x37d23bec67f0ef9) (w 0x18645e34eed893a 0x3bbe34386a2978f 0x2bac68182a70bbd 0x1d5433086bd0d7e)) (q (w 0x6944314ef18c62 0x1c042a2872a9de7 0x1cae10a8eaa8a8b 0x18326fec3a51bf9) (w 0x32d277ac673042a 0x15fc2d64cb58c3e 0x12542ce4ef78936 0x3bee3b58e389df3))) (q (q (w 0x15b277ecce91065 0x239c1874eff8b0e 0x3c0e035812c9e03 0x362a782cec30701) (w 0x3c143944f078b0e 0xe2e1a8838a9e0b 0x4e2784c1e3061d 0xf422f4f0b810e)) (q (w 0x179631985e488bf 0x2eb276ac6271da9 0x1d343da4f0d8896 0x2f9630c8be48f6b) (w 0x246a6cfc3351b3d 0x77c765491b8eb2 0x3c3e3ad8cc89d97 0x36723bec6270ef9))))) (q (q (q (q (w 0x186c6ff4d9d8a0e 0x30ce36e8c329bff 0x29226e0c3c31b81 0x29841ad4a498a0a) (w 0x30be6178e9886b7 0x33c274cc61d0481 0xf0c6ef4cf18786 0x29761108a5c9bbf)) (q (w 0x39b26e9c6191ba5 0x18647674e6d800e 0x15663a585589d9f 0xc7a53ecbdb14f9) (w 0xdee1c3855706f6 0x2d0659a8b411845 0x3442788ca6712f5 0xe945f14f138b0e))) (q (q (w 0x15d429e85ac9e2b 0x32260e08c889e2f 0x1ca439687031dcd 0x1a1c35543818702) (w 0x7fc7454ee7893a 0x1ba637488c89d17 0x37ea78cc6371241 0x2b7473a4f1b872a)) (q (w 0x15440de8ea303a2 0x39d62ba8e8095bb 0x1a0c2fd8ea70e85 0x1d0e66e83808bf7) (w 0x106a4c7c633131d 0x364433c4e8180fa 0x129c24d80129b23 0x3b0c78a85be9d47)))) (q (q (q (w 0x266a753c74b0dfe 0x6940944b6996d2 0x3c7e0f383129e3b 0x3b5434582c70459) (w 0x6cc41a4f218c4e 0x3c840094f23835a 0x19cc59e4f25801e 0x3ca62dd89269e4f)) (q (w 0x16ce0de8e750b65 0x324a439c4b710e5 0x1b4c4c54f2b8eaa 0x258400e8d2a9317) (w 0x289c6174d2b8ae6 0x22c430b88b2985f 0x186c4854f2d9776 0x186c4954f2f915e))) (q (q (w 0x1cac39d4f31917a 0x3cce2b28a311c6a 0x3cca79ac49b1a25 0xa9c6814f37873a) (w 0xf2a65ac5bd196a 0x28fc0194d0387f6 0x185c49540339cb6 0x185c4644f399242)) (q (w 0x26a44854f3b918e 0x211c30b88489353 0x2444518c2e9e7b 0x289c5ac828e9147) (w 0x223430b889096b3 0x229433e8af49e7f 0xf3a57ac1db03be 0x3d0600c801d0026))))))) (q (q (q (q (q (q (w 0x37627a1c6c50e51 0x3a727a2c26f06be 0x2a6c44e4e9d8226 0x1d643734a9b8c4e) (w 0x3d2608081289e8f 0x236a549c4c71525 0x1e363c6831503e2 0x1f3c6bd850f09d9)) (q (w 0x1d247824d7b8f92 0x1c7465c4f058dfe 0x286437385dd0556 0x188c4c8471d87b2) (w 0x128c2d749918b7a 0x15042a9856c9e97 0x3d3e26389cc9e9b 0x271637f89c512c9))) (q (q (w 0x378a7a8c55710ad 0x3d4e2358bf10d62 0x20dc41a4f558b3a 0x3d5e3a58914906f) (w 0x11c46e04f598eb2 0x3d6e059819c9b83 0x188e2de86231431 0x3d762a0855311e5)) (q (w 0x3a5a7afc2c9051d 0x5e471c814b0146 0x3a5e010876b02ea 0x39927b0c4e3024d) (w 0x21c27b1c5410aa6 0x149c2ab88630fea 0x16f41008a868feb 0x1d642a489b08403)))) (q (q (q (w 0xd841b787ac950f 0x12f437c85169ecb 0x1b1c64a45178ad2 0x2d027b3c66716d6) (w 0x1bfc36c874d0b02 0x3da618083109683 0x2d527b5c1071915 0x41c6df86731c16)) (q (w 0x17f608385fd0a0e 0x336c46285491681 0x382e43c8507020e 0x3db61ce862f0bf9) (w 0x854033862f04d1 0x26cc0f083311b3a 0x234a7b7c10705fe 0xd047b68f6f1c16))) (q (q (w 0x22dc3d24f6f8dbe 0x8946e5879d097e 0x9c58e8299068e 0xcc46ce89f70576) (w 0x1417f89b31be2 0x265214cc507020e 0xd1e5248b430e56 0xbfc4d9823b0531)) (q (w 0x26d44fe423b820e 0x23142a488d3096a 0x4a40d08cdb1c16 0x1c440f81070a0e) (w 0x3dbc6ce823b114e 0x1b547a3423b8bce 0x22745a0893a8e57 0x1524314872b132b))))) (q (q (q (q (w 0x24542ab8f048e57 0x336c43189111112 0xef24dac1071e3a 0x27f61b483150526) (w 0x8ec7b5872b1369 0x15940838346936b 0x24447b5872a868f 0x3cac4da85050476)) (q (w 0x26d62828cda8e57 0x1b543168f47118a 0x8ec083872b119e 0x152464589948e57) (w 0x26d44884995820e 0xcf44c18107132a 0x1ba24cac72b0476 0x8ec46785e7067a))) (q (q (w 0x20ea11dc72b132a 0x3a5c4738811141a 0x2a2c645810b0212 0x1416b81bd10a6) (w 0xd740f0884b1072 0xdac41a855706be 0x1bfc6ca885285af 0x18a479b46e98de2)) (q (w 0xe742b289430e57 0x26543a58852932b 0x155c42286e90e52 0x1ba61ae836b106a) (w 0x20ec6188623108d 0x7844fb82d70dd2 0x360440a42d79366 0xdac1db81a10352)))) (q (q (q (w 0x21142a48add106a 0x2d02374c39d0a06 0x1ba24dac5491072 0x21144da88530eb2) (w 0x213c1a082d70a06 0x3b0211dc23b107a 0x250c79942d7811e 0x1444f946e98aca)) (q (w 0x20da506c10b0662 0x8ea41bc35d06d6 0x8ee11d87551926 0x25fa56ec5571d91) (w 0x1b1c65e4b418a92 0x15240de89b09b03 0x6400e83c89c17 0xf7e1f183df0882))) (q (q (w 0xeda74bc3db0791 0x12ec4e64ec98366 0x3cce25d84ee9e0b 0x2dbc781c1051e05) (w 0x1c042628a689e6f 0x14144f84a698aae 0x189c2fe4f47820e 0x3dbe7b588cf073a)) (q (w 0xe0f481e30005 0x139c199856b1d41 0x140838b551aba 0x3a867958f6e83c7) (w 0x131c26284410795 0xfcc1fd83db07aa 0x18ac20d841d09a6 0x2bb40ed83cc9edf)))))) (q (q (q (q (q (w 0x101c36584c70c1e 0x3dbc26984d90072 0xa7b7c6d50c56 0x2b72001c00505fe) (w 0x3782761c6ff1d86 0x15cc7324f719c72 0x269c0b187b50cce 0x21c443186ff0db2)) (q (w 0x3b0c48a47b59eb2 0x3bc3da8e0b1112 0x1ed67508f590476 0x2f524d3cb1d1b95) (w 0x3c146f34e0b88d6 0x372c0d98f709bcf 0xcc415d8de70ed6 0x21c408382ff1be2))) (q (q (w 0x3bc75085e7126a 0x1ed411d80e901e2 0xe546f8423b800a 0x244211dc23b0b7e) (w 0x141444e893b1046 0x3cac750823b0a0e 0x1ed62c78db48477 0x163c411c5531be9)) (q (w 0x58c62c8c230b0e 0x1bfc43c874b0b7e 0x3a844698c598db2 0x1504411423b8476) (w 0x379e25e84ee9047 0x1b2c5764ea18ad2 0x189c2698b0f0d82 0x21142a488391182)))) (q (q (q (w 0x3d27b8c23b1e0b 0x3dce002875f0f06 0x397a70fc4bf1c3d 0xe743744f758376) (w 0x214c7b886271eef 0x140c7824f718476 0x3c1611d884f1ee2 0x1cec10a8eab1461)) (q (w 0xe742b28a0f1286 0xe8c10b8a1c9463 0x3c167958f049d57 0x26d6782823b1369) (w 0x20d25eec44d17b9 0x156441b8395192e 0x26d4422874b0b7e 0x1b6437f823b107a))) (q (q (w 0x3ac3b545599e0a 0x11542408018936b 0x2dce0858b7288ab 0x19540f48aaf1765) (w 0x2abe64d87251212 0x29a597cb2f1155 0x1ebc21240a78502 0x3dc617f8bb2884b)) (q (w 0x2eca7bcc4c509a5 0x1b0c7044f7b86d6 0x18cc6124e098d82 0x317a612c66107b2) (w 0x317e36086c312e2 0x33fa23dc47b0ddd 0xc0c5d64cff81e6 0x15046594f7d862a))))) (q (q (q (q (w 0x3e060778e7e9eff 0x34c66988ecb1e7d 0x99a7c1c10719b1 0xbfc6be4f858c7e) (w 0x3e1e1e88bd09afb 0x32d27c4c62715e9 0xdd265ac6610c3e 0x3bc09480ef020a)) (q (w 0x19ec018880486eb 0x3e2e0838d7c8063 0x1a8a7c6ced516e9 0x41c7694f8f8c66) (w 0xe961d28d169f23 0x77c22084c50da1 0x1a0c3da4f9383ba 0x1bfc1d38c228f6b))) (q (q (w 0x3bc677886e69f2b 0xbfc7678adf1765 0x3e6619d8e949f2f 0xf7a572c39715c9) (w 0x2c1664d8b050e02 0x11ea7cdc5411a21 0x1c3c448447b8672 0x1b1c5574f9d83be)) (q (w 0xf444404aaf965e 0x3e7e363865509ae 0xd747d0c7290e5a 0x363c64a4aaf955e) (w 0x2cbc5d986c70d6e 0x1ca2597c1e90a92 0x2cbc1ae8cc11f3e 0x3dc44624b2f8a92)))) (q (q (q (w 0x3e7e2b9897e9b1f 0x224a7d1c57302c5 0x16ec5584fa58a92 0x121416686131216) (w 0x13144ab8a7b1bba 0x195426986c10d96 0x1a141bf8c5512ca 0xdfe4448787144e)) (q (w 0x127435482c91a2d 0xdfc2a087231bba 0x31544448a270d0a 0x78463084d48593) (w 0x16ec2e585cd07a2 0x3c8402b841a86ff 0xdfc48588cd0c4e 0x195462f8a21090a))) (q (q (w 0x1e1c341849d1336 0x15046ee89091dbe 0x35721bfcc551302 0xdfa309c3950aba) (w 0x24444848edf0592 0xdfe2c78cdc8593 0xba435484a5104d 0x7045434a7b85b6)) (q (w 0x3e947cf8d109563 0x1524558885318aa 0x2f643678b0898bf 0x47c5ecc5490686) (w 0x377431f8ee698c3 0x3d3c11383cc9f3f 0xa1c6f58e5d139a 0x161c4f242878122)))))))) (q (q (q (q (q (q (q (w 0xd4c68b8ddd098a 0x84c1438c23051e 0x271462a888919be 0x3e7a143c6ff0e52) (w 0x2d6417784d3098a 0x315444489c5050e 0x37ae24e841a850f 0x127420d84850bf5)) (q (w 0x2454444863f0122 0x315414385411bba 0x29dc1ab4287922a 0xc4407788630702) (w 0x1ca41ae88451112 0xd5e46282ff0dfe 0x134c25d8d8912ad 0x2d6434281070a0e))) (q (q (w 0x211444489c506ae 0x3e0446243579222 0x58a1c0c1a50a0e 0x2ca4355890b08fe) (w 0xc8c0f0825f04ae 0x2f8c4cd83090caa 0x1bfc1bf8a27185e 0x377253bc6831112)) (q (w 0xa3a6c4c5410aa6 0x1c0c3378e5b1596 0x19be31a86610d8a 0x3a40788b1d0ed5) (w 0x4b41cd83970f5a 0x41c6f88e690252 0x19bc582470385fe 0x2b2e10e8a988cdf)))) (q (q (q (w 0x363a582c4a70b59 0x363e37f872906ba 0x346a72ec4410799 0x41c0964d1b8afa) (w 0x2d661c28b589f3f 0x1242025c21d0095 0x3e9679083f3016a 0x3e9e1ae8f7d1765)) (q (w 0x3ba27d4c2c91189 0x266a774cd1706fe 0x2ca422686551f4e 0x3e9e0f4821f18a6) (w 0x163c7d5c58717f9 0x1ca42ab88669f5b 0x22cc5d9835d06d6 0x3d8c7bd856c9167))) (q (q (w 0x3b0c2c785871f2a 0x22cc0b185bf1f12 0x22ce62a86ff0e5e 0x22cc48b8fad02c5) (w 0x22ce62a86ff05fe 0xbc59f86070ed5 0xc5435c83010606 0x7a43f78bb31156)) (q (w 0x163c7834f7b8c3a 0x2f8c1d28d8a9e0f 0x3c1c6fc8cdd0a82 0x315437f88911192) (w 0x2f8e2c38df8874b 0x3eb60f487ef0095 0xdac43885571f41 0x22f46d38bb306ba))))) (q (q (q (q (w 0x3dec58f4fa185fe 0xd27bdc1ad06d6 0x3ec613e8faf85e2 0x167a6f0cf651bc1) (w 0xb741dd4fb38a62 0x3ede6f0839b1f6b 0x2cfc1dd805d0779 0x328a02ecb4d0f9e)) (q (w 0x337c2698139098e 0x44c08783c8969b 0x3ee666f8b4d09b2 0x134c68b84c50ad9) (w 0x3eee43a8c551f2a 0x216468b836b19a1 0x3eb47dd85571e9a 0x3e867d088b30c2e))) (q (q (w 0x3c527d6c1b91f71 0xdfe37f8d1706fe 0xdfc2b68f4d17c5 0x21d445e88a718aa) (w 0x37d43398e8697c7 0x3e544648d17167a 0x234c43c8c5518b2 0x2ffc01885ca9d0f)) (q (w 0x16ec10f821d167a 0xe541cd85bf074a 0x3ee2018c61d000a 0x6840d6883510ae) (w 0xd7401883b71d92 0x271c4b289810caa 0xd7455440319d0e 0x6fc5eb883312cb)))) (q (q (q (w 0x229466f8fb9041e 0x29e45b78cda97af 0x37845eb8853020e 0x21c45ac81ad0566) (w 0xe140188935114a 0x2f8c0028e87138e 0xe5410e8e108063 0x6b468b88c90b32)) (q (w 0x234c42d8df518b2 0x58c3f083a4870b 0x3d8a3f0c6ff0aba 0x6b45ebc85706fe) (w 0x155c29387e11ac6 0x125c3e78de08fc3 0x2c0c19988330736 0x226c33983e509d6))) (q (q (w 0x24d4002821d167a 0x157c2ae8469035a 0x24ac7728fa489d7 0x16642cf855d09d6) (w 0x21c45ba81ad093a 0x15042a983850fc2 0x2f8c01885270aae 0xe162dd8bc88063)) (q (w 0xa0c1de80c51ec9 0x6b43e78ba305d2 0x111422485ca89d7 0x13ae30e85bb09d6) (w 0xfba018cfa10061 0x17c415f84731b22 0x1cec3b3832d1bc6 0x27c41ce810b1286)))))) (q (q (q (q (q (w 0xc601884738aca 0x15047bf89c508bd 0x345c0df8bfd01aa 0x12dc1ba8847011a) (w 0xb6c16e82e91052 0xdac1db83bd072a 0x22c446e891902ae 0x31321bacc550062)) (q (w 0x8745b9861b1132 0xb8c17f88b313ee 0x155c394835d077a 0x237448c837510ca) (w 0xdd637f80311162 0x219422fc5571f71 0x6840d981ad108e 0x3eac6fc47e1911a))) (q (q (w 0x2ff244cc88d06fe 0x226644c854106fe 0x223462a8375118e 0x24821bac0310fc2) (w 0xc6018837508e6 0x1b7c7d48fa71165 0xdd60188909115e 0x1a2c55c87011bb9)) (q (w 0xb6c31386810e52 0xedc1dd890b06ba 0x23145ac839d143e 0x3b7c4578889155e) (w 0xc41ba89151212 0xb6c313868a9167 0xe7450f83bb1216 0x27c61cf8fb48d17)))) (q (q (q (w 0x22cc55cc68b1b11 0xdd448a8edf115e 0x3ee442248b38062 0x23144e38863034a) (w 0x2abe0d08889155e 0x3c945acca1f1215 0x33406982f70156 0x211441380b3011a)) (q (w 0x218c24e81a50352 0x155c2a085531b12 0x245445981a1155e 0x22bc4848edf06ea) (w 0xdac7b840318062 0x3ea46c7855710c6 0xb2648488af0592 0x131434583d51bb9))) (q (q (w 0x2ae445784d309b2 0x3b7c1648915115e 0xdd601885030dbe 0x4e40898f2116b1) (w 0x218c0d48827011a 0x68455785571b12 0x2114164891506ea 0x141c45789091dbe)) (q (w 0xc636f80310a06 0x2dcc70f83a11e01 0x360464d42c985fe 0x1a2e2498f8e86eb) (w 0xc3c5b98bdf11cd 0x2f6c17f8e1f0592 0x34415680348593 0xa3c3ee8734806b))))) (q (q (q (q (w 0xab65758c0f0de2 0xef416d88550d51 0x6b46088d168de3 0x155c45e8f4d10b2) (w 0xb6c249884c8fbb 0x140c459c3bd0b3e 0x3c6c68b48e786ba 0x155c4388f6310ce)) (q (w 0x2abc0d688e6955f 0x19841ae8cb50fba 0x1f761ba8527061a 0x21c40d6836b1165) (w 0x155c33087dd1336 0x1f7628183750a4e 0x3ec4156835d0591 0x3d447b18b630166))) (q (q (w 0x6840d681b510b2 0x1dfc2cb8d630926 0x198438587dd0aca 0x154c2ab85270a06) (w 0xe5441042ad86ea 0x1a0c1de83b705b6 0xd7433088d31bea 0xedc14486f08593)) (q (w 0x2dd42208a270d0a 0x289a144c35d0cc2 0x1bc63438683114a 0xef416d8a4f0d51) (w 0x198416482890de2 0xd742a985410a4e 0xa262818375055a 0x6b44388bd710b5)))) (q (q (q (w 0x1a2c2cf42c98aae 0x81414786870a06 0x22945ba88d30646 0x2bac607899b0d92) (w 0x149c33082c90512 0xab41ba85530a82 0x1a2e2b28d628513 0x2dc25282f10069)) (q (w 0x3d447b18b63144e 0x6840d681b510b6 0x155c293870b0d16 0x3ec414740358aa6) (w 0xc8c25280b3040a 0x216c7a88f6316c6 0x1a2c0d081ad036a 0xd45758c0f0d92))) (q (q (w 0x155c2a982ad0512 0xc438583750a4e 0xa26444837e806b 0x32d468b8f1b1215) (w 0x266c6c48289118a 0x22bc018866108f2 0xbc41474289806a 0xdd61ba8030855b)) (q (w 0xb6c53d84811099 0x242c7978a1e8903 0x3ec2345c8af196a 0x6840d48827094a) (w 0x1a1c53d80b7077a 0x3624431868b144e 0xd741ba85570aa6 0x22bc44480310cc2))))))) (q (q (q (q (q (w 0xdd601a8289122a 0x350a240c4810779 0x2cc7d8828f0c66 0x6840d48827094a) (w 0x2224330836b0902 0x12947d7448190c6 0xeec0d081a9104e 0x1a1c53d80b7073a)) (q (w 0x23141918205051e 0x154c6c488630902 0x303c4dd86c90aae 0xa2448a837515d6) (w 0x198401a8889115e 0x23406a40318062 0xf0c1e284ec806b 0xdd670f8f728513))) (q (q (w 0xf7c00e83cf0bc5 0x154c2a080190026 0x178e046841c8903 0x1ca2345c4bb1db5) (w 0x3d4c3ef46f19032 0xedc2ce84471956 0x140c1de82e305d2 0x1d2c45e477f8aca)) (q (w 0x11ca3eec5930062 0x1f763ee87df8a06 0x3b4097802302c1 0x5862ab8d828047) (w 0x2f4c29cc7eb0a71 0x20661ea84668fd7 0x1a2e269868b1699 0x7a45d98f7d1155)))) (q (q (q (w 0x213603787329043 0x4a4096806b17a9 0x1bc59d406b8e66 0x239e03789fe9167) (w 0x3d524cdc3e712f1 0xfec74049bb8a06 0x24ac66f86271656 0x358c295852709d6)) (q (w 0x140d689870926 0x361a53dc8a5126a 0x149c4c38a7b08d6 0x29ee28181ad1ac6) (w 0x2f6c5f089bb00b9 0x17628181ad088e 0x164c018874b14f5 0x26ee3ee800500ba))) (q (q (w 0x358c2cb81b51745 0x140c53dc70b0a72 0x3ee2557c9bb000a 0x155c452859d0342) (w 0x38ac1de4ab990e2 0x20cc74082e90d32 0x6840e283cd0d8e 0x1a2c66f8f4f139a)) (q (w 0x22942ab8ab90926 0x13b41f2874b10e2 0x35ea34cc503097a 0x1dfc71c83ab0ca6) (w 0x261c6b1839f0c3a 0x21e47d643ab8a06 0x1be44d0465390b6 0xc455786990df3))))) (w 0x1a664dd87dd0b26 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,2150150837085292667578302660231172),(2,67),(4,15101214877),(5,1108007568822427798),(6,1805979735667294212),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(17,26598581784941819729223685),(24,9445872499601592754263),(25,348491517697194590451075377167460298203298),(26,7674638256168789745804),(33,98531291680769657035685929),(37,3911178174619298734121),(46,314473343563621668854723584029),(53,306061462689945128311030947667275000083988842044137476),(57,17614238573116594006839822205619388460),(74,135254628819094),(76,1108007568822427783),(83,918837137985609860),(94,70126147096801536703266948),(97,8523726907),(98,468430992672546863),(99,1044962121103302852),(103,7674638251220450508936),(110,1153061707440586897),(112,1108007568553951367),(113,34087612186641),(123,279256165802983465),(124,127558449922184),(155,441403896880578610),(161,139102315380893),(167,9224371956933029240979),(168,68723033743385),(176,140204712566941),(177,1153061709118496990),(178,1148555359436914878),(180,4686035993059998187599),(191,1004423675800428684),(192,1044962121573073032),(196,1121523315238346888),(197,14462468055461750177808),(203,53329871110173),(207,69827377856572),(231,262470492332655769768214151186),(232,1153045214430617760),(233,1108012515215138985),(234,4685909894469522219040),(235,12839492372788973019164),(241,314473645463003640241206738948),(249,10773132750418941878276),(250,10773348923201055662084),(256,1044962122512277637),(261,810742502202318980),(262,136905707823257),(263,1026915284316102788),(264,1026919682362613892),(265,1026919682631049348),(268,15089936610131060293671),(269,887310292400414853),(271,4464575992130506661895),(274,10847144907794660253702),(278,95668787273862),(279,4685909894469522219088),(280,270245118056210477),(281,126455112851590),(282,126455515504774),(285,9335092931777203462169),(286,55617081739906142700634246),(287,8412530502476195242009),(296,11878760480),(297,8523726942),(301,69826371133527),(313,16712122593),(317,1806001728584532012),(321,53330475032593),(323,633901773084929522890739531872),(324,51682952798275),(326,4612122915974922108945),(327,102266259734690),(332,36573769570975876607320084),(338,1153052362061512877),(342,837766849014022289),(350,3355828239),(352,1802445),(356,77380587503202357605728289),(360,74357498236005667501834374),(361,8191345248616529993875),(363,7674777876554405118097),(367,981902380337037398),(370,1148557009711120606),(381,1108003719927357575),(398,1112492474403037348),(403,53881573187643),(418,1802387),(419,70126220505421030842097689),(420,4094124070),(426,53330475089945),(427,5192928284428571857083823131721815),(428,1108003719927685270),(429,9408654724793481052317),(435,101167217836179),(442,232759326963542596333456113668),(445,139100570427549),(447,9445881522746383835298),(448,67706487271274106530799641),(449,633902378211913120656611623069),(450,31435871794176437294587936),(452,720660063086321797),(453,860291444757594268),(455,138551150149788),(457,1157564758922084448),(466,9445881522747926691892),(469,52250846609935494133526340218720679318556749327363645087842304006),(470,14647106643978392584196),(471,212945636320730506980732485636),(476,761925),(479,80273342496835),(483,1843405),(484,887298196832829572),(485,896305396087570564),(486,950348591616016516),(487,124804368744580),(489,178125984538628),(494,1044961022799421573),(495,125908712800453),(500,468430992672677895),(502,1468220762757849094),(503,1468229558850871302),(512,1035945575865442438),(518,2028404386586195586889184733970438),(528,16979828869),(529,1576329145255452749),(530,33551602663459632861003820),(532,58830852235332),(533,99516138307731),(534,15053020595190753755202),(536,923326993851793540),(538,1157548810567663656),(539,932334193106534532),(541,68727664844845),(542,986377388634980484),(543,468430992001654791),(544,119860593524899),(547,436900846807654432),(552,1013431976714305681),(553,1783483730783223852),(554,1076480171736342663),(556,140754468610253),(558,9445804950007913750725),(559,1139499776905289881),(569,572023679639814231),(570,314470018906910242585411444806),(572,140204712960220),(573,1153058405952585881),(576,9335083947121561804964),(577,8523235350),(583,131401304367238),(598,9445746397714998100125),(608,1751949738842415122),(628,815244451555491985),(629,164714279950016648835418890345101440393245),(634,17181958393),(636,122060220711062),(639,123709488226454),(640,3246757575107312492552),(650,3837138962656105013265),(651,572007736318550042),(656,14430101639),(657,1794203),(668,307041169708493860410606764060),(674,1139540462795194525),(679,1801492083522560018),(684,1139537711398584407),(691,2150098843603384418182525842767876),(694,981897982156013608),(695,68726725271643),(724,1876115),(729,633900261816956547207403905144),(732,136904097587350),(735,140204712976574),(737,4501496501875354517541),(746,127558718456006),(747,8707908164912011411631),(749,1049447026616762533),(753,1044949475913834641),(754,15369609380),(764,495453140528185385),(765,77380661339771032286077090),(766,70126220505434224914317337),(767,9187550532977523703905),(769,7674552683927042113669),(770,623988277693590468266422411404),(771,31435318328795581733175303),(774,1071984270166769830),(776,563007134804615245),(777,1004407726170365977),(785,15504023716),(801,8389492795),(806,4501469469831491633191),(807,499956188252192790),(808,572013782290120726),(809,990890884336091164),(814,1639370194458083372),(815,1639378441399271468),(818,125907236135081),(822,1139538264443338957),(823,77380587638366979531022498),(824,1135037413527748780),(828,1648378493358686254),(829,1648386740299874350),(837,66496897544544545831321687),(839,1144045712428351662),(841,9076843046387410346119),(844,344393672215409491146739618551079551746124),(847,572013784035156009),(884,70126220505421030842097726),(888,1153060607593316540),(892,8523595867),(894,8560253110688288637014),(897,262473816952464694093178732569),(900,1144052860663341242),(902,37782953708079925550268453),(903,140204444541154),(909,9482765999847532806322),(910,76473745677187069708615848),(917,69821701654252233564020818),(921,15089828501747556081668),(929,77380661434346625333215389),(930,125355601207437),(943,1751936540138848260),(944,3579091739248066535449),(945,1769950938648330244),(946,1135030266031128732),(947,69825297104947),(948,1751958533056086060),(949,1823994134176776196),(950,1842008532686258180),(951,945855437886111891),(952,454892702174257172),(954,3252489),(955,3285257),(956,3318025),(957,3350793),(958,135255434215631),(960,3350799),(962,2150079032935904534211003999731716),(963,140204712566957),(964,3318037),(965,3252503),(966,262473816140686350512724017158),(967,3350807),(968,3318043),(970,3350817),(972,3252517),(975,3252519),(977,3350823),(978,1769972931565568044),(979,14352044320389790793794),(980,1783483730447679532),(981,14499618272979467206722),(982,1819512527466643500),(983,1842030525603495980),(986,140204713124047),(987,8389091360),(988,127558449938628),(990,127008694124740),(991,68726724976693),(992,3318085),(995,3252551),(996,3318087),(998,14794766178158820032578),(999,14942340130748496445506),(1000,14610298737421724516418),(1001,1801489334743490578),(1002,1837518131762454546),(1003,14757962780698666025018),(1005,2150158271677774314969489413120046),(1006,9334809172561395114024),(1007,69827109331031),(1008,1139536056761983009),(1009,15053110685878018891834),(1010,14905536733288342437946),(1011,945844991988646020),(1013,20605184127606240086878078970483736604),(1015,58830852235300),(1016,468429893160902701),(1017,3318111),(1018,628950012780200512009875456025),(1020,80273342496875),(1021,1643850149081956356),(1024,1652857348336697348),(1025,756685010740740136),(1027,1026900988382969956),(1028,1134987379439861884),(1029,1143994578694602878),(1030,963850593599782998),(1031,1035908187637710950),(1032,684627416702812184),(1033,1008886589873487968),(1036,1062970472298815628),(1037,657604719426961424),(1040,31435797894589808457883654),(1041,1139532215585505332),(1046,9297848144166145523836),(1051,77380587633821038034722840),(1055,1648386740299874343),(1056,810728206269186100),(1062,123615875086324775648419849),(1066,7711284011698127298592),(1070,140204713124024),(1071,127008693756039),(1077,70126220825214540153864254),(1081,96218610139281),(1083,53330340872217),(1085,17181909207),(1086,1031432077814243388),(1088,3984965149812410720297),(1089,127008022667411),(1091,77380624464302782478155950),(1093,9445881522749001416767),(1095,16980386007),(1097,140202833838287),(1098,16711950551),(1100,633902378470194567532646776932),(1101,544992186539229222),(1103,544992186538844167),(1105,76473081315149197694222489),(1109,3837377668281373466665),(1113,3246811622151735681029),(1115,7181320242),(1120,139103321735302),(1126,140203236311206),(1130,1044949475913965721),(1131,138548934582325),(1133,2150098844208105591415719610859524),(1135,2150098844208105591415721020260358),(1137,15369633928),(1139,3246865670295267778565),(1140,15369773192),(1141,8412544059460740653206),(1143,1116972980930379896),(1145,1117012568181407864),(1147,125909182128261),(1152,69825297096763),(1159,140203236565190),(1165,139103321694361),(1170,139103590449316),(1175,68723436593188),(1177,557127425834246824780670337040),(1179,1783483730783322156),(1183,441397847687389234),(1184,69827377741886),(1185,69825297276990),(1186,7674606730971398152334),(1187,108313439240333),(1188,140202162667727),(1189,468430990793293846),(1190,4612122919274195558432),(1191,396364601467912217),(1192,53881573171238),(1193,113260906021007),(1194,1071984270166614182),(1195,1153061708313116883),(1196,8254898198),(1197,1013432525396541492),(1198,423386749323337750),(1199,2056412),(1200,1148541615004549255),(1201,4161183766),(1202,103906600550417),(1203,1148539965200285846),(1204,17114521753),(1205,69827377725500),(1206,846776247694729353),(1207,84122774044758),(1208,1720453),(1209,9335174028461703037104),(1210,15369691343),(1211,1067452076055625780),(1212,495453140528439366),(1213,17181909176),(1214,13540387581146570522690),(1215,140752589668572),(1216,140204712886460),(1217,16711999672),(1218,833250051756556328),(1219,4464548966684452061216),(1220,9445881510652762488994),(1221,140204713124072),(1222,140754199969961),(1223,139103590695108),(1224,16980435173),(1225,127008023134358),(1226,8523156940216337104983),(1227,968383332164452484),(1228,15101214925),(1229,4058752127208975425615),(1230,34088081891345),(1231,17114521807),(1232,8523825246),(1233,140754199945385),(1234,139103322128580),(1235,138849828976429584674662619537784904425476),(1236,8486529217774857560160),(1237,7010469897823791005838),(1238,135802304004277),(1239,8191061518541202309262),(1240,140752589652128),(1241,3557064724),(1242,122406174444905658178387972),(1243,1139548159443697773),(1244,136905774579798),(1245,5131865623822949672273319312416797),(1246,262470492037476332793191841836),(1247,103366442524819),(1248,1802455),(1249,8389042212),(1250,1153061709319733421),(1251,140754468380829),(1252,7896039713597162946600),(1253,86321931665544),(1254,16980263069),(1255,15369732229),(1256,127557107761288),(1257,127557241962632),(1258,1679517),(1259,563003283896442905),(1260,1031445273564848297),(1261,115457244766268),(1262,1044936279962443929),(1263,1013396238090027144),(1264,4612122919274195165209),(1265,69825498669118),(1266,9335052421375286984858),(1267,101166412488840),(1268,1153061707440586912),(1269,122060220711065),(1270,8264974595073636040744),(1271,274854729019115366590001463342),(1272,69822142816288),(1273,4464548966684451979286),(1274,563017030140600349),(1275,4026966036),(1276,454896551270359060),(1277,3557007385),(1278,29140078297108),(1279,3246865665346995552261),(1280,9076816019291618558130),(1281,127557107744904),(1282,15570935944),(1283,87971199107217),(1284,1148553160883421371),(1285,127556502822921),(1286,4464548966684451815431),(1287,8523235366),(1288,95668719894569),(1289,68723637919776),(1290,68725651243059),(1291,68726725247027),(1292,127558718603428),(1293,12818202662),(1294,4161183782),(1295,572014334193623081),(1296,9445881522749001547998),(1297,1013431976714690720),(1298,8117378109642684268596),(1299,1139514621721690274),(1300,68727664812061),(1301,4026966052),(1302,69827377455136),(1303,554002134774620196),(1304,70126220505421030842097714),(1305,139102919516317),(1306,15053034108739421585474),(1307,9371945884229978734734),(1308,9408974493560760926310),(1309,8523259942),(1310,114362498031749),(1311,77380034150470326601253037),(1312,77380550686333686760734924),(1313,101716705206406),(1314,1148555905367113890),(1315,68723033899040),(1316,572010484829044761),(1317,140754200355045),(1318,1121523314164293758),(1319,941305654609117216),(1320,1787965337157812228),(1321,9408839379524223475862),(1322,3246811622151467221009),(1323,468430992873742368),(1324,563017029805252677),(1325,16912310364),(1326,57181517258799),(1327,4612172464368527114300),(1328,851279847053607069),(1329,21104030009139818081447655068085469228),(1330,1157564758922084476),(1331,141303955308668),(1332,139103120875677),(1333,1148538865957093533),(1334,101167217918125),(1335,262473513614020486333089488900),(1336,8117414157133615865989),(1337,140203236565158),(1338,1148553160883396798),(1339,42540468506031606470948061775951339616),(1340,396339309344661511),(1341,2821208981893952132262205626418215002393034780),(1342,4686022489958167199788),(1343,3557081110),(1344,1720413),(1345,141304224751742),(1346,396364600662343702),(1347,16980385952),(1348,396364600662450198),(1349,990895282853224595),(1350,9371909852130196578344),(1351,62870636653085369849487502),(1352,563000534983155732),(1353,97867072192659),(1354,140754200363223),(1355,1157562005512503348),(1356,396364600662343705),(1357,1139545961158434936),(1358,101165338525729),(1359,101165607100566),(1360,1121531562716111001),(1361,101166412464281),(1362,135254830145686),(1363,9408974512256620175567),(1364,32988100558865),(1365,553994437119369286),(1366,1121531562716209305),(1368,16980385945),(1369,1144038015242321948),(1370,1761476),(1371,68722698199065),(1372,5152358483233464306768688330702876),(1373,74357129206533206764601396),(1374,33249297426088779860983830),(1375,7674638264415596716168),(1376,1121523316177813670),(1377,8117414164280642871441),(1378,110016824845891427021455428),(1379,9076811512392852299974),(1380,127008694296791),(1381,3800425643784830001177),(1382,932341890627543180),(1383,8117414164280978440349),(1384,314470321470415540720478142508),(1385,1157564204535513140),(1386,136905708331192),(1387,6789217068524942598277),(1388,423386198426673174),(1389,1153045214430601376),(1390,9445872513895646904477),(1391,1153060609605869629),(1392,1153045214564835488),(1393,101165808427141),(1394,144296838723718669606406667453108018388996),(1395,1013431975908999325),(1396,846777897163235461),(1397,1153060609606852796),(1398,9076843046387410083975),(1399,9445881518900173889726),(1400,124806919266468),(1401,8781690634858913120422),(1402,127558852305022),(1403,1148541614467629206),(1404,1135011021691650204),(1405,495453140528439334),(1406,1148541614467727510),(1407,9482639885311252045960),(1408,1121523862712123545),(1409,1071978770998018193),(1410,1153045214564942029),(1411,127008694124680),(1412,16980386002),(1413,14093983877),(1414,69827377872958),(1415,127008693616775),(1416,77380661402821425928437922),(1417,77380661402821424854696098),(1418,136904768676024),(1419,16711950520),(1420,1148555906038276252),(1421,101167217803411),(1422,396364597642207239),(1423,29140279623709),(1424,123708347064456),(1425,828761849185247365),(1426,98966516506685),(1427,1153045214564942031),(1428,544994935452770340),(1429,120957151789188),(1430,262474118076930293647676858374),(1431,77380587521204661755748393),(1432,5030602148861385268364493989322904),(1433,4612172464368527310884),(1434,9445881522749001416894),(1435,9445872497403912192181),(1436,1787965337627713540),(1438,60480052568105),(1439,1819512527466668073),(1440,140754468741342),(1441,423386749323231254),(1442,118209647976595),(1443,129757876101316),(1444,5838979091),(1445,4160954387),(1446,990880989202030742),(1447,34087612129297),(1448,314468809833471633322033012780),(1449,77078171589914098054824056),(1450,396364600662540313),(1451,1108016365720846502),(1453,307041168527758110209454997532),(1454,19949194611137382822494212),(1455,8523218976),(1456,16980304029),(1457,995374690807808016),(1458,468430992672604201),(1459,468430992873930793),(1460,9445881522749269713084),(1461,16980263117),(1462,1117015317564457080),(1463,14942159953224739758086),(1464,8523227183),(1465,47832111587335),(1466,1144034165945630846),(1467,7674638256169058181253),(1468,76775201828339497806086180),(1469,463926291520102436),(1470,14899929223),(1471,468430992873914404),(1472,16912310332),(1473,8389484636),(1474,135254360342663),(1475,9408654726442077364369),(1476,118211393142934),(1477,9408947493957323702462),(1478,8389361723),(1479,9408965508355497582782),(1480,9150553446643296927864),(1481,69827176046639),(1482,76170591772475986719899784),(1483,9150431836806961201304),(1484,37480722203628425615786028),(1485,1148554258850832504),(1486,37480722203628425615786033),(1487,8523395679379461947524),(1488,3984965149810598518789),(1489,32039854998555396720312336),(1490,8523849822),(1491,2576128491365168170659189658861612),(1492,127008492937426),(1493,12027628455864977121286),(1494,342311506240749574),(1495,572014334193483817),(1496,3288719382),(1497,454896551270432809),(1498,1116991674373054614),(1499,8043748802220791185540),(1500,51131451678741),(1501,1035953266741813289),(1502,69822209974304),(1503,127008492937366),(1504,436900847076179993),(1505,468430992672219143),(1506,468430992873758767),(1507,486445391383175204),(1508,31435871780665638412476448),(1509,8523317280),(1510,178126320082948),(1511,9445881511203122577584),(1512,486445941273698372),(1513,468429892825489444),(1514,168797668150216573936684183442075429158916),(1516,9335169517711827206296),(1517,8523702366),(1518,222658420056068),(1520,8523595835),(1522,463926291520200745),(1523,1761373),(1524,468430992873545735),(1525,14765711556),(1526,1044943978355630216),(1527,12684083232),(1528,4686022487208985485344),(1529,76473708490929757775700120),(1530,1071978770998018190),(1531,122060220457095),(1532,108312969494662),(1533,6789217068525882196125),(1534,1026940575633997924),(1535,56631627472937),(1536,3837377657284981891077),(1537,1720525),(1538,15503966423),(1539,572024229395554366),(1540,127008023117960),(1541,136354073288824),(1542,1116968032187777040),(1545,8486529173794392449040),(1546,633902378211985201891961487505),(1547,981897982156251301),(1548,633902378211985201893505482950),(1549,9445881518899099697314),(1550,1876195),(1551,140204444549335),(1552,69827377766429),(1553,77380587633858430155210914),(1554,2072805),(1555,17614360195764928003663795611616092181),(1556,1157564205609975989),(1557,1121523315976626344),(1558,563003286044213277),(1559,9334881263145949929634),(1560,55528894308372),(1561,70126220933327874010955926),(1562,68723637747741),(1563,1761413),(1564,135254360342735),(1565,127556637565063),(1566,15436906723),(1567,127557309087877),(1568,16712122552),(1569,16711868600),(1570,1121523316177952936),(1571,15638126791),(1572,16980304077),(1573,17181909238),(1574,2150190453584290749503065928286212),(1575,69827377872990),(1576,123709689569415),(1577,4464575992129231691817),(1578,140754603188429),(1579,936844940499099788),(1581,1134991228871409788),(1582,17114800360),(1583,1153060607928287256),(1584,9335169517711827206169),(1585,70126220726137000102527111),(1586,127557308579911),(1587,9297987763452249145468),(1588,1468220762757849127),(1589,6912622639),(1590,56628204453895),(1591,17614360195764927892965315670062546948),(1592,262463237744553761984097738756),(1593,9408902454662783434928),(1594,9408902454111483855017),(1595,32988368994321),(1596,140202431144134),(1597,14905541226988338266156),(1598,1148553160413692102),(1599,68725651431484),(1600,178128199131145),(1601,68727664902197),(1602,108313439436965),(1603,88859811269304740122779671),(1604,140752589545625),(1605,8523259926),(1606,1035945575395221638),(1607,1035950524204638342),(1608,756688860172288040),(1609,17181909223),(1610,1139548160517742812),(1611,53330475188253),(1612,16980385988),(1614,1044961022799061125),(1615,828750302635237509),(1616,140204444549304),(1617,7785255666367503343748),(1618,136905708314808),(1619,6198795142532256833576),(1620,828755250907390087),(1621,1819524075560099884),(1622,101165808427143),(1623,8412544059460740776068),(1624,62870636653085369849487496),(1625,14765744324),(1627,135254360244374),(1628,120957823156389),(1629,1121527164602982497),(1630,15369732306),(1631,477438192128532521),(1632,1153060608667295932),(1633,1153051262550024368),(1634,4612122917624928198688),(1635,68725651120160),(1636,140752589668512),(1637,56631627259945),(1638,1044962121103302792),(1639,14765670533),(1640,105009870503965),(1641,3579082729849251667993),(1642,887312493034512518),(1643,3246865665347264126998),(1644,3579064696205866115094),(1645,436897544044462100),(1646,140754602934447),(1647,1802373),(1648,8818588628804915822788),(1649,139103322226908),(1650,136904701313193),(1651,7563957791726800871560),(1652,10268885137),(1653,9408911461862038323398),(1654,32039854985043497856811012),(1655,1148545463832297679),(1656,32040297760945562395926534),(1657,1153061707440578750),(1658,1148545463832068262),(1659,68723033915428),(1660,1040449725517054102),(1661,140202833739929),(1662,69827377725469),(1663,454892702778236933),(1664,1876178),(1665,1040440926202380420),(1666,125905088258108),(1667,101166412406934),(1668,136904768757944),(1669,828758550046343304),(1670,115460265017509),(1671,34088417493021),(1672,981897982155882520),(1673,1013430876397756576),(1674,1044962121572974728),(1675,140754602811582),(1676,1139548160517439645),(1677,1148557008704381135),(1678,562979093835128857),(1679,87971199107081),(1680,2089209),(1681,140204444549345),(1682,29140413816852),(1683,136904097587335),(1684,139104932921559),(1685,77077323039681759478710324),(1686,136905708339425),(1687,136904768757975),(1688,1139537160501665897),(1689,1652879341253935148),(1690,17114800359),(1691,1153061707440685213),(1692,53330475130909),(1693,222108462866476),(1694,16980566241),(1695,1153060609539768545),(1696,423386749323427862),(1698,129757943210210),(1699,69825901010985),(1700,9445804950007913455761),(1701,69827377766487),(1702,8449491560009442959410),(1703,2150173131189928839054456693186604),(1704,15369732311),(1705,1876183),(1706,123709958095008),(1707,34088887230489),(1708,15101255815),(1709,1876188),(1710,423386749323427865),(1711,1135026966690889852),(1712,1135030815786934396),(1713,4464548966684787662880),(1714,8523317296),(1715,86321931550855),(1716,9445804952206936891567),(1717,815244452025278600),(1718,99517145022617),(1719,15503909014),(1720,563017029805056045),(1721,1153051262548844593),(1722,563000534513369133),(1723,138551150149807),(1724,396364601467748359),(1726,56628405936150),(1727,572025879535558743),(1728,16846201052),(1730,121504558719036),(1731,990843600974307398),(1732,1139533865859792992),(1733,1035947774888738918),(1734,4464503896599156670484),(1737,8301827550826086908040),(1738,69827176439895),(1739,116010826244260),(1740,1153058409375244441),(1741,396364600662237203),(1742,544983385345523720),(1743,8560104494653659881605),(1744,26599172247387013847777286),(1745,3468384250458863247379),(1746,9371914347487110922366),(1747,9371972902526926135401),(1748,311992929976338370547801489474),(1749,5838782483),(1750,396334361072533523),(1751,423386749323231257),(1752,1466501),(1753,1008890439305035872),(1754,1148557009912447198),(1755,1040445876421034153),(1756,32988368936977),(1757,999917325514907783),(1758,69826371084375),(1759,69826370846742),(1760,3763563672035219521540),(1761,2576128491667288936085707345477676),(1762,15235514564),(1763,1139537163991171100),(1764,127556637491333),(1765,252559716987521837668862312452),(1766,15369781412),(1767,262463237744553761983627837444),(1768,86321931624583),(1769,110016824841387825380556841),(1770,1071984268623061157),(1771,19948751844240868136501252),(1772,2028404386586195586886435954900998),(1773,136905774579814),(1774,1008926177124515936),(1775,262474421489161483201370275844),(1778,495453140527923222),(1779,423388398658183190),(1780,262472305979671133941301526556),(1781,127557241979016),(1782,119687567288493311217205314),(1783,1648378493358686257),(1784,47832916992025),(1785,101167217918013),(1786,981897982156111924),(1787,77078356061841390669471840),(1788,9408979010358152175778),(1789,56629010014249),(1790,140200551743650),(1791,544992182982221832),(1792,140754200338616),(1793,463926290513526825),(1794,3837138962656239230993),(1795,572018181947047958),(1796,1112514464635592872),(1797,1382790497486574181116957251121854086912196612),(1798,14765072517),(1799,69827377856604),(1801,982955826473932651420346269719),(1802,609138438975003871652138901529),(1803,42540468506034024875989613248339189896),(1804,5050909320894186727920939218616524),(1805,122604069830694),(1806,549493036447842323),(1807,51682952798227),(1808,1153061708313141311),(1809,95668787273879),(1810,123707407409288),(1811,56629009915926),(1812,968375085223272584),(1814,68726725247029),(1815,4685909892270431715350),(1816,67623992074276),(1817,1143993478645817377),(1818,69825297104934),(1819,2028404387190916764624879892971526),(1820,1819512527668027438),(1821,10773132750418941878293),(1822,756690507694317608),(1823,38085258972469627871150124),(1824,722988418740655753939327975428),(1825,563000534983155748),(1826,1139536612960837796),(1827,572024229798355023),(1828,9408979010355736256674),(1829,12349513891),(1830,88520954478620),(1831,88520953921552),(1832,9076843046385531379878),(1833,1153051262079860905),(1834,756693258352263196),(1835,6494042131851214160008),(1836,3246771085906328821767),(1837,102266461036706),(1838,65894242622850078675615876),(1839,76472675441733133845897361),(1840,14315123785353289572356),(1841,1153052361591488681),(1842,981897982155915292),(1843,77078356043825342087135260),(1844,55528894382125),(1845,10847144917140509089798),(1846,1324114371378741267),(1847,110621398517228526578942012),(1848,9445746397716005118112),(1849,69827176136751),(1850,1117016417612955768),(1851,7181320245),(1852,1116976830361927800),(1853,9076843046387410395302),(1854,8560118008751278063751),(1855,396364598112100372),(1856,1044949476048052359),(1857,5192923322995532342541559224672418),(1858,1148554259388268664),(1860,1139548160047980764),(1861,1139536614974202025),(1862,136904298660009),(1863,6789217066326187851933),(1864,1008885487810912285),(1865,139104932921528),(1866,139104932528297),(1867,108312768168070),(1868,4464566955791106752548),(1869,3800452665933491200022),(1870,810732055700734004),(1871,172884213794315999365151217887529065201710),(1872,572007186361409558),(1873,123709689569413),(1874,9408956494009484279928),(1875,1148557008704020642),(1876,8560325195776425787526),(1877,69822545518633),(1878,1143998428126150782),(1879,126455716831366),(1880,70126183868677649702387846),(1881,11207589910),(1882,936862535101046920),(1883,9150598490336890814584),(1884,136904298537113),(1885,990912325283455116),(1886,89162190343223924555874370),(1887,2150190453584585906418744278794244),(1888,7674777876553801015432),(1889,9445881522747994292381),(1890,270245116042616837),(1891,1112504567017422995),(1892,53330475188249),(1893,139103590228131),(1894,9076843046387410657446),(1895,486445391383273513),(1896,9445881522749001294014),(1897,3579064689608527888401),(1898,15503843494),(1899,1121497474365390900),(1900,1769987775509184518),(1902,74357498236005667501695111),(1904,8412526037911579992116),(1905,1071984270166843558),(1906,1076487319165960318),(1907,1153049061848645807),(1908,1153061706232332450),(1909,936844940499099784),(1910,981899631423553588),(1911,9445795942808659026095),(1912,77380587629361430147793064),(1913,1008892084880678937),(1914,1044962120431427623),(1915,140752589652175),(1916,3579091737048439324689),(1917,262463237855265752722788368388),(1918,1143998428058992656),(1919,9408843893572164190248),(1921,3247018792682598375431),(1922,9372085527155850805335),(1923,1148544363783618662),(1924,270245118056177705),(1925,87971199107205),(1926,418872699906048006),(1927,136904298971296),(1928,136901546721404),(1929,9408843893572164059160),(1931,1153060607929049296),(1932,1144051210187161700),(1934,396332711805108244),(1935,238718270792957957),(1937,85772108308513),(1939,131398552559657),(1940,1117019159478968419),(1941,16980582631),(1942,1035953269896061033),(1943,8486511172590022500448),(1944,9371981909726180876393),(1945,950311204327972886),(1946,123709823770784),(1947,8214593793222412480128112081969173),(1948,9371981942711529709673),(1949,8486529193585601749044),(1950,8486529178192438960152),(1951,1035953269560516713),(1952,124809201172684),(1953,1153060608063275196),(1954,247607957310054215329660420102),(1955,69825498636313),(1956,3247018787734326247443),(1957,8302034753246746378385),(1958,1139532215585407016),(1959,16979828883),(1960,139103053307932),(1961,314473343563594647257966305312),(1963,1157564207488548960),(1964,141304223744096),(1965,8191286718314249896081),(1966,1139547059999326328),(1967,860289795288826018),(1968,28715272128123324644622344),(1969,1139532215585308700),(1970,1819512527667970077),(1971,139103322210509),(1972,32989308690452),(1973,69824827269145),(1974,8523156940217947709465),(1975,136904701608144),(1976,55529364168745),(1977,1033125766064871882756),(1978,9335043388883439165585),(1979,8560329651540653178967),(1980,1802459),(1981,2454421655249485912574332418465821),(1983,16980336836),(1984,3247018799279668174873),(1985,3579064714899174432793),(1986,792726454291169416),(1987,887268507200053349),(1988,15503483006),(1989,463918593932075033),(1990,9371986440818833801342),(1992,3579064714898369093649),(1993,1126035160598937763),(1995,77380587633794102684196905),(1996,139104932405401),(1997,9335047910078071111704),(1998,140204443983974),(1999,396364598112100360),(2001,9445881521098727366875),(2009,3579064711052494372893),(2011,1819512526325678109),(2012,120957152002201)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2727481 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x117a3bfcbdb1269 0x6843a58871114a 0x16ec53e4aaf888e 0x172c53ec1e50d5e) (w 0x2cee2278bd30896 0x11142e58a7d0ba5 0x2abc59d85970892 0x26ec3ee861d0d32)) (q (w 0x164c018874b0efe 0x71434546998a06 0x155c55c84951066 0x1d2c2398871114a) (w 0x1a644dd85930062 0x1f3c7db468b8a06 0x6b400285310d33 0x6b434c49bb926a))) (q (q (w 0x13c234cc005126a 0x24ac07e862718ca 0x13ac35a808d19d2 0x112422288330b96) (w 0x167c2498699092e 0xc43a589351376 0x157c2b185650b26 0x1430e81ad0d16)) (q (w 0x117a34cc7dd0a06 0x21c445289bb8372 0x1a2c34c85650e96 0x10b2345c5930062) (w 0x2f34562406b80d6 0x13cc39987c30ffa 0x22cc035846b09da 0x261c3bf88530a56)))) (q (q (q (w 0xa2402e84471ac6 0x1760d685030c3a 0x1ccc2cf8ed30931 0x1e9c216806b0fb2) (w 0xbc42eb406b8a06 0x7845cb871f144e 0x24ac41985d30c4e 0x124c24b8449088a)) (q (w 0x1ac298859f09d6 0x22944598f7b11a6 0x157c42988f5126a 0x1d2c02e85650ac6) (w 0x164c01886df0e16 0x1a2c28187dd0c3a 0xa2453d805d835a 0x164c018874b0efe))) (q (q (w 0x268442944998a06 0x16742cb81b30a22 0x199c40c44eb8a06 0x5dc0bd84911a22) (w 0x2e5c3a2817902fe 0x19cc1d5883d070e 0x214c41a89e31b7a 0x1dfc144805d0dbe)) (q (w 0x13bc02783e50a16 0x13ac24984bd09da 0x1a2c2c980310e96 0x140c6b185270fba) (w 0xa43fd41778932 0x24ac5f28dd31b42 0xc3441083691e0a 0xba428a417b8e16))))) (q (q (q (q (w 0x1d140bc81bb1066 0x234c1c38b9703c2 0x5da0bdc87102f6 0x140c25e84ef020e) (w 0x1be442941778932 0x1a2c24c81770366 0x5de2c980310e96 0x13cc082810102f5)) (q (w 0x3d4c293846b10a6 0x187436f8d63130e 0x1d2c02e868b0fba 0x140c14485930062) (w 0xe1c598417b82ee 0x19d44cd417f8aae 0x20d40bf8f051092 0x5ec0d081b310a6))) (q (q (w 0x1f7430e86df02ee 0xc43a5805d0d16 0x111444041778b26 0x5fc2cb883d0892) (w 0x6cc42988351676 0x5dc20f84470342 0x140c3ee861d0dbe 0xc43a5805d0d16)) (q (w 0x2e745d041778b26 0x1ac0378c01025e 0x234a035c5030c3a 0x5ee0f081e917e6) (w 0x167c22484450ba5 0x6cc035817b0fd6 0x214c47a893510e2 0x5dc2b285630abe)))) (q (q (q (w 0xc436f870b0e96 0x140c3ee861d0b26 0x248202ec05d0d16 0x164c018874b0fbe) (w 0xb8c1de405d80ba 0x19cc353406b86de 0xf642ab84d882ef 0x5fe6e285dc82f7)) (q (w 0xeae2af852b1ac5 0x5fa02ecc2500b9 0x56c4fb417f87b2 0xb47b9415d82ba) (w 0x376421487ac883f 0xadc14983970ed6 0xef41db8f0d005a 0x10a617f89f7061e))) (q (q (w 0x361a222c9cd10e1 0x24431f841b07ca 0x149c2ce849300ba 0x3dca24cc5030b32) (w 0x27dc187802d035a 0x1bfc17f872906ba 0x1274059894489d7 0x13ac2ab8f6316c6)) (q (w 0x68408f805d0e16 0x155c4398e5e8a2b 0x22942ebc8711066 0x1740d681b50a2a) (w 0x283424c81a11c3e 0x175a345c50305fe 0x1d2c45281ad036a 0x35b432945d78342)))))) (q (q (q (q (q (w 0x68402e81ad0592 0x17424c85d70d16 0x27da164c50308e6 0x235224cc36b01e6) (w 0x3992329c63507b2 0x194c2558f7f093e 0xeb2345c81707b2 0x35cc1de43ad8212)) (q (w 0x2bac293835d0b3e 0x198437f84790e96 0x1be61cb87a48d33 0x219a38fc6350d31) (w 0x337444881ad15ba 0x1f6637f874b02c6 0x19b23eec49f1999 0x1b04445466d8d96))) (q (q (w 0x26041ae84d3076e 0xa4c3d747df8e96 0xc3c216839b072e 0x2c7c1b58531076e) (w 0x1b043f347eb85fe 0x110400e80190026 0xedc1ca8d17166a 0x17ea3f3c74b18aa)) (q (w 0x3d8c7a887fb8c7e 0x155c2a087e706d6 0x157402e874b0fbe 0x125c0c547e78592) (w 0x1f820c5c7db0f4a 0x1aec3eb827b1cd2 0x39dc27883970bde 0x12fc0848dab1692)))) (q (q (q (w 0x157c2b2870b0a2a 0x31ac21f81b5035a 0x15743f3874b0fb2 0x145628182ff0592) (w 0x145423c85570d15 0x1f9c0da81ad00ba 0x385c2fd8df48a2b 0x1f6631f80910e96)) (q (w 0x1f6443c833513cd 0x315404887df0a82 0x117c42d47d98e96 0x117e551833510f2) (w 0xb242ae87d900b9 0x6b422f47d98a2a 0x17428a87d90342 0xe5c149818a88bf))) (q (q (w 0xedc187859f0736 0xbfc58f836b0fd6 0x7f4685418b835a 0x4f408781131016) (w 0x62c4698335185e 0x229404889bb10e2 0x8dc281845f126a 0x158c2b2800500ba)) (q (w 0x1db20c5c2c90abe 0x2f52164c0f101d2 0x111c279846b0a56 0x3eca22fc59d0b32) (w 0x1d422f8ded092e 0x39c52887630ee6 0x10fc6e7445f804a 0x3ac1cd83970526))))) (q (q (q (q (w 0xedc187884b1092 0x12641b58f8113ee 0x140c00281ad163e 0xd744c0449985fe) (w 0x8dc70f85990852 0x212421f800500ba 0x126441a85570a06 0x10a60c5830d0ab2)) (q (w 0x3b0228ac74b0ff5 0x1d2c3a1452b893e 0x10a43b9c55d0e87 0x126441c88350aae) (w 0x10a60c5830d0ab2 0x166427784bd03ad 0x139c32641d78b3a 0x157c3f2867b157a))) (q (q (w 0x1ffc3f481d70ac6 0x372c3b1875f0ed6 0x3a41cd8397163a 0x37c4096833101e2) (w 0x1c2c214810719b6 0x1cbc002805d046e 0x156424c82ff0a06 0x13aa0ebc18b061a)) (q (w 0x140c424843f0e96 0x75c0d988350aae 0x62c18685590932 0x155c3b985031c3e) (w 0x75c0d98839106a 0x62c18685590932 0x37e41bf8f1283af 0x149c41c874b18aa)))) (q (q (q (w 0x62c41e85030b32 0xdfc7cd442983ae 0x20e43a58c551bf2 0x62c41e84290aba) (w 0x2fc1de437f83ae 0x16645ae8dd702be 0x140c0028e1f0b3a 0x2ca448c40bf804a)) (q (w 0x3a9c38f81f3074a 0x9c4465879b0e96 0x117c5b78645112e 0x9402e82370e16) (w 0x216a0afc503025a 0x399a138c87915ba 0x345c13889c71ec6 0xe5437f874b19ba))) (q (q (w 0x140af8b5d1696 0x2c7405f855d004a 0x41c2818cdb025a 0x17411b81d706fe) (w 0x57e2ab8478817f 0x6b441e81611069 0x62c0eb80bf0366 0x111c25e8e0a817f)) (q (w 0x13cc277859d0b32 0x1f243d041618efe 0x1cac42441d787de 0x250c39d84ed0be2) (w 0x214c2b2839d1c6a 0x140c0c580bf00ba 0x38e411883bc8317 0xe6c3b58dcb18de))))))) (q (q (q (q (q (q (w 0x37c407483311e8a 0x1428182ff0e06 0x36e2118c1070366 0x9ec03a82718fe2) (w 0x248435d87d70eee 0x24d411b85ef13b2 0x110c772427b897e 0x18a43ce860d0f56)) (q (w 0xf9413d892b1cda 0x253c10a82bb072e 0x12fc6d583071696 0x8c44698b5d070e) (w 0x15742b1855f14d2 0x117c0b087f510e2 0x4b449a8b1d004a 0x6cc0838cdb1e8e))) (q (q (w 0x1c2c00280bf0316 0x17411b85030b26 0x18e41ec8416817f 0x7fc1ec8e4482c3) (w 0x117c25f8b5c8317 0x13bc27980250092 0x8c6144812d0252 0x212213dc6391431)) (q (w 0x340c20c42898ab2 0x80404885a907b2 0x283420683bc8403 0x26041ae82ff1c3e) (w 0x185c0028d630a4e 0x15047bc437f8a06 0x3cfc28a8bfd07df 0x1d2c62a86170bce)))) (q (q (q (w 0x140c1bf855d0d32 0x2fc30a805d046e 0x1504776865286ff 0x1c2c1bf8f3b144a) (w 0x185c2f3872f00ba 0x10363a58c55017e 0x140c20686991e79 0x10362f380bf0c2a)) (q (w 0x3c1c2fd83ef1b15 0x2fc30a805d1122 0x1aaa1f7c74b18aa 0x15741dd82db10aa) (w 0x19f42df8163072a 0x2fc30a874b07de 0x76410043ef8dfe 0x10341f742018c46))) (q (q (w 0x140c2398f3887df 0x2fc612840d8bce 0x140c23988528853 0x10a61f784288933) (w 0x139e28184731255 0x1ea413383ad1d65 0xb6c1cd839703c2 0xdac1de83b7061e)) (q (w 0x39a4048887119fe 0x229449a89211376 0x185402e82ff1462 0x142738503017e) (w 0x13ae214828907de 0x174275820109cd 0xa241f780bf0c2a 0x3ddc46442018852))))) (q (q (q (q (w 0x1854281820111a6 0x80621483ef017e 0x37d41c586bf1da1 0x155c2a086650bba) (w 0x25dc5128aeb07b2 0x1d2c62a837f1e76 0x174385872f0dfe 0x80408f823b0c2a)) (q (w 0x5fa144c0bf0c2e 0x18542c98f810fea 0x10343308503017e 0x5fe14480bf0402) (w 0xdfe1ce89591b29 0xa240bf8f4711a5 0x269c096417f8402 0x3c4074839b0662))) (q (q (w 0x41c17f829912c6 0x5fc00285031192 0x8dc100811f0476 0x223444c417f80ba) (w 0x2882100c74b18aa 0x1afc741868308fe 0x3b2c23c8aeb0902 0x1d2c37f81ff1d16)) (q (w 0x185c02e82010513 0x62c2064201817e 0x5fc10080bf00ba 0x8064ee88a28317) (w 0x8021c5c74b0749 0x2bd47534201866a 0x2fc30a872f0716 0x3ddc42943a5861a)))) (q (q (q (w 0x185402e85030402 0x5fc1d284e7017e 0xc341c543a58316 0xe2c1bf892a8717) (w 0x184c0b1437f820e 0x140c37f874b0b7e 0x39b40eb894e8717 0x158c22f8b5d097e)) (q (w 0x4b41188025163a 0x24d408385030252 0x1c2c1bf838b068e 0x185402e82370a06) (w 0x62c1d2830d017e 0xf2a0bfc17f000a 0xb2c30683fb021e 0x4f41148d9f04d6))) (q (q (w 0x62e19a8091185e 0x75e5a185eb09e5 0x251420d805f1919 0x3cf46098091096e) (w 0x5ec34542318c2a 0x57c24c417b80ba 0x8c40d6817b106a 0x5fc0d081b3036a)) (q (w 0x57e26d805d017e 0x1b6433e84b71829 0x2bd44dd8871102e 0x17428184730bae) (w 0x6d40d680bf0c2a 0x5ee0af817f0ab2 0x2652100c6150401 0x20e475388530a06)))))) (q (q (q (q (q (w 0x6cc0af817b0402 0x1760bf80bf00ba 0x100400c866d16d5 0x194c7bf841908fa) (w 0xf3205fc3d90122 0x101c26a415f8026 0x1d7c472876882f7 0xc0c08281f50f2e)) (q (w 0x27f418a82b70602 0xef41db83110252 0x4ba0bfc36b01de 0x3bc0bf82019d8a) (w 0x12c462417f86d6 0x243448588af1212 0x20ec59788468097 0x3ccc58442318eb2))) (q (q (w 0x141c2a4897f0aba 0x1d640e089b086ff 0x1d64083837e8717 0xdfc118883c86ff) (w 0x3cb402e804b1562 0x8c650f8f588097 0x1744858031115e 0x2f2c62f43a59e5a)) (q (w 0xd7436f8c610eb2 0x6840e08343166e 0x1b7c02585491362 0x8c2025c3a50eb2) (w 0x242c01888af1e5e 0x360464a423180ba 0x12c33082310a92 0x8c62a48f668097)))) (q (q (q (w 0xe9677b8f171a21 0x29aa1f7cb6f1ec9 0x164209440d898a 0x68c4134059883a) (w 0x117e2838e7e8853 0x4e443181a11a1d 0x322c07e80911376 0x11ce02e8889073a)) (q (w 0x342c6c481fd1655 0x18fc0488ee71cfa 0x222419a8c2f05de 0xa1c02e8473118a) (w 0x43c74b448180ba 0x30bc09e8c291cfa 0x231419a863f0122 0x1747ac888908e6))) (q (q (w 0x17402588450902 0x1dac1d68c6c88e7 0x12061cb8d3b0f52 0xe9611884b30749) (w 0xe9224ccab108e5 0x11cc24c85490eb2 0x218c53b8380874b 0x24541ab85571b12)) (q (w 0x242408f86df1eb2 0x19445aa435780ba 0xe062838107073a 0x4a239c4bb09ad) (w 0xd5a24cc49d0952 0xe94025837f0702 0xe9625f8da286ff 0x5fa228c1c908a1))))) (q (q (q (q (w 0x3a220bfc507034a 0x135e76585490cde 0x136c4228639017d 0x2fe1bf804b00ba) (w 0x2fc26bc75909ad 0x245205fc37f0096 0x218c2ab838108f2 0x17411b85c102fe)) (q (w 0x11e414488c488f3 0xe0448a428980ba 0x2fc26b805d0512 0x362a025c04b06fe) (w 0x8c477b80bf8aea 0x242c2a4875912fe 0x2dba025c04b00ba 0x69478e8fb714f2))) (q (q (w 0xd0c1bd88630513 0x243446c86df020e 0x8ec283805d115e 0xc211dc04b023e) (w 0x1f72018c05d1eae 0x3ee44138d89011a 0x189c44481a10352 0x3ee40598d8886ff)) (q (w 0x2340df84b701a6 0xeec16d82e9104e 0xe74444804b06fe 0xc602e88af0062) (w 0x22241c0c9bb10c5 0xeda018c05d0062 0x211223cc39906c2 0xc602e80310476)))) (q (q (q (w 0x12c2ac805d050d 0x17448a874b0062 0xe741bf83b68477 0xe041b5804b00ba) (w 0x12c2ac88c50476 0x62a11dc05d1112 0xcd46fb418b8c5e 0xd5c422428780ba)) (q (w 0x245411d8031050e 0x321c197428780ba 0x1ea417e879f141e 0xeec1ae8295063e) (w 0xd5e1ce8479076e 0x98c08781fd1025 0x209c04584e905da 0xd5c0d081a91952))) (q (q (w 0xcd461782b30452 0x2224486804b0bce 0x78a131c23700ba 0x41c22f895901da) (w 0x2d241318845034a 0xc4143805d073a 0x62c42240ed8476 0x174444804b0a0e)) (q (w 0x21147b682868317 0x3b4431837b066a 0x174025823b0316 0xe742fe40318062) (w 0xc4558855880bb 0x18bc34940ed8096 0xc20c5c6cb0d82 0x1b7c5ec41e39562)))))))) (q (q (q (q (q (q (q (w 0x3b601881e301da 0x3e4a0f1c3351c95 0xf5446081db1d9a 0x1b0436386cb0316) (w 0x3b43178b091932 0x3dca018c0310096 0x264402540ed81b2 0xdac18740318062)) (q (w 0xbac3b487b08097 0x8ee1ce88bc8317 0x7c43d2835f061d 0x39a41128dcb0f3a) (w 0x28745a4832f0216 0x15e427b426385fe 0x24640f487ee850f 0x18bc30743578c3e))) (q (q (w 0x320c465437b87ee 0xe0626184f686ff 0x1924323861b0be9 0x135e61f83c888f3) (w 0x3752273c62b0c11 0x9f421784a90d1e 0x14cc4b58a9689d3 0x2312275c33906e6)) (q (w 0x216c46884eb0eb6 0x85c2b344eb8672 0x14563ad886289db 0x25aa2b3c75b1225) (w 0x1d3c48a83111772 0x235c28a85670eb6 0x16ba275c4eb05fe 0x3d2a28ac5750a76)))) (q (q (q (w 0x1d3c1c945d78afe 0x29ba1c9c4eb073a 0x23a448f44eb805a 0x18f465045eb9226) (w 0x13b459c83308bdf 0x17ee17f80e901e2 0x25fa2fec22115f5 0x77c36846138a7a)) (q (w 0x15c4309461f83ba 0x18be01888848ae3 0xa1a31cc577164d 0x150c20642878db6) (w 0x4b40128128881b 0x88c1f58a98804b 0x7be0f785cc87d7 0x19261b883631b85))) (q (q (w 0x10b2326c5051ab9 0x1ebc3268563051a 0xeec1b8836305c2 0x19362828cc5076e) (w 0x19466638b8d0f51 0x194e25b82f701a9 0xef459288d711a1 0x16f431086088ccb)) (q (w 0x23440f466d8daa 0x21c087881a8cdf 0x4ec656868b811a 0x19453946938282) (w 0xddc7844699921e 0x1c7e3678c028e07 0x17da395c5290859 0x227c09680470092))))) (q (q (q (q (w 0x1dde1708ba28ee7 0x373a3bfcbb10775 0x940968305008e 0x2d2c3bf832f0666) (w 0xf2c1e684f68f43 0x19f439b880a8faf 0x1d7435647d98ce6 0x662356c62918ea)) (q (w 0xea40aa84410b16 0x9fc1c889690a82 0x116c1e4828b050a 0x25a44054155822a) (w 0x2024293828592d6 0x5561ae8155070e 0x6840df8aa91035 0x20344e0835d02aa))) (q (q (w 0x15d430941559006 0x1f7e0d78aa888b7 0x183a3f0c23f1159 0xfdc3f2c1db03be) (w 0x37d23f3c8850dba 0x135a3f4c5890b06 0x1b74441841305f6 0xc446144d787ee)) (q (w 0x1fbe3ad8c928fd7 0x1fd617f836d1765 0x7945e382970481 0x77c0ed8af283cb) (w 0x20661ce87368ff7 0x1f6242ac63b1315 0x5c008801b073a 0x22823ecc8910de6)))) (q (q (q (w 0x27743aa88030fea 0x5c008801b12f6 0x37ec40148738c76 0x4400d88730676) (w 0xc82439c39d002e 0x22060ec81dd0672 0x220442088731149 0x348400d8011002e)) (q (w 0x2a6c3ec88a090e7 0x18943058f9d114a 0x76c0ef889d0daa 0x1f6644e88731122) (w 0x1b5430586911925 0x76431885df03b6 0x351c452487383be 0x6c1068c5d1006))) (q (q (w 0x222e31880170022 0x222c369819f1149 0x22841b68873101e 0x18c42ef86550cc2) (w 0x77c0ec87d9111a 0x5c44e88811082 0x1f6641c801b0022 0x25aa439c4c30c3d)) (q (w 0xc8c43c4881964a 0x7640ee835d06da 0x22662278de89117 0x36fa439c6ff10e5) (w 0x1c147c9489f873a 0x1c542278e9e9147 0x25ac6278399073e 0x201c57a8b0d0de6)))))) (q (q (q (q (q (w 0x189c3f3888b0c46 0x76400b80110036 0x35921ccc89710fe 0xe7e048826705b6) (w 0x1f9a1ccc3991121 0x228401888c18c4e 0x239644886730732 0x25f23fdc3f70ff5)) (q (w 0xed438a8def0cae 0x15ac2b48623100e 0x21fc0ec89411116 0x22441ce8399112e) (w 0x5c01888a10de6 0x1fec44280110036 0x149c38c43999122 0x2d5a487c4d90ff7))) (q (q (w 0x23941cc880b0db2 0x6c0ef81db1122 0x21d21ccc0170022 0x14a444448918c7e) (w 0x17dc6d588931bbe 0x1b04363821d1f26 0x18fc40181eb09a6 0xf441ea85bb0b9e)) (q (w 0x149c6ad84d9100e 0x6c38a8717089e 0x185444b80170022 0xba40338dfe91cb) (w 0x33a40dc881b0272 0x200c10e833101fa 0xc8419183350722 0xa2c0ec81dd04fe)))) (q (q (q (w 0x6c00b80310732 0x2ecc44843918022 0xe444208d05100e 0x76444588e50d66) (w 0x6c01888a10732 0x2102448c0170022 0x1c5c35983911766 0x136404885271006)) (q (w 0x201c44584db1d52 0x179c0ef81d91432 0x5c01888a10732 0x5e2472c0110036) (w 0x6d442b88890a96 0x206c4a381a10352 0x99c16d82f9077a 0xe345d988750122))) (q (q (w 0x76c13f83911082 0x2284472888b0516 0x76450c88070062 0x5c008801b03be) (w 0x1db439588888723 0x7ac5ff83071126 0x1b1c4018f93043e 0xc8426983350d82)) (q (w 0x1c5c29382ff10f2 0x173c32b83910d66 0x23941e883d517a2 0x222c4038f3f0b76) (w 0x77c0ec81dd1432 0xe642f3889710fe 0x4400d80311142 0x200a1c8c891002e))))) (q (q (q (q (w 0x185431f8891943e 0x2396008801b002e 0x5c2f38f3f1121 0x222c1cf80110036) (w 0x77c0ed81d91432 0x229447280311142 0x1f6441c83990722 0xf442e4890e8723)) (q (w 0x341f487cc873f 0x1c3428780db0fa6 0xa142dd889710fe 0x7c41cf8a5f0cae) (w 0x185c44582ff1456 0x5c00d8011101a 0x2e22006c88b13ee 0x150422083f112de))) (q (q (w 0x5c4068c491382 0x3445080110036 0x1b6c439400d8732 0x346e6888c850b) (w 0xc8a006c1df03b2 0x21e426a81e302aa 0x7640ee84c3001a 0x5c008801b101a)) (q (w 0x160c2c48440801b 0x77623889bc82ab 0x20e43ec83910019 0x77c0ec8dcc801b) (w 0x77e2a38ada83b3 0x78e21c84331145 0xe462fa8c690be5 0x21e21ccc54b09b1)))) (q (q (q (w 0x14ec2d843e99c96 0xdee36e837a8867 0x11022e4c5d70881 0xb422fac5470a76) (w 0x158c4de470d8c56 0x1c323e9c52f0a52 0xa9c567470d8daa 0x1c1c0198cea8fb3)) (q (w 0x19f431486c50e0a 0x13c2019c75302c6 0x1b2c2ff47078d62 0x18947b784d30d2e) (w 0x21fe074876290e7 0x16ec0628bc50765 0x1d4c2a58d368767 0x2d246f88b5c911b))) (q (q (w 0x28545d94891800a 0x228e0da8aa8912f 0x12be25184af16e9 0x167415b83970fa5) (w 0x1f4e1de83b70b3e 0x23967368ebd1c3d 0x3102487c9c1120d 0x251619c8943935a)) (q (w 0x251e26a86c11881 0xce46578959807e 0x329218cc9450632 0xce418c8d010d82) (w 0x25167568d068633 0x234c18c81fd0672 0x1f3c69d83b68633 0x141408381d70ac6))))))) (q (q (q (q (q (q (w 0x174432c86570366 0x245428281b3198a 0xf4449e8b7f1d1a 0x134c26a835d0e42) (w 0x1bbc36089b9135a 0x23d449a863d0dda 0xcdc672892b0b76 0x234c0ff81e11242)) (q (w 0x75e49d831910a6 0xa9c18d8c85128d 0x158c3e7431b9276 0x162c693880a928f) (w 0x14743b283df168a 0x176437386d10e36 0x81410484d50bb6 0x26e411f89c10986))) (q (q (w 0x17662c988bd120e 0x6405a83f50921 0x157434d86910cc6 0x13142cc85dd1016) (w 0x321426a86cb098e 0x82465c85050a4e 0x24aa38dc5d9040a 0x13641e8887316f6)) (q (w 0x21ce49088bd03c2 0x305c772849d1ba9 0x26462828f9e92ef 0x12dc6ea86010835) (w 0x264403380711066 0xa0438486d1187a 0x22f401f84cf041e 0x107425b88328503)))) (q (q (q (w 0x1414096806700e2 0x1b9438d88730502 0xc5c2ec8107117a 0xaac44342819896) (w 0x321418bc27d053e 0x1b5437086e309aa 0x324a140c2810d82 0x34322ecc70b14ce)) (q (w 0x312c31d83170d82 0xa0438585d914ce 0xa06469831910a6 0x17664958ddb15a9) (w 0x1b8646989431275 0x1b82371c5c11e31 0x234c0eb831b0502 0xc6442981b31276))) (q (q (w 0x12bc68942819276 0x5d43a2814d07be 0x20cc2a584d902f2 0x6840d281af10e2) (w 0xf445bd89208633 0x1b046ed84d51a02 0x18ec0f08d2d117a 0x24ec0eb8281122a)) (q (w 0x3bc1bc831483af 0x24f41b68e428503 0x1b8601f84d88637 0xc5a38dc3d90179) (w 0x1c6c68048738c62 0x256437182108e37 0x1afc6a246e3861a 0x82c15586e30dda))))) (q (q (q (q (w 0x1b8e18689590422 0x82c1088a4b10e5 0x270c5334211861a 0x1072108c1e10422) (w 0x131437288738932 0x13543608c4b09aa 0x1b8c1088037007e 0xdc57f86e08423)) (q (w 0x846108893a8dc7 0x502372cead0275 0x1b960e086e5006e 0x84a443c2e71a75) (w 0x135401f8d01062e 0x263412f86c1061a 0x18f4373425f8daa 0x25212fc25f1287))) (q (q (w 0x46c40549598232 0x16145ba49958232 0x28ac1b68a649337 0x75c108825f03c2) (w 0x150c43841d79276 0x97e76e82d08423 0x269e2aa85430025 0x271e36e83fd158d)) (q (w 0x341a4ecc53b09a5 0x39440549dd866a 0x13e427d83f90d86 0x2dfa4f3c5190a3e) (w 0x264c512c92b1e72 0xf4449084c303c2 0x28c401f89949463 0x28965128920807f)))) (q (q (q (w 0x2ad46a9803f03ad 0xa7414b83bc807f 0x11362268bac9463 0x13b2532c4c709a9) (w 0x1c0c07480f106ca 0xbfc19889b31456 0x23d449a88d314d3 0x41c018893d03c2)) (q (w 0x1e420b4a6b917a 0x200433d441787f6 0x90c6f28bb100de 0x8741f38dab0482) (w 0x1be08385071596 0x245220bc4b7082d 0x105c4198ed30f7a 0x33c2400c3fb0c4e))) (q (q (w 0x13bc2788a6f88e2 0x1ad432b850b16e6 0x173c2e989770d6e 0x7841e88c8507aa) (w 0x24822e9c6270bce 0x135468083d10b9e 0x39424bbc4bb0d6a 0x29845fd83e5135a)) (q (w 0x36ac77584f1042a 0x21c45ae81bb097e 0x41c2838a69114a 0x23d40f08031127a) (w 0xfc4838a6b126a 0x1b7c08f82370686 0x2dbc7db4a6983ae 0x24ac3138a6914ef)))))) (q (q (q (q (q (w 0x94033806f096e 0x6cc419812d14f2 0x241c08385071da6 0x23d40f081d7007e) (w 0x174c4904a69926a 0x1bc49587bd07b2 0x24f40f088f5126a 0x8dc08385070062)) (q (w 0x25dc278860707ca 0x41c2838a69122a 0x75c01f890703c2 0x32e4153831880df) (w 0x4a443889150a96 0x141c0378f1d19b6 0xfc4838237020e 0xd743fd406f83ae))) (q (q (w 0x202c26389bf197a 0xf645a388010caa 0x1bc7988da70412 0x41c2838031127a) (w 0x29ac36f811f0686 0x75c01f8907046e 0x1abc0ff8b7880df 0x784515871511a6)) (q (w 0x13bc6bc8a6e8633 0x112c35885110e0e 0x14462e287190e2a 0x171638a86af0ba1) (w 0x36740d28e6d01f5 0x39ac0008b1d025a 0x34ec3d287890f3a 0xe6c1cb83310a0e)))) (q (q (q (w 0x1712000c107065e 0x41b886590a22 0x185c28389c3020e 0x14460d9877e81f7) (w 0x1f3c6f489bd1a76 0x15bc225837106e6 0x24d450b87150ba2 0x234c0ff892111ea)) (q (w 0x1bc45e81e11386 0x11c418286b70d66 0x41c4ae86b909e2 0x241c2838031127a) (w 0x293a2b7c1d7007e 0x2c8448a86ad0366 0x1c444b6831f04ae 0x1954469893d06ba))) (q (q (w 0x36a41cd851084af 0x1c5c51a850d0f5e 0x15bc32c865704ae 0x257427883e508e2) (w 0xbf435986b9060a 0x23d449a8f3901f6 0x7fc49081070dbe 0x24f428389c311a6)) (q (w 0x75c01f89070062 0x3ee03788bd03c2 0x15bc2e786571759 0x7fc49086b7060e) (w 0x4b458e8cdb11a6 0x270c03788bd0366 0x24f407d810703c2 0xfc48385070062))))) (q (q (q (q (w 0x23946e5425783ae 0x14465998b2917a6 0x195c00083851379 0xe5c1cd85110cb2) (w 0x2c7412b832f0662 0x6cc662812d004a 0x248408388f5126a 0x141c4e188d303fe)) (q (w 0xfc4838031127a 0x1bc45e81e103ae 0x964353425781f6 0x28941e880f919c2) (w 0x431f84b30bce 0x248449a86550cb2 0x24f44e188d303fe 0x75c01f89070062))) (q (q (w 0x245403788bd03c2 0xdc4000425984ae 0x24d412c83191652 0x270c46981ff1242) (w 0xfc4838031127a 0x1bc45e81e103ae 0x18fc3dc400181f6 0x173c27883d107ca)) (q (w 0x245400086b70d72 0x7fc49080fb04ae 0x1bc45e89c311a6 0xc449e81e1020e) (w 0x75c01f89070a0e 0x41472c82ea8003 0x1eb43d2876b0f66 0x1be1de83b7056e)))) (q (q (q (w 0x251207dc54b1971 0x270c469833503fa 0x24f4000885303c2 0x75c01f89070062) (w 0x95e03e880a83ff 0x9662d488f711d2 0xba441981cb0069 0x9643a283bd05b6)) (q (w 0x2e8a01ac8bd0966 0x30b42cf85630892 0x1c5c17486f50e32 0x24542818533077a) (w 0x22f447a8935006a 0x7fc018893d06e6 0xfc483800110a6 0x16a412b403583ae))) (q (q (w 0x22f417482471b4e 0x20cc04881ff80ce 0x91e0f08037011a 0x4e212bc1b905a5) (w 0x91c0dc82599d5a 0xb843c2831485a7 0xef4180830305ce 0x7f4469836d19ee)) (q (w 0x78449a82d30042 0xc40008853127a 0x21c40eb803f120e 0x35ac46942d3806a) (w 0xc66018893d1386 0x7841698833038a 0xd44388247120e 0x75c01f800110a6))))))))) (q (q (q (q (q (q (q (q (w 0x3ec0e387d885a7 0x3ee28189150a96 0xa3c16d8e571065 0xd7415383bd1146) (w 0x22940b9817906a6 0x3341468832870b 0x24d415980b7137a 0xdb444b451191ea)) (q (w 0x80c10388d31242 0xdf472188d28407 0xa3c0a5817106ba 0x158c24985110406) (w 0x2e342cf8b750abe 0x15542a18599198e 0x78445283850a4e 0x80e01d8031127a))) (q (q (w 0x80c48a854b0dc1 0x22f407d81b904b2 0xd4438824705a6 0xfc483800110a6) (w 0x2e54419403583ae 0x150c48a8b75036a 0xec370854b0aaa 0x96207dc031006e)) (q (w 0x80e48380fb0342 0x80c0ff808d1065 0x442981e101f6 0xd40eb803f120e) (w 0xa7c01d80aa81f7 0x12bc05980d3019a 0xee2a3853b16ea 0x23401d86e104b1)))) (q (q (q (w 0x6a40d68833122a 0x442980fb10e2 0xc6201dc0350342 0x245207dc1a103c2) (w 0x22c41981b50dca 0xd401d80fb04ba 0x214c01f890703ae 0x6a41de40018002)) (q (w 0xee4455403586e6 0x1d6c700403b912e 0xb4074876a807f 0x39a41888d3b0446) (w 0xbfc6f883311456 0x24d475c8853020e 0x18ec697890711ea 0x3ec5f288bc81f7))) (q (q (w 0x26645208ce107a2 0x12cc69786e70d82 0x18ec49085e70eb6 0x31ac57289d681f7) (w 0x75e1b682ff0622 0x341c13480611d61 0x75c429833b0122 0x23d449a80fb122a)) (q (w 0x78473485e70e16 0x22f431e8a2b03e2 0x248417f836d1766 0x75e1fb87bc81f7) (w 0x214c58080fb11a5 0x1afc4dc8a190a0a 0x4788863b0dda 0x12744cd40fb8bb2))))) (q (q (q (q (w 0xfe45fb8e8113a2 0x244714863f1016 0xf6c68a8eb083e3 0x24413481f1001e) (w 0x369409e41f18c7e 0x7a412141ff90a6 0xd9c2d488d31242 0x7fc033807d1016)) (q (w 0x264c4958f31043a 0x7c445e89711b4a 0x140c42989070986 0x407d893b0a12) (w 0x18cc60e8a1881f7 0x131426a41f18002 0x12742548b7503ff 0x140c49d863b083a))) (q (q (w 0x81e2a184d28407 0x1314174819710e2 0x127425b8b751066 0xce4469833b117a) (w 0x214c07d85031276 0x3ab477e42238a0a 0x150c438819705d2 0xfcc5ba8f79117a)) (q (w 0x88c20d8be51256 0x80c1e883db07aa 0xcec45e81f11242 0x18ec07d833911a6) (w 0x141442985031276 0x21c44e6831a8407 0xba42638527032e 0x4d4419880b169a)))) (q (q (q (w 0x21c046807d0266 0x22f446981e90406 0x24ec429833b0672 0x3ec45285030a0a) (w 0x372209ac1f11242 0x189c4c98da50266 0x24aa101c4c307ee 0x4d448382031996)) (q (w 0xcf40f8892101f6 0x88e11b830d01f6 0x91e43889cd1279 0x173471c802f17b9) (w 0x96651589b30b9e 0x91e1b6836b048d 0xf6c5ba8bb71bd5 0x31244e084d50a82))) (q (q (w 0x134a169c4c3114a 0x12746d28b7513ce 0x106420d89d107b6 0x38cc1de43198986) (w 0x19cc35282db05f2 0x195418c83e50be6 0x24f43ae839f14be 0x31ac12c824705a6)) (q (w 0x24ec30b85bb05fe 0x80c19d80911256 0x130c07d8593126a 0x7c44908135120e) (w 0x80e11188bd0c7e 0x21c42a18c3916e9 0x130c07789c11806 0x24f41b682ff0622)))))) (q (q (q (q (q (w 0x142449d8d291372 0x22f431f820310a6 0x80e09a89070446 0xcd449d850910a5) (w 0x2edc5c44223866e 0x214c6d289e716ea 0x2ad4487823f07aa 0x234c61b8223117a)) (q (w 0x4d448384c30406 0x3ee07d88a503e2 0x18dc68086cb0bc1 0x1d54778413587b2) (w 0x18ec69441f18c62 0xa5414983148407 0x9661b98bca8447 0x333c26a85ab0435))) (q (q (w 0x16ac20881408437 0x1362169c4d309aa 0xc8465685db0b56 0x1b3c26383cd14da) (w 0x365c10d42d385a6 0x2f3a10dc2d30dc6 0x10e42ad42d38ea6 0x18dc2ea4319885e)) (q (w 0x2edc1f880128637 0x11fc22b8df4870b 0x14ec6fa439f8a32 0x16c4257c4a10773) (w 0x7040ef895b0b6a 0x44442045118eb6 0x171610188d08adf 0x180a2b7c1170add)))) (q (q (q (w 0x127e043849f1d6a 0x12744b982db16bd 0xd7439485411bea 0x216c33981ad1796) (w 0x1b045b589cd167a 0x18ec62588d30d7a 0x144446287551a42 0x174636f898511a2)) (q (w 0x231a2e9c7551895 0x234446481f10ba2 0x3cac46841f1867a 0x1d544bd41f183e2) (w 0x7c646881f10ba3 0x1b045b5895b12fd 0x23443ab85490dce 0x20f22eac1f10c82))) (q (q (w 0x34844698f991e8e 0x7c446885c51186 0x37d20f8c5d5118a 0x12c462b45c5894a) (w 0x4643eb45d58142 0x348a2eccb9f0236 0x3c9c52045f38c62 0x18e46fa46a59332)) (q (w 0x2bbc2ff46ad8a92 0x348446746af8da6 0x15742b28aba8dc3 0x2b241ea8df48dc7) (w 0x75e26189c703ae 0x35444ba89990771 0x75e26181d71e76 0x4b21dcc663168d))))) (q (q (q (q (w 0x20f440f85090362 0x30240338091011e 0x1b96261899301fa 0x12a423f85851be9) (w 0x3cec7708c050dca 0x75c46246e59aa6 0x1fa44b341d78dca 0x1d1616d86a68dcb)) (q (w 0x20f23c2c40f09b1 0x208a3dec1b113d6 0x115c25747d7893a 0x207c0d5859e895f) (w 0x140c2938493096e 0x75c46184af118a 0x115c776854310b6 0x1f660d9859e8357))) (q (q (w 0x216a3f4c1150015 0x207a3fdc543035a 0x1fec6fa84a5036a 0x115c29384930b3e) (w 0x230a3fdc4b3118a 0x23143fd8503180a 0x13523fdc39f0966 0x15ba400c4c30806)) (q (w 0x130c40084f912e2 0x1424281883d1186 0x12bc4624801873e 0x2b42400c8011157) (w 0x231c4bc865706c6 0x383c32a829d0bba 0x2c46986bf12d6 0x45428588bf0dca)))) (q (q (q (w 0xe1420184090a36 0xe7c22b83e510f2 0x149c0d587fb1192 0xe7c4f587d711a2) (w 0x23140d8859e8357 0x20f425b84b3103e 0x200429384930356 0x216c20685c48357)) (q (w 0x167c0da81ad103e 0x200422b85270926 0x22aa204c4af118a 0x230c20488d3045e) (w 0x149c24988010356 0x1cf434a86e68357 0xe7c0d588cf0da6 0x6cc326422f8a3a))) (q (q (w 0x25ac2a18b248813 0x8bc46984af8a4e 0x8be0d588cf03e2 0x1b4060802b025d) (w 0x30636b87e88057 0x3bb228dc6d70701 0x234a117c457045e 0x352c54b45c59a96)) (q (w 0x6ac46781f11156 0x11f428d464d845e 0x2a5c25781f088fb 0x115c23e8df5045e) (w 0x6ac467864d1186 0x14243ec41ab873e 0xe7e31f88d4845f 0x37d223ecbc318d9))))))) (q (q (q (q (q (q (w 0x15c2257c5850b16 0x233c3f588c515a6 0x2102326c70b03e2 0x25d441146958232) (w 0x7c446787eb1aa2 0x12d406e47d78e16 0x1f660438ca2896b 0x7c44678c490fd5)) (q (w 0x12bc27c47e98e16 0x1b6c17247fb822a 0x233c4e087ea85cb 0x2006411870b03e2) (w 0x7c446787eb07e2 0x2f9c2cc48238e16 0x12dc31f8d489157 0x19343f486ac91ab))) (q (q (w 0x233c3f588c515a6 0x1a52326c70b03e2 0x1574356c4f916fa 0x2cf410e8e068fd3) (w 0x3f431f88c9114e 0x1b8c27c8c3f0dba 0x231c3f5855d0fd2 0x1934400849d1046)) (q (w 0x1c2c0f888cf0fae 0x1f5e34182e48dc7 0x20043eb86e311a5 0x1c2c0f888cf0fd6) (w 0x149c66f86ac8dc7 0x2c0c40f87bd0b32 0x1fac40085091046 0x193438581f1119e)))) (q (q (q (w 0x193433982528c9b 0x1fac40087d711a6 0x94e38581f1119e 0x1fac12987fb1079) (w 0x208c38581f1119e 0x162c3718801085e 0x1c2c0f888cf0fd6 0x162417242539002)) (q (w 0x130c12942e58d06 0x1c2c0f888cf0fd6 0x16c2217c8d104a7 0x73a0d5c5b50356) (w 0x33e20e7c51301b6 0xfd40b043ff87fe 0x300c257416180fe 0x46c26183f909f2))) (q (q (w 0x1936043856e8a27 0x17dc1f28c030ff5 0x16a410e88c70b76 0x264c45388411192) (w 0x130c2898091010e 0x2ad22fbc1d70c9a 0x1b5c27e86e3880e 0x193426185f7119e)) (q (w 0x15be61b856e8bef 0x1c4c14e8b8d0f49 0x1eac37a85290e2e 0x232c45f867b0ffe) (w 0x166c29382c0853b 0x4e40d0829d08de 0xafc12988d10886 0x75c2fb89791136))))) (q (q (q (q (w 0x2bf4462872f0dca 0x13f41f289670aba 0xa76261856f0db6 0x13f414e83f71191) (w 0xa762b784c30db6 0xa7446383df09a9 0x259c2c186db06b2 0x234214ec56f0986)) (q (w 0x234c2ae8253174a 0xb6c49944fd853a 0x23141db83b50352 0x216a326ca2906e6) (w 0x17e02f864d1ace 0x148c0a481c10ab5 0x39409c8c0309a6 0x6e4440464d8d86))) (q (q (w 0x210466781390a4e 0x1c2c379805f0c9a 0x234c2fb842f073a 0x13f427d84f9053a) (w 0x216a02fc56f0986 0x300c372429d9396 0x2e94261856f11a6 0x233c0f885b90aba)) (q (w 0x216a02fc56f00be 0xf5426885551452 0x1d6c46286f30986 0x13f625781f110f6) (w 0x130c60188790709 0xf6c06f88408adf 0x134c2b7851d0da2 0x30f436b84c309aa)))) (q (q (q (w 0x13f42dc8d270a36 0x147631d841c89fb 0x301227ecd5309f9 0x130c27e8c03095e) (w 0x15543b0885a89fb 0x20f425785090a4e 0x157427e88cf00be 0x15be2a38df489fb)) (q (w 0x146427e88c50aee 0x17de08d869489fb 0xb0627e82c1095d 0xe1427d851f1d8d) (w 0xf6c42086ad0bee 0xb0426188790a26 0x130c26a84c309a6 0x12be06287368583))) (q (q (w 0xb062618c030581 0xb0c48083711379 0x13f63798739189e 0x3aea289c39d1d91) (w 0xa541dd45f78a86 0x6cc1ce87a10a26 0x1a563a58c548c9b 0x1d0461182d51441)) (q (w 0x1ab63a582d58dfe 0x234a2b7c53b0add 0xa0a368c2c11a42 0xcec42846e5873a) (w 0x3c443f47619176 0xd441508f5e8f7b 0x3c401389b286a3 0x3bc43047d793fe)))))) (q (q (q (q (q (w 0xa41e947e99086 0xf8404e84668053 0xf4e1748244813b 0x20c40388619043a) (w 0x22ec23d81c310a2 0x16ac64989291346 0x1fee077877088cf 0x1fee3fd8c8910a1)) (q (w 0x24f4400cf6b1209 0x26346918a950ec2 0x23443fd88bb0c82 0x152c43785ab08ce) (w 0x119e2a3853b1abe 0x28022d5c03111e1 0xf7c2ee47fb899a 0x11dc28689ee87bf))) (q (q (w 0xed439c87370572 0x320c227870b1702 0x208e1b6896b0de6 0x210629d85470ad9) (w 0xa7243dc2e90069 0x145243fc37306da 0x189c20c48e58382 0x26f247bc3cb0792)) (q (w 0x1c64480c2b70892 0x331c5c683bd076e 0x1240238a84921f 0x14060778500808f) (w 0x24ce4598f0314a1 0x25f24a2c6b3141d 0x25ac38a8e6f089e 0x1bcc38b850d0de6)))) (q (q (q (w 0x256e586894108ee 0x130c2d689490be9 0x25762bc84b30ea6 0x22244b3c88b1d91) (w 0x257614288a112ba 0xe541db81a113d1 0x2224259888b0ea6 0x221401888a112ce)) (q (w 0x2576006839512ba 0x20fe44d883f12f1 0xccc01280511121 0x22460838b5508be) (w 0xcc24b3c121076d 0x34ca4b6c32f1cd6 0x1c524b9cdef16e2 0x1c561b883b5052e))) (q (q (w 0x25d629d854711e5 0x36224bbc14b0335 0x1b5c556498d8a92 0x3062c280c09337) (w 0x1a2a4dcc5471609 0x1b54273468b80aa 0x105e313841689cf 0x3e422ecc6dd0bb1)) (q (w 0x191c21249c78a0a 0x135e0ed84d6884b 0x1dfa0f2c61903c9 0x9dc3bb477f8736) (w 0xd1e282834684ef 0x194213bc2770fb5 0x185c3b946519706 0x13f65ed84fc8ee7))))) (q (q (q (q (w 0x247a3bbcb83121d 0xb4a3edc9290c2e 0x19141bf42d38966 0xee61eb83b886ff) (w 0x243e2c98e4d0b5d 0x272e3a987051f45 0x36e216bc2f905ad 0x187445d49e786e2)) (q (w 0x117452049e9923e 0x27ae250849088bb 0x28aa0a2c1450a2d 0x145e1bb819f0536) (w 0x1c5a4ffc27d15f1 0x1732500c6f50a1a 0x45c4094a178526 0x1d646604a198222))) (q (q (w 0x28960d480e29443 0x16c251ac33719c9 0x1d5c2a881d1017e 0x2fe47e8031124e) (w 0x1694309849b1b15 0x249c3ab8459017e 0x16da05fc8fd0062 0x15443ab80bf037a)) (q (w 0x2fe47e8031124e 0x7462a88b050af6 0x15c40e886391b15 0x2fe3ac80bf0aa2) (w 0x746237846d189d 0x1baa22cc0311175 0x15d4219446f8672 0x15c60e08d610867)))) (q (q (q (w 0x16c67b5857b1209 0x1a3a309c2550835 0x394c245867104fa 0x2c8418d82611482) (w 0x1b044cc84b31926 0x234231cc63d0dce 0x22ea2d8c8510b62 0x97413d46eb9d1a)) (q (w 0x25fc233891f0bd6 0x1afc49e85b11e1e 0xcdc19d86e71a46 0x18f42c985670dd6) (w 0x151c6af427b9176 0x16dc2da85750afe 0x164c2b381c10ae2 0x15c61ce8e2688cf))) (q (q (w 0x3484649893d1252 0x21442c981070ace 0x241213dc27b08ce 0x337a13dc27b112a) (w 0x8744a544678a96 0x24fc5a545678c36 0x1da43af830501b6 0xb414d8e410f2e)) (q (w 0x16c62dd8b7f17a2 0x14960a6853f0a49 0x14fe262853b1979 0x1e822dbc34d0fc5) (w 0x9e613c826f072e 0xc7a2f5c1bf0281 0xba41de835d1b62 0x234445d85eb1062)))))))) (q (q (q (q (q (q (w 0x228a375c30d153a 0x204574883106ba 0x2412375c8bb0dd6 0x194a3f1c503186e) (w 0x31ac2404653813e 0x20b6043882c8903 0x1abe3a7867d0d5d 0x1d0638285870e81)) (q (w 0xc244ff8e5b0479 0x2140fe8b23064a 0xcd44508c5b0226 0x189c200423d93ba) (w 0x2c2c3678ad6927f 0x20224eecc5b1297 0x27fe1b38ae3195a 0x2022023c045008d))) (q (q (w 0xf6420b80830b52 0x22ec30d892913d2 0x27a430a83d9083a 0x13146804417896e) (w 0x107424e8d5f149f 0xee41ec85a9105a 0x12cc4e3891294d3 0x29a442884171062)) (q (w 0x27a445d861b1252 0x271c4184a6b8c2a 0x24a45348851082e 0x18544f488bb0c36) (w 0x14fc0638d5e882f 0xee453584171226 0x24a44f4861507b2 0x35ba063c8bb0c36)))) (q (q (q (w 0x1b741fb85bd04be 0x186c49480c7120a 0x31e45d861513d2 0x364a12fc1e10c45) (w 0x3e42448c890d3a 0x151c1ed8a3d1abe 0x145462d813319be 0x105e0e084b919d2)) (q (w 0x24f4437839d1449 0x12cc7dc8cfb0a96 0x105c41881c11142 0x276220bc3351176) (w 0x3f41994489898a 0x2ebc1f284f90a7f 0x105e20b891293b3 0x70471289dd0275))) (q (q (w 0x27fa20bc4171226 0x5243b249dd9ada 0x20b4263876f02a6 0x27a620b85930272) (w 0xf944ffc4990829 0x241425d84c509e2 0x4543f183db12e2 0x27a407e813318b6)) (q (w 0x277419c8939082e 0x341c1b3882c8267 0x8f43754367827a 0x6e420b813118b6) (w 0xdc6cb41318266 0x4c41b340379616 0x1434298894686cf 0x1436281859f130e))))) (q (q (q (q (w 0x125c24a83ab1379 0xa0c7db839b0a1a 0x24e41de836f06c2 0x23c449883670672) (w 0xba443781a1082e 0x20c40dc823d1176 0x2eba11ec133037e 0xd9c19a88bb018e)) (q (w 0x13e436e83e51252 0x30428c80951272 0x130c4b48765127a 0x4c411e89051382) (w 0x105c2c981330372 0x1dac5b78dac818f 0x4c60d288b31f6e 0x4ce097806d05d5))) (q (q (w 0x1da43b58b6f0f62 0x3fc5af8b711eca 0x19341b0836f0206 0x8f628481b30a26) (w 0xd9e00287d71df5 0x193408181310479 0x37ba11ec0050a12 0x89611287a3100a)) (q (w 0xd2c1a480c3180e 0x301c4b9434b96b6 0xe743798b0d06c6 0xd9c14a834b052a) (w 0x2dc4002864d0206 0x144c1ce8b4b16be 0xd2e11e85090366 0x4ba1b3c61717a1)))) (q (q (q (w 0xef21b7c129109a 0x234a171c2e306e2 0x1b8446183ab8582 0x34ca20bc5090a0a) (w 0x354c463883f14ae 0x301427b88c907ca 0x2e342cc855d08da 0x1b6c0eb822f198e)) (q (w 0x130c16088d30dc2 0x105c0d988cb17ce 0x207c0dd82d683af 0x8be221828d1bea) (w 0x9dc3e78d3b06a9 0x1ddc592840d045e 0x167c236855f0926 0x232c6638b8d0b32))) (q (q (w 0x229c20b81b3117e 0x21fa117c1d71186 0x20f40488cdf1d3a 0x94c4688891076e) (w 0xb5c0508df484ef 0x23c25b81bb01aa 0xef416d82e7103e 0x232c13b8d3b06e2)) (q (w 0x103442d825311a2 0x232c2ca85630f9e 0x14a429388a7117e 0x2344299885b0a5e) (w 0x2f9c461850304a6 0x3a7414e42778dc2 0x2344293853319be 0xb5e453809104a6)))))) (q (q (q (w 0x3a741ed8499073d 0x24442d829d081a 0x167c2368900873f 0x1c6450083b7198e) (w 0xdcc0d68c2d077a 0x22fc4658b8d073e 0x229c281825311a2 0x12cc67d42d785ae)) (q (w 0x228c54f8b24873f 0x105e12988d10cde 0x4fc43d81bf103d 0x94c4688417053a) (w 0x2c942368776853b 0x6e42cc859f198a 0x337c0a085270342 0xcfc14e8e9d010e))) (q (w 0x1b7c45f82d7046e 0x2314281825311a2 0x17c46186e1073e 0xac42328670853b) (w 0x19643f8819e8563 0x20f402f88c285af 0x20bc5090a06 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,17047003262),(1,2150150837085292667578302660231172),(2,67),(4,15101214877),(5,1108007568822427798),(6,1335320),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(17,26598581784941819729223685),(18,396334361072549893),(20,178125984538633),(21,26599319654702568483962885),(24,16979533911),(25,9408879932815751585954),(26,68722698199057),(27,101167217582213),(29,4612154448317998604329),(31,136904567431352),(33,98531291680769657035685929),(35,48384350167047),(37,29140413874205),(44,127557309071495),(46,8560329651542263783449),(47,118209580834868),(53,24741763350557),(55,1182059289371972438605669066512746617688440836),(57,17614238573116594006839822205619388460),(74,135254628819094),(76,1108007568822427783),(78,8707854109071897665669),(83,918837137985609860),(94,70126147096801536703266948),(95,1139537164662710374),(96,136903896260761),(97,8523726907),(98,468430992672546863),(99,138550613057660),(103,7674638251220450508936),(110,1153061707440586897),(112,1108007568553951367),(113,34087612186641),(118,1033125767164584837124),(123,279256165802983465),(124,127558449922184),(125,139646433239129),(152,32039781144004763351982086),(153,50512448813203952637728450889788850181),(154,16711983268),(155,441403896880578610),(161,139102315380893),(162,698236568946338024480699547666),(167,9224371956933029240979),(168,68723033743385),(170,1148540514956050595),(174,51130847731741),(175,65894242622850079749456006),(176,1031438677770051719),(177,1153061709118496990),(178,1148555359436914878),(180,4686035993059998187599),(187,1062977069368344687),(189,14094491785),(191,36573695783999581769146393),(192,1044962121573073032),(196,1121523315238346888),(197,32038674262801896899411984),(203,53329871110173),(207,69827377856572),(213,9445746397713320378420),(231,262472003489930288054682533909),(232,69827377635407),(233,1108012515215138985),(234,4685909894469522219040),(235,7932910668354020605977),(236,1876131),(238,2150170653798176453410861072367660),(239,140752589529248),(241,140204243116195),(242,463926289976598566),(247,3984965149814423920645),(248,136901278269492),(249,10773132750418941878276),(250,10773348923201055662084),(255,1794244),(256,26598581879519061104295941),(257,16980582615),(259,14698561693),(261,810742502202318980),(262,136905707823257),(263,1026915284316102788),(264,1144035816084848668),(265,1026919682631049348),(268,15089936610131060293671),(269,636371608423541608465388814489),(271,4464575992130506661895),(273,29140346839060),(274,274853519207667371243443904518),(278,95668787273862),(279,631403826309549516683682840601),(280,16980385997),(281,126455112851590),(282,126455515504774),(285,139649251532840),(286,4686017988557764010009),(287,8412530502476195242009),(291,1144029762529239093),(296,11878760480),(297,16980017204),(299,999920074092650643),(300,69827377233949),(301,69826371133527),(303,15504023589),(305,2150187988283678258524364005031976),(312,3837377684773041020945),(313,16712122593),(315,77075662265200542224908328),(316,3246924226986028245014),(317,138555177050236),(320,562979092895604761),(321,53330475032593),(322,140204712845475),(323,1148541614467727558),(324,32039781144004763351982102),(326,4612122915974922108945),(327,102266259734690),(332,36573769570975876607320084),(334,140199813390388),(338,1153052362061512877),(342,837766849014022289),(344,138554371768461),(350,3355828239),(352,118209580621876),(356,15089733919008555704326),(360,74357498236005667501834374),(361,1148545463832289456),(362,77380661434359819607441570),(363,4686036001857030864941),(367,981902380337037398),(369,68722496970784),(370,140204712845519),(381,1108003719927357575),(395,9445877007603427811493),(396,1135030266232430748),(397,136904567292102),(398,1112492474403037348),(403,53881573187643),(418,1802387),(419,8560329651540653170713),(420,4094124070),(421,38387859362267956112588825),(424,105016045478050),(426,53330475089945),(427,8597223128693425479721),(428,1108003719927685270),(429,9408654724793481052317),(435,544994935452770372),(439,1012661551713503315652331642900),(442,232759326963542596333456113668),(445,1040455773166313638),(447,98964436107371),(448,135254830145734),(449,633902378211913120656611623069),(450,981902929958592674),(452,720660063086321797),(453,139103322210457),(455,138551150149788),(456,98531513050719486512644174),(457,77682782190751096599945312),(460,15101100189),(463,17114603673),(466,423386749323124755),(469,139652406607924),(470,1787976885251268612),(471,212945636320730506980732485636),(473,3837386693622570016800),(476,15504023757),(479,80273342496835),(483,1843405),(484,887298196832829572),(485,896305396087570564),(486,950348591616016516),(487,124804368744580),(489,468396903785177096),(494,1044961022799421573),(495,8707908163813708087502),(500,12349366324),(501,463919145969459207),(502,1468220762757849094),(503,262463237855234218180017823750),(511,1040449725516660871),(512,1035945575865442438),(516,309517049934625056153189687313),(518,17114554525),(523,810714459890458676),(527,1365185175439622160390),(528,16979828869),(529,1576329145255452749),(530,4095636594410358423596),(532,8264789916146993438745),(533,99516138307731),(534,15053020595190753755202),(535,12080611380),(536,923326993851793540),(537,140752589643936),(538,1157548810567663656),(539,932334193106534532),(541,68727664844845),(542,986377388634980484),(543,468430992001654791),(544,119860593524899),(546,1144053407666913308),(547,436900846807654432),(550,490930293943975942),(552,1013431976714281105),(553,1783483730783223852),(554,1076480171736342663),(556,756672915240050728),(557,140754468741339),(558,77380550686333686760734917),(559,544983385815326740),(563,15100780677),(567,1153058410314768537),(569,14765555795),(570,314470018906910242585411444806),(572,544994385696464934),(573,1153058405952585881),(574,468430992672440327),(576,2150190459931741683865219334553604),(577,8523235350),(580,1843419),(583,131401304367238),(588,14631444613),(591,7637834838364650610821),(598,9445746397714998100125),(599,38387896273771601955930159),(602,140754602958993),(608,1751949738842415122),(619,70126220901799928511389849),(627,1121527164602958022),(628,9371990951015598104741),(629,262473513614020486333089488917),(630,262463237744544753136515039236),(634,17181958393),(636,122060220711062),(638,314474552378742799696000467005),(639,123709488226454),(640,3246865663697728184328),(648,1121520014354227252),(649,69825498415129),(650,123709756670112),(651,69827377405997),(653,136904097587398),(654,136903157907592),(656,14430101639),(657,1794203),(658,9224385468831423414429),(661,932341890627543176),(668,307041169708493860410606764060),(671,10133946406),(674,1139540462795194525),(679,1801492083522560018),(684,1139537711398584407),(691,544992184458616854),(694,981897982156013608),(695,1013431426019131444),(696,69825900912662),(724,1876115),(725,68177841807427),(728,1182081070102621274382749052140319357108658182),(729,633900261816956547207403905144),(731,15053110685878018891839),(732,136904097587350),(735,140204712976574),(737,4501496501875354517541),(738,9371756706103365918772),(740,68010194902612203172790417),(744,16980582584),(745,16980582646),(746,923334141617086609),(747,1013430876330262673),(748,1040453574143000708),(749,1049447026616762533),(753,1044949475913834641),(754,15369609380),(757,101165338599560),(759,140204444156073),(761,140204444524769),(762,123709890871459),(763,120407261945996),(764,495453140528185385),(765,8052379075887457743594241323638805),(766,495453140528439343),(767,9187550532977523703905),(769,7674552683927042113669),(770,623988277693590468266422411404),(771,31435318328795581733175303),(774,1071984270166769830),(776,563007134804615245),(777,8560226107787792687271),(783,137455463973027),(785,15504023716),(791,139102583545977),(796,5192925808246298729413015441449129),(801,8389492795),(804,2576175536713622981926657091674158),(807,499956188252192790),(808,1783494178089844768),(809,779210707002597512),(814,1639370194458083372),(815,1639378441399271468),(818,1135006072613240864),(822,1121527164602982598),(824,1135037413527748780),(828,1648378493358686254),(829,1648386740299874350),(837,84122774085648),(839,1144045712428351662),(841,101165808427024),(842,17114833101),(844,140203236565127),(847,572013784035156009),(850,42540407606810523455983845499615354921),(854,9408979023552426246306),(855,9408961001457939103841),(872,136903627538484),(880,140199813120052),(881,14430036105),(882,69825498259473),(884,70126220505421030842097726),(888,1153060607593316540),(892,1769972931901112364),(894,8560253110688288637014),(897,562979093835259945),(899,553991138517237782),(900,1144052860663341242),(902,9187519004479382159494),(903,140204444541154),(906,68727664525357),(909,1044961019712307332),(910,76473745677187069708615848),(911,1679539),(917,1010196854899879905402200621122),(921,15089828501747556081668),(928,1153061708849963198),(929,9408979010358152020125),(930,1071986469257216049),(943,1751936540138848260),(944,9298280511169976664088),(945,1769950938648330244),(946,1135030266031128732),(947,69825297104947),(948,1751958533056086060),(949,1823994134176776196),(950,1842008532686258180),(951,945855437886111891),(952,454892702174257172),(953,299612623073600807260307791879),(954,3252489),(955,309512818435974972918718758944),(956,3318025),(957,3350793),(958,135255434215631),(959,3154378774),(960,3350799),(962,14765662345),(963,140204712566957),(964,3318037),(965,3252503),(966,262473816140686350512724017158),(967,3350807),(968,3318043),(970,3350817),(972,3252517),(975,3252519),(976,262469887131781605218419154966),(978,1769972931565568044),(979,14352044320389790793794),(980,1783483730447679532),(981,14499618272979467206722),(982,1819512527466643500),(983,1842030525603495980),(986,140204713124047),(987,8389091360),(988,127558449938628),(990,14499438108649850052614),(991,68726724976693),(992,3318085),(995,3252551),(996,3318087),(998,14794766178158820032578),(999,14942340130748496445506),(1000,14610298737421724516418),(1001,20771337609744264790676011981352566816),(1002,1837518131762454546),(1003,396345906414428165),(1004,950348592085876873),(1005,9298194966416557285481),(1006,1044962121035686024),(1007,32988100501521),(1008,68916667739741308687400985),(1010,1108013067185733795),(1011,127558852304982),(1012,7895909108658213396501),(1013,1139528365549494324),(1015,16711999713),(1017,3318111),(1018,68726255165481),(1020,80273342496875),(1021,9076816019291618295955),(1024,9298122853297181597721),(1025,756685010740740136),(1027,1026900988382969956),(1028,1134987379439861884),(1029,1143994578694602878),(1030,963850593599782998),(1031,1035908187637710950),(1032,684627416702812184),(1033,1008886589873487968),(1036,8523825262),(1037,657604719426961424),(1040,31435797894589808457883654),(1041,4686036000755170132021),(1051,77380587633821038034722840),(1055,906210194384796718875747663942),(1056,1013431426019033128),(1066,17114833145),(1070,140204713124024),(1071,127008693756039),(1077,70126220825214540153864254),(1081,1044954973471834245),(1083,53330340872217),(1085,68722228437009),(1086,1031432077814243388),(1088,810733703357505628),(1089,127008022667411),(1091,1819512527802212369),(1093,10939768893),(1094,17114603677),(1095,16980386007),(1096,36573253062146760005353497),(1097,140202833838287),(1098,16711950551),(1099,4612140932571314167849),(1100,269902968640626434001976442908),(1101,544992186539229222),(1103,8523726870),(1105,53330340814865),(1109,968327252507557920),(1115,7181320242),(1120,15503482966),(1126,140203236311206),(1130,140753461649553),(1131,138548934582325),(1133,2150098844208105591415719610859524),(1135,2150098844208105591415721020260358),(1137,15369633928),(1138,123709756670105),(1139,3246865670295267778565),(1140,15369773192),(1141,8412544059460740653206),(1143,1116972980930379896),(1145,1117012568181407864),(1147,8523125425466923597956),(1159,8302034753246813429788),(1165,139103321694361),(1170,139103590449316),(1175,68723436593188),(1177,8052334516393199116736534071681042),(1179,1783483730783322156),(1183,1049456374747553926),(1184,69827377741886),(1185,140754200477865),(1186,8523833382),(1188,140202162667727),(1189,6789217058628868055173),(1190,4612122919274195558432),(1191,396364601467912217),(1192,53881573171238),(1193,113260906021007),(1194,1071984270166614182),(1195,1153061708313116883),(1196,135254628819091),(1197,38388006936220543708807228),(1198,140200551669881),(1199,2056412),(1200,1148541615004549255),(1201,4161183766),(1202,103906600550417),(1203,279256163923714069),(1204,17114521753),(1205,69827377725500),(1206,10847144909993683369990),(1207,84122774044758),(1208,1720453),(1210,1117016417478754424),(1211,8191210155471317213326),(1212,495453140528439366),(1213,17181909176),(1214,13540387581146570522690),(1215,140752589668572),(1216,140204712886460),(1217,16711999672),(1218,833250051756556328),(1220,9445881510652762488994),(1221,140204713124072),(1222,139103053660256),(1223,139103590695108),(1224,436896994758434824),(1225,127008023134358),(1226,1144032512986611838),(1227,968383332164452484),(1228,15101214925),(1229,1121523864993964185),(1230,34088081891345),(1231,17114521807),(1232,8523825246),(1233,140754199945385),(1234,139103322128580),(1235,121509860581509),(1236,8486529217774857560160),(1237,7010469897823791005838),(1238,135802304004277),(1239,8191061518541202309262),(1240,140752589652128),(1241,3557064724),(1242,122406174444905658178387972),(1243,1139548159443697773),(1244,140752589668557),(1245,139099093835929),(1246,262470492037476332793191841836),(1247,103366442524819),(1248,1802455),(1249,8389042212),(1250,1153061709319733421),(1251,436896995362414609),(1252,7896039713597162946600),(1253,140203236532443),(1254,16980263069),(1255,15369732229),(1256,127557107761288),(1257,127557241962632),(1258,1679517),(1259,563003283896442905),(1260,549710361891454554085834170406),(1261,115457244766268),(1263,1013396238090027144),(1264,4612122919274195165209),(1265,69825498669118),(1266,9335052421375286984858),(1267,68722496839697),(1269,8781663611061588770958),(1270,8264974595073636040744),(1271,274854729019115366590001463342),(1272,69822142816288),(1273,4464548966684451979286),(1274,563017030140600349),(1275,4026966036),(1276,454896551270359060),(1277,3557007385),(1278,29140078297108),(1279,981893583572369541),(1280,68725852823612),(1281,127557107744904),(1282,15570935944),(1283,87971199107217),(1284,1148553160883421371),(1285,127556502822921),(1286,4464548966684451815431),(1287,8523235366),(1288,95668719894569),(1289,68723637919776),(1290,68725651243059),(1291,3984965149814423953453),(1292,8265109703064537825376),(1293,12818202662),(1294,4161183782),(1295,572014334193623081),(1296,139104060448956),(1297,1013431976714690720),(1298,34087612162065),(1299,1139514621721690274),(1300,68727664812061),(1301,4026966052),(1302,69827377455136),(1303,554002134774620196),(1304,7315234848),(1305,139102919516317),(1306,136904701288617),(1307,9371945884229978734734),(1308,9408974493560760926310),(1309,8523259942),(1310,114362498031749),(1311,77380034150470326601253037),(1312,77380550686333686760734924),(1313,101716705206406),(1314,1148555905367113890),(1315,68723033899040),(1316,572010484829044761),(1317,140754200355045),(1318,1121523314164293758),(1319,1876187),(1320,1787965337157812228),(1321,9408839379524223475862),(1322,3246811622151467221009),(1323,468430992873742368),(1324,563017029805252677),(1325,16912310364),(1326,57181517258799),(1327,4612172464368527114300),(1328,851279847053607069),(1329,21104030009139818081447655068085469228),(1330,1605779),(1331,141303955308668),(1334,101167217918125),(1336,8117414157133615865989),(1337,140203236565158),(1338,1148553160883396798),(1339,262463237117301404836852572166),(1340,396339309344661511),(1343,3557081110),(1344,1720413),(1345,141304224751742),(1347,16980385952),(1348,396364600662450198),(1349,990895282853224595),(1350,9371909852130196578344),(1351,62870636653085369849487502),(1352,563000534983155732),(1353,97867072192659),(1354,140754200363223),(1360,1121531562716111001),(1362,135254830145686),(1363,9408974512256620175567),(1364,32988100558865),(1365,553994437119369286),(1366,1121531562716209305),(1368,16980385945),(1369,1144038015242321948),(1370,1761476),(1371,68722698199065),(1374,33249297426088779860983830),(1375,7674638264415596716168),(1376,1121523316177813670),(1377,8117414164280642871441),(1380,127008694296791),(1381,3800425643784830001177),(1382,932341890627543180),(1384,314470321470415540720478142508),(1388,423386198426673174),(1390,9445872513895646904477),(1391,1153060609605869629),(1392,1153045214564835488),(1393,101165808427141),(1395,1013431975908999325),(1398,9076843046387410083975),(1400,124806919266468),(1402,127558852305022),(1403,1148541614467629206),(1407,9482639885311252045960),(1408,1121523862712123545),(1409,1071978770998018193),(1411,127008694124680),(1412,16980386002),(1414,69827377872958),(1415,127008693616775),(1416,77380661402821425928437922),(1417,77380661402821424854696098),(1418,136904768676024),(1419,16711950520),(1420,1148555906038276252),(1421,101167217803411),(1422,396364597642207239),(1424,123708347064456),(1426,98966516506685),(1428,544994935452770340),(1429,120957151789188),(1430,262474118076930293647676858374),(1436,1787965337627713540),(1438,60480052568105),(1439,1819512527466668073),(1440,140754468741342),(1441,423386749323231254),(1442,118209647976595),(1444,5838979091),(1445,4160954387),(1446,990880989202030742),(1447,34087612129297),(1448,314468809833471633322033012780),(1449,77078171589914098054824056),(1450,396364600662540313),(1453,307041168527758110209454997532),(1454,19949194611137382822494212),(1455,8523218976),(1456,16980304029),(1458,468430992672604201),(1459,468430992873930793),(1460,9445881522749269713084),(1461,16980263117),(1462,1117015317564457080),(1463,14942159953224739758086),(1464,8523227183),(1465,47832111587335),(1466,1144034165945630846),(1467,7674638256169058181253),(1470,14899929223),(1471,468430992873914404),(1472,16912310332),(1474,135254360342663),(1475,9408654726442077364369),(1476,118211393142934),(1477,9408947493957323702462),(1478,8389361723),(1479,9408965508355497582782),(1480,9150553446643296927864),(1481,69827176046639),(1482,76170591772475986719899784),(1484,37480722203628425615786028),(1485,1148554258850832504),(1487,8523395679379461947524),(1490,8523849822),(1491,2576128491365168170659189658861612),(1492,127008492937426),(1493,12027628455864977121286),(1495,572014334193483817),(1496,3288719382),(1498,1116991674373054614),(1501,1035953266741813289),(1502,69822209974304),(1503,127008492937366),(1504,436900847076179993),(1505,468430992672219143),(1508,31435871780665638412476448),(1509,8523317280),(1512,486445941273698372),(1520,8523595835),(1522,463926291520200745),(1523,1761373),(1524,468430992873545735),(1525,14765711556),(1526,1044943978355630216),(1527,12684083232),(1528,4686022487208985485344),(1530,1071978770998018190),(1532,108312969494662),(1533,6789217068525882196125),(1534,1026940575633997924),(1535,56631627472937),(1537,1720525),(1538,15503966423),(1539,572024229395554366),(1540,127008023117960),(1541,136354073288824),(1542,1116968032187777040),(1548,633902378211985201893505482950),(1549,9445881518899099697314),(1551,140204444549335),(1552,69827377766429),(1553,77380587633858430155210914),(1554,2072805),(1555,17614360195764928003663795611616092181),(1557,1121523315976626344),(1558,563003286044213277),(1560,55528894308372),(1561,70126220933327874010955926),(1562,68723637747741),(1563,1761413),(1564,135254360342735),(1565,127556637565063),(1566,15436906723),(1567,127557309087877),(1568,16712122552),(1569,16711868600),(1570,1121523316177952936),(1571,15638126791),(1572,16980304077),(1573,17181909238),(1574,2150190453584290749503065928286212),(1575,69827377872990),(1576,123709689569415),(1577,4464575992129231691817),(1579,936844940499099788),(1582,17114800360),(1585,70126220726137000102527111),(1587,9297987763452249145468),(1589,6912622639),(1591,17614360195764927892965315670062546948),(1592,262463237744553761984097738756),(1593,9408902454662783434928),(1595,32988368994321),(1596,140202431144134),(1597,14905541226988338266156),(1598,1148553160413692102),(1599,68725651431484),(1600,178128199131145),(1601,68727664902197),(1602,108313439436965),(1604,140752589545625),(1605,8523259926),(1607,1035950524204638342),(1608,756688860172288040),(1609,17181909223),(1611,53330475188253),(1614,1044961022799061125),(1615,828750302635237509),(1616,140204444549304),(1619,6198795142532256833576),(1621,1819524075560099884),(1622,101165808427143),(1624,62870636653085369849487496),(1625,14765744324),(1627,135254360244374),(1629,1121527164602982497),(1631,477438192128532521),(1633,1153051262550024368),(1634,4612122917624928198688),(1635,68725651120160),(1636,140752589668512),(1637,56631627259945),(1638,1044962121103302792),(1639,14765670533),(1640,105009870503965),(1641,3579082729849251667993),(1642,887312493034512518),(1643,3246865665347264126998),(1644,3579064696205866115094),(1645,436897544044462100),(1646,140754602934447),(1647,1802373),(1648,8818588628804915822788),(1649,139103322226908),(1651,7563957791726800871560),(1652,10268885137),(1654,32039854985043497856811012),(1655,1148545463832297679),(1657,1153061707440578750),(1658,1148545463832068262),(1659,68723033915428),(1661,140202833739929),(1662,69827377725469),(1663,454892702778236933),(1664,1876178),(1668,136904768757944),(1671,34088417493021),(1672,981897982155882520),(1674,1044962121572974728),(1675,140754602811582),(1676,1139548160517439645),(1677,1148557008704381135),(1678,562979093835128857),(1679,87971199107081),(1680,2089209),(1681,140204444549345),(1682,29140413816852),(1683,136904097587335),(1685,77077323039681759478710324),(1687,136904768757975),(1688,1139537160501665897),(1690,17114800359),(1692,53330475130909),(1693,222108462866476),(1694,16980566241),(1695,1153060609539768545),(1696,423386749323427862),(1699,69825901010985),(1701,69827377766487),(1702,8449491560009442959410),(1703,2150173131189928839054456693186604),(1705,1876183),(1706,123709958095008),(1707,34088887230489),(1708,15101255815),(1709,1876188),(1711,1135026966690889852),(1713,4464548966684787662880),(1714,8523317296),(1716,9445804952206936891567),(1719,15503909014),(1720,563017029805056045),(1722,563000534513369133),(1723,138551150149807),(1724,396364601467748359),(1726,56628405936150),(1727,572025879535558743),(1730,121504558719036),(1734,4464503896599156670484),(1737,8301827550826086908040),(1739,116010826244260),(1740,1153058409375244441),(1741,396364600662237203),(1742,544983385345523720),(1749,5838782483),(1751,423386749323231257),(1753,1008890439305035872),(1754,1148557009912447198),(1755,1040445876421034153),(1756,32988368936977),(1757,999917325514907783),(1759,69826370846742),(1760,3763563672035219521540),(1761,2576128491667288936085707345477676),(1762,15235514564),(1763,1139537163991171100),(1764,127556637491333),(1765,252559716987521837668862312452),(1768,86321931624583),(1770,1071984268623061157),(1771,19948751844240868136501252),(1772,2028404386586195586886435954900998),(1773,136905774579814),(1774,1008926177124515936),(1775,262474421489161483201370275844),(1779,423388398658183190),(1780,262472305979671133941301526556),(1781,127557241979016),(1782,119687567288493311217205314),(1784,47832916992025),(1785,101167217918013),(1788,9408979010358152175778),(1789,56629010014249),(1790,140200551743650),(1791,544992182982221832),(1793,463926290513526825),(1794,3837138962656239230993),(1796,1112514464635592872),(1798,14765072517),(1799,69827377856604),(1801,982955826473932651420346269719),(1802,609138438975003871652138901529),(1804,5050909320894186727920939218616524),(1805,122604069830694),(1806,549493036447842323),(1807,51682952798227),(1808,1153061708313141311),(1809,95668787273879),(1811,56629009915926),(1814,68726725247029),(1815,4685909892270431715350),(1816,67623992074276),(1819,2028404387190916764624879892971526),(1821,10773132750418941878293),(1822,756690507694317608),(1823,38085258972469627871150124),(1824,722988418740655753939327975428),(1825,563000534983155748),(1827,572024229798355023),(1828,9408979010355736256674),(1830,88520954478620),(1831,88520953921552),(1834,756693258352263196),(1838,65894242622850078675615876),(1840,14315123785353289572356),(1841,1153052361591488681),(1842,981897982155915292),(1844,55528894382125),(1846,1324114371378741267),(1848,9445746397716005118112),(1849,69827176136751),(1850,1117016417612955768),(1852,1116976830361927800),(1853,9076843046387410395302),(1855,396364598112100372),(1856,1044949476048052359),(1858,1148554259388268664),(1863,6789217066326187851933),(1864,1008885487810912285),(1865,139104932921528),(1866,139104932528297),(1868,4464566955791106752548),(1869,3800452665933491200022),(1872,572007186361409558),(1873,123709689569413),(1874,9408956494009484279928),(1875,1148557008704020642),(1876,8560325195776425787526),(1877,69822545518633),(1878,1143998428126150782),(1879,126455716831366),(1883,9150598490336890814584),(1884,136904298537113),(1887,2150190453584585906418744278794244),(1889,9445881522747994292381),(1892,53330475188249),(1895,486445391383273513),(1898,15503843494),(1899,1121497474365390900),(1900,1769987775509184518),(1905,1071984270166843558),(1906,1076487319165960318),(1908,1153061706232332450),(1909,936844940499099784),(1911,9445795942808659026095),(1913,1008892084880678937),(1914,1044962120431427623),(1915,140752589652175),(1916,3579091737048439324689),(1917,262463237855265752722788368388),(1919,9408843893572164190248),(1921,3247018792682598375431),(1925,87971199107205),(1927,136904298971296),(1934,396332711805108244),(1935,238718270792957957),(1937,85772108308513),(1940,1117019159478968419),(1941,16980582631),(1946,123709823770784),(1947,8214593793222412480128112081969173),(1948,9371981942711529709673),(1949,8486529193585601749044),(1950,8486529178192438960152),(1951,1035953269560516713),(1952,124809201172684),(1953,1153060608063275196),(1955,69825498636313),(1956,3247018787734326247443),(1958,1139532215585407016),(1959,16979828883),(1964,141304223744096),(1965,8191286718314249896081),(1966,1139547059999326328),(1968,28715272128123324644622344),(1972,32989308690452),(1973,69824827269145),(1976,55529364168745),(1977,1033125766064871882756),(1978,9335043388883439165585),(1980,1802459),(1983,16980336836),(1985,3579064714899174432793),(1986,792726454291169416),(1987,887268507200053349),(1988,15503483006),(1989,463918593932075033),(1990,9371986440818833801342),(1995,77380587633794102684196905),(1996,139104932405401),(2011,1819512526325678109),(2012,120957152002201)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2727481 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25fa10cc2191009 0x2a2419744658ea6 0xf861f084d88a1b 0x18e41f28ad9065d) (w 0x2202298c75b0aba 0x25fc326c5270a96 0xcf4083839d0a62 0x1c2c3708ed711a6)) (q (w 0x20f42c986df03e2 0xab2288c75b0a22 0x121c52042ad85ee 0x144444a88c285ef) (w 0x1b2c64e80bc8a23 0x19be2828bc08a63 0x1b842e246eb8aca 0x230c36f8511118a))) (q (q (w 0x167a0f8c1f10da2 0x325a288c1ad0a66 0x19ac35345c5873a 0x1b46518819e8cd7) (w 0x1b8642d8b251aad 0x70c33282e9103d 0x334a332c1a1037a 0x149c44047a38a66)) (q (w 0x20f23f1cae70b5e 0x1f8c0e081bd0dc2 0x1fac46889410aba 0x1b8616081f1119e) (w 0x14cc1b987770b3d 0x1f8e0128dde8eef 0x14bc2cb84490e25 0x1fc61cd87688e27)))) (q (q (q (w 0x2322402c2151199 0x85410e83e5119a 0x945ae8dab1b36 0x230c09881071b1a) (w 0x20f40d981d714f2 0x22fc46588d3053a 0x229c46288cf082e 0x352c461413183e2)) (q (w 0x231409881d78582 0x2342098c25311a2 0x75e462825303ae 0xb060eb829d11a5) (w 0x234c0988237045d 0x2344462883d03ae 0x7c446784db0fd6 0x20f40d988c4905b))) (q (q (w 0x2d7413b8e1e909b 0x4b40948025008e 0x41c4168533109a 0x8dc20b88bf107a) (w 0x23440eb88d30262 0x7c446784db0fd6 0x6b43bb4277918a 0x9de1608276882f)) (q (w 0x2f9c129822f11a1 0x75c4698131046e 0x20f446282771186 0x17e13b88c300be) (w 0xe7402f84b30dc1 0x75e14e88d30263 0xe7410e861b13b1 0x94e710805e845f))))) (q (q (q (q (w 0x1c2c2c086650355 0x234c3a9842f00be 0x6ae02f88a70262 0x15e43a988791625) (w 0x8d213bc6db00be 0x7ec132826d00ae 0xe020fdc2f50c6a 0x231c79d897907ca)) (q (w 0xd04467827703f6 0x19cc0d581f103ae 0x1b6c02f85790d0a 0xf5469541fb9192) (w 0x12cc31f8ce112fe 0x6ac34181fb0ade 0x207a0fdc05f0ea6 0x398c46a82db133a))) (q (q (w 0x94c0d581d7107a 0x7ee0fd805f0ea6 0x193c5aa42538756 0x141c08388d1161a) (w 0x7c446788c30fd6 0x7ec469839d04a6 0x75e0eb883d1192 0x4c446985810065)) (q (w 0x17c43c81ab03ae 0x17e4a58b2a8067 0x199c39683510d51 0x6ae2be8e708263) (w 0xb7c2d285a30261 0x272c33e8d1b02c6 0x4c637f88850b7e 0x58e29e854d05bd)))) (q (q (q (w 0xb7a0ebc44b14b1 0x1cda0f8c5730afa 0x7ee1ce821d128a 0x33b2129c0ff18dd) (w 0xe841a7402f805e 0x16da13bc6fb060a 0xa761a687310f5e 0x4e409d808b067d)) (q (w 0x2d241cd84528583 0x1e6c3cc878901ea 0xdd20fac02d03ea 0x3f44b1434d941a) (w 0xdd62c48b5286a3 0x14921c0cb190065 0x297416243a18aea 0xe8c15e86770442))) (q (q (w 0x160c0a78996857b 0xaec75f42c58e0a 0xaee17f89630662 0x2e36d85830015) (w 0x28521d5c3f50825 0x10be68e83790a66 0x112e2168ded1df1 0x6560cc848d0329)) (q (w 0x19c2229c3031c39 0xfdc61f448d88c2 0x9f433845258c4e 0xc5614d83148a7b) (w 0x14e22a6c0c710a1 0xc447e4539888e 0x162601888f88adf 0x14022d1c03111f5)))))) (q (q (q (q (q (w 0x32045bf407180e2 0x14bc53145019652 0x19963598c828b4b 0x1cb2370c27b1225) (w 0x46c1ff45518aa2 0x1cb61b887ae87ff 0xca332c6650621 0x1b2c4c94799847e)) (q (w 0x207e0d78a468fd7 0x1a9a103c4c5040d 0x290c116853d8a7a 0x20f64d38cce905b) (w 0xff633f83fd0c19 0x337c365877d134d 0x1a5c20d484d92e2 0x2b04386805710b7))) (q (q (w 0x28043bb48798b7a 0x34541ed89948eef 0x2dd243fcd6f0c56 0x122c2698c030a32) (w 0xfdc43f82550c1a 0x18ac3768c050986 0x7340cd487f8daa 0x134c2a185190a76)) (q (w 0x36da0a9c4c702a6 0xd1477283d508ae 0x954306848f02a6 0xe54044807f1016) (w 0x241c429808f1be2 0x28d40198aa110fe 0x5ec36a862b0dda 0x1fc044880b098e)))) (q (q (q (w 0x207c17c883282f7 0x4526826705b6 0x156449e88530066 0x2a8451a887f120e) (w 0x66e0bd86d50c56 0x2e45ba839502a5 0x74c24e84b71be2 0x540cd89d10836)) (q (w 0x2a8443f890710a6 0x28d401986d50c56 0x1a8463140b982f6 0x106c20c83db11ee) (w 0xf6c350841c82a7 0xfec52688f704ce 0x445280b902a6 0x2e60bd862b1926))) (q (q (w 0x54e0f48247061d 0x131c45e803305fe 0x66e157867082f7 0x2dd43fd86010d4d) (w 0x20ca0e9c41b07e6 0x24540d984b71552 0x2adc43846018b4e 0xfcc16d8b750a86)) (q (w 0x66c300841b03a6 0x300c1ae8721127a 0x2ab418588530646 0x22f41a284c702f6) (w 0x431189210172 0x5ee64986d50c56 0x24540d98991047d 0x19c55688530fde))))) (q (q (q (q (w 0x18ac05c88bd02f6 0x5ee00086230daa 0x8b42a185551f19 0x1c840bd8d77071e) (w 0x324c05c8345002a 0x5ee1858322802b 0x22f431181531241 0xcc17f84c70172)) (q (w 0x56000801502f6 0x54e04180791015 0x124c48a80fb0a21 0x3dfc49e85a70337) (w 0x269c22b887116ea 0xfec1f988f709b2 0x74e452841d0832 0x12745ba819b0421))) (q (q (w 0x2a0c0cdc5a7127a 0x23dc1fd841b07aa 0x5464981d307b6 0x2dd2108c62b114a) (w 0x106c1ea849d1ef2 0x74c1ed88f707f6 0x18ac45280151926 0x174c0cd41d38422)) (q (w 0x324c20784d908ae 0xc8a0cdc1d30daa 0xcf40d7821192ca 0x135404386cf10a6) (w 0x420983fb1016 0x22f436a862b0dda 0x74c0a988330172 0x8420cdc19b002a)))) (q (q (q (w 0x2e419e88bd0002 0x18ac57686cd0dda 0x54c41981af0daa 0xf6c405807d10a6) (w 0x560e980150336 0x5205cc55f1bcd 0x269c1f041539a6a 0xdb44fb419b8026)) (q (w 0x84622a841a83a7 0x98a116c4190c1a 0x352c00a4263856a 0x1554688438f9a6a) (w 0x17644088585068a 0x20d41ff83fd107a 0x1bcc51d8a29042a 0x210c2618d35002a))) (q (q (w 0xcc41c862d071e 0x3cac3b043e1866e 0xf8619d823707c2 0xf84249c7ef1089) (w 0xb43b543e18676 0xc447348d3b0216 0x28741988dab061e 0x260a288c2ff000a)) (q (w 0x85461943e187c2 0x169e6458a3b01fa 0x176669a839d0029 0xcc07bc2ff01ed) (w 0x176424986d5155a 0x176631283e1115e 0x17641b68aad0065 0x124e24986d50c4a))))))) (q (q (q (q (q (q (w 0x124e2498f2b0dc1 0x124a2ecc36d01ed 0xce44c144938fde 0x18b63398d7e8c03) (w 0xfcc76a8e811059 0x2e2240fc67f093a 0xa946fe482d822a 0xe3e1c784929073)) (q (w 0xe742ec483d9086 0x20f436a8aac90ff 0x18861c788fb0c42 0xcc387887f0029) (w 0x22b447d85bd0c42 0xca310c3e1071e 0x188441e86010fea 0x52300c3e1115a))) (q (q (w 0x124c1ca839d0d5e 0x28bc64146218c4a 0xe3e1c786008d5f 0x388a300c7eb1855) (w 0xd6417d8a430a7a 0x344433f83fd094a 0x20d440a8c03040e 0x543798a290506)) (q (w 0x20ec69a86ed0986 0x1c2c1f086d51336 0x1884312838f0926 0x36140b9470f8b82) (w 0x2845cf80d1031a 0x4542b683890962 0x207442c83fd0182 0x28ec2ec82151076)))) (q (q (q (w 0x325c312838f001a 0xb6c1db81b50342 0xcc1b68493076a 0x541f086210e1e) (w 0x1a441ef40d19a6a 0x16f465d8a4b0182 0x176410a88b107fa 0xf844cd80331476)) (q (w 0x1884312838f0926 0x3114423418d81a2 0x3441c783e1031a 0x1c746af40d182a6) (w 0x292c43c84870772 0xf8436a85bd1976 0x63631580d10926 0xe260688f2b123d))) (q (q (w 0x6361c48a4f031a 0x357a1c4c55710c1 0x21bc10389d5103e 0x18ac37685c10096) (w 0xcc0f482ff0daa 0x22ec0c68851018e 0x12e06883e11e56 0x31e31588790cd9)) (q (w 0x57a068cea3187d 0x57e253849b18a2 0x6361fd8aed0831 0x18ac25486971c31) (w 0xf860098e5c871f 0x20c0e6848f146d 0x20320e6c04b023e 0x1a040e688091a96))))) (q (q (q (q (w 0x47c08e862b0bfe 0x218a08ec0150096 0x4740e6c6e119fa 0xe3c20e83e10aaa) (w 0x3cac3a780150b22 0x133c0c6870d07e6 0x1b2c26284c3098e 0x1b543158c93146a)) (q (w 0x292457a411d8a4e 0xf941e58813101a 0x14147178152871f 0x28d43f080fd0096) (w 0x25ac0a943fd8096 0x123e370886306e6 0x150c28f842b07fa 0xf641c7801d0a82))) (q (q (w 0xfdc1fd84d507aa 0x18ac02583e507e6 0xff608e89710a4e 0x149c2a08543091d) (w 0x742e98318891f 0x29941ea86d5091e 0x5ec6ea8c848927 0x25ac1ae849d0cfe)) (q (w 0x1b8451a862b02a6 0x149c249855714ca 0x29941ea848f003a 0x22b408c86008927) (w 0xf6451a804b047e 0x38f445d44a794ca 0x6cc0ea8152899f 0x129c02585050a4e)))) (q (q (q (w 0xd1c0a944938926 0x3452253c62b0096 0x15428c860d0422 0x200c3008c0505f6) (w 0x12c063823f115a 0x1b544b88c93146a 0xff408e84a70c56 0x31e01987ef0926)) (q (w 0x115c108c49d0031 0x129e76a801885f7 0x104c20d83d500ae 0x204c247862b05f6) (w 0x25c41fe8493018e 0x31e3f78033023a 0x1d3c00a839d169d 0x18ac61d804b104e))) (q (q (w 0x25c41e483fb115e 0xd1464984c51966 0x8b208eca351112 0x129a116c05500c2) (w 0x183c36584d107aa 0xbee315811d0daa 0x15c20d89d10421 0x47608e862b05f6)) (q (w 0x204c108c6cb12e1 0xd1451a811d0e1a 0x337c1a2881307f6 0x131422a8608823b) (w 0x1b5426984d90d96 0x96c0a942fb8c56 0x8fa12dc8ad02a7 0x28d4025825b02a6)))))) (q (q (q (q (q (w 0x15c300860d0ce6 0xbec18d841b00aa 0x15e08e862b146a 0xd1402b83cf0e19) (w 0xe3a02bca3519be 0x337c02b83f707f6 0x18ac3f780c7068a 0x218202bc0330096)) (q (w 0xa8c05540c786e6 0xf82055c0d3019a 0x308443040cd8032 0x149c0e68347120a) (w 0x3cac025820709a6 0x96200acd35002a 0xfdc00a411d834a 0x216a0a9c4cd0c56))) (q (q (w 0x54c273860f04aa 0xc34025811f067a 0x1b543768c9300ae 0x25c20a9c01d0c56) (w 0xfec1c78013098a 0x12c315815307ee 0x9546e488f6839b 0x7343f2860f0456)) (q (w 0x12c08f8153067a 0x1b543768057061a 0x54e36a877d0c56 0x183420d82550679) (w 0xc3408f848b08fe 0x18ac376804b00ae 0x73636a83f709ee 0x13dc0e685851e81)))) (q (q (q (w 0x73636586d507ee 0x1b2c31580151e81 0x184a00ac153039a 0xcf41f98ed5093a) (w 0x15c186804b023e 0x5431586d50dda 0x1bb20a9cc03002b 0x9540c441cd867a)) (q (w 0x131c601418986f6 0x954044860f071e 0x6241ea818d0096 0x1b5431580151306) (w 0x5431583d51406 0x543658152802b 0x47c36a81cc802b 0x18ac02b830d0096))) (q (q (w 0x13ba00ac7ef002a 0x85467a404b9b82 0x27dc2fd87a880af 0x54e17f80050e06) (w 0xca0c4c6411a45 0x56c188418d866e 0xdcc17f825912d6 0x1d6c31e8d3e839b)) (q (w 0x9f43388cc2847f 0x98407c425b8596 0x98625986ab08ba 0x23a4130825b0d1d) (w 0x323c242899900fe 0x1b9c54a86390d82 0x62400a8b17047e 0x20d211fc75b0c7a))))) (q (q (q (q (w 0x15242a5827b04b2 0x3c3c25981a10b5a 0x96e11f8eb90eb6 0x62412d8eb910a5) (w 0x98632080f884b7 0x14ec2a482f716e9 0x1d6c2598b2112fe 0x9841ea83d90c82)) (q (w 0x2c6a130c189047e 0x152c1a242a3866e 0x41c2dc89068597 0x21c4077812701fa) (w 0x415180330596 0x1fc419880b035e 0x9840338089011e 0x49e0c4825b047e))) (q (q (w 0x19320c4c39d1425 0x49c3ad897f1346 0x1d5c5a04127847e 0x8fc2c981270dc2) (w 0x8fe1cb87f0824f 0x134a130c3db1d51 0x11ec01942a38a82 0x376432b87d085f7)) (q (w 0x3ac0798d7914a2 0x27dc38c86b10dea 0xbfc1bc8d750e2e 0x1c5c2358aaa866f) (w 0x337a1a3c379066e 0x130c4a4837b934e 0xf862c78efe871f 0x3d6a18fc31f0065)))) (q (q (q (w 0x2dbc3d643fd8b1e 0x11761f8882c88ab 0x2df427c81191005 0x32445a64485986e) (w 0x13e2245c87519be 0x2a2c401448f8232 0x1b44655449394e2 0x7044208d54894f)) (q (w 0xf1c2b644cd915e 0x22bc266857509cf 0x100c0bb8978899b 0xb4a0bbc3e5080a) (w 0x1d4427a42d38c4e 0x2b342b64403917a 0x1a146b4873e880b 0x16462c68c1a8a3f))) (q (q (w 0x200a2fdc4c31805 0xf5461b8b8514ca 0x21622ffc6d70986 0x14144f0860193aa) (w 0xa445884613915a 0x355c1ca8d3b0e9e 0x1f3c4ea8859099e 0x157454685630da6)) (q (w 0x6cc2828cc50c26 0x22b443a88b51152 0x17fe45d84430bfe 0x216464b874f0475) (w 0x2ab42ed84d90aaa 0xc845368df30d82 0x261423d871f1806 0xcc36f85ff1076)))))))) (q (q (q (q (q (q (q (w 0x14cc0778a9088f7 0x14722edc36d0c02 0x136426387d908ae 0x20ec1ea88751806) (w 0x11ee45d847b0bb6 0x147668b87410ad9 0x14642edc58b0ad9 0xe1406f87fa8bff)) (q (w 0x16e4693851b1006 0x30f42ff86d710ea 0x2ad44e08d5307b6 0x22f206fc47b002a) (w 0x34842dcc55d174a 0xc2e18580328bff 0x22ea300c36d12d5 0x17c0a045ff8bfe))) (q (q (w 0x6cc41d8985195a 0xcc36f88750342 0x184e294859880bf 0x127445e862d0921) (w 0x15b405a83f51a42 0x337c10383451006 0x37c45685ff08f6 0x22ec29988590a4e)) (q (w 0xf430280ca8923 0x124c18688031c1a 0x68402f825709b2 0x6b442c85ff1ba2) (w 0x6d440e81b31076 0x26bc65380ca80bf 0x32e04f816b0542 0x52440180811729)))) (q (q (q (w 0x164c04f80cb02e2 0x17c0d688591ba2 0x6cc41d85ff0166 0x17e0da881d0342) (w 0xa3c34682f105b1 0x22f402f8dfd12ee 0x124443a836d12d6 0x17fc6e882330166)) (q (w 0x20ec0d688591176 0x6d440e81a10366 0x327c648405f802a 0x1b7c02f89850276) (w 0x20ec0da881d0342 0x81c2b6405f8366 0x6b442c805f0197 0x195c38c405f88f6))) (q (q (w 0x18ec41c8d1682d7 0x22f4341874f093a 0x4ec01b8c908467 0xde01989850282) (w 0xe5412bc74f1a2d 0xdb44b5823285e3 0x1b7c43a8e55006e 0xbc46f8403782ae)) (q (w 0x20ec28281d5117a 0x22b423d80cb006e 0x17c45d849101be 0xaa40dd8acc80bf) (w 0x1024191881d053e 0xe0c1ca8dfd0d92 0x1a0c3a782570e7a 0x21d445a88a90da6))))) (q (q (q (q (w 0x754546866e83ab 0xdc41d805f0066 0x22b42ff847b0196 0xde24888bb01be) (w 0x1b4c3a78cd10a39 0x22f45468ba480bf 0xdc267885900be 0xde45d847b01be)) (q (w 0x2a3c04e80af1005 0x52c1c682a1055e 0x5cc0bc8f750292 0x28462b80a110ea) (w 0x276018893080bf 0x2860d280ef13f9 0xef464182931c61 0x357a057c3691462))) (q (q (w 0x35ba065ce6506e6 0x7dc0194173822e 0x7de19c803283ab 0xca119c3210065) (w 0xc9401942578646 0xaa619a80328543 0xca0fec1fd0065 0xdf401942af8612)) (q (w 0x816102803285e3 0xcf2104c2090065 0xc341a04309861a 0xc8e186833e8643) (w 0x84a105c30d0415 0xe1c0194213861a 0xcd65308032864b 0xca19cca6d0065)))) (q (q (q (w 0x2bc4019433d944e 0xd065a28032867f 0xca1bec7870065 0x3354019438397f6) (w 0xe364758032870f 0xca23dc76f0065 0xc3405e442b8856 0x12465c38032817b)) (q (w 0xca249cb010065 0x26b4019431d863a 0x17fe6fc80328a3b 0xca302ce490065) (w 0x26fc019435b86b6 0x189674780328c43 0xca315cd990065 0xf74019462d9d4e))) (q (q (w 0x18e6704803287bb 0x1562320cdf30065 0xc345da4559861a 0x19b64cd80328c9b) (w 0xdfa10dc21b0065 0xc34298437f861a 0x19be6cb80328a63 0xb022a6c54d0065)) (q (w 0x5ec01942c1861a 0x1a06186871a82f7 0x17a019c46f0065 0x3c478f405f861a) (w 0x11be3f48310861b 0xcde2998503066d 0xcdc2b183470b2d 0x140c29987170c96)))))) (q (q (q (q (q (w 0xd6a19bc379000a 0x95a1a3c3351586 0x1cb2178c2af05e2 0x39c7a4459786c6) (w 0x1a3e2c084648d1b 0x13fa348c88b076d 0x151c29d801d0232 0x25c421b46c99382)) (q (w 0xe7458646d18986 0x356436885491142 0x1b4445289c10d92 0x1b564cf86c91ab2) (w 0x206c0d1839d0d21 0x3442b88a51142 0x16c3688b030022 0x152436a867313d6))) (q (q (w 0x267c36489c10a96 0x16e1f8857709fe 0x2dd437980cb0e2d 0x4c6af83cb050e) (w 0x1b2402d80190bea 0x152429d85470a96 0x16e26189c10a4e 0x2262065c75301b9)) (q (w 0x3764b5819f1402 0x2d920d1c1bd0959 0x285a256c32d0d6e 0x160c39e44ff852e) (w 0x36122bbc6db0e0a 0x1b0c119469186ba 0x12b610e84ac8d93 0xf5c33186330bb9)))) (q (q (q (w 0x2b424b802a8cc7 0xf6c4b7402b85d6 0x209425b8ce90bc6 0x144c4218bcb036a) (w 0x2b669089070c76 0x241224bc6c109a9 0xe261b6836b0712 0x6424e83f50635)) (q (w 0x8242ee880d08c2 0x4d426c86cb098a 0xf6453286371a02 0x8261b6803a826b) (w 0x26f218dc44f0cb9 0x18cc439446197e2 0x21842a889048a27 0x15461ae836b06da))) (q (q (w 0x21822f9c5f3120d 0x15447b8463786d6 0x22b43ad8ecf0caa 0x96c47d801511fa) (w 0x1bb212dc903023e 0x7dc17d821b0c72 0x240c12d88851d72 0xbfc50785f28437)) (q (w 0x23f410e803f03ee 0x240c10d88ad002a 0x240a01fc9031d72 0x19044b5420d841a) (w 0x240c10686c30676 0x83610686c11502 0x23e4106836d0159 0x17ba106c903007e))))) (q (q (q (q (w 0x398210dc9030676 0x86c483425b847e 0x25bc09d420d841a 0x8347cc89048437) (w 0x7dc2e8420d9206 0x17be69089028aa3 0xba40dc803510c1 0x83445681bf104a)) (q (w 0x18e617481968be7 0x7da2f7c5ef120d 0xfc47c89030c72 0x6fc41281b910c2) (w 0x23e231cc20d115a 0x6fc412803f0dca 0x2174483820d115a 0x240c2f989050c72))) (q (q (w 0x87451d85ee807f 0x22b4481801511fa 0x1d3c019420d841a 0x4ec571896e8067) (w 0x240c10681f7007e 0xafc1618a1c807f 0xb0e1858a92841b 0xccc02783070219)) (q (w 0x87430d84ad141e 0xe743d484250f16 0x1efc0f4831a809f 0x1dda137c26f125e) (w 0x21646b185030ac6 0xc6e45688af099e 0x16a40ec87d911c5 0x17ce22b855a8bdf)))) (q (q (q (w 0x356c22b849d0199 0x34042d484c50bde 0x3d0433083de8bdf 0x127452783df8ab6) (w 0xf6420984570966 0x293c2ad46398c66 0xc418c84010772 0xee62c9863909b6)) (q (w 0x14242cf8a0b025d 0x1fa44308843034e 0x17bc1ec83b91aa6 0x16221dcc5270c66) (w 0x784140465d8a92 0x211418c84010c46 0x18e42f7891310c6 0x1aaa1dcc3b90cba))) (q (q (w 0xf2a064c5b50192 0x14c468045a98b52 0x16a4298c3d90112 0x18cc0ec83b911d2) (w 0x213a1dccd530c72 0x78443685ef0502 0xa0661283b91272 0xde407785271521)) (q (w 0xa0449289390b53 0x17bc1ec884f10da 0x125c62542818772 0x1a8a1dcc3d90eb6) (w 0xee418c86610eaa 0x3aa4200840b090e 0x18e46a98281002a 0x156a140c63307b2))))))) (q (q (q (q (q (q (w 0x1b2c03f866311d2 0x7fc6808c250d02 0x18cc1ec8281001e 0x620ffc3d909b2) (w 0xf34331807f13a6 0xd1436584c5017a 0xf640ec84d1139e 0x12740b042818c66)) (q (w 0x131c06680bd079a 0x2f631983d903b2 0x58600c849d0755 0x15542a180bd1a01) (w 0x144a05ec1ff0502 0xa042a180bd0a62 0x2f631983d903fe 0x3340b083dd086d))) (q (q (w 0x275468082070d96 0x2f4532863303b2 0x12cc1ef41ff87b2 0x10dc1e6841309a2) (w 0x18cc0ec83cb0862 0x7fe0ff83d914ca 0x5860b084a900b1 0x7fa108c21107b9)) (q (w 0x2f410883d902c2 0x33205eca4f0c66 0x2e2a066c4c7098a 0x7fe2c781618d7e) (w 0xcf2108c6730e89 0x1a9a140c7211dde 0x39c1b743ab8d0e 0x3c0c16443b99266)))) (q (q (q (w 0xc6c45c436f86de 0x6b445488bb006e 0x22ec29988af10b2 0x2b9a18dc59302ae) (w 0xf7e0de83dd8966 0x16ba205c4a7076d 0x7242eb44318386 0x25ac21a41c98a96)) (q (w 0x175c2da8527099e 0x128c0e481c30afe 0x16c45684590062 0x10d63a98cf28393) (w 0x25ac29a852d16a1 0xb9c1ca8435117a 0x133c0d48035076e 0x216423488a9116a))) (q (q (w 0x16c45684590062 0x288a0e4c1c9103a 0x7242a5857f037a 0xf72243c4e70393) (w 0xf760de84870aea 0x28b403781470045 0x102c1de879105ce 0x20ec40e85070d1a)) (q (w 0x142c28a81c10386 0x216422c88a9116a 0x16c4568031099e 0x11cc0b4402387ba) (w 0x1c5c205852d0f9e 0x133441d41478de6 0xf540a3850702d3 0x22d4011856d0886))))) (q (q (q (q (w 0x210422c85931152 0xc426788590392 0x12cc1ee805b115a 0x164c0d281688047) (w 0x8c1ee88590392 0x8c34788bc8047 0x27ca011c1c91082 0x158c2ce846b020e)) (q (w 0x8c45781b30a06 0x4b4024876c828f 0x10b408389f3004a 0xe946b184470a52) (w 0x140c22c88a9116a 0x51c01188af0366 0x22bc2818b1c8093 0x2a0438b41698046))) (q (q (w 0x1de414680748393 0x6cc2818d3b137a 0x37b43ba807485cf 0xb9c4f38cc70a5e) (w 0x5a413c877f1122 0x22a445a8025025a 0x136c18d84590a06 0x157c0a381b30062)) (q (w 0x41c01188af0092 0x27c2aa84048093 0xd6c2068491068e 0x149c7dc414790ea) (w 0x395443a81b51ac6 0x20ec01884db0636 0x5a601188af0092 0x3f41fe85d50ad9)))) (q (q (q (w 0x2c416c82151686 0x12440a383a70d0a 0x5a440e840d10ea 0x136c18d88591caa) (w 0x22f401880491076 0x22bc28184591a96 0x15547dc40b18046 0x26c566416990ea)) (q (w 0x165c63b409b8922 0x1edc21687af04f3 0x26c40e81b5051a 0x15b405b819d1922) (w 0x22d415983a702d2 0x157420688a910ea 0x165a05bc55f0ac6 0x34ec1db83bb05c2))) (q (q (w 0x6d414687cf085a 0xd6c0a38291103a 0x2c42b1855f016e 0xc6c45e88591caa) (w 0x22a443a88b51a96 0x1164281803109b6 0x12441d8023115e 0x1f3c1d680b88163)) (q (w 0x34ec01684950f52 0x270c4fb87d3072e 0x140c52382b7051a 0x2bc1b681b5076e) (w 0x22bc45488b5036a 0x2de22c80b10046 0x17e2aa84b100bd 0x294c6fe82ad151d)))))) (q (q (q (q (q (w 0x12943018c9107fa 0x17c2b683e10166 0x2c443a80b7103a 0x1034024883b0372) (w 0x149c245405f90b2 0x17c45e836d12d6 0x216405884590372 0xc418d80491076)) (q (w 0x12601188af09b6 0x22bc21789691075 0x22f402488ad0046 0x53c04c843c80bf) (w 0x15b42a185830e0a 0x21d44a489d5071e 0x12445686db0986 0x17e45e805f10b2))) (q (q (w 0x14a414b8a2d08c1 0x6cc73983bd0a5e 0x1bcc1b6896b1906 0x2c62b086128133) (w 0x22b205bc5850bb5 0x1c5a0a3c04917ce 0x17c379814706da 0x36ec1a08bf880bf)) (q (w 0xd7412b89a10aba 0x1b6c45e86f312d6 0x25c440141478d86 0x22b426181170222) (w 0x39540a3414f8092 0x81c2b6814f06b2 0x300c5408ab502ae 0x17c02488ad0986)))) (q (q (q (w 0x25ac4b488bc80bf 0x2a04385805f099e 0x17e02488ad0986 0x12445685551381) (w 0x2dc1c28484828f 0x1244568875028e 0x2dc2a189c0816f 0x30b205bc049115a)) (q (w 0x1bd42cf841708da 0x133c0a3c5330e2e 0x14240d980b710b2 0x22bc454805f1076) (w 0x20ea02fc70b0046 0x22bc45a845d047a 0x22f42ab88590046 0x17c45d8f4d133e))) (q (q (w 0x22b44e08049115a 0x80c45c40238092 0x16c45740498046 0x8c45c804901be) (w 0x22e43ad897e8093 0x2de6c2805f8046 0x6f4269815f0b5d 0x133c103854b068a)) (q (w 0x2de3858875016e 0x2dc01184031171 0x9ec2a4805e816f 0x17e01188b9016e) (w 0x36d416a86831e99 0xdc43a86d30e92 0x8c45c805f115e 0x1247a388ac816f))))) (q (q (q (q (w 0x1d5468782fa81bf 0x22f406f883b0476 0x22bc01b81ad016e 0x2de01188b900be) (w 0x37e2e986c11399 0x22bc01b80b710b2 0x17e01188b900be 0x22e47a388551179)) (q (w 0x12602488ad0046 0x22bc05bcd3d0ba5 0x20ec01188b90092 0x34e458488ae8093) (w 0x37c024885905f6 0x174c69086c10476 0x12601188b90eaa 0x12445d85b900bd))) (q (q (w 0xdc457805f0b02 0x8e01188b90092 0x28aa01bc35f1ed1 0x84439b40498526) (w 0x2fe42ef405f8776 0x2874026896281bf 0x53e3598d74809b 0x1f143ff867b0721)) (q (w 0x1e741cd86f882bf 0x1c06c896d12c6 0x15ac23a400785fe 0x3cf20b4c1d10cea) (w 0x14da0cec5e7017a 0x13ac72141d18fda 0x8461b68b8d1522 0x31ea11dc39d1045)))) (q (q (q (w 0x842148c3a30a2e 0xbfc6ba8a1d0736 0xa1e1fb82868423 0x6e40ca89531355) (w 0xb663aa8d3e832b 0x8dc31d83090ddd 0x1b7c01f82e18eaa 0x210c09a879885cf)) (q (w 0x2dc47c86df007e 0xe24237413585ce 0xfc74a818d05fe 0x4d401185570dbe) (w 0x1ca41ae80ac85cf 0x2dc47c87550d7a 0x8c3aa894305ce 0x7c423240ad826a))) (q (q (w 0x2fba09ac5490d2a 0x1df42b742e7873a 0x1c041e882df06ce 0x1ca437886550d7a) (w 0x6841738a211e86 0x152447d89b10462 0x2f409a89070eb2 0x32240b1838a826b)) (q (w 0x2e4c5de41638eb2 0x1f3c216840b0b2e 0x1bcc0da828d0162 0x9b6136802285cf) (w 0x23ba17dc8c111ed 0xd6a08bc111022e 0xc6e77584911962 0x1c6203dc07b0045))))))))) (q (q (q (q (q (q (q (q (w 0x8a1a3c3790a66 0x220c17d426984d2 0xe5c63842fb89b6 0xf9402b43798736) (w 0x5841ca8b550666 0x1b6433e81071c2a 0x98e1318a1c80af 0x24221c5c1e90d5d)) (q (w 0x2f44d4438f817a 0x162c2c28ddc8723 0x31241518384874b 0x11dc21242a38986) (w 0x1d9c1d6c819074f 0xadc46d43dd8d66 0xef402283b70142 0x3bc1b5812f0252))) (q (q (w 0x3b601680ec808b 0xff64b183e1809a 0x100e7918ef31089 0x101640a81b3104d) (w 0x102e0d781b51089 0x105e43681a5109d 0xd9a21ec03110c1 0x372223c65703ae)) (q (w 0x250433b86750c92 0x245206ec6f30e6e 0x1bfc5b4445980b6 0x37b41dc842c88c3) (w 0x1c642cc84490ac6 0x8c2cf87170dea 0x11321dcc533034e 0x314c4d980ff0206)))) (q (q (q (w 0x1e640f48ecf1afa 0x113402d8812889b 0x201c40884db101e 0x1136011820311de) (w 0x189c36e83f705a1 0x263a168c3cf089a 0xb44330863301be 0x2f943cc40df879e)) (q (w 0x70c28a85c885a3 0x25ac29387df1036 0xf24006888b0046 0x1102226c3d50966) (w 0x17a235c5151e6a 0x149c23581a1073a 0x1bcc226863f12d6 0x1c2c338888b0966))) (q (q (w 0x17e1ea83c904fe 0x348421a895d11dd 0x1102226c3c90bea 0x113423288930ae6) (w 0x2272226c3d50792 0x17c4508031016e 0x16c406844d1016 0x17e1e481d90792)) (q (w 0x1fdc2b08be10ed1 0x167a05bc65f1732 0x2f2405b8449089e 0xefc3fc81b314ae) (w 0x14245bf829b0b76 0x201c1e8880f06ce 0x204c40682851016 0x23041e488a100be))))) (q (q (q (q (w 0x1f9c69840b78792 0xf2445080b70c2a 0x18543f38f3e816f 0xa1646083c883b3) (w 0x1eac224ca010c25 0x222c1de82eb0f66 0x113628481b314ae 0x229436d815509ed)) (q (w 0x113416d82e702ee 0x6cc4458bc9077a 0xa6c32a865707aa 0x16ec5bf82d117a2) (w 0x2dc0ec8285101e 0xf441df87f90a12 0x201c02f88130792 0x134a05bc80d0986))) (q (q (w 0xa2c31e8c5d0e12 0xf2436b84c30c3e 0xb4401141558e16 0x17c40983d102aa) (w 0x227400a880f100e 0x5561e4880d016e 0x22740aa82031141 0x3440683c9016e)) (q (w 0x341e440b78792 0x2fc40588ba682ab 0x2c0a058c6f30aca 0x11040bb858f0d06) (w 0x22947c4840d101e 0xadc32b881b0162 0xedc00f82db052e 0xee443b8a5f1146)))) (q (q (q (w 0xc440486711116 0x9fc1e883bf0ff2 0x8dc05b8505100e 0x17c40981b307aa) (w 0x202a058c1550792 0x2c444e8d211e8e 0x17c40981550792 0x19c7c240b1816e)) (q (w 0x21dc16d8107025a 0xc440481b31116 0x14141e481db17f2 0x2dc02f881302aa) (w 0x2292058c0b10046 0xf24058889d1a42 0x17c7a388128163 0x2c402fc155016e))) (q (q (w 0x3cfc690889c8163 0x17c30a88a515ea 0x17e1ec83c90162 0x2c6006811f01bd) (w 0x269429386eb1025 0x3174360880b09a2 0x18bc44e863b0ba6 0x2c4006805f101a)) (q (w 0x17c55a40b19012 0x78c3da8440816f 0x204a06fc6d30d2a 0x37c4058f47024e) (w 0x2dc406862f113a 0x2c6404800d0162 0x37e1e6805f09a9 0x18fc01140b18162)))))) (q (q (q (q (q (w 0x55639885b6824f 0xe920bbc57903e1 0x102c20241d98af6 0x78e325837e83b7) (w 0xa720d5c7530355 0x152c22841f18c96 0xa1636d859084ff 0x17f2145c36d0c81)) (q (w 0xf140e742978cee 0xa6e32389ee839f 0xba14ec3c119d9 0x1d34098402f8782) (w 0xb4630b883e8263 0x26a1bfc6f31ce5 0x12e4064409b8022 0xa0639182808193))) (q (q (w 0xa0b4c3e702d1 0x141c448400383ce 0xee62dd8772874b 0x1bbc19dc33b0045) (w 0xf1631e80228783 0x8a179c2f30045 0x7e401142f585ea 0x7560ea802283f3)) (q (w 0x8a1e4c6350045 0xbe401144058c52 0x926124802285f3 0x8a177c2ef0045) (w 0x93c01142ed85da 0x22e0458022849f 0x8a047c08f0045 0x21401140918122)))) (q (q (q (w 0x1fe03f8022810b 0x8a0fec1fd0045 0x8a40114227844e 0x8ae11580228453) (w 0x8a044c0890045 0x92c011425584aa 0x93612680228497 0x8a12ec25d0045)) (q (w 0x63401142a98552 0x9961328022831b 0x8a135c26b0045 0x8dc107402384ce) (w 0x82e11b820a841f 0x24a133c2370685 0x8dc1844093846e 0x8de11b83228613))) (q (q (w 0xeec1db82950f41 0x13e182804e8647 0x17742f082ab0415 0xd0e04884188557) (w 0x102e093808f17d9 0x1782220c677095d 0x1b6463e43c98792 0x11461e684d4889b)) (q (w 0x270a235c0bd100d 0x3dca236c0b103c2 0x36e06d8c7f0a66 0x1142235c61d08d5) (w 0x3608f805f001a 0x114619d83c51a11 0xaaa019c6d30065 0xf2c30442ab8c62))))) (q (q (q (q (w 0x202c1e7867d15ea 0x16a426c43cb880a 0x204402f80b1003e 0x7e02f8399001a) (w 0xc3c41086b90c0d 0x352c62e880a88df 0x2c400f8813078a 0xea239c0b7101a)) (q (w 0xaac403803b8c32 0x17c00a880f08e6 0xaae058836d079e 0x294459f826f0ca1) (w 0x1ff446f80e90ed6 0xdb41b78f0311ce 0xbac297844a84df 0x29443b687b30ca2))) (q (q (w 0x1e3407880e90f7a 0x14140d9836d0892 0xf2a175c9d7056e 0xee4407836f8db2) (w 0x9bc1e4880705d6 0x11b44eb80af056e 0x23bc04c8a471016 0x1fe41df81b30556)) (q (w 0x14141e7805f0162 0x34408801f1026 0x32200fc0b7101a 0x33842098093191e) (w 0x2c5c259818d083a 0x7c006805f0c76 0x202a049c75b002a 0x3260588d211a96)))) (q (q (q (w 0x136c06480931025 0x63458a409391de 0x24c406801f078a 0x225440940c991de) (w 0x203406480bd0f32 0x3440888ef0126 0x2e4c0c54093803e 0xc1415f83dc8193)) (q (w 0x19420c5c32f0666 0xaae1dc8a5714a2 0x203215bc36f1015 0x3440880b700ba) (w 0x203c15b82eb8126 0x24c30a846b0c2e 0xadc20282ea86df 0xa7614e8e4085d7))) (q (q (w 0x7c71d80271b39 0x2dc406800d1022 0xbc6ce43c98126 0xa741e48b7f0a02) (w 0x1f3c3d3879b0f76 0xb5c00f87f9077e 0x5a437984470b76 0x2c41b782eb101e)) (q (w 0x24c05b880d0a0e 0x13ba0b4c00d1022 0x5a425e8569020e 0x203400688110a0e) (w 0x204a0b4c093016e 0x253c05c83e50f72 0x141c02f84bd020e 0x204404980b7101a))))))) (q (q (q (q (q (q (w 0x1f8a14ec127001a 0x1ee440981b1088e 0x253c1f2840b1036 0x1fe435986b9060e) (w 0x203c14e812700be 0x24c058850705d6 0x204405b880d020e 0xbc2d842d7801a)) (q (w 0x204c0d8845f051a 0xf9c20587b91036 0x17c3fc83bf07ca 0x10fc14e8127003e) (w 0x41c16b83310442 0x141c1b782eb101e 0x2034058800d1022 0xb42017c093016e))) (q (q (w 0x13cc23b844712fa 0x41c0178abd0e0e 0x5a414e87f9077e 0x141c1b782eb101e) (w 0x2034058800d1022 0x37a017c093016e 0x7c006826707d2 0x3601780930dbe)) (q (w 0xe7440c843b0315 0x34403402f8de6 0x9c189400d817a 0x9aa013c0f10256) (w 0x12cc0c0405f8122 0xdac10080448163 0xa3a022c1a501de 0x98206fc2f505de)))) (q (q (q (w 0x49c20d412b801e 0xc442841698122 0x14ec2a38d108303 0x6c6045813e8317) (w 0x30fc4858d7d024d 0x46408d800d0a4a 0x2ea208dccb701fa 0x12740ec8ddd0992)) (q (w 0x242c36e811b0952 0x351c48583f71a8e 0x80663c8ddc8237 0x88661b8a651025) (w 0xe146ee849d0825 0x9864448c491efe 0xa764ea82071bb9 0xdec63c85430589))) (q (q (w 0x27546ee42c5933e 0x141c47c899f058a 0x267c6ee42d79112 0x3772175c889058a) (w 0x32189c9d5081a 0x4e21b7c113021e 0xefe04881b91b66 0x27fc09383f31d51)) (q (w 0x2441df800f07b6 0x1874104400f8872 0x17bc484800f0413 0x275417585891226) (w 0x31471f400f8626 0x139426f833312a2 0x8745b28b3d03ca 0x52423d43bf8b76))))) (q (q (q (q (w 0x3a04365800d021e 0x1b64313844d109a 0x18741df890b07e6 0x17bc484872f121a) (w 0x2754175846911f2 0x21140078313093a 0x5b459542eb85ae 0x5041fa83db070e)) (q (w 0xaa40938169083a 0x2224175849d0122 0xb5c422800f0626 0x3f42b3890a801f) (w 0x31e400583e507ee 0xb5e69089108017 0x17bc484400f801e 0x1b9c1c986ec85d7))) (q (q (w 0x82448443939316 0xf3e48985ef0793 0xf3a1c9c6d30725 0x263426943dd8b12) (w 0xf7426183cf133e 0x311c63c43cf85ae 0xefa1eec4c30eca 0x2424313890b17fe)) (q (w 0x1cbc48688f90bde 0x267c4c643bf8c2a 0xefc4e083dd07d3 0x2c3b243bf801e) (w 0x24444e083e90986 0x2d9c485400b8066 0xf7601989110c3a 0x14641da839502c9)))) (q (q (q (w 0x33426982db0e0a 0x19f43ee86a71bba 0xf9452f865507ba 0x107420d83d107aa) (w 0x21ec413808d096e 0x17bc1b989090c3a 0xefc00585891226 0x218c1e780331222)) (q (w 0x286c5c7400b801e 0x17e45b286730d6e 0xb6c0114033843a 0x120410a81e1076a) (w 0xbfc2888a2b1cd2 0x23644fb80f301d6 0xdcc47c8127121a 0x162448985ef1212))) (q (q (w 0x4f21dfc09112d2 0x4ac1df82a906de 0x218c4888091024e 0x25a42f3800b001e) (w 0xefc1e28392877f 0x26a21c9c00b001e 0x60c0b243bf8bde 0x1b1c4b843cf830a)) (q (w 0x44c0c183cb02ca 0x4f40a0810f030a 0x61604886d90e5e 0xf761fd822b0c19) (w 0x148c1e5810f01c9 0x2554365876512e2 0xf7436c872f0c16 0xf6c43940e58cfa)))))) (q (q (q (q (q (w 0x29d43b284c70796 0x6141548a1d072a 0xf7404886d90e5e 0x101407282150cfa) (w 0x5448889690b12 0x2c00783931216 0x13442f984148017 0x31e46ee8c4907aa)) (q (w 0x1fea0c2c99f0986 0xc2c3b283f7187a 0x134c4cb80bd131a 0x1b6c4448971030a) (w 0x8020c2c99f0986 0x8064cf83d5080e 0x1561fc8055196d 0x3bc4fb43938442))) (q (q (w 0x218c1b5800b108a 0x26344e043cb801e 0x1fc100822087d3 0xf2e00783cb030a) (w 0x1b6c0c282010725 0x2f41e48910830b 0x8244884201983e 0xfa2100c2010c76)) (q (w 0x8044894393933e 0x61405e89090726 0xb5a007c00f0796 0x211400788f90a0e) (w 0x634376400b8016 0x76447c400f878a 0x806274820a830b 0x82e1eb86331405)))) (q (q (q (w 0xe4e0d08d0f1c99 0x22246ee83851bd5 0x227c77a83328793 0x11fc6ee43cb873a) (w 0x3f44c984f90992 0x24544e8841b0796 0xf2e31383f70016 0x50415081a117dd)) (q (w 0x4e21ebc1fd0552 0x322c07e83938726 0xfa60058915073a 0xf5c10e8e1b045d) (w 0xe741e5890b07d2 0x209a1e5c00b122a 0xf5e7268a25037e 0x4e40058915073a))) (q (q (w 0x4f21f4c3cb1432 0xe741c943f9846e 0xf2c50c800b122a 0xe4c154813c8727) (w 0xe4e1e58a1907d2 0x370c32b81d70b95 0x1c5435b8305057e 0x2c3427184830666)) (q (w 0x75e379839d1282 0x3b544b580cd1501 0xccc17e82150516 0x4f407e839d0906) (w 0x171c641428b8552 0x2814145836d1456 0x75c30a861d1352 0x23e42c489130de6))))) (q (q (q (q (w 0x23642f789090726 0xa2e0058915121a 0xd7403186210125 0x1a840fe83b502d2) (w 0x854135826905b6 0x1af47cb89088727 0x1d54373862b0bde 0x244c00a890b0c76)) (q (w 0xf021e5c28b1222 0xf2c1f4c755078a 0xf2e14589111226 0x4f407e83930665) (w 0x24544f6839d0dde 0xa2c48883c50016 0x322c27086ba8727 0x24242dd839305fe))) (q (q (w 0x1bb436b88f90bde 0x245437980151216 0xf2c1e289ed0016 0x4f21c9c28b1222) (w 0x24541ce81f70a7e 0x54485821d0016 0x37ec1c9828b1222 0x544858393073a)) (q (w 0x2c48a828b1222 0x2c2b889148517 0x23e44228393820e 0xf2e00a890b0516) (w 0x244c26986910a39 0x25ec37687550d82 0x245431d83cb031a 0x389c0c643cb8016)))) (q (q (q (w 0x24541ce863b0dda 0x242c1e586d70016 0xf1437643fb802a 0xf240dd8ce6880f) (w 0xb6c174863b104e 0x254005891516be 0x21141fd80fd0246 0xa2c1e586d7001e)) (q (w 0x2c12c891487f7 0x244a205c40310c6 0xfec20584498406 0x8ba1e5c28b0796) (w 0x245428388f9030a 0x26dc1b341858016 0xf241e885410e02 0xd740c2812704c2))) (q (q (w 0xe7405e8909076e 0x3124201800b122a 0xf2c488850711f2 0x2ea20c2c28b108a) (w 0x31240c2890b03b2 0x244428388f90986 0x61614588450796 0x100c0c28c351225)) (q (w 0x2454145839d10c6 0x11fc60441858016 0x141c47c84c31752 0xf2c4888185053a) (w 0xf22130c28b108a 0x242c0ec822f024e 0x61410389d504c2 0xf2c488850711f2)))))))) (q (q (q (q (q (q (w 0xa2c422800b122a 0x24540918c8a830b 0xa2c42281850016 0xa8c1a884f88247) (w 0x2c48a839d1112 0x98662481d9030a 0x48c1308a131225 0x6140058915073a)) (q (w 0x48c7b588f88247 0x21140c2800b122a 0xe455a41238516 0x4643718cb6830b) (w 0x61436b80551026 0x99c12e40558246 0x26320c2c38704ae 0x22244b589130502))) (q (q (w 0xd74293800b122a 0x103c1a2830b030a 0x30dc11088130822 0x3d3c48941858246) (w 0x2f2c1b6836b10c6 0x204c08d808f03b6 0x2c48a81230072 0x218a110c055030a)) (q (w 0xdb41b589130286 0x2f2c09289f68287 0x21140c282210286 0x2c48a80550986) (w 0x220c6ff890a824b 0x21c413881305d2 0x19c0928091011a 0x15602a89110246)))) (q (q (q (w 0x49602a807d0245 0x1e441381db01c5 0x1541ce812500fe 0x156091800b122a) (w 0x244400a83931215 0x38e02a88f90a0e 0x242407185ef1089 0xba47018550824b)) (q (w 0x2114091808d104e 0x244400a890b01c6 0x49402a88f90062 0x61630e81d68287) (w 0x75e10e86190489 0x75c174808d104d 0x61448880151216 0x211409281431226))) (q (q (w 0x245448688d901c6 0x23e409180670016 0x23c09140e380aa 0x1a441a2412581c6) (w 0x3c0c688130a3a 0x24440c4807f0112 0x48c42281db0a0e 0x494071805511f2)) (q (w 0x48a007c00b122a 0x3e00780e30122 0xc448880e307d1 0x1bba0a1c05511f2) (w 0x63431083450e42 0x204c7a788631a1e 0x76c03f8089078a 0x244c01889110286))))) (q (q (q (q (w 0x23e4091839d001e 0x38c005891500aa 0x3abc134400b824a 0xbd4136400f84da) (w 0x5426d812a81c7 0x4f2091c3c50122 0x54134800f00c2 0x1861e280910676)) (q (w 0x149c390896b1225 0x49618f84d306ba 0x9ac11a81130279 0x494109827d053e) (w 0x1b0436186d3122a 0xcec00a85ef0dda 0x1841e283c10122 0xf5c09f40618246))) (q (q (w 0x8741ce853f073a 0x242c37686d3122a 0x48e31d8061002a 0x1704701830b0719) (w 0x24c1748db305d6 0x1f40468087104e 0x5448586df0246 0x28ec0fb409380c2)) (q (w 0x242c0308093043a 0x348448a4061802a 0x3a4461a406180c2 0x111c52080dd096e) (w 0x2440938909140a 0xe7440c8673017a 0x243446c875d143e 0x162448986f30e5e)))) (q (q (q (w 0xefc030891109b6 0x24e2f380611222 0xa6a06ec1e908dd 0x206413a86430cae) (w 0xdfc21241238de6 0xe7437987151032 0x1bcc38a8424824b 0x2d46ee413f8ad6)) (q (w 0xa3c05180a5001a 0x5e40ba814d0296 0x4e2051c8891516 0x28dc0a4800d00a6) (w 0xea423180a680a7 0x2ec029819902e2 0x1e543b681b70042 0x149c7078657085a))) (q (q (w 0x3f40858a370146 0xacc5b8802f0776 0xdcc4318e4d027e 0x15ac091812506ba) (w 0x20645a4855d0ad2 0x17bc484839d1342 0x236439786f30126 0x1624489811f121a)) (q (w 0x14e030891109b6 0x85c19682fd04ad 0x2422049c2a10552 0x81416e82171d32) (w 0x24c1ad81e103aa 0x14c48a88890736 0x24e03089110566 0x209c07e82a90361)))))) (q (q (q (q (q (w 0x6840d48bb105ba 0xdcc051c3b7076a 0x244c1cd809310c6 0x136c03089110b12) (w 0x218c1cd80a28127 0x2224049835d066a 0x98c71b40938566 0x1341da8b4918d6)) (q (w 0xdb41cd82ff01ee 0x244c48688d90126 0x18448884db0b12 0x28e1b28f688127) (w 0x296278847109dd 0x270c0f080910045 0x136c2c489130552 0x29e09380611222))) (q (q (w 0x17e053812700bd 0x270c0fe8db30279 0x1624489826d03c2 0x244030891109b6) (w 0x2bc0ad80ec814f 0x14440858dd90422 0xbfc4e181d314fe 0x49c05382a906da)) (q (w 0x236402f82151b56 0x1624489811f121a 0x17e26d80611222 0x37f453f80fd0329) (w 0xd443186250296 0x244c02989151112 0x136c03089110b12 0x93c1248215104e)))) (q (q (q (w 0x36cc09d40a785b6 0x49c13481b9010a 0x218c1ad89c303c2 0x244c0298915006a) (w 0x136c03089110b12 0xbbc053882705b6 0xbd444480df05f2 0x2946a7403580be)) (q (w 0x387c25f8a010846 0x244c029800b11b2 0x136c03089110b12 0x3d44868d3b0fe6) (w 0x144469d832b0f12 0xdb408f890d03da 0x162448989c3005a 0xe3c030891109b6))) (q (q (w 0x6a417f8311076a 0xd4154836d148e 0x17c16d82f9104e 0x18448885891226) (w 0xb3453a403589b6 0x198c508877d1bba 0x19f453985bd0d32 0x186c484890b0db2)) (q (w 0xd402989150c3a 0x135202fc0611222 0x13b40f585cf07a2 0xcc4197843b072e) (w 0x1ac425d86b5097e 0x244c48688d90d72 0x18448884db0b12 0x2454362844c814f))))) (q (w 0x201419940b580a6 0x157405a8165072a 0x29c27884ef07ca 0x2c01a8053122a) (w 0xa780be 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,17047003262),(1,262469584605138265085242023954),(2,67),(3,32040297594293682069217299),(4,15101214877),(5,15033172057),(6,9798992004),(7,70126183868674899044253736),(9,119860593524869),(10,2040039),(12,119860593524871),(14,119860593524883),(15,80273342496821),(17,8560081975006121230376),(18,396334361072549893),(19,3246865675242600316933),(20,178125984538633),(21,227504470769116270882738042502236610625862814866128901),(23,572025878998720534),(24,16979533911),(25,631424986090592554350415495209),(26,1008890435613679656),(27,3959857172),(29,4612149944718371233833),(31,117658012811350),(33,98531291680769657035685929),(34,3911106096681074270233),(35,48384350167047),(36,32988906004525),(37,2069023683316546772584944172580868),(38,4161183751),(39,172883549220882921580418931832447161409560),(41,1008890437694128215),(42,123159731503193),(43,77077581330136376739029017),(44,127557309071495),(45,1843415),(46,8560329651542263783449),(47,1008890436217733207),(48,1121519462786007127),(53,24741763350557),(55,1182059289371972438605669066512746617688440836),(56,3246865670295066451985),(57,17614238573116594006839822205619388460),(61,84121834545192),(63,9195020328),(66,84121834528808),(68,9195003944),(69,84122371432488),(71,9731907624),(72,10268778536),(73,1008890435613679663),(74,135254628819094),(76,314474552821496188159308242969),(77,77076658673141387415822388),(78,68177841971287),(80,29140078272537),(81,68723436593172),(82,396364601467985942),(83,69823730913196131486457878),(85,515044717463179285298995593348),(86,139104932773974),(87,68723033874464),(88,1044962122244219016),(91,118207298977924),(92,436899197540294678),(94,229),(95,1139537164662710374),(96,136903896260761),(97,8523726907),(98,468430992672546863),(99,963856090553565245),(100,314473646126955815360006520848),(101,140202833739921),(102,14161658060),(103,7674638251220450508936),(104,1044958823239434373),(109,309514329334900468891244347396),(110,257522056795323178491610308649),(111,102266460979240),(112,1108007568553951367),(113,8560118007651430891560),(114,5172638440837196732073230648680488),(118,1365185175439756402694),(123,34088887427113),(124,127558449922184),(125,139646433239129),(139,9150553418602596302968),(141,8265109688767195029545),(142,69827377209369),(147,1908776),(149,1044961571749560453),(152,77078356093389130263961686),(153,50512448813203952637728450889788850181),(154,1139534415145148502),(155,441403896880578610),(162,698236568946338024480699547666),(163,37782510927660516481695773),(167,563017579560869933),(168,68723033743385),(169,309517048569435383161589932057),(170,1837536825943253055),(174,51130847731741),(175,970583075800442688314964295726),(176,1148548762098712766),(177,1139534415145410646),(178,1148555359436914878),(180,114362498097192),(181,563005484933161020),(185,127008022667399),(187,1148541615004549206),(189,103365100068916),(191,36573695783999581769146393),(192,684615321202122776),(196,69827377405984),(197,1013431426018902040),(198,136901613223976),(203,53329871110173),(205,119860593139845),(206,684613670861070360),(207,69827377856572),(209,1153045214564819101),(213,1148541614803247264),(228,115457110523964),(230,69827377405981),(231,32040039488516880866050069),(232,15052975560844552798236),(233,8389042196),(234,95118829191208),(236,122609976574048),(237,123155504037921),(238,2150170653798176453410861072367660),(239,140752589529248),(241,8389484597),(242,463926289976598566),(247,3984965149814423920645),(248,4575346525265165926444),(249,10773132750418941878276),(250,2150183032290694211254387390742549),(251,136901614051380),(252,95118829854760),(253,69826371182633),(254,90718635196456),(255,1148548762098589886),(256,628943666140936430689460854825),(257,16980582615),(259,1794205),(260,563016480653221929),(261,15369609352),(262,7449518127),(263,1026915284114505769),(265,1026915284114505781),(268,13540410107939457957927),(269,828750302635130966),(271,4464575992130506661895),(273,29140346839060),(274,274853519207667371243443904518),(275,96218475716648),(276,127005338427432),(277,127004801294376),(278,8560329701575210754183),(279,8191322712474034954281),(280,16980385997),(281,101167016476724),(283,136351857418281),(285,572025878998433845),(286,4686017988557764010009),(287,213862125658156),(291,1144029762529239093),(293,101716034101288),(294,91820295004200),(296,11878760480),(297,17614360195764927892965315670062587908),(298,101716033871912),(299,103366039732276),(300,69827377233949),(301,32040223852353383504846852),(303,15504023589),(306,8560118009300832780328),(307,136351858229289),(308,8560118003803140194344),(309,8560118009300832550952),(310,8560118009300698333224),(311,1393940869255011110948188420911033859442999321),(312,3837377684773041020945),(313,16712122593),(315,69823015378970),(316,123617277219021112790482961),(317,138555177050236),(319,123709957578897),(320,626467785730337810705343070260),(321,53330475032593),(322,1153061706769203362),(323,1148544913673740498),(324,32039781144004763351982102),(326,4612122915974922108945),(327,102266259734690),(328,14905541237436584550453),(331,572014334193737775),(332,36573769570975876607320084),(333,33551455035463848864268334),(337,139102650949794),(338,1153052362061512877),(340,101715093651496),(341,1393961288855806964047077611575842063257845764),(342,102266460979345),(343,12550823988),(344,138554371768461),(347,8523053361275547402280),(349,2150190453584585937943940529537028),(350,572014334193319983),(352,9150305720623023923253),(353,86321730314292),(354,1148538315932450973),(356,15089733919008555704326),(357,15100780691),(360,110621361619237330831917126),(361,140203236532400),(362,77380661434359819607441570),(363,140202765910112),(364,139104932921569),(367,981902380337037398),(368,1139547605123375145),(369,68722496970784),(370,140204712845519),(371,314474552821496188160113655825),(373,123155570786400),(374,97318524297256),(375,11879702568),(376,102815344336948),(377,97318390079528),(379,633901471001066607665733009607),(380,11879456808),(381,8523364120095464931460),(388,101715026550825),(389,12013690932),(390,238718270792998917),(393,1148541064107499616),(394,490925348289355796),(395,9445877007603427811493),(396,1135030266232430748),(397,631412290155629643059306758196),(398,1112492474402897972),(400,136351858229301),(401,32039781144016308425400342),(402,139100905775156),(403,53881573187643),(410,851275997957562420),(411,37783396411919995588902941),(412,101167016550452),(413,136901614051368),(414,1139514621251829812),(415,124806919127092),(416,118208037281844),(417,1044943978355695656),(418,1802387),(419,563009333559205917),(420,4094124070),(421,38387859362267956112588825),(422,20106541062737733753342882394597924868),(424,10133946421),(426,53330475089945),(427,8597223128693425479721),(428,1108003719927685270),(429,9408623198495906701364),(439,10268893316),(442,9408956492909435781240),(444,32038969473756370248589316),(445,13825712261),(446,140204712501300),(447,69827377463343),(448,1148555906038071348),(449,6789203555527171481652),(450,981902929958592674),(451,887312493034127412),(452,995413171164913717),(453,4612172464368526991401),(454,8412544057809795465268),(456,1035951067718557792),(460,15101100189),(463,17114603673),(464,1126023616599310493),(466,4464503913092300898329),(467,4095636603756207259692),(469,8707908152267560583343),(470,38387896237737854114316332),(471,212945636320730506980732485636),(473,3837386693622570016800),(476,36573806527533659726225415),(480,1153058409375014952),(482,16712015912),(483,1843405),(486,950348591616016516),(487,1148555359436415127),(489,468396903785177096),(494,1071984270166253608),(495,15101313181),(496,18740305725547146406715413),(500,139104932274216),(501,463919145969459207),(502,1468220762757849094),(503,262463237855234218180017823750),(508,9150274193775424610345),(510,2287634976263079395349),(511,127008023134343),(512,1035945575865442438),(513,123155772538913),(514,15638257704),(515,136905707946024),(516,309517049934625056153189687313),(518,17114554525),(523,1116978479696379937),(527,1365185175439622160390),(528,16979828869),(530,4095636594410358423596),(532,8264789916146993438745),(533,84672462872628),(534,15053020595190753755202),(535,563003283292266521),(536,1013431976714698897),(537,140752589643936),(538,140202833731774),(539,932334193106534532),(541,68727664844845),(542,1139528363938881564),(543,468430992001654791),(544,4686022491058282971183),(546,1144053407666913308),(547,4612235524109293625421),(548,1121519466946986080),(550,140203236540614),(552,136904298405928),(553,549493036447866899),(554,2150098843603384418175927833501702),(556,139652406165600),(557,140754468741339),(558,14430101657),(559,544983385815326740),(560,1153061709319610556),(562,140202833854684),(563,15100780677),(572,544994385696464934),(574,468430992672440327),(576,2150190459931741683865219334553604),(577,8523235350),(580,1843419),(582,1135037413527888044),(583,122060220711059),(584,9408636703796895031348),(585,1121523861571182644),(588,14631444613),(591,7637834838364650610821),(598,468430990793490473),(602,140754602958993),(608,1751949738842415122),(619,70126220901799928511389849),(630,262463237744544753136515039236),(634,17181958393),(636,122060220711062),(638,314474552378742799696000467005),(639,468429893160804397),(640,97927455969281793736343561),(646,396364600662540310),(648,3911164655021572136998),(650,123709756670112),(651,69827377405997),(653,136904097587398),(654,135802304004148),(655,77380661420849021664755887),(656,14430101639),(661,932341890627543176),(668,168797668231356120405593579677318780289052),(670,623993719446414914264226988207),(674,1139540462795194525),(678,138546787024920),(679,1801492083522560018),(684,1139537709519003701),(695,1139537163924217958),(696,69825900912662),(699,1153061708313092311),(708,1139533865389334624),(721,1139536064412590180),(722,2576175538225075449395465035399212),(723,70126220933327874010636341),(725,68177841807427),(729,633900261816956547207403905144),(735,140204712976574),(737,4501496501875354517541),(738,69825498415133),(744,16980582584),(745,16980582646),(748,68723637919785),(753,1044949475913834641),(754,15369609380),(757,101165338599560),(759,1876121),(763,120407261945996),(765,1761485),(767,9408979010358152020020),(768,69827377725493),(770,9408979010355736100916),(776,563007134804615245),(777,4612122919274396975136),(785,15504023716),(790,1148557008703864884),(795,963856087936114741),(806,1116980678786990133),(807,499956188252192790),(808,1783494178089844768),(809,779210707002597512),(814,1139532216121892960),(818,563009331076177940),(821,8781695128562264572077),(822,1121523864993734708),(823,116010826104884),(824,1135037413527748780),(828,1648378493358686254),(829,1648386740299874350),(837,84122774085648),(840,121508719485053),(841,101165808427024),(842,17114833101),(847,572013784035156009),(850,42540407606810523455983845499615354921),(854,9408979023552426246306),(868,135802035404852),(880,138555176222816),(882,69825498259473),(884,70126220505421030842097726),(894,8560253110688288637014),(897,562979093835259945),(905,4612235510914550005837),(906,68727664525357),(917,1010196854899879905402200621122),(921,15089828501747556081668),(929,9408979010358152020125),(943,1751936540138848260),(944,9298280511169976664088),(945,1769950938648330244),(946,1135030266031128732),(948,1751958533056086060),(949,1823994134176776196),(950,1842008532686258180),(952,454892702174257172),(954,3252489),(957,3350793),(958,135255434215631),(959,3154378774),(960,3350799),(962,14765662345),(967,3350807),(968,3318043),(972,8412152194057900466201),(975,3252519),(976,262469887131781605218419154966),(977,4612122915975123410969),(978,1769972931565568044),(980,1783483730447679532),(982,1819512527466643500),(983,1842030525603495980),(987,8389091360),(991,68726724976693),(992,3318085),(995,3252551),(996,3318087),(998,14794766178158820032578),(999,14942340130748496445506),(1000,14610298737421724516418),(1002,1837518131762454546),(1003,396345906414428165),(1005,9298194966416557285481),(1006,1044962121035686024),(1012,7895909108658213396501),(1018,68726255165481),(1021,9076816019291618295955),(1024,9298122853297181597721),(1036,8523825262),(1051,77380587633821038034722840),(1062,135255433650309),(1071,127008693756039),(1077,70126220825214540153864254),(1083,53330340872217),(1085,68722228437009),(1086,1031432077814243388),(1087,69827377405993),(1089,127008022667411),(1091,1819512527802212369),(1094,17114603677),(1095,16980386007),(1097,140202833838287),(1099,4612140932571314167849),(1101,544992186539229222),(1103,8523726870),(1105,53330340814865),(1109,968327252507557920),(1115,7181320242),(1126,140203236311206),(1131,138548934582325),(1138,123709756670105),(1139,3246865670295267778565),(1143,1116972980930379896),(1145,1117012568181407864),(1159,8302034753246813429788),(1165,139103321694361),(1177,8052334516393199116736534071681042),(1179,1783483730783322156),(1183,1049456374747553926),(1184,69827377741886),(1188,140202162667727),(1190,4612122919274195558432),(1191,396364601467912217),(1195,1153061708313116883),(1196,135254628819091),(1197,38388006936220543708807228),(1199,2056412),(1200,1148541615004549255),(1201,4161183766),(1203,279256163923714069),(1204,17114521753),(1205,69827377725500),(1207,84122774044758),(1208,1720453),(1210,1117016417478754424),(1212,495453140528439366),(1213,17181909176),(1216,140204712886460),(1220,9445881510652762488994),(1222,139103053660256),(1225,127008023134358),(1226,1144032512986611838),(1227,968383332164452484),(1228,15101214925),(1231,17114521807),(1241,3557064724),(1242,122406174444905658178387972),(1244,140752589668557),(1245,139099093835929),(1246,262470492037476332793191841836),(1248,1802455),(1249,8389042212),(1250,1153061709319733421),(1251,436896995362414609),(1252,7896039713597162946600),(1253,140203236532443),(1254,16980263069),(1258,1679517),(1259,563003283896442905),(1261,115457244766268),(1263,1013396238090027144),(1264,4612122919274195165209),(1265,69825498669118),(1266,9335052421375286984858),(1267,68722496839697),(1269,8781663611061588770958),(1272,69822142816288),(1274,563017030140600349),(1275,4026966036),(1276,454896551270359060),(1277,3557007385),(1278,29140078297108),(1279,981893583572369541),(1282,15570935944),(1283,87971199107217),(1284,1148553160883421371),(1287,8523235366),(1288,95668719894569),(1289,68723637919776),(1294,4161183782),(1295,572014334193623081),(1300,68727664812061),(1301,4026966052),(1302,69827377455136),(1305,139102919516317),(1308,9408974493560760926310),(1309,8523259942),(1310,114362498031749),(1311,77380034150470326601253037),(1312,77380550686333686760734924),(1313,101716705206406),(1314,1148555905367113890),(1320,1787965337157812228),(1322,3246811622151467221009),(1323,468430992873742368),(1325,16912310364),(1331,141303955308668),(1338,1148553160883396798),(1339,262463237117301404836852572166),(1340,396339309344661511),(1343,3557081110),(1347,16980385952),(1362,135254830145686),(1363,9408974512256620175567),(1368,16980385945),(1369,1144038015242321948),(1370,1761476),(1371,68722698199065),(1375,7674638264415596716168),(1380,127008694296791),(1381,3800425643784830001177),(1382,932341890627543180),(1384,314470321470415540720478142508),(1390,9445872513895646904477),(1391,1153060609605869629),(1392,1153045214564835488),(1393,101165808427141),(1395,1013431975908999325),(1403,1148541614467629206),(1407,9482639885311252045960),(1411,127008694124680),(1412,16980386002),(1414,69827377872958),(1415,127008693616775),(1418,136904768676024),(1419,16711950520),(1422,396364597642207239),(1430,262474118076930293647676858374),(1436,1787965337627713540),(1438,60480052568105),(1439,1819512527466668073),(1445,4160954387),(1450,396364600662540313),(1453,307041168527758110209454997532),(1454,19949194611137382822494212),(1455,8523218976),(1456,16980304029),(1461,16980263117),(1462,1117015317564457080),(1463,14942159953224739758086),(1464,8523227183),(1465,47832111587335),(1467,7674638256169058181253),(1470,14899929223),(1471,468430992873914404),(1472,16912310332),(1474,135254360342663),(1478,8389361723),(1480,9150553446643296927864),(1485,1148554258850832504),(1490,8523849822),(1491,2576128491365168170659189658861612),(1493,12027628455864977121286),(1495,572014334193483817),(1501,1035953266741813289),(1503,127008492937366),(1505,468430992672219143),(1508,31435871780665638412476448),(1509,8523317280),(1520,8523595835),(1523,1761373),(1524,468430992873545735),(1525,14765711556),(1528,4686022487208985485344),(1530,1071978770998018190),(1534,1026940575633997924),(1535,56631627472937),(1537,1720525),(1538,15503966423),(1539,572024229395554366),(1541,136354073288824),(1542,1116968032187777040),(1548,633902378211985201893505482950),(1551,140204444549335),(1552,69827377766429),(1553,77380587633858430155210914),(1555,17614360195764928003663795611616092181),(1558,563003286044213277),(1560,55528894308372),(1562,68723637747741),(1563,1761413),(1564,135254360342735),(1566,15436906723),(1567,127557309087877),(1568,16712122552),(1569,16711868600),(1572,16980304077),(1573,17181909238),(1574,2150190453584290749503065928286212),(1575,69827377872990),(1582,17114800360),(1587,9297987763452249145468),(1589,6912622639),(1593,9408902454662783434928),(1596,140202431144134),(1601,68727664902197),(1604,140752589545625),(1605,8523259926),(1611,53330475188253),(1616,140204444549304),(1622,101165808427143),(1631,477438192128532521),(1634,4612122917624928198688),(1635,68725651120160),(1636,140752589668512),(1637,56631627259945),(1638,1044962121103302792),(1639,14765670533),(1640,105009870503965),(1643,3246865665347264126998),(1644,3579064696205866115094),(1645,436897544044462100),(1646,140754602934447),(1647,1802373),(1649,139103322226908),(1651,7563957791726800871560),(1652,10268885137),(1655,1148545463832297679),(1659,68723033915428),(1661,140202833739929),(1662,69827377725469),(1663,454892702778236933),(1671,34088417493021),(1675,140754602811582),(1676,1139548160517439645),(1679,87971199107081),(1680,2089209),(1682,29140413816852),(1687,136904768757975),(1693,222108462866476),(1694,16980566241),(1696,423386749323427862),(1699,69825901010985),(1701,69827377766487),(1702,8449491560009442959410),(1705,1876183),(1707,34088887230489),(1713,4464548966684787662880),(1714,8523317296),(1719,15503909014),(1720,563017029805056045),(1722,563000534513369133),(1726,56628405936150),(1727,572025879535558743),(1730,121504558719036),(1737,8301827550826086908040),(1741,396364600662237203),(1749,5838782483),(1751,423386749323231257),(1753,1008890439305035872),(1756,32988368936977),(1759,69826370846742),(1761,2576128491667288936085707345477676),(1762,15235514564),(1763,1139537163991171100),(1765,252559716987521837668862312452),(1771,19948751844240868136501252),(1773,136905774579814),(1774,1008926177124515936),(1780,262472305979671133941301526556),(1782,119687567288493311217205314),(1784,47832916992025),(1790,140200551743650),(1791,544992182982221832),(1793,463926290513526825),(1794,3837138962656239230993),(1801,982955826473932651420346269719),(1807,51682952798227),(1811,56629009915926),(1814,68726725247029),(1827,572024229798355023),(1830,88520954478620),(1831,88520953921552),(1844,55528894382125),(1846,1324114371378741267),(1850,1117016417612955768),(1852,1116976830361927800),(1853,9076843046387410395302),(1855,396364598112100372),(1856,1044949476048052359),(1858,1148554259388268664),(1865,139104932921528),(1868,4464566955791106752548),(1869,3800452665933491200022),(1872,572007186361409558),(1874,9408956494009484279928),(1877,69822545518633),(1878,1143998428126150782),(1883,9150598490336890814584),(1889,9445881522747994292381),(1892,53330475188249),(1895,486445391383273513),(1898,15503843494),(1900,1769987775509184518),(1905,1071984270166843558),(1906,1076487319165960318),(1908,1153061706232332450),(1915,140752589652175),(1916,3579091737048439324689),(1917,262463237855265752722788368388),(1921,3247018792682598375431),(1925,87971199107205),(1934,396332711805108244),(1940,1117019159478968419),(1946,123709823770784),(1947,8214593793222412480128112081969173),(1948,9371981942711529709673),(1950,8486529178192438960152),(1955,69825498636313),(1959,16979828883),(1964,141304223744096),(1966,1139547059999326328),(1968,28715272128123324644622344),(1973,69824827269145),(1976,55529364168745),(1978,9335043388883439165585),(1983,16980336836),(1985,3579064714899174432793),(1987,887268507200053349),(1989,463918593932075033),(2011,1819512526325678109),(2012,120957152002201)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2727481 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc4c413887b10c5 0x209a05aced519d2 0x85474c82e919d2 0x91205ac1eb016a) (w 0x21ec1748e4d1a3e 0x3f405dcce9104e 0xd8c1b884ec8247 0x2e340ac834e824b)) (q (w 0xba459f81b70dee 0xca409283b7076a 0x1dac3c981230656 0x42408580b50ebe) (w 0x236448580a701fa 0x14c48a811f121a 0x136c2c48913006a 0x29e030891100be))) (q (q (w 0x19ec6d98ed90ffd 0x2cf45ff8dab0176 0x2364053821f043a 0x244c01a809300a6) (w 0x244402f84db0b12 0x328201ac2eb00c2 0x3140ee4053878a 0x2b4439b8979189e)) (q (w 0x173202fc6f30b76 0x3772030c65903da 0x115c28f40938b06 0x199c2308725067a) (w 0x24c16a40a78dfe 0xb944448695131a 0x24e48985890db6 0x2d6093867d07b9)))) (q (q (q (w 0x248205dc0bd0fb5 0x8a473d40c5817a 0xba46ff4109880a 0x25e410c82d08217) (w 0x6400f41239136 0x219a092c013003a 0x4fe494884902a2 0x7400c80130019)) (q (w 0x66219857f0027 0x33242be85730025 0x21400f401d83be 0xd447c401f80f6) (w 0x50e673801280f7 0x94a0a4c1e31261 0x143c09b414b93fa 0x244c3a58092826f))) (q (q (w 0x53605980128127 0x34ea0a8c0fd0575 0x325c6928cff136a 0x16546ba417186d6) (w 0x195c7164175815e 0x6166dc8dd682f3 0xbfc0fa81750699 0x5d60e989c3005a)) (q (w 0x502071c1d501c5 0x65604882a9038e 0x1961348065001d 0x6666d582150045) (w 0x21120d8c5870025 0x8b41e641b780f6 0xa1c57b80d10996 0x7a068cac907ee))))) (q (q (q (q (w 0x342087c141021e 0x15dc00940d1880a 0x29e172874b014e 0x75603f8089056d) (w 0x6ec04f82f301a9 0x35636c8c18813f 0x1014177822904d5 0xff411f878283af)) (q (w 0x1e003802d01ea 0x39b452840f583da 0x37c51f41dd8f3e 0x1604504898901aa) (w 0x272c202867d0db2 0xf9401940d58ea6 0x1b6c27d84f90d8e 0x384a019cd7d01fa))) (q (q (w 0x36419841e98656 0xbfc38140d9860e 0x7d625a881483db 0xe6c1cb836d02a5) (w 0x81616e826e82a7 0x20604d80810285 0x2e43e785631df1 0xe6c69d87a903d2)) (q (w 0x228c141828d06c6 0x26e0da82e305d2 0x6cc43b80af0409 0x7a61fe89c28287) (w 0xbfc635814b19b5 0x7a40e9414b8366 0x8162a0801283d3 0x1b6c34a82e50d5a)))) (q (q (q (w 0x51e1b981468423 0x1f5c4fb835f0295 0x5c006414b8366 0x51a008c01b0022) (w 0x142402a4017835a 0xb144ea83848037 0x1a5c3a340558022 0x7e438282851bfa)) (q (w 0x22420e800f0932 0x464190899707b6 0x2a9407084f712d2 0x130c36d86df024e) (w 0x74a070cc050022 0x1e4e18017000e 0x134c18587fb0ec9 0x13dc61e899700aa))) (q (q (w 0x1b6c0a3c0bd186e 0x38400882110986 0x5840848a4481c3 0x426008867d02ca) (w 0x342070cc0501c1 0x16c07040d18022 0xce019813e81c3 0xca09fc1530bb1)) (q (w 0x25a400880e10422 0x2f427b8bbb00aa 0x38426186db180a 0x1b6c60281468067) (w 0x84202ac0110986 0x16c01980550022 0x1560e28ce68067 0x2142070c40518e5)))))) (q (q (q (q (q (w 0x24450241479892 0x5860098153824e 0x1072019c58d0065 0x115c3c24165824e) (w 0xf541fb84190826 0x28b417380c883f3 0x339c0a680d28193 0x53617c80d38376)) (q (w 0x34c108c4a50025 0x206210cc2f919ce 0x1cea110c64b0c8e 0x3bea106c3a3041a) (w 0x3aac1ce80f7009a 0x8660dd821881ef 0x302c606814d105d 0x1ab434a8374829b))) (q (q (w 0x1092116c0110db6 0xf1437342358572 0x2e4211fc6d70eaa 0x130c6248ccf0546) (w 0xcec20342458022 0xb144ea88f28493 0x93e00884c31292 0x281a0c4c1b30311)) (q (w 0x2fc485425d838a 0x92636b8248817f 0x6ac3a981a30025 0xf5400941a3837a) (w 0x15542a180128357 0x10e41f889fe84c3 0x98e1bd808907b6 0x8b61728f5d0459)))) (q (q (q (w 0x9ae43689fb109d 0x180449c85570489 0x9ac127893b17ce 0x25604a8012848b) (w 0xcd2127c011051d 0x4419e426f8022 0xa16008843684eb 0xe12143c0110705)) (q (w 0x44611428b8022 0xa760088490851f 0x181214fc0110bfd 0x441ad42a18022) (w 0xae60088adc856f 0x3b0a162c0111ee9 0x444dd42cd8022 0xb560088fb885a3))) (q (q (w 0xab216ec0110d59 0x4431642ad8022 0xa06008828085cb 0x1d0a173c011132d) (w 0x4418d42eb8022 0xbd60088ee885e7 0x37a151c0110545 0x4405340df8022)) (q (w 0x4600880d4814f 0xbfc07580f3075d 0x8b42e2893a81ab 0x24ea079c86d06d6) (w 0x6b4122825912d2 0x8b40798938845b 0x21c10040f390da 0x806319820b0bca))))) (q (q (q (q (w 0x135a079c0f31221 0x233463c86cb1816 0x16c079420b889a 0x6e408a864c81e7) (w 0x3ce12280f3045b 0x82e31383f70415 0x4a122c5210509 0xdac2e242858a8e)) (q (w 0x245430086e08627 0x8fe1e2823f1a5e 0x9842ad89590019 0x2ad44e08c0307b6) (w 0x80c36b8b851872 0x8fe11f84c30b26 0x1b5c31d83090dd9 0xc7e44b89208637))) (q (q (w 0x3cc5f3831b047d 0xc6e02d8844847f 0x3cc31d8c1f047d 0xca643f8928847f) (w 0xcae4948d471279 0x3040098201063d 0xcac1b6887f08ba 0x307c1248203002a)) (q (w 0x2f9c079823f0c76 0x15941ef89108183 0x10c2100c55d01e7 0x253421642039cea) (w 0x92674282ea847f 0x15ac3e8853502cd 0x68a0b3c36d0ad2 0x338a0d1c54b081a)))) (q (q (q (w 0x3d84097431f8a92 0x10b404b8166825f 0x1b4399809794a2 0x3bc097856b0ad2) (w 0x25d2080c101020a 0x70c10180ab0166 0xf6c08080ab905e 0x12cc78e80f9140a)) (q (w 0xc7c49c812f00ce 0x24b42ae85651222 0x105c43680ef11da 0x4060608903109e) (w 0x15ac2b4876d012d 0x1aec5878f28812f 0x41606b830311de 0x4bc034806d012d))) (q (q (w 0x247408280ab01de 0x3e41ec83d507b6 0x1bcc259810109ba 0xc7c49c812f00ce) (w 0x24b42ae85651222 0x105c43680ef11da 0x1b60608903109e 0x18cc09389f91239)) (q (w 0x21b4077836b00da 0x14147c1406d909e 0x304481831f1222 0x25e436855d109e) (w 0x2a9c48e8771024d 0x1d4c2d68975017a 0x24e421789110966 0x3bc036893b012e))))))) (q (q (q (q (q (q (w 0x1b62ae884f10da 0x155c10082eb1275 0x25e2ae89031272 0x1b42ae80f31205) (w 0x141473f40ab8182 0x304481884f0366 0x406297816a81e7 0x4b43998105885a)) (q (w 0x14141b6892d11da 0x240c2b1855f0366 0x1b404b80bd123a 0x213c07980f10182) (w 0x1a41648104825f 0x20bc12880d280d3 0x3cc097806700d2 0x2f4206891d1816))) (q (q (w 0x23b40d9855f0ac6 0xdb44278903125a 0x24ec060806d012e 0x68c48840978156) (w 0x1b4055893b012e 0x8c473a406d8aba 0x3d1c4814097863e 0x8c42d940ab8182)) (q (w 0x3cc48884b30eb2 0x74c13589390aae 0x4161e3820281e7 0x2ae42780ab1275) (w 0xf1c0de8e7515cd 0x9ac05589110966 0x155c34a82488157 0x249a097c0ab04d6)))) (q (q (q (w 0xf941f38dc5089a 0x11a447984f307aa 0x59c034812c82cf 0x24b447685990a4e) (w 0x14140d9806d0c26 0x2f448e80c11206 0x534097893906da 0x2ac42780f3081a)) (q (w 0x11a411f406984d6 0x59e49688ed11e6 0x59c2218ef90859 0x23b40a680690e66) (w 0x1b430980f1125a 0x30448185050366 0x3cc206812f1272 0x3dc4055826b109e))) (q (q (w 0x24e41b680bd123a 0x3a940d14069825e 0x2ac0348911078e 0xfd4740406984d6) (w 0x1b60938153019a 0x334665877d124d 0x1b2c605806d13aa 0x3d3c10388ef0d82)) (q (w 0xc4c4368421139a 0x1a449c80bd123a 0x240c49d8d4b1276 0x155c16240ab8182) (w 0x23cc1a989e481e7 0x27143608d17049e 0x1bfc4c082dd051e 0x4be3a58cdd0d2a))))) (q (q (q (q (w 0xdb450988870779 0x127415282f4829b 0x1d2c0978f5d0d06 0x26f437b8a28825f) (w 0x5ac3e7814c82cf 0x158c2af853306d6 0x59c32b8346829b 0x14cc17f8d750736)) (q (w 0x178c01e8e788347 0xbe425b8ce9019e 0x68c68740cf905e 0x24b4476855f0ac6) (w 0x2f448e80c11206 0x54c742812f1272 0x70e055812700d2 0x1c5a100cd0f10d9))) (q (q (w 0x80e299836b0dea 0x80c0d184950b35 0x2f448e892d11da 0x80406789390a66) (w 0x49c742812f0386 0x1a4055809102a6 0x2342f540cf90da 0x8dc0cb82e9105e)) (q (w 0x33e034886d019e 0x2b8c1ed823702c9 0x19346058e79010e 0x2ac06781b9081a) (w 0xf6c24f40cf80d2 0x103432688f31cf2 0x6b4417886d13aa 0x1a406781a1036a)))) (q (q (q (w 0x24fc2f140ab8156 0x337c1ed8a3d0632 0x1a2477140cf896e 0x5960e082c0825f) (w 0x33ec0ef84331d6d 0x16ba0cbc1c10ea6 0x5940c880b312ea 0x12e417c808b1b26)) (q (w 0x24ec12c81a9105e 0x7045588939032e 0x2ce03480ab1222 0x39d42fb8eb70b5d) (w 0x152c0e383c7007a 0xb2c00f403d8732 0x244401e8e7913be 0x2cc43680690156))) (q (q (w 0xf60d48258803f 0x704543887b1271 0x2ac4888069003e 0x1802059c86d105e) (w 0x55c259890f0a4e 0x2ac488891b1272 0x275473a416580d2 0x2444059893b02ca)) (q (w 0x8dc0a040b38156 0x2cc0e5808d003e 0xe7c03480ab1222 0x7e03480ab1222) (w 0x6fc045833b0281 0x54189892a80d3 0x1a4419408b803e 0x17bc48f406990a6)))))) (q (q (q (q (q (w 0x96442940ab90a2 0x3ac2408c968167 0x64601f884282cb 0x4ea056c0ad1209) (w 0x1662087c1b9021e 0x1fc00641978a72 0x39a44de407f8112 0x14bc0bc408985fe)) (q (w 0x1b4c08788528347 0x2b20d4c33b0dda 0x626060801f0312 0x1d6c37386c10391) (w 0xf14379818911f2 0x30400f80ad06da 0x62462e89068313 0x62600f80c1078a))) (q (q (w 0x3040e1c0bd11f5 0x62400a88fd0076 0x30400f80ad06da 0x11120c4cf6b0077) (w 0x245462586c119b2 0x7c01d8107127a 0x62400f83c518ba 0x68c2348088838f)) (q (w 0xe6c26982610113 0x331443889210d82 0x2f46258a130f6e 0x24d448a81b31f06) (w 0x13d400f803b000a 0x68e0c481c7003e 0x8a0e3c5050015 0x9f417782270426)))) (q (q (q (w 0x3d3c15c807f001a 0x68a0e4c0bd0842 0x134a0d1c03b038e 0x4a0e5c0ef1566) (w 0xb6413d42019dee 0x80e0d1801f078a 0x1b047b581cb03a5 0x7c1e286e718ba)) (q (w 0x68e101803b0346 0x81c49080890025 0x21c405e839b13aa 0x336466287b7076e) (w 0x24d41b681070366 0x140c48a67122a 0x68c3ad81c70e9e 0x4a044c03b003e))) (q (q (w 0x77c219801915c2 0x68e2e886e08033 0xc240c48ddb1881 0x62608f8089003e) (w 0x6240448f8b0075 0x2260de80188077 0x62605e82731211 0x2452044c75b0111)) (q (w 0x107c51541cb84e6 0x21c20efc2ff0622 0x25ec0d48a67029a 0x24d406281b50676) (w 0x142b2806910a6 0xec0c8801f078a 0x2f442340698182 0x1af40e48834829b))))) (q (q (q (q (w 0x1d5442986e70626 0xec00f83c507d2 0xc4c087886e8353 0x6a44288761127a) (w 0x214a087c01f0076 0x5a20d4c03b174a 0x24413680650d42 0xcec1e08ba50002)) (q (w 0x7c1e280150352 0xf1462e8069021e 0xb844284065803e 0x3dc2034c01f0076) (w 0x1b9c76786bd15be 0xb44433410f8c76 0x7c00a89290116 0x64434f80c48117))) (q (q (w 0x43c03280c10076 0x1a400f808b0eaa 0x33a4418410f80ca 0x380c64582e901fa) (w 0x22c087893d0156 0x1a601d806500d2 0x7c00a83291255 0x351c7b880c48117)) (q (w 0x1a4385836d0116 0x19600f8d2100ca 0x663ad81c10031 0x2c24370836d13b5) (w 0xf1442986e70d82 0xec0db875b08a2 0x2c5a034c0c1003e 0x1a400c801f0612)))) (q (q (q (w 0xec03281b7003e 0x6600f8d210182 0x7e20980590801 0xc4201dc04d1659) (w 0x15bc494405992ce 0x1a621e886e80cb 0x22e64580ff01ed 0x23f2060c0311279)) (q (w 0x2412062c92b0066 0x245207bc93d0066 0x309a07fc8f90066 0x3bec02c410f85fe) (w 0xaf41ce8483009a 0x6a607480f105fe 0x72617f8c6b04a5 0x24e00c80931229))) (q (q (w 0x80e47f80331269 0x1992109c0311225 0x24a11fc377062a 0x92600c80f7111e) (w 0x1261b480491ac9 0x7340e983e11455 0x7361b6839d1916 0x2e9c4de85951459)) (q (w 0x9463798e470a52 0x812129c5bb00c1 0x2fc43342058aa6 0x170c18740bf9252) (w 0x241c5b0887084d7 0xe7401d8a3a84e7 0x248401988fa8077 0xa9602d8904851f)))))))) (q (q (q (q (q (q (q (w 0x22aa15cc08f0431 0x6215ecc050aba 0x1d6466442c18696 0x99417c8831104e) (w 0x6bc09089b303c2 0x2dc42ae83bb0342 0x8541af803b041a 0x28ec645832100b2)) (q (w 0x6436f82ff073a 0x11416080bf080a 0x3140d982bc80b3 0xe244c041218032) (w 0x16fc1ca8ec906ba 0x640628121120e 0x241c098801c8243 0x4840498f590492))) (q (q (w 0x6402c80c501ee 0x142402d800a80b3 0x142400581350032 0x142400582a50032) (w 0x301202cc01900b2 0x23fc10187350aba 0x16432586471246 0x4a02cc0050032)) (q (w 0x31241318f4f048a 0x7e400940939466 0x486602858b0b0a 0x169c10a855d10d5) (w 0xb32098c39d1476 0x9fc10941f98e96 0x6bc0d9855d1062 0x2c74028812d09e6)))) (q (q (q (w 0x3a453f839b1b96 0xa640838df101e2 0x141c2d5804500d2 0x83600c84db013a) (w 0x7fe677868903fd 0x6402c80310419 0x9260778dc680b3 0xda40508877017d)) (q (w 0x28649482490446 0x284111c4050241 0xa9400540a180b2 0x78437e42658a12) (w 0x1641b48e691456 0x2840328559080a 0x241202cc01905fe 0x1660508059041a))) (q (q (w 0x9244d981e70115 0x6426d8923018a 0xc3404540a1800a 0xd5a045c00505fe) (w 0xfdc098808b0c2a 0x2652106c0590142 0x9262618d6f12e2 0xcc02c80a1041a)) (q (w 0x12ac10840a18032 0x66c66c886e841b 0x4644898585001a 0x30141ff8c3901fa) (w 0x1b742618d6f00b6 0x136c050892904ca 0x97c47d40a18032 0x1620cdcc311366))))) (q (q (q (q (w 0x1942ac88ff0116 0x1fa2045c0190142 0x1564483819b03f2 0x28403280590116) (w 0x284400808b8032 0x784311891e8337 0x13b20fcca2b1ee2 0x29fc1cb80e906d2)) (q (w 0x41c6f88cdb03f2 0x6cc473893111e2 0x19402c80190a0e 0x64050808b120a) (w 0x164446821280b3 0x66c49e804500d2 0x23c449889050a0e 0x16600c80a10116))) (q (q (w 0x1241db835f0391 0x14110839d1916 0x14244fd87d704e6 0x6401984db0366) (w 0xd7c087408b80b2 0xbfc635800506d2 0xa4c1cb810e8143 0x2841de83b71456)) (q (w 0x31ac00281b30296 0x28600c850905fe 0x2afa087c09d11fd 0x43c050414b85da) (w 0x22e02c808b0032 0x218c106842919ad 0xf6c21084151efe 0x3f408c807f016e)))) (q (q (q (w 0x7641518b7d09f2 0x2de02d800b1892 0x2da08ccd531211 0x3dac09a40b78116) (w 0x2dc00c85890032 0x2de02c8d470116 0x5da0cdc03308b1 0x1d3425985ad0d2a)) (q (w 0x1624018865d120e 0x2dc0bbc0190336 0x24c4050408b8116 0x200202cc08b00b2) (w 0x22c02c891300b6 0x114446886e816f 0x24c447880591226 0x2dc07b8507127a))) (q (q (w 0x26202cc0190116 0x142402c81e3000a 0xcc430408b8032 0xde4096409990e2) (w 0x9b403389d70fae 0x21dc0f082db0526 0x142436f89c30642 0x6cc02c836d0032)) (q (w 0x140628203080a 0x1ba045c08b0032 0x143eb839701d2 0x78c4eb836d0532) (w 0x6428481b3015e 0x7fc2068012815f 0x164057808a816f 0x1640f180a08117)))))) (q (q (q (q (q (w 0x14bc395408b8116 0x2be0a78d708143 0x53e485822311f1 0x257c06683a10025) (w 0x7262a583c71e6a 0x7e00f85730355 0x23d20d5c1bd0391 0x6f616d88e105a6)) (q (w 0x6ac438801110cd 0x2adc0de80448393 0x6428381e30392 0x1bc15c81da837b) (w 0x10340138e6901d2 0x37c408381d3072e 0x2f4431890905fe 0x6f446c8915008a))) (q (q (w 0x141c0f1836d1ed6 0x9e02c808b0032 0x6f6009853b08c9 0x6ac4388aa70b02) (w 0x7261e38127017a 0x48a077c70b01de 0x5fc1e184270c2e 0xdc11f81c9008a)) (q (w 0x141c0f1870b01de 0x113c0e840378032 0xc043df82c9026e 0x76c03782ab0772) (w 0x3c4074840d0572 0x2364022886306da 0x24242dd806103c6 0x24541c88507017a)))) (q (q (q (w 0x9c7b580370bce 0x74c00c80590116 0x6ac3f4402780b2 0x6a201bc02700b6) (w 0x3fc08c814f0c2e 0xdc48688d911f2 0x9e013808b0032 0x74a01bc53b0509)) (q (w 0xda013c059004e 0x49c05e8465154e 0x70a022c581006f 0x2a045c0190412) (w 0x88409f40e98a12 0x2092077c059004e 0x12cc02d89070196 0x64101813e8197))) (q (q (w 0x3c6077802700b2 0x12d443280711051 0x2f44908753111a 0x1c600c85070fea) (w 0xe2c44b844f01b9 0x9c038805881bb 0x372038c0ef01e2 0x3761b680190c3a)) (q (w 0x141c48488dd0285 0x37405e836d0032 0x3c4283802700b2 0x1640f180710032) (w 0x14bc2208250804f 0x3cf42dd896b04a6 0x53405e81211092 0x1bcc093884b000a))))) (q (q (q (q (w 0x211400c803310a6 0x210c1b6802700b6 0x2f2c4294059804e 0x100c00c80270066) (w 0x16402d88510126 0x20d2038c0271086 0x24e013807106d6 0x1c042a2869b106d)) (q (w 0xb9c20d849d0026 0x51c1318f4f00fe 0xd740138851024e 0x210c02c80710126) (w 0x123c0064059804e 0xf6c145858b0a42 0x270426a8541040a 0xf6c00640718986))) (q (q (w 0x49c03f80f9161e 0x1f7450280128127 0x68440a8515011e 0x1cbc09380b3007a) (w 0x1642ac88510966 0xb2c41a403d804e 0x9c4228093007a 0x1642ac88511a96)) (q (w 0x39a4003403d804e 0x140c013884b000a 0x211417f801900b2 0xf4429814d0022) (w 0x1642f3855910a2 0x56c5164007804e 0x14296805f0146 0x20d201ec0271096)))) (q (q (q (w 0x320c32b803d0356 0x16ec030836d12d6 0x6401381810de6 0x9c422819d029a) (w 0x2a9c00f403d8032 0x2f401e8853006e 0x6442284b30062 0x2124093805909b6)) (q (w 0x9a200fc027000e 0x78406b821500fe 0xdb44e181df0a22 0x49c42586df0642) (w 0x10fc0c08337029a 0x67402c801f0a06 0x9c00388490032 0x7e013831a800f))) (q (q (w 0x60400382090299 0x9c00c801f1086 0xfdc3138130803f 0x1c4258cbf1092) (w 0x64013803310a6 0x2f40138843108e 0x60428180dc807b 0x1c01e801f004e)) (q (w 0x1e013814d0032 0x7e03d81631209 0x9e1f9849b0835 0x8ec48389cb02c1) (w 0x1c0028091004e 0x1ec00f88fd080a 0x244058401f800e 0x3546924027880a))))))) (q (q (q (q (q (q (w 0xbfc003811f000a 0x1a01ec39d009a 0x2fa013c01f004e 0x1c08f81cd007a) (w 0x9e0138019018a 0x3fc20283f70261 0x7c01380191216 0xfcc4728012803f)) (q (w 0x2442598b0702a6 0x7c0038035000e 0x8ac031860e804f 0x7041b7864c80b3) (w 0x4ac00380190dbe 0xd426d8027024e 0x7e0038091003e 0x5cc1a183db05f5))) (q (q (w 0x9e202809107ee 0x1c08f833702e9 0x74c07a80190a06 0x1c08f89c3066e) (w 0xc42030c019003e 0x1c08f830f01da 0x1a4079882480c7 0x15745df89050032)) (q (w 0xafc1dd873b036a 0xd7c01d82b3056a 0x283c026822100c6 0x258c07e83130092) (w 0xe7417f85e7003e 0xee2f380050476 0xdac66885bf120d 0x1c01385e7003e)))) (q (q (q (w 0x1b2c67780cc8093 0x12404c89d5139a 0x9c48384050032 0x29d40924049800e) (w 0x85450e839503fe 0x1b64202859301ca 0x55c003867d02a6 0x12448385e7003e)) (q (w 0x2fd2024c007004e 0xb7c0c7819307e6 0x2dc0dc840d0c9a 0x19f400380190dbe) (w 0x241c0a980490132 0x101400380270032 0x144410a80e4804f 0x10142c9815706d6))) (q (q (w 0x24f4003811f0156 0x179c00f814900c2 0x12600c80270062 0x6e41ca83510c99) (w 0x12443789d5016e 0xc40a48061127a 0x642f386df004e 0xec013c405000e)) (q (w 0xec28186e88077 0x642028027073a 0xd3200fc5e7003e 0xc3c0168007023e) (w 0x6428182ff0622 0x45422e8094804f 0x1f3c05081788077 0x34ec2b1855f0f5e))))) (q (q (q (q (w 0xdb40f48027072e 0x1463581751cd2 0xcdc17f8007023e 0x223446b40498032) (w 0x24a44918060809b 0x5240244061803e 0x6401880610a06 0x2bc5c681508093)) (q (w 0x1b7c0d0815d0c9a 0x27dc0758007000a 0x1202031c36d0032 0x18c1de8a130526) (w 0x52401681c901d6 0xbfc00289f71456 0x64018806106da 0x126003804900f6))) (q (q (w 0x1ebc70f815508a5 0x258c01083970902 0x1c00280fd06de 0x6428182ff18d6) (w 0x349467f81648043 0x19340dc886f11ae 0x1c00286df0042 0x6417f8e690b76)) (q (w 0x3ac24089628043 0x21bc4fb80fd19fe 0x704446804d0c9a 0x2ac734802100f6) (w 0x184024810f127a 0xbfc08f80050dbe 0x12600c8031000e 0xef40d0896f0c99)))) (q (q (q (w 0x4ac10a802305b6 0x7840168127189a 0x1b7c1b681d31456 0x11f447f8091000a) (w 0x185c17f8e690b76 0x31400385ef051e 0x8e00c801f0092 0xbfc734800502e1)) (q (w 0x1341688068809b 0x23fc011890502ee 0xa3c30b85bb08fa 0x31417f80070bde) (w 0x8e00c801f0092 0x15ac2b4815d1bd1 0x25041db8645089e 0xdb4002819f12d6))) (q (q (w 0x1e440a24049873a 0xa4472385a509fa 0x145c70f802717c2 0x35fc281800500c2) (w 0x159437980190e72 0x15944fa81490e26 0x6437980310a06 0x1932024c0230092)) (q (w 0x8407e807b0382 0x2ac08786df1916 0x640188007023e 0x8c00f804900ca) (w 0x11dc0e740218032 0x2504586865704d6 0x17bc47d819f13ee 0x23fc00382ff073a)))))) (q (q (q (q (q (w 0x84011836d0de6 0xb7c24e806c8093 0x3d3c4e68207001a 0xf4034842113aa) (w 0x12448280070046 0x1932010c0190042 0x8b404c40238372 0x1c00286df002e)) (q (w 0x12600c802109b6 0xaec12d8be90ed5 0xef41cb82930f5a 0x2640d68c9701d6) (w 0x1402480f716c2 0x24ac17f8c6b126a 0x91c51589f7005a 0x136c00f80330986))) (q (q (w 0x840cd80190042 0xcc07d402d8032 0x64016819b0032 0x47c0e6402d8042) (w 0x21ba024c02d000e 0xf400386df0046 0x8464580fd09b6 0x1c2011c02d0032)) (q (w 0x124261802316d6 0x273443240238042 0x6426180bb0bde 0x185c010801f000e) (w 0x371c494402d8032 0xc4c010801f005a 0x7c1c8402d8046 0xf6010805b0032)))) (q (q (q (w 0x2c32016c023005a 0x1a024c39d0bd2 0x6e400c86df0c9a 0x1244338115009b) (w 0x840038a3b0626 0xf40168023003e 0x17bc79c402d8046 0x7c0038023005a)) (q (w 0x7e00c80210066 0x8600f8d4710cd 0x7c00c86df07f1 0x8e0038115000e) (w 0xb600381110099 0x220c01683130041 0x21c03e800d000e 0x20ca010c0070046))) (q (q (w 0x220c010892b0216 0x234043807d001a 0xcc003802300ce 0x3fa010c019003e) (w 0x7c26d80210236 0x247a010c05b0032 0x8e00f89291996 0x168a016cc4900e1)) (q (w 0x7c01180651996 0x3dc2011c0210032 0x241447d82d10c6e 0x1c2f78021003e) (w 0x6e45718c66807b 0xf401881f911ae 0x7c00385ef0046 0x7c36f82370032))))) (q (q (q (q (w 0x17bc2d140238032 0x1262f788fa807b 0x13600f80210115 0x36c11c804309e1) (w 0x1f242b18d7d14fe 0x34ec01380ed03ce 0xdb40e98cf7002e 0x1c08f80050bb2)) (q (w 0x7c17f8b7303da 0x78c02680190a06 0xf8c10d40278046 0x82447d8d4d0382) (w 0x6400f802106da 0x2192021c2ff000e 0x3401c839910fa 0x3ac7268cad0282))) (q (q (w 0x28ac0f0800301ae 0x74c104839b072e 0x6400f85d906da 0x10c003802100f6) (w 0x7c36f81e3046e 0xe03d80190046 0x8e0038021004e 0x1874010803d000d)) (q (w 0x9e00f80190046 0x18740108049000d 0xe600f80190046 0x228c01ece4f0d25) (w 0x1b7c1b68017046e 0x2ac01c8503000a 0x1874003811f004e 0xc00f80190046)))) (q (q (q (w 0x8ba001c0070042 0xc9468c40078aba 0x1b3c12b40198006 0x7e0018325139a) (w 0x662ab895f0031 0x95a010c0030585 0x283c12082fd03c2 0xd8c11a8425042e)) (q (w 0x287c4ad871506ba 0x1bcc0028b0d0c8e 0x842011c003073a 0x3403b82f300aa) (w 0xa74040836f0042 0x9e001840d0372 0x219c495809b1056 0xe628180051246))) (q (q (w 0xd52021c30b0465 0x6cc38a8c070192 0x1263798005073a 0x1dac3d689e71bad) (w 0x10e0018042809b 0x27c451683ad1749 0x2945d540558de6 0x294425f8dab1b36)) (q (w 0x18608380050f8e 0x18e43381ab1215 0x134c1a0824504c1 0x26f2034c0030986) (w 0x1c4a0406d93ce 0x1e3c3e54007873a 0xc1c5e183ed021a 0x283c19986750bda))))))))) (q (q (q (q (q (q (q (q (w 0xe7410e81fb175e 0x1de0d68c3480e3 0xbca03dcd4b0301 0x32040c0030376) (w 0x1aaa03cc0790106 0xb3c16389eb0b42 0x217c1f98ed51422 0x8ca041c67f0942)) (q (w 0xc12b40878006 0x23e001830a8117 0xaba04ac00303e5 0xc4e440a38006) (w 0x2be001826e8157 0x9d2058c0030671 0xc19f40b38006 0x2ee0018380816f))) (q (q (w 0x2d6a05fc00306f9 0xc5ae40c98006 0x35e001879881ab 0xe1a06dc003050d) (w 0xc1c640dd8006 0x3ae001842a81cb 0x124a076c0030539 0xc18e40ef8006)) (q (w 0x3ce001829e81e3 0xada07ac0030541 0xc28e40f98006 0x436001866c8217) (w 0x1532088c0030cdd 0xc0bd41198006 0x48600181f68237 0xbc2091c00305c9)))) (q (q (q (w 0xc14041258006 0x4de00186c88263 0xaa209fc0030319 0xc0fe41438006) (w 0x51e0018194828b 0x29a071c00301c5 0xdbc09d40038006 0xdc41d340a795c6)) (q (w 0x256c4a08b0d06c6 0x28e051824e8293 0x211401a80ff1221 0x5360e080a6806b) (w 0x1a20a7c77d0025 0x28a40a1883504c6 0x219a0a8c1190de6 0x130c61b899300d2))) (q (q (w 0x5441338007022a 0xb408c86f31452 0xec36180e4800f 0xee05e85fb022a) (w 0x20d4034cc3700d1 0xb408c86f31452 0x12b2003c0070076 0x13e449383e50c32)) (q (w 0xec5b68143177e 0x213c1ce85fb022a 0x1e05e8007123a 0x33a420e83db06dd) (w 0x3960468627096e 0x1c447e86e5104a 0x23ec05580718c3a 0x2ae05e88430322))))) (q (q (q (q (w 0x2a40a283db0081 0x38c0dc81bf06de 0x49c0a980a7027a 0x2ac03880a78122) (w 0x1c0c8884311f6 0x8f44374007817a 0x2f406b82210092 0x4ca038c069005a)) (q (w 0x40c59c87b107de 0xd843d087a90ed2 0xedc5b88221052a 0x1c2054c39d16be) (w 0x308449c401b8036 0x6c034802d10da 0xac3e6401b800e 0x153c3d887810eda))) (q (q (w 0x6cc06b84c10faa 0x16ec112402b817a 0x2f845f8802b064e 0x32437d83490186) (w 0x2dc44f18103052a 0x2a419183b71696 0xe74074804906aa 0x6c48188fb11fe)) (q (w 0x1c00280d70366 0x2ebc4854007817a 0x50c5df83e50c3a 0x45401d81d909f2) (w 0x6e05e89090bf6 0x218a015c02d1225 0xedc015837300d2 0x1a4201402b873a)))) (q (q (q (w 0x244447c801b0056 0x4fc58a4007800e 0x134a00dc007078a 0x1bb4360810b0d22) (w 0xf14056802b827e 0x46200dc01b000e 0x157405e80d7174a 0x273400d828b0a36)) (q (w 0x1c2618c03040e 0x46461088348093 0x310c05e812101ae 0x1b5c2e980070036) (w 0x15c2024c0070092 0x134c130835901fa 0x12448586d70986 0x1c600d8007002a))) (q (q (w 0x2a6003863b0219 0x218c00382590891 0x12405480710806 0xfc06b88428093) (w 0x6c47c80070dbe 0x213a003c0bd0092 0x3200dc14300f6 0xd14066803f87ea)) (q (w 0x54c66f816909a6 0x1c00d80a68093 0x1c08c8031109e 0x1c617b80128037) (w 0x75c07180a301b5 0x352c00d407b880a 0x6e0038f47000e 0x3a4a051c0310231)))))) (q (q (q (q (q (w 0x6c08c813f078a 0xeaa054c0071e8e 0xbbc130848d093a 0x2f406d84d30162) (w 0x2b667e88348157 0x101c36086c30155 0xaa055c3c5027e 0x6e054801b078a)) (q (w 0x2844045827d041d 0x1274015ce810262 0x25c41028ed507e6 0x2f436086c309a6) (w 0x30e334820e8153 0x2f42108019003e 0x13141ea814e8033 0x7e26984d90d96))) (q (q (w 0x12743668c3f0055 0x81476a83f30efa 0x189c05e80a9003e 0x1c018869f124e) (w 0x6c08c8031109e 0x7e0038f47000e 0xb52015cd4b000d 0xac00f40a98372)) (q (w 0x326090897a803f 0x83a066c8350eaa 0xc5c10740b18162 0x2f2c4b8835d0116) (w 0x18ec2e986c10d86 0x2f400a872f0eaa 0x46400c80cd035a 0x22a00cc01f0036)))) (q (q (q (w 0x127409887270186 0x2f44b884d3040a 0x6e35e86c10d86 0x660038f470031) (w 0x7e090810b0dd9 0x1b041538971041d 0x48437680ef003e 0x6200fc63b017a)) (q (w 0x60442740198056 0x24742d1891e8057 0x6c09f40c3817a 0x1d540d18c4b0c76) (w 0x244c00382131222 0x193c017401b8032 0x41c1ce889f0a1a 0x136c0db8909005f))) (q (q (w 0x2f400380190016 0x9403040078036 0x1a005c10714f2 0x2f447d801980b6) (w 0x30c69e81888037 0x164c48f801b09b6 0xdba030c0bd000e 0x21609d8141010a)) (q (w 0x33600381430382 0x287a06dc0bd108e 0x20c5fe40e38c36 0x122431383c705aa) (w 0x38c48b80bd0382 0x6c00380db108e 0xc142124083817a 0x120c2b582bf0be2))))) (q (q (q (q (w 0x2d5440c87150666 0x1bcc1ce8107174a 0x18400d80830a0e 0x1d6c064884680c3) (w 0x1bba041c0bd000e 0x1d6c713813f078a 0xe7400a8917000e 0x247405e8083020e)) (q (w 0x6e05e801b00c2 0x210a030c05b0269 0x50c053408380b6 0x29c0418006814f) (w 0xa5c0278a0e8107 0x2c3423b8647043a 0x187421d839d1282 0x22a027c01b0de6))) (q (q (w 0x90450781e105fa 0x5241d8835d042e 0x10ec027805512b6 0x20c30e8b0d0c8e) (w 0xe7403081190de6 0x13e00d8005000e 0x64202ac1170279 0x2412027c04f0032)) (q (w 0x18600c8007026a 0x6ac43080c71aad 0x1841ce804f000e 0x8c410040618032) (w 0x24143ac845b0a92 0x1a041c019000e 0x22448140c98356 0x186003801900c2)))) (q (q (q (w 0x20c030811d10c1 0x9da00cc019009e 0x256c02f804f82b2 0x2b41b98535076e) (w 0x15a438a80c9106a 0x212c00d80051282 0x50c0c086f3073a 0x954583405f8032)) (q (w 0xd140c58ed507e6 0x50c02f8f3d0126 0x1a02fc0bd000e 0x370a02fc05f029a) (w 0xe745d283b7009e 0x2b41b9837f0a6a 0x1bcc21d80c9106a 0x1402f81811096))) (q (q (w 0x213a027c0190036 0x172027c04f019a 0x2d542f88065080a 0x41c1ce8dbf0666) (w 0xba02ec50709b6 0x17400d80190a0e 0x30d2017c04f0032 0x6ac1ce886d082e)) (q (w 0x25c49c811f000e 0xbe027802f000e 0x1d8a027c0a30031 0x10943ff865b03de) (w 0x1adc182829b0cf2 0xccc2388051057e 0x227c6a084831d42 0x38c1ce8b4b16aa))))))) (q (q (q (q (q (q (w 0x16ac0278507020e 0x13e00c801b0c3a 0x18745d2856b0045 0xbc02780190036) (w 0x90c0148b7e8033 0x1eb43e1876b03d6 0x2c4043401b8f5e 0x36140824023817a)) (q (w 0x24e41b9887b105e 0x12cc0d5886d012e 0x6600c8007005e 0x290437986731031) (w 0x1b044cc8b0904f6 0x1d6c259863b1896 0x1e05e80070032 0x12200cc07102d1))) (q (q (w 0x64259809115fe 0x49c2598489078e 0x1e5c04a4019817a 0x50c42740298ed2) (w 0x50c042402f827e 0x2f40538846809f 0x294146806c80a3 0x103410c84bf1052)) (q (w 0x21940338b1d01aa 0x1dfc09687b7004a 0x6cc00b8cc519b6 0x141c48c81071242) (w 0x17600380bd051e 0x248402e80451211 0x1c05e828f0062 0x248401980c300a2)))) (q (q (q (w 0x1c05e8005123a 0x210c019885280a3 0x1c0a1802f00bb 0x1a542c781b0805f) (w 0x1c01d890701ea 0x176003805c80bf 0x1860a2811112e1 0x1c6048813d12de)) (q (w 0x17e017805f00b9 0x17c0c8803b109d 0x1a54742403b805e 0x17e003893b01ea) (w 0x24409e80611cf1 0x50c02f40618286 0x46401d802b0062 0x4c2c380f28077))) (q (q (w 0x1d2c05f82f5040a 0xb4483805f8d2a 0x20e00380f7000e 0x20c435d827103e1) (w 0x35415c8307097e 0x24f40ab840d032e 0x1ba042c0070366 0x21bc07383ef030a)) (q (w 0x6cc0128cdb010a 0xc8c0968397020e 0x6cc05c8a571792 0xfac04e80310b76) (w 0x1be08386170a0e 0x24f403780450425 0x1404180070062 0x57a01dc03b00a2))))) (q (q (q (q (w 0x17c49d406f800e 0xee01d8939000e 0x174038c02f00e1 0x24461b80548107) (w 0x20c481884f005e 0x1e944f38824805f 0x1034101806f0572 0x295c0038069120e)) (q (w 0x16ec0d985091792 0x5c04c87b70c2e 0xec00281b30a12 0xbe0038051005e) (w 0x1c2c02d8045120d 0xbc07f803b000e 0x9844e0402f800e 0x1d9404787fa80ab))) (q (q (w 0x2e6c034c00d09a6 0x30dc261899f00aa 0x240c36d870b00b6 0x1ba041c0071276) (w 0x295c5e4806f8f4a 0x20a042c5bb171a 0xbc01d85e7187a 0x3e1c5f5402f817a)) (q (w 0x1aa2041c5270e22 0x224c42940878ce2 0xd4009854b028e 0x140c044c20713aa) (w 0x29c4294093800e 0xfd406e4095800e 0x1240b4841d02da 0x2441038013093a)))) (q (q (q (w 0x49c0a189d5009e 0x28413c89bc8093 0x331c039404f8a52 0x2f24146804f1ac6) (w 0x185c2dd87b714ae 0xae440a81db009f 0x212c2c98049081a 0x24c04480950092)) (q (w 0xbc028803b000a 0x6d40274073800e 0x21a40a1803d009f 0xf62818017106a) (w 0x22638581430031 0x1c2c044804510a5 0x1cc01e8035000e 0x144017803b000a))) (q (q (w 0x140c00b403d800e 0x1dd4050865080e7 0x22dc02780750ef6 0x9406a8307097e) (w 0x2f2466d8a57025a 0xfac08385bb0366 0x1402027c5070c2e 0x9469d80290f82)) (q (w 0x1edc1d28a57025a 0xae441381db13ce 0x72448a890d081a 0x41c283811f0e16) (w 0x185c0028157009e 0x5c0274029800e 0x114438404f8a0e 0x13fc22a4075800e)))))) (q (q (q (q (q (w 0x3c745c083b30f6e 0x16ec1b981a5156e 0x218a044c6170e16 0xa4027808900ea) (w 0x1c2c002810707d6 0x14401d803d0a0e 0x158c6164029805e 0x13e030884e807b)) (q (w 0x258401b40618052 0x119c165800d078e 0x1c2c02281c6806f 0xa4030893b0076) (w 0x26f203ac007005e 0xe6c0d98371051a 0x24e2b18e9a8113 0xe6c044810100d9))) (q (q (w 0x1b608384090126 0x83404f814b01f1 0x1b44178c0d0376 0x6cc66287b7081a) (w 0x14400280371222 0x24ec496803b0e16 0x1d4017802900c2 0x196438c4037800e)) (q (w 0x5ac299837302ce 0xe6c299837300db 0xf601e8cc5186a 0x105c01e80451221) (w 0x144002803710da 0x24ec496803b0e16 0xbc0148061023e 0x24aa014c00700ea)))) (q (q (q (w 0x1c48380290492 0x4f402c800c805f 0x50c048840512e2 0x10c09b8111016e) (w 0x50c014892b0002 0x35201bc00710a6 0x19c02380df0332 0x6cc66d812d004a)) (q (w 0x21c40d58125122a 0x1c28381070002 0x1164f387a88077 0x9407380470099) (w 0x3c743db812d0efe 0x24d4202803b034a 0xc449e8507020e 0x24ac0178037000e))) (q (q (w 0xbe00380050052 0xbc01980711085 0x3b5413084d2806f 0x8a4057808a8077) (w 0x23c263803b0496 0x37c15880e0809b 0xf6c24c81250082 0x13403f800d028a)) (q (w 0x1034020c0bd016a 0x20d40a188490062 0x2122026c0290286 0xea024c0290092) (w 0x7542638043049a 0x12401dc00700f6 0xf3c09e4049809a 0x20d404880bb0282))))) (q (q (q (q (w 0xa4026804910ce 0x13600880348093 0x1c01488490a06 0x14400b804c80a3) (w 0x46402480291092 0x62026c0070062 0xd200cc1430062 0x124026801900e6)) (q (w 0x1400380310232 0xea00cc02f006e 0xde20681230082 0x3da01dc0070132) (w 0x142401d801700be 0xee0038029018a 0x1401d801101fd 0xa4062802f0032))) (q (q (w 0x114415403b800e 0x9415c804703ba 0x6cc09687b70efe 0x248c4338063081a) (w 0x141c083803300ca 0x8541f288cc8083 0x15c2ae8daf09e6 0x140208405020e)) (q (w 0x12c4a740418a0e 0x11c6e583310d72 0x4b43bf802501ce 0x41c02081a51e3a) (w 0xec0148507000a 0x15200cc019005e 0x24ec481802f933e 0x1d9201dc0070032)))) (q (q (q (w 0x19f400183f718f2 0x1c261893b0db2 0x24ec48180d10076 0x1c0148019124e) (w 0xee00c804e8007 0x302c00980df0cd5 0x29d40ff8a090212 0x30d42cc83950aba)) (q (w 0x1b6401b886d0a66 0x17c49c85050366 0xc01d84050cfa 0x6449d8029124e) (w 0x444934003800e 0xc488893b0052 0x252001c0070032 0x46001813f00a6))) (q (q (w 0x9a407882270165 0xf14203807f001e 0x24f409f8043002a 0xf2007c0070006) (w 0x24540e388710806 0x47c0028b170156 0x3c3858011126a 0x2c5448389210002)) (q (w 0x1c001813f078a 0xc09f8053017a 0xc401689068007 0x1c001801f1276) (w 0x241c0418084801f 0x24d404d88a3036a 0x3ec10e81e50c3a 0x2f400180071242)))))))) (q (q (q (q (q (q (w 0xab432980868023 0x4441981c5011a 0x21c44ea8b3d0ce6 0x7c490893b002e) (w 0xc00380bd01f6 0x189c7728a408023 0x4c24e80111256 0x21c44ea8125040e)) (q (w 0x3c08c875d002e 0x245400080fb003e 0x1c05e800510a6 0x17c08c400f8006) (w 0x157c3e74011801e 0xa342cc8cc71a76 0x149c2348283036a 0x6e416a80131052))) (q (q (w 0x21944ea8207004e 0x2474147850300e6 0xc0028919108e 0x1ba00cc007017a) (w 0x2092014c39b072e 0xccc14180fd04ba 0x16ec10e81e50052 0xa6001861d11fe)) (q (w 0x3a0450882c70a79 0x3143138ed507e6 0x11a424e86830052 0x240c10389d50026) (w 0xc05e802f0e16 0x840064029800e 0x393c785813900fa 0x111c00d400d82ae)))) (q (q (q (w 0xcc41cd83970d66 0x26c00680fd0666 0x36ac28181e508f2 0xc30c821f043a) (w 0x1ffc33d8b3c8037 0x1edc1cd82e30f4a 0xc174892d0776 0x20ba010c1b5000e)) (q (w 0x4c2348021004e 0x1400d820713aa 0x2a200dc0190052 0x1c2c04d8a5b0a4e) (w 0x3332010c0030a06 0x3401c868b0c4e 0x81c009849d02ae 0x84003800313aa))) (q (q (w 0x14f2006c0030c3a 0x3a040118a111486 0x1df409783f30d9a 0x189c6058013109a) (w 0x81c4ea86d90cfa 0xa400d800d124e 0x2f400c870b000a 0x23c011400d8006)) (q (w 0x6ec0408b7700f2 0x205400dc0ed096e 0x210c30e85030136 0x3442782671096) (w 0xc0178019000a 0x59c5ff80c4801b 0x209432b86f501ca 0xe6c17487190e2e))))) (q (q (q (q (w 0x14cc1db83bd00d6 0x80c04c80c7035a 0x8600380030066 0x2e6c61b8c3d00d1) (w 0x240c10584c30db6 0x6438580050042 0x1c05e800f006a 0x8402e884e8043)) (q (w 0xdbc08980ce8043 0x26c40b802799d2 0x136c385807310d2 0x187400280030a06) (w 0xe6c03b40298006 0xbe43d8002805b 0x21b40178027105d 0xd400c870b0052))) (q (q (w 0x1c01084db001e 0x213c03988348033 0x1400680210032 0x1c01a800f0022) (w 0x4aa006c00f1a42 0x394756852b0d3a 0x20cc6748c89011a 0x6ac438887b0382)) (q (w 0x4c483893b0182 0xf1c244805b003e 0xc003800d10a6 0x3c1cf800c801f) (w 0x99c36780228023 0x26001800908ce 0x20d4001887b03e9 0x210c01587530012)))) (q (q (q (w 0x3c0088d2100b6 0x5bc08d400d801a 0x4c03c8acd068a 0x12dc10389d501a6) (w 0x3e09282ad0376 0x1dfc00582e30f51 0x35c08381b30f6e 0x24f4008c0bd0006)) (q (w 0x35c07d89350062 0x6605e8003000e 0x3c03383d31065 0x4c1f2849d0836) (w 0x275430c821d1596 0x5431d892b040e 0x449080191276 0xc00680d701f6))) (q (q (w 0x37b2000c0bd000e 0x24cc4f087a30c22 0xc4094893d01ce 0x248447a89350c3a) (w 0xc0d380d7020e 0x3812007c0bd000e 0x4b2009c00305d2 0x20cc25b841b00ce)) (q (w 0x87456583e50026 0x5431d892b0c32 0x21c40d3800f1276 0x3406b81070002) (w 0xc00380fb1242 0x24d41444001817a 0x21c4003800311ea 0x47c36f85070012)))))) (q (q (q (w 0x1c02d8907020e 0x1b0458486a4801f 0x72c3ad863b1256 0x34007893b002a) (w 0x448a84b31242 0x600380bd0006 0x85410e80111471 0x366c06c88b707ca)) (q (w 0x9406a8307097e 0x41c0d98cdb1e06 0x3e05e800301ae 0x2dbc00b89311f6d) (w 0x6cc66d800f1e06 0x2f400180d7020e 0x3a406b8031000a 0x2f4001800d0002))) (q (w 0xc0d78a54801f 0x4400d88268023 0x41c36f811f04ce 0xc074803311f2) (w 0x23 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,254),(1,40),(2,67),(3,127),(4,136354542624920),(5,14647111159124100120601),(6,24),(7,15033376865),(8,9408848370228186054681),(14,140754602959008),(22,68725986680861),(24,16979533911),(25,17114521721),(31,113812809334916),(45,1843415),(47,2089213),(54,170158797780176940012057972138233213337629),(64,1148532264726044808),(94,229),(101,123703514546192),(107,1026874047126118425),(116,123153423212569),(117,10335994003),(123,1134976383652405334),(135,117656066662507),(154,1139534415145148502),(222,1148541614937456844),(227,123151275712537),(363,140202765910112),(369,68722496970784),(466,4464503913092300898329),(513,123155772538913),(518,17114554525),(538,140202833731774),(559,544983385815326740),(562,140202833854684),(987,8389091360),(1179,1783483730783322156),(1195,1153061708313116883),(1208,1720453),(1210,1117016417478754424),(1244,140752589668557),(1251,436896995362414609),(1269,8781663611061588770958),(1339,262463237117301404836852572166),(1541,136354073288824),(1634,4612122917624928198688),(1680,2089209),(1921,3247018792682598375431),(1934,396332711805108244),(1947,8214593793222412480128112081969173),(2011,1819512526325678109)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2727481 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (w 0x100c7db8f371e39 0xc08380e9023e 0x243447c801110c6 0x40198005001e) (w 0x2f406b400f801a 0x19c04040118006 0x41c4e3812d105e 0x6cc2068c0b0006)) (q (w 0x158c03640139a42 0x14cc01683730b32 0x24e4662801310da 0x24b400281b300be) (w 0x40088d21123a 0x440e380bd001a 0x3c16b800f001a 0xba4065400f8002))) (q (q (w 0x218407b8373077a 0x1c02d8903026a 0x29dc22f40078006 0xc002810f10de) (w 0x1edc0058936800b 0xc2838869074a 0x16044dc81bc8017 0xdcc1db8395086a)) (q (w 0x3c0c00282e30016 0x1c02d85070062 0x243a9801d0342 0xe0018d21023e) (w 0x27ac0758971007d 0x60c0c3817d12ae 0x11944ba84350d06 0x1d4c00e8d210b02)))) (q (w 0x3c000800d0006 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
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
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h32 h36 h42 h56 h58 h59 h64 h74 h79 h91 h96 h100 h106 h108 h120 h122 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2727481 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3821,(R u1 Z3 1),(R u1 Z3 1)⟩,Z925,Z1817,Z2632⟩,⟨⟨Z178,Z3992,Z178,Z178⟩,(R u85 Z1062 85),(R u101 Z1987 101),(R u120 Z2839 120)⟩,⟨⟨Z516,Z4128,Z516,Z516⟩,(R u57 Z1242 57),Z2222,(R u121 Z3137 121)⟩,⟨(R u79 Z755 79),Z1536,(R u79 Z2418 79),Z3390⟩⟩,⟨⟨⟨Z35,Z3904,Z35,Z35⟩,(R u27 Z954 27),(R u37 Z1874 37),Z2675⟩,⟨⟨Z288,Z4014,Z288,Z288⟩,(R u85 Z1104 85),(R u120 Z2045 120),(R u120 Z2905 120)⟩,⟨⟨Z566,Z4147,Z566,Z566⟩,(R (R Z1338 u74 74) u122 122),(R u101 Z2317 101),Z3200⟩,⟨Z777,(R u27 Z1566 27),Z2464,Z3505⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3927,(R Z87 u74 74),(R Z87 u74 74)⟩,(R (R Z1011 u28 28) u148 148),(R u101 (R Z1904 u69 69) 101),(R u100 Z2693 100)⟩,⟨⟨(R Z375 u136 136),Z4037,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u21 Z1143 21),(R Z2086 u42 42),(R u121 Z2937 121)⟩,⟨(R (R Z617 u74 74) u108 108),(R (R Z1443 u91 91) u96 96),(R u106 Z2361 106),Z3260⟩,⟨(R u79 Z810 79),(R u37 (R u1 Z1666 1) 37),Z2541,Z3639⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3951,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1032,(R u101 Z1939 101),(R u120 Z2790 120)⟩,⟨⟨(R u65 Z449 65),Z4089,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u32 Z1190 32),Z2174,Z3085⟩,⟨(R Z692 u142 142),(R u32 Z1503 32),Z2385,Z3318⟩,⟨Z883,(R u106 Z1756 106),(R Z2591 u122 122),Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3865,(R u1 Z10 1),(R u1 Z10 1)⟩,Z929,(R u100 Z1850 100),Z2641⟩,⟨⟨(R u100 Z183 100),Z4000,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u85 Z1068 85),(R u101 Z1997 101),Z2849⟩,⟨⟨(R u27 Z528 27),Z4133,(R u27 Z528 27),(R u27 Z528 27)⟩,(R u121 Z1268 121),Z2242,Z3155⟩,⟨(R u79 Z762 79),Z1546,Z2425,Z3418⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3910,(R u1 Z39 1),(R u1 Z39 1)⟩,Z969,(R u37 Z1879 37),(R u120 Z2680 120)⟩,⟨⟨(R Z297 u69 69),Z4020,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1108 85),(R u120 (R u100 Z2049 100) 120),(R u120 Z2909 120)⟩,⟨⟨(R (R Z588 u28 28) u140 140),Z4152,(R (R Z588 u28 28) u140 140),(R (R Z588 u28 28) u140 140)⟩,(R u27 Z1355 27),Z2332,(R Z3207 u122 122)⟩,⟨(R u32 Z791 32),(R (R Z1601 u91 91) u96 96),Z2476,Z3521⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3933,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1016,(R u37 Z1908 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z396,Z4043,Z396,Z396⟩,(R u85 Z1157 85),(R u121 Z2102 121),(R u121 Z2941 121)⟩,⟨(R u79 Z645 79),(R u21 Z1452 21),(R u106 Z2367 106),Z3291⟩,⟨Z818,(R u101 (R u65 Z1692 65) 101),Z2560,Z3649⟩⟩,⟨⟨⟨Z146,Z3955,Z146,Z146⟩,Z1039,Z1958,(R u120 Z2794 120)⟩,⟨⟨Z462,Z4093,Z462,Z462⟩,(R u32 Z1199 32),Z2183,(R Z3100 u122 122)⟩,⟨Z701,(R u32 Z1511 32),Z2394,Z3323⟩,⟨Z898,Z1784,Z2601,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3871,(R u65 Z22 65),(R u65 Z22 65)⟩,Z933,(R u100 Z1860 100),Z2645⟩,⟨⟨(R u100 Z187 100),Z4004,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1076,Z2009,(R u120 Z2887 120)⟩,⟨⟨Z542,Z4138,Z542,Z542⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u37 Z2284 37),Z3178⟩,⟨(R u79 Z768 79),(R Z1550 u96 96),Z2429,Z3447⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3916,(R u1 Z45 1),(R u1 Z45 1)⟩,Z985,(R u101 Z1890 101),(R u120 Z2684 120)⟩,⟨⟨(R u79 Z334 79),Z4026,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u85 Z1112 85),(R u120 Z2053 120),(R u57 Z2924 57)⟩,⟨⟨Z597,Z4158,Z597,Z597⟩,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2344,Z3227⟩,⟨Z795,(R u32 Z1620 32),(R Z2484 u108 108),Z3545⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3938,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1021,(R u37 Z1914 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z403,Z4048,Z403,Z403⟩,(R u85 Z1168 85),(R (R (R u106 Z2164 106) u108 108) u122 122),(R (R u121 Z2945 121) u122 122)⟩,⟨(R u79 Z656 79),(R u85 Z1475 85),Z2371,Z3296⟩,⟨(R u21 (R u1 Z836 1) 21),Z1712,(R (R Z2566 u58 58) u178 178),Z3665⟩⟩,⟨⟨⟨Z158,Z3960,Z158,Z158⟩,(R u21 Z1048 21),(R u37 Z1969 37),Z2804⟩,⟨⟨Z473,Z4099,Z473,Z473⟩,(R u120 Z1218 120),(R (R Z2194 u59 59) u171 171),Z3105⟩,⟨(R Z718 u74 74),(R u32 Z1515 32),Z2409,Z3351⟩,⟨Z903,(R u100 Z1796 100),Z2613,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3898,(R u65 Z27 65),(R u65 Z27 65)⟩,Z943,(R (R u100 Z1868 100) u108 108),Z2651⟩,⟨⟨(R Z270 u5 5),Z4008,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1081 21),(R (R Z2034 u36 36) u56 56),(R u120 Z2896 120)⟩,⟨⟨(R u79 Z551 79),Z4142,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1319,(R u101 Z2304 101),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z773 79),(R u32 Z1557 32),(R (R Z2458 u64 64) u176 176),Z3491⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3921,(R u65 Z65 65),(R u65 Z65 65)⟩,Z990,(R u101 Z1895 101),(R u100 Z2689 100)⟩,⟨⟨(R Z349 u69 69),Z4031,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1133 21),(R u120 Z2057 120),(R u57 Z2928 57)⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z4165,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,Z1436,(R Z2354 u42 42),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z804 79),(R (R (R u32 Z1630 32) u64 64) u160 160),Z2488,Z3613⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3943,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1027,(R u101 Z1934 101),Z2771⟩,⟨⟨(R u1 Z408 1),Z4085,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1180,(R (R (R u106 (R Z2169 u74 74) 106) u108 108) u122 122),(R u121 Z3036 121)⟩,⟨Z675,(R u85 Z1493 85),Z2375,(R u120 Z3304 120)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u106 (R u100 Z1752 100) 106),Z2577,Z3689⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3984,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u21 Z1057 21),(R u37 Z1974 37),(R Z2829 u56 56)⟩,⟨⟨(R Z483 u42 42),Z4124,(R Z483 u42 42),(R Z483 u42 42)⟩,(R u120 Z1227 120),(R Z2218 u108 108),(R u57 Z3117 57)⟩,⟨(R Z723 u74 74),Z1519,Z2414,Z3357⟩,⟨Z921,(R u100 Z1800 100),(R (R Z2619 u59 59) u179 179),Z3811⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3823,(R u1 Z6 1),(R u1 Z6 1)⟩,Z926,(R u100 Z1845 100),Z2636⟩,⟨⟨(R u100 Z180 100),Z3997,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1064 85),(R u101 Z1988 101),(R u120 Z2840 120)⟩,⟨⟨(R u27 Z520 27),Z4130,(R u27 Z520 27),(R u27 Z520 27)⟩,(R u57 Z1245 57),Z2229,(R u121 Z3138 121)⟩,⟨(R u79 Z756 79),Z1543,Z2420,Z3412⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3905,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u27 Z956 27),(R u37 Z1875 37),(R u100 Z2676 100)⟩,⟨⟨Z290,Z4015,Z290,Z290⟩,(R u85 Z1105 85),Z2046,(R u120 Z2906 120)⟩,⟨⟨Z572,Z4148,Z572,Z572⟩,(R (R Z1339 u74 74) u122 122),(R u101 Z2320 101),Z3204⟩,⟨Z788,(R u27 Z1571 27),Z2465,Z3506⟩⟩,⟨⟨⟨Z88,Z3930,Z88,Z88⟩,(R (R Z1013 u28 28) u148 148),Z1905,Z2700⟩,⟨⟨(R Z378 u136 136),Z4040,(R Z378 u136 136),(R Z378 u136 136)⟩,(R u21 Z1144 21),(R u121 (R u106 Z2093 106) 121),(R u121 Z2938 121)⟩,⟨Z618,(R (R Z1445 u91 91) u96 96),(R u106 Z2362 106),Z3261⟩,⟨(R u79 Z812 79),(R u37 (R u1 Z1672 1) 37),Z2548,Z3641⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3952,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1036,(R u101 Z1940 101),(R u120 Z2791 120)⟩,⟨⟨(R u65 Z450 65),Z4090,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u32 Z1193 32),Z2177,Z3087⟩,⟨(R Z693 u142 142),(R u32 Z1504 32),Z2387,Z3319⟩,⟨Z894,(R u106 Z1758 106),(R Z2592 u122 122),Z3697⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3866,(R u1 Z16 1),(R u1 Z16 1)⟩,Z930,(R u100 Z1851 100),Z2642⟩,⟨⟨Z184,Z4001,Z184,Z184⟩,(R u85 Z1069 85),(R u101 Z1998 101),Z2850⟩,⟨⟨(R u27 Z532 27),Z4134,(R u27 Z532 27),(R u27 Z532 27)⟩,(R u121 Z1271 121),Z2276,Z3158⟩,⟨(R u79 Z763 79),(R Z1547 u96 96),(R u79 Z2426 79),Z3425⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3911,(R u1 Z40 1),(R u1 Z40 1)⟩,Z972,(R u37 Z1882 37),(R u100 Z2681 100)⟩,⟨⟨(R Z298 u69 69),Z4021,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1109 85),(R u100 Z2050 100),(R u120 Z2910 120)⟩,⟨⟨(R (R Z589 u28 28) u140 140),Z4153,(R (R Z589 u28 28) u140 140),(R (R Z589 u28 28) u140 140)⟩,(R u27 Z1358 27),Z2333,(R Z3209 u122 122)⟩,⟨Z792,(R u32 Z1608 32),Z2477,Z3522⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3934,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1017,(R u37 Z1910 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z400,Z4044,Z400,Z400⟩,(R u85 Z1159 85),(R u121 Z2106 121),(R u121 Z2942 121)⟩,⟨(R u79 Z647 79),(R u21 Z1456 21),(R u106 Z2368 106),(R u120 Z3292 120)⟩,⟨Z821,(R u101 (R u65 Z1698 65) 101),(R (R Z2562 u58 58) u178 178),Z3651⟩⟩,⟨⟨⟨Z149,Z3956,Z149,Z149⟩,Z1040,(R u37 Z1959 37),(R u120 Z2795 120)⟩,⟨⟨Z465,Z4094,Z465,Z465⟩,(R Z1205 u56 56),Z2188,(R (R Z3101 u108 108) u122 122)⟩,⟨Z707,(R u32 Z1512 32),Z2399,Z3325⟩,⟨Z899,Z1785,Z2604,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3872,(R u65 Z23 65),(R u65 Z23 65)⟩,Z934,(R (R u100 Z1865 100) u108 108),Z2646⟩,⟨⟨Z188,Z4005,Z188,Z188⟩,(R u21 Z1077 21),Z2011,(R u120 Z2890 120)⟩,⟨⟨(R u79 Z543 79),Z4139,(R u79 Z543 79),(R u79 Z543 79)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u37 Z2287 37),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z769 79),(R Z1552 u96 96),Z2435,Z3469⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3917,(R Z61 u130 130),(R Z61 u130 130)⟩,(R Z986 u91 91),(R u101 Z1891 101),(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨(R u79 Z335 79),Z4027,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1129,(R u120 (R u100 Z2054 100) 120),(R u57 Z2925 57)⟩,⟨⟨Z599,Z4159,Z599,Z599⟩,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2345,Z3231⟩,⟨(R u32 Z796 32),(R (R u32 (R Z1627 u28 28) 32) u160 160),Z2485,Z3546⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3939,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1022,(R u37 Z1915 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z404,Z4049,Z404,Z404⟩,(R u85 Z1169 85),(R (R (R u106 (R Z2166 u74 74) 106) u108 108) u122 122),(R u121 Z3026 121)⟩,⟨(R u79 Z657 79),(R u85 Z1481 85),(R u106 Z2372 106),(R u120 Z3298 120)⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z1734 u36 36) u42 42),(R (R Z2567 u58 58) u178 178),Z3666⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3981,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u21 Z1049 21),(R u37 Z1970 37),Z2806⟩,⟨⟨Z476,Z4100,Z476,Z476⟩,Z1220,(R (R Z2195 u59 59) u171 171),(R u57 Z3106 57)⟩,⟨(R Z719 u74 74),(R u32 Z1516 32),Z2411,Z3352⟩,⟨Z904,(R u100 Z1797 100),(R (R Z2615 u59 59) u179 179),Z3755⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3899,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u27 Z944 27),(R (R u100 Z1869 100) u108 108),Z2656⟩,⟨⟨Z284,Z4011,Z284,Z284⟩,(R u21 Z1083 21),(R u100 Z2042 100),(R u120 Z2899 120)⟩,⟨⟨(R u79 Z556 79),Z4143,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1325,(R u101 Z2307 101),Z3187⟩,⟨(R u79 Z774 79),(R u32 (R u27 Z1558 27) 32),(R (R Z2459 u64 64) u176 176),Z3495⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3922,(R u65 Z67 65),(R u65 Z67 65)⟩,Z992,(R u101 Z1896 101),(R u120 (R u100 Z2690 100) 120)⟩,⟨⟨Z353,Z4032,Z353,Z353⟩,(R u21 Z1140 21),Z2064,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z4166,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,Z1440,(R u106 Z2356 106),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z805 79),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R u57 Z2490 57),Z3632⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3944,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1028,(R u101 Z1936 101),Z2772⟩,⟨⟨(R u1 Z415 1),Z4086,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1182,Z2170,(R u121 Z3037 121)⟩,⟨Z684,Z1496,Z2379,(R u120 Z3307 120)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u106 (R u100 Z1753 100) 106),Z2583,Z3690⟩⟩,⟨⟨⟨Z175,Z3989,Z175,Z175⟩,(R u21 (R Z1059 u5 5) 21),(R Z1983 u167 167),(R Z2830 u56 56)⟩,⟨⟨(R Z484 u42 42),Z4125,(R Z484 u42 42),(R Z484 u42 42)⟩,(R Z1229 u96 96),(R Z2219 u108 108),(R u57 Z3118 57)⟩,⟨(R u79 Z752 79),Z1525,(R u79 Z2415 79),Z3359⟩,⟨Z922,(R u100 Z1801 100),(R (R Z2620 u59 59) u179 179),Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3825,(R u1 Z7 1),(R u1 Z7 1)⟩,Z927,(R u100 Z1847 100),Z2639⟩,⟨⟨Z181,Z3998,Z181,Z181⟩,(R u85 Z1065 85),(R u101 Z1995 101),(R u120 Z2841 120)⟩,⟨⟨Z521,Z4131,Z521,Z521⟩,(R u57 (R u27 Z1248 27) 57),Z2230,(R u121 Z3143 121)⟩,⟨(R u79 Z757 79),Z1544,(R u79 Z2421 79),Z3415⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3908,(R u1 Z37 1),(R u1 Z37 1)⟩,Z959,(R u37 Z1876 37),(R u120 Z2678 120)⟩,⟨⟨Z293,Z4016,Z293,Z293⟩,(R u85 Z1106 85),(R u120 Z2047 120),(R u120 Z2907 120)⟩,⟨⟨Z578,Z4149,Z578,Z578⟩,(R (R Z1340 u74 74) u122 122),Z2325,(R Z3205 u122 122)⟩,⟨(R u32 Z789 32),(R u79 Z1595 79),Z2470,Z3517⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3931,(R u1 Z90 1),(R u1 Z90 1)⟩,(R (R Z1014 u28 28) u148 148),(R u37 Z1906 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R Z379 u136 136),Z4041,(R Z379 u136 136),(R Z379 u136 136)⟩,(R Z1154 u151 151),(R u121 (R u106 Z2096 106) 121),(R u121 Z2939 121)⟩,⟨(R (R Z639 u5 5) u15 15),Z1447,Z2365,Z3262⟩,⟨Z814,(R u37 (R u1 Z1677 1) 37),Z2553,Z3644⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3953,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1037,(R u101 Z1941 101),(R u120 Z2792 120)⟩,⟨⟨(R Z455 u74 74),Z4091,(R Z455 u74 74),(R Z455 u74 74)⟩,Z1194,Z2179,Z3096⟩,⟨(R Z695 u142 142),Z1507,Z2388,Z3321⟩,⟨Z896,Z1765,(R Z2593 u122 122),Z3703⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3868,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z931,(R u100 Z1854 100),Z2643⟩,⟨⟨(R u100 Z185 100),Z4002,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u85 Z1073 85),(R u101 Z1999 101),Z2852⟩,⟨⟨(R Z534 u15 15),Z4135,(R Z534 u15 15),(R Z534 u15 15)⟩,Z1288,(R u37 Z2278 37),Z3166⟩,⟨(R u79 Z765 79),(R Z1548 u96 96),(R u79 Z2427 79),Z3427⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3913,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z983 u91 91),(R u37 (R Z1888 u5 5) 37),Z2682⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4024,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u85 Z1110 85),(R u120 Z2051 120),(R u120 Z2911 120)⟩,⟨⟨(R (R Z590 u28 28) u140 140),Z4156,(R (R Z590 u28 28) u140 140),(R (R Z590 u28 28) u140 140)⟩,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2339,(R Z3210 u122 122)⟩,⟨(R u32 Z793 32),(R u32 Z1609 32),(R Z2482 u108 108),Z3524⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3935,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1018,(R u37 Z1911 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z401,Z4045,Z401,Z401⟩,(R u85 Z1166 85),(R u121 Z2109 121),(R u121 Z2943 121)⟩,⟨(R u79 Z648 79),(R u21 Z1462 21),Z2369,Z3293⟩,⟨(R Z829 u96 96),(R u101 (R u65 Z1703 65) 101),(R (R Z2563 u58 58) u178 178),Z3661⟩⟩,⟨⟨⟨Z152,Z3958,Z152,Z152⟩,Z1041,(R u37 Z1960 37),Z2796⟩,⟨⟨Z470,Z4097,Z470,Z470⟩,Z1214,(R (R Z2191 u59 59) u171 171),(R (R Z3102 u108 108) u122 122)⟩,⟨Z713,(R u32 Z1513 32),(R Z2406 u15 15),Z3327⟩,⟨Z901,(R Z1787 u36 36),Z2606,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3895,(R u65 Z25 65),(R u65 Z25 65)⟩,Z936,(R (R u100 Z1866 100) u108 108),Z2647⟩,⟨⟨Z261,Z4006,Z261,Z261⟩,(R u21 Z1078 21),Z2020,(R u120 Z2891 120)⟩,⟨⟨(R u79 Z545 79),Z4140,(R u79 Z545 79),(R u79 Z545 79)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u37 Z2290 37),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z771 79),Z1553,Z2439,Z3475⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3918,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z988 u91 91),(R u101 Z1892 101),(R u120 Z2686 120)⟩,⟨⟨(R u79 Z344 79),Z4028,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u21 Z1130 21),(R u100 Z2055 100),(R u57 Z2926 57)⟩,⟨⟨Z608,Z4160,Z608,Z608⟩,Z1434,Z2349,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u32 Z797 32),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R Z2486 u108 108),Z3598⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3941,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1023,(R u101 Z1932 101),Z2753⟩,⟨⟨Z405,Z4083,Z405,Z405⟩,(R u85 Z1170 85),(R (R (R u106 (R Z2167 u74 74) 106) u108 108) u122 122),(R u121 Z3027 121)⟩,⟨(R Z669 u69 69),(R u85 Z1487 85),(R u106 Z2373 106),(R u120 Z3301 120)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u106 (R u100 Z1749 100) 106),Z2568,Z3668⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3982,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u21 Z1050 21),(R u37 Z1971 37),Z2823⟩,⟨⟨(R Z481 u42 42),Z4101,(R Z481 u42 42),(R Z481 u42 42)⟩,(R u120 Z1221 120),(R (R Z2196 u59 59) u171 171),(R u57 Z3111 57)⟩,⟨(R Z720 u74 74),Z1517,(R u79 Z2412 79),Z3353⟩,⟨Z906,(R u100 Z1798 100),(R (R Z2616 u59 59) u179 179),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3900,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u27 Z945 27),(R (R u100 Z1870 100) u108 108),Z2662⟩,⟨⟨Z286,Z4012,Z286,Z286⟩,(R u21 Z1085 21),(R u120 (R u100 Z2043 100) 120),(R u120 Z2903 120)⟩,⟨⟨(R Z562 u91 91),Z4145,(R Z562 u91 91),(R Z562 u91 91)⟩,(R Z1336 u122 122),(R u101 Z2310 101),Z3198⟩,⟨(R u79 Z775 79),(R u32 (R u27 Z1560 27) 32),(R (R Z2460 u64 64) u176 176),Z3500⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3923,(R u65 Z68 65),(R u65 Z68 65)⟩,Z995,(R u101 Z1898 101),(R u120 Z2691 120)⟩,⟨⟨Z369,Z4033,Z369,Z369⟩,(R u21 Z1141 21),(R u57 Z2076 57),(R u121 Z2935 121)⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z4167,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,(R (R Z1441 u91 91) u96 96),Z2358,Z3258⟩,⟨(R u79 Z807 79),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R u121 Z2516 121),Z3633⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3947,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1029,(R u101 Z1937 101),(R Z2776 u56 56)⟩,⟨⟨(R u65 Z443 65),Z4087,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u32 Z1187 32),Z2171,(R u121 Z3039 121)⟩,⟨Z687,Z1500,Z2382,(R Z3313 u96 96)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u100 Z1754 100),(R Z2588 u122 122),Z3692⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3990,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u85 Z1060 85),(R u101 Z1985 101),(R u120 Z2837 120)⟩,⟨⟨Z512,Z4126,Z512,Z512⟩,Z1235,(R Z2220 u108 108),Z3129⟩,⟨(R u79 Z753 79),Z1532,Z2416,Z3372⟩,⟨Z923,Z1808,Z2627,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3854,(R u1 Z9 1),(R u1 Z9 1)⟩,Z928,(R u100 Z1848 100),Z2640⟩,⟨⟨(R u100 Z182 100),Z3999,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u85 Z1066 85),(R u101 Z1996 101),(R u120 Z2842 120)⟩,⟨⟨(R u27 Z522 27),Z4132,(R u27 Z522 27),(R u27 Z522 27)⟩,(R u57 (R u27 Z1251 27) 57),Z2233,(R u121 Z3144 121)⟩,⟨(R u79 Z758 79),Z1545,(R u79 Z2424 79),Z3417⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3909,(R u1 Z38 1),(R u1 Z38 1)⟩,Z968,(R u37 Z1878 37),(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨(R Z296 u69 69),Z4017,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1107 85),(R u100 Z2048 100),(R u120 Z2908 120)⟩,⟨⟨(R (R Z586 u28 28) u140 140),Z4151,(R (R Z586 u28 28) u140 140),(R (R Z586 u28 28) u140 140)⟩,(R u27 Z1353 27),Z2329,(R Z3206 u122 122)⟩,⟨Z790,(R u79 Z1599 79),Z2475,Z3519⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3932,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R Z1015 u28 28) u148 148),(R u37 Z1907 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z386,Z4042,Z386,Z386⟩,(R u85 Z1156 85),(R u121 (R u106 Z2100 106) 121),(R u121 Z2940 121)⟩,⟨(R (R Z644 u5 5) u15 15),(R u21 Z1449 21),(R u106 Z2366 106),Z3263⟩,⟨Z816,(R u37 (R u1 Z1678 1) 37),Z2554,Z3645⟩⟩,⟨⟨⟨Z141,Z3954,Z141,Z141⟩,Z1038,Z1957,(R u120 Z2793 120)⟩,⟨⟨Z460,Z4092,Z460,Z460⟩,(R u32 Z1196 32),Z2181,(R (R Z3099 u108 108) u122 122)⟩,⟨(R Z697 u142 142),Z1510,Z2390,Z3322⟩,⟨Z897,Z1782,Z2594,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3870,(R u65 Z19 65),(R u65 Z19 65)⟩,Z932,(R u100 Z1857 100),Z2644⟩,⟨⟨(R u100 Z186 100),Z4003,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z2000 101),Z2858⟩,⟨⟨(R u79 Z539 79),Z4136,(R u79 Z539 79),(R u79 Z539 79)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u37 Z2281 37),Z3168⟩,⟨(R u79 Z767 79),(R Z1549 u96 96),(R u79 Z2428 79),Z3430⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3915,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z984 u91 91),(R u101 Z1889 101),(R u100 Z2683 100)⟩,⟨⟨(R u79 Z331 79),Z4025,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u85 Z1111 85),Z2052,(R u57 Z2923 57)⟩,⟨⟨(R (R Z591 u28 28) u140 140),Z4157,(R (R Z591 u28 28) u140 140),(R (R Z591 u28 28) u140 140)⟩,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2343,Z3211⟩,⟨(R u32 Z794 32),(R u32 Z1614 32),(R Z2483 u108 108),Z3525⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3937,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1020,(R u37 Z1913 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z402,Z4047,Z402,Z402⟩,(R u85 Z1167 85),(R u106 Z2148 106),(R u121 Z2944 121)⟩,⟨Z651,(R Z1470 u157 157),Z2370,(R u120 Z3295 120)⟩,⟨Z830,(R u101 (R u65 Z1704 65) 101),(R (R Z2565 u58 58) u178 178),Z3663⟩⟩,⟨⟨⟨Z155,Z3959,Z155,Z155⟩,(R u21 Z1046 21),(R u37 Z1961 37),Z2797⟩,⟨⟨Z471,Z4098,Z471,Z471⟩,(R u120 Z1215 120),(R (R Z2193 u59 59) u171 171),(R (R Z3104 u108 108) u122 122)⟩,⟨Z717,(R u32 Z1514 32),(R Z2408 u15 15),Z3328⟩,⟨Z902,(R Z1788 u36 36),Z2610,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3896,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u27 Z941 27),(R u100 Z1867 100),Z2649⟩,⟨⟨Z262,Z4007,Z262,Z262⟩,(R u21 Z1080 21),Z2026,(R u120 Z2893 120)⟩,⟨⟨Z547,Z4141,Z547,Z547⟩,Z1316,(R Z2299 u173 173),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z772 79),(R u32 (R u27 Z1554 27) 32),(R (R Z2456 u64 64) u176 176),Z3488⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3920,(R u65 Z64 65),(R u65 Z64 65)⟩,Z989,(R u101 Z1894 101),(R u100 Z2687 100)⟩,⟨⟨(R u79 Z346 79),Z4029,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u21 Z1131 21),(R u120 (R u100 Z2056 100) 120),(R u57 Z2927 57)⟩,⟨⟨(R Z612 u74 74),Z4161,(R Z612 u74 74),(R Z612 u74 74)⟩,Z1435,(R Z2351 u42 42),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R Z799 u15 15),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R Z2487 u108 108),Z3602⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3942,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1026,(R u101 Z1933 101),Z2770⟩,⟨⟨Z406,Z4084,Z406,Z406⟩,(R u85 Z1171 85),(R (R u106 (R Z2168 u74 74) 106) u122 122),(R u121 Z3028 121)⟩,⟨Z671,(R u85 Z1490 85),(R u106 Z2374 106),Z3302⟩,⟨(R u21 (R u1 Z849 1) 21),(R u100 Z1750 100),Z2570,Z3670⟩⟩,⟨⟨⟨Z172,Z3983,Z172,Z172⟩,(R u21 Z1052 21),(R u37 Z1972 37),Z2824⟩,⟨⟨(R Z482 u42 42),Z4102,(R Z482 u42 42),(R Z482 u42 42)⟩,(R u120 Z1224 120),(R Z2217 u108 108),(R u57 Z3112 57)⟩,⟨(R Z722 u74 74),Z1518,Z2413,Z3355⟩,⟨Z920,(R u100 Z1799 100),(R (R Z2618 u59 59) u179 179),Z3810⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3901,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z946,(R u37 Z1873 37),(R u120 Z2674 120)⟩,⟨⟨Z287,Z4013,Z287,Z287⟩,(R u85 Z1103 85),(R u100 Z2044 100),(R u120 Z2904 120)⟩,⟨⟨Z565,Z4146,Z565,Z565⟩,(R (R Z1337 u74 74) u122 122),(R u101 Z2311 101),Z3199⟩,⟨(R u79 Z776 79),(R u32 Z1562 32),(R (R Z2461 u64 64) u176 176),Z3501⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3926,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1001,(R u101 Z1901 101),(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨Z372,Z4036,Z372,Z372⟩,(R u21 Z1142 21),(R u57 Z2080 57),(R u121 Z2936 121)⟩,⟨(R Z616 u108 108),(R (R Z1442 u91 91) u96 96),Z2359,Z3259⟩,⟨(R u79 Z808 79),Z1659,Z2537,Z3635⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3948,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1030,(R u101 Z1938 101),(R Z2777 u56 56)⟩,⟨⟨(R u65 Z446 65),Z4088,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1188,Z2172,Z3052⟩,⟨Z690,(R u32 Z1501 32),Z2383,Z3317⟩,⟨(R u85 (R u65 Z875 65) 85),(R u106 Z1755 106),(R Z2589 u122 122),Z3694⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3991,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1061 85),(R u101 Z1986 101),(R u120 Z2838 120)⟩,⟨⟨(R u27 Z515 27),Z4127,(R u27 Z515 27),(R u27 Z515 27)⟩,(R u57 (R u27 Z1239 27) 57),(R Z2221 u108 108),(R u121 Z3132 121)⟩,⟨(R u79 Z754 79),Z1533,(R u79 Z2417 79),Z3378⟩,⟨Z924,Z1811,Z2630,Z3820⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
