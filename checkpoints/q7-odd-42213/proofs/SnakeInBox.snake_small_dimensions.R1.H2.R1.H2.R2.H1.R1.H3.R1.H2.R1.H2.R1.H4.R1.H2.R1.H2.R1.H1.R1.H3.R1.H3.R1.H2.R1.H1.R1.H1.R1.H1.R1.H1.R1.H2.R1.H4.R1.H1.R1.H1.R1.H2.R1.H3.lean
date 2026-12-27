import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s2612700 : Store4 := (node (node (node (node (node (lf 155653) (lf 103366241058964) (lf 1007675) (lf 155653)) (node (lf 10134659219) (lf 1441187619047604256) (lf 3391797) (lf 10134659219)) (node (lf 999903581619568782) (lf 123709085556881) (lf 3252619) (lf 999903581619568782)) (node (lf 4094042157) (lf 1585320401457348640) (lf 4094042157) (lf 4094042157))) (node (node (lf 4764803079) (lf 106115288604825) (lf 141304224686305) (lf 4764803079)) (node (lf 12147957909) (lf 1613957) (lf 3547567) (lf 12147957909)) (node (lf 15101075617) (lf 120960574849172) (lf 3506559) (lf 15101075617)) (node (lf 7449485359) (lf 7449894983) (lf 7449485359) (lf 7449485359))) (node (node (lf 10268778631) (lf 11658900734477227950124) (lf 3449251) (lf 10268778631)) (node (lf 18143619768341) (lf 14631420108) (lf 3408215) (lf 18143619768341)) (node (lf 11342749829) (lf 68725718605909) (lf 11342749829) (lf 11342749829)) (node (lf 62126769446957) (lf 925807) (lf 62126769446957) (lf 62126769446957))) (node (node (lf 9731956871) (lf 16980091053) (lf 3244315) (lf 9731956871)) (node (lf 1794203) (lf 16040714383) (lf 3359079) (lf 1794203)) (node (lf 26940786647049) (lf 16980353237) (lf 26940786647049) (lf 26940786647049)) (node (lf 132503030800529) (lf 13577312604388730732592) (lf 132503030800529) (lf 132503030800529)))) (node (node (node (lf 1409359877) (lf 1564857) (lf 1711436586065690684) (lf 1409359877)) (node (lf 46730922074131) (lf 141300197728433) (lf 3522869) (lf 46730922074131)) (node (lf 53328528744465) (lf 16174948497) (lf 3375485) (lf 53328528744465)) (node (lf 7315365933) (lf 1153045214564941984) (lf 7315365933) (lf 7315365933))) (node (node (lf 13355786375) (lf 4228341811) (lf 141304157569248) (lf 13355786375)) (node (lf 12147925125) (lf 581639) (lf 3244363) (lf 12147925125)) (node (lf 15100813457) (lf 188021991850006) (lf 1245208) (lf 15100813457)) (node (lf 12819243183) (lf 7584161833) (lf 12819243183) (lf 12819243183))) (node (node (lf 92919001325701) (lf 12685107381) (lf 3211529) (lf 92919001325701)) (node (lf 1261021641035644936) (lf 7315628109) (lf 3539287) (lf 1261021641035644936)) (node (lf 12148056197) (lf 68725718556749) (lf 12148056197) (lf 12148056197)) (node (lf 106114751783081) (lf 7584210991) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 11745222791) (lf 1432179870104240174) (lf 3227943) (lf 11745222791)) (node (lf 14832328845) (lf 62128917192781) (lf 3178861) (lf 14832328845)) (node (lf 10920940892388331913224) (lf 6510338139) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 3557187603) (lf 1153054011597390000) (lf 3557187603) (lf 3557187603)))) (node (node (node (lf 10000343173) (lf 12953526453) (lf 140754468831452) (lf 10000343173)) (node (lf 46732801155093) (lf 9445602264933327044768) (lf 3277119) (lf 46732801155093)) (node (lf 1319065) (lf 745555) (lf 3473789) (lf 1319065)) (node (lf 12684992677) (lf 1933508) (lf 12684992677) (lf 12684992677))) (node (node (lf 1122313) (lf 1548349) (lf 3187075) (lf 1122313)) (node (lf 1677910035) (lf 114362498449544) (lf 3293521) (lf 1677910035)) (node (lf 1351717) (lf 6241869851) (lf 1736788) (lf 1351717)) (node (lf 1450033) (lf 1639371844329504812) (lf 1450033) (lf 1450033))) (node (node (lf 11342585993) (lf 12953559221) (lf 3326231) (lf 11342585993)) (node (lf 720660063086346376) (lf 5436465223) (lf 3318163) (lf 720660063086346376)) (node (lf 2751782919) (lf 15101305051) (lf 2751782919) (lf 2751782919)) (node (lf 132503030849681) (lf 16108085422) (lf 132503030849681) (lf 132503030849681))) (node (node (lf 44532435656713) (lf 1581247) (lf 3522857) (lf 44532435656713)) (node (lf 990895282853200020) (lf 16174948559) (lf 3408241) (lf 990895282853200020)) (node (lf 828759099802173576) (lf 778319) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 33538661720085) (lf 811091) (lf 33538661720085) (lf 33538661720085)))) (node (node (node (lf 11074183301) (lf 12953526425) (lf 210014909087838) (lf 11074183301)) (node (lf 117108257235091) (lf 1679557) (lf 3408193) (lf 117108257235091)) (node (lf 12953329817) (lf 1531274456545771540) (lf 3383707) (lf 12953329817)) (node (lf 15906218125) (lf 15839297700) (lf 15906218125) (lf 15906218125))) (node (node (lf 22541666230281) (lf 68723839311925) (lf 3293443) (lf 22541666230281)) (node (lf 1253527) (lf 647245) (lf 3473749) (lf 1253527)) (node (lf 1315075283132653572) (lf 122060556427418) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 62125695688721) (lf 16175177901) (lf 62125695688721) (lf 62125695688721))) (node (node (lf 13758505101) (lf 16980123837) (lf 3473689) (lf 13758505101)) (node (lf 155035032051730) (lf 14966972615) (lf 3473761) (lf 155035032051730)) (node (lf 11342766215) (lf 15101305037) (lf 11342766215) (lf 11342766215)) (node (lf 132504104607917) (lf 13577312605488510992464) (lf 132504104607917) (lf 132504104607917))) (node (node (lf 7674638256168252850312) (lf 1581121) (lf 3309867) (lf 7674638256168252850312)) (node (lf 14966546575) (lf 132505178595473) (lf 3539313) (lf 14966546575)) (node (lf 163831125229612) (lf 1843297) (lf 163831125229612) (lf 163831125229612)) (node (lf 1387141674136010772) (lf 1024123) (lf 1387141674136010772) (lf 1387141674136010772))))) (node (node (node (node (lf 141838207991812) (lf 846777897163456660) (lf 2072701) (lf 141838207991812)) (node (lf 84672462880915) (lf 1441187618913386528) (lf 3424565) (lf 84672462880915)) (node (lf 999903581619536014) (lf 132505178579089) (lf 3449251) (lf 999903581619536014)) (node (lf 7315267629) (lf 1585320401457250336) (lf 7315267629) (lf 7315267629))) (node (node (lf 4764917767) (lf 864792845361676440) (lf 141304224686273) (lf 4764917767)) (node (lf 14295441557) (lf 14295801989) (lf 3178821) (lf 14295441557)) (node (lf 12953329817) (lf 120960574849172) (lf 3539327) (lf 12953329817)) (node (lf 4228243495) (lf 1612349146718289990) (lf 4228243495) (lf 4228243495))) (node (node (lf 11342520455) (lf 106115557187765) (lf 3514795) (lf 11342520455)) (node (lf 13745439023113) (lf 6241787981) (lf 3424599) (lf 13745439023113)) (node (lf 99517413499013) (lf 53332555767885) (lf 99517413499013) (lf 99517413499013)) (node (lf 35737416572945) (lf 7584211023) (lf 35737416572945) (lf 35737416572945))) (node (node (lf 113809185431687) (lf 1564735) (lf 3277089) (lf 113809185431687)) (node (lf 10403094669) (lf 8781650092566125265038) (lf 3424615) (lf 10403094669)) (node (lf 10920688686960707141640) (lf 16980353229) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 132504104607889) (lf 1153054011731837136) (lf 132504104607889) (lf 132504104607889)))) (node (node (node (lf 2483101701) (lf 1515671) (lf 1711436586065559612) (lf 2483101701)) (node (lf 46732801122323) (lf 7121298999747529801888) (lf 3178813) (lf 46732801122323)) (node (lf 53330676293657) (lf 132506252353681) (lf 3391869) (lf 53330676293657)) (node (lf 11879686309) (lf 9445746397716005126304) (lf 11879686309) (lf 11879686309))) (node (node (lf 10134610055) (lf 12819341499) (lf 141304157569216) (lf 10134610055)) (node (lf 14295408773) (lf 13893165191) (lf 3260747) (lf 14295408773)) (node (lf 15101075617) (lf 188022797156374) (lf 1376296) (lf 15101075617)) (node (lf 16040468655) (lf 1941613) (lf 16040468655) (lf 16040468655))) (node (node (lf 10268778629) (lf 139100906021045) (lf 3391763) (lf 10268778629)) (node (lf 1261025489527685128) (lf 15906513101) (lf 3391835) (lf 1261025489527685128)) (node (lf 810742502202318980) (lf 12839492374438441861196) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 97318524493969) (lf 909391) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 13892706439) (lf 12953575611) (lf 3375401) (lf 13892706439)) (node (lf 12684894357) (lf 62128917192721) (lf 3309933) (lf 12684894357)) (node (lf 97318121824421) (lf 6510338127) (lf 97318121824421) (lf 97318121824421)) (node (lf 1378133375302656018) (lf 1007715) (lf 1378133375302656018) (lf 1378133375302656018)))) (node (node (node (lf 11074084997) (lf 12416622761) (lf 140754468831420) (lf 11074084997)) (node (lf 46732801122309) (lf 9445602263833815416992) (lf 3326271) (lf 46732801122309)) (node (lf 1319057) (lf 679955) (lf 3506557) (lf 1319057)) (node (lf 11611185293) (lf 1933476) (lf 11611185293) (lf 11611185293))) (node (node (lf 22541666164743) (lf 35738222026805) (lf 3195139) (lf 22541666164743)) (node (lf 1677910023) (lf 114362498449544) (lf 3375445) (lf 1677910023)) (node (lf 29140078370853) (lf 6376087635) (lf 1835104) (lf 29140078370853)) (node (lf 35737416622121) (lf 1639378441399271468) (lf 35737416622121) (lf 35737416622121))) (node (node (lf 11342651529) (lf 139101174472885) (lf 3375385) (lf 11342651529)) (node (lf 828750302635278484) (lf 6375989319) (lf 3375457) (lf 828750302635278484)) (node (lf 1324083581899038726) (lf 14832853205) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 106114751766697) (lf 16040706222) (lf 106114751766697) (lf 106114751766697))) (node (node (lf 97316511015053) (lf 12953575599) (lf 3162411) (lf 97316511015053)) (node (lf 990895282853200012) (lf 14027448465) (lf 3441009) (lf 990895282853200012)) (node (lf 828759099802157192) (lf 15101321435) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1387141674136125476) (lf 811059) (lf 1387141674136125476) (lf 1387141674136125476)))) (node (node (node (lf 13221798021) (lf 12416524441) (lf 210014909087806) (lf 13221798021)) (node (lf 12147925139) (lf 13758931077) (lf 3440961) (lf 12147925139)) (node (lf 15100813465) (lf 1531270608053633044) (lf 3408255) (lf 15100813465)) (node (lf 8707709976289488437388) (lf 7047241799) (lf 8707709976289488437388) (lf 8707709976289488437388))) (node (node (lf 9740061023700435124228) (lf 68723839311917) (lf 3326211) (lf 9740061023700435124228)) (node (lf 10268893319) (lf 181425459019852) (lf 3490133) (lf 10268893319)) (node (lf 11611218085) (lf 1810525) (lf 11611218085) (lf 11611218085)) (node (lf 35737416605737) (lf 16980484301) (lf 35737416605737) (lf 35737416605737))) (node (node (lf 13758472325) (lf 12685058221) (lf 3490073) (lf 13758472325)) (node (lf 155037179789339) (lf 16040714439) (lf 3490145) (lf 155037179789339)) (node (lf 11745419399) (lf 16980386013) (lf 11745419399) (lf 11745419399)) (node (lf 132503030833297) (lf 13577312605488510992432) (lf 132503030833297) (lf 132503030833297))) (node (node (lf 7674638256168252833928) (lf 35738356260897) (lf 3326251) (lf 7674638256168252833928)) (node (lf 855771900466610318) (lf 15101206733) (lf 3359091) (lf 855771900466610318)) (node (lf 1433773) (lf 53332690051153) (lf 1433773) (lf 1433773)) (node (lf 103366442524836) (lf 8389615707) (lf 103366442524836) (lf 103366442524836))))) (node (node (node (node (lf 9798992004) (lf 12819308711) (lf 68726792364093) (lf 9798992004)) (node (lf 1220629) (lf 141300197744817) (lf 3473717) (lf 1220629)) (node (lf 1318945) (lf 16175079633) (lf 3187075) (lf 1318945)) (node (lf 4094009381) (lf 1585320401323032608) (lf 4094009381) (lf 4094009381))) (node (node (lf 10134560903) (lf 4228358203) (lf 141304224555201) (lf 10134560903)) (node (lf 99516071190661) (lf 1630279) (lf 3260741) (lf 99516071190661)) (node (lf 15100813465) (lf 188022797254726) (lf 105562780467216) (lf 15100813465)) (node (lf 7449600047) (lf 1612349146718289958) (lf 7449600047) (lf 7449600047))) (node (node (lf 92918464454789) (lf 12953559227) (lf 3547567) (lf 92918464454789)) (node (lf 10330320810210796666888) (lf 7315529805) (lf 3473751) (lf 10330320810210796666888)) (node (lf 12148121765) (lf 68725987057749) (lf 12148121765) (lf 12148121765)) (node (lf 62126769446953) (lf 7584210991) (lf 62126769446953) (lf 62126769446953))) (node (node (lf 11745239183) (lf 4362592315) (lf 3195173) (lf 11745239183)) (node (lf 14832328853) (lf 1712209) (lf 3457383) (lf 14832328853)) (node (lf 10920940892388331929636) (lf 1826911) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 8855234388183685070992) (lf 1085498367919390896) (lf 8855234388183685070992) (lf 8855234388183685070992)))) (node (node (node (lf 4630585349) (lf 1564839) (lf 1711436585126035516) (lf 4630585349)) (node (lf 29138736029701) (lf 9445602264933595545760) (lf 3277117) (lf 29138736029701)) (node (lf 53330676293649) (lf 8855446076609906966672) (lf 3416479) (lf 53330676293649)) (node (lf 12685025453) (lf 1153045214564843680) (lf 12685025453) (lf 12685025453))) (node (node (lf 11208351879) (lf 12819325083) (lf 141303352131776) (lf 11208351879)) (node (lf 14295670933) (lf 13826056326) (lf 3293515) (lf 14295670933)) (node (lf 123705863905425) (lf 1794139) (lf 1474612) (lf 123705863905425)) (node (lf 11745419407) (lf 68727060930637) (lf 11745419407) (lf 11745419407))) (node (node (lf 11342520453) (lf 16980091067) (lf 3522835) (lf 11342520453)) (node (lf 1261025489527668744) (lf 15906480269) (lf 3277149) (lf 1261025489527668744)) (node (lf 1368103) (lf 12839492372788973043788) (lf 1368103) (lf 1368103)) (node (lf 106114751783057) (lf 909359) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 13892968591) (lf 12953575611) (lf 3457321) (lf 13892968591)) (node (lf 846764701211852940) (lf 12396644407632502292496) (lf 3285391) (lf 846764701211852940)) (node (lf 828759099802173604) (lf 794719) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1482805) (lf 1007699) (lf 1482805) (lf 1482805)))) (node (node (node (lf 10000375941) (lf 12416622745) (lf 140754468700348) (lf 10000375941)) (node (lf 10268876947) (lf 1613893) (lf 3350935) (lf 10268876947)) (node (lf 1581217) (lf 1744981) (lf 3539325) (lf 1581217)) (node (lf 15906218149) (lf 1605796) (lf 15906218149) (lf 15906218149))) (node (node (lf 13745036271621) (lf 68723570860085) (lf 3227907) (lf 13745036271621)) (node (lf 1252013892092182534) (lf 13960265864) (lf 3391829) (lf 1252013892092182534)) (node (lf 29139809902597) (lf 104576584825608357357961242) (lf 1966192) (lf 29139809902597)) (node (lf 62125695688745) (lf 16980517101) (lf 62125695688745) (lf 62125695688745))) (node (node (lf 9731940485) (lf 12953559213) (lf 3408153) (lf 9731940485)) (node (lf 828750302635278472) (lf 7449731143) (lf 3408225) (lf 828750302635278472)) (node (lf 11745435815) (lf 16980353243) (lf 11745435815) (lf 11745435815)) (node (lf 97318390276241) (lf 1974385) (lf 97318390276241) (lf 97318390276241))) (node (node (lf 7674566190327676371080) (lf 1564859) (lf 3244331) (lf 7674566190327676371080)) (node (lf 990895282853150860) (lf 132506252353743) (lf 3457393) (lf 990895282853150860)) (node (lf 385069) (lf 15101321423) (lf 385069) (lf 385069)) (node (lf 1387141674136125460) (lf 679987) (lf 1387141674136125460) (lf 1387141674136125460)))) (node (node (node (lf 7231862348606289805445) (lf 106115288703145) (lf 210014908956734) (lf 7231862348606289805445)) (node (lf 14295408787) (lf 1745093) (lf 3506497) (lf 14295408787)) (node (lf 12953329809) (lf 14765695172) (lf 3441023) (lf 12953329809)) (node (lf 1433647) (lf 7449944135) (lf 1433647) (lf 1433647))) (node (node (lf 92918464454791) (lf 68723570810925) (lf 3350935) (lf 92918464454791)) (node (lf 1237139) (lf 1695949) (lf 3539285) (lf 1237139)) (node (lf 99517145063557) (lf 53332555817045) (lf 99517145063557) (lf 99517145063557)) (node (lf 62125695672361) (lf 16980484269) (lf 62125695672361) (lf 62125695672361))) (node (node (lf 13758734477) (lf 139100905971885) (lf 3522841) (lf 13758734477)) (node (lf 1269907) (lf 16040845519) (lf 3514795) (lf 1269907)) (node (lf 95668787273862) (lf 139103053717709) (lf 95668787273862) (lf 95668787273862)) (node (lf 106114751733905) (lf 13577312605488510795824) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 1543675923) (lf 1441187619047702576) (lf 3227955) (lf 1543675923)) (node (lf 999887088542466190) (lf 16174948557) (lf 3391859) (lf 999887088542466190)) (node (lf 12483674284) (lf 53332555735073) (lf 12483674284) (lf 12483674284)) (node (lf 103366442524820) (lf 8389615675) (lf 103366442524820) (lf 103366442524820))))) (node (node (node (node (lf 1089541) (lf 12819308695) (lf 1711436586065690716) (lf 1089541)) (node (lf 29138736029715) (lf 106115557171377) (lf 3506485) (lf 29138736029715)) (node (lf 35736342700049) (lf 15101206673) (lf 3219847) (lf 35736342700049)) (node (lf 7315234853) (lf 1013431976714698912) (lf 7315234853) (lf 7315234853))) (node (node (lf 11208302727) (lf 4094124059) (lf 141303419248833) (lf 11208302727)) (node (lf 117108257235077) (lf 647239) (lf 3162443) (lf 117108257235077)) (node (lf 12953329809) (lf 188022797254678) (lf 1179664) (lf 12953329809)) (node (lf 11879702695) (lf 1612349146718060582) (lf 11879702695) (lf 11879702695))) (node (node (lf 9731907717) (lf 139101174472891) (lf 3383707) (lf 9731907717)) (node (lf 1261025489527685140) (lf 6241755205) (lf 3490135) (lf 1261025489527685140)) (node (lf 11611185285) (lf 68725987057741) (lf 11611185285) (lf 11611185285)) (node (lf 62125695639569) (lf 7584211023) (lf 62125695639569) (lf 62125695639569))) (node (node (lf 13892722831) (lf 4362592303) (lf 3227941) (lf 13892722831)) (node (lf 12684845197) (lf 62128917192783) (lf 3506535) (lf 12684845197)) (node (lf 10920940892388331929608) (lf 6510338139) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 3959857203) (lf 1153054011731607728) (lf 3959857203) (lf 3959857203)))) (node (node (node (lf 4630814725) (lf 104465954029718) (lf 141304224653533) (lf 4630814725)) (node (lf 46730922074117) (lf 9445602264933595480224) (lf 3244351) (lf 46730922074117)) (node (lf 1297089473536073744) (lf 696403) (lf 3441021) (lf 1297089473536073744)) (node (lf 15906250925) (lf 1153045214430625952) (lf 15906250925) (lf 15906250925))) (node (node (lf 7305658333200028598407) (lf 104466222637210) (lf 3162371) (lf 7305658333200028598407)) (node (lf 1237015) (lf 13960265924) (lf 3342667) (lf 1237015)) (node (lf 123708011454617) (lf 6376104027) (lf 1572928) (lf 123708011454617)) (node (lf 12819226767) (lf 68727060930605) (lf 12819226767) (lf 12819226767))) (node (node (lf 10268844169) (lf 106115557138605) (lf 3211543) (lf 10268844169)) (node (lf 6789122479188201341064) (lf 8707854109071898083468) (lf 3293533) (lf 6789122479188201341064)) (node (lf 3154452519) (lf 123709890978005) (lf 3154452519) (lf 3154452519)) (node (lf 132504104607919) (lf 132507191861423) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 927837190414786694) (lf 12953575599) (lf 3506473) (lf 927837190414786694)) (node (lf 990879889287708812) (lf 15101206735) (lf 3375473) (lf 990879889287708812)) (node (lf 828755251310133384) (lf 778331) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 33538661834789) (lf 1007667) (lf 33538661834789) (lf 33538661834789)))) (node (node (node (lf 11074117765) (lf 12953526441) (lf 139104060407996) (lf 11074117765)) (node (lf 99516071190675) (lf 178125984538628) (lf 3375425) (lf 99516071190675)) (node (lf 1843361) (lf 12544200348022960848916) (lf 3359103) (lf 1843361)) (node (lf 12684992653) (lf 15839297700) (lf 12684992653) (lf 12684992653))) (node (node (lf 22541666164741) (lf 35738221977645) (lf 3252619) (lf 22541666164741)) (node (lf 10268893331) (lf 13960249480) (lf 3424597) (lf 10268893331)) (node (lf 29140078338053) (lf 14967070875) (lf 2064508) (lf 29140078338053)) (node (lf 62126769446959) (lf 16175177933) (lf 62126769446959) (lf 62126769446959))) (node (node (lf 11611021453) (lf 139101174472877) (lf 3424537) (lf 11611021453)) (node (lf 828750302635262088) (lf 14966989007) (lf 3440993) (lf 828750302635262088)) (node (lf 96218610196615) (lf 15101305045) (lf 96218610196615) (lf 96218610196615)) (node (lf 106114751766673) (lf 62129856946257) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 7674638256168252850316) (lf 1564847) (lf 3260715) (lf 7674638256168252850316)) (node (lf 12819062927) (lf 123709085573265) (lf 3482023) (lf 12819062927)) (node (lf 483375) (lf 123160269373646) (lf 483375) (lf 483375)) (node (lf 1387137825643986964) (lf 1666398938913718322) (lf 1387137825643986964) (lf 1387137825643986964)))) (node (node (node (lf 1105927) (lf 106115288703129) (lf 210014103650366) (lf 1105927)) (node (lf 10268876933) (lf 14295801989) (lf 3522881) (lf 10268876933)) (node (lf 15100813457) (lf 14295793812) (lf 3473791) (lf 15100813457)) (node (lf 4228259887) (lf 7047012391) (lf 4228259887) (lf 4228259887))) (node (node (lf 9731907719) (lf 11658900736126696767532) (lf 3416479) (lf 9731907719)) (node (lf 1237127) (lf 1794253) (lf 3359063) (lf 1237127)) (node (lf 12148088997) (lf 68725987057755) (lf 12148088997) (lf 12148088997)) (node (lf 35737416605713) (lf 1135039063399170220) (lf 35737416605713) (lf 35737416605713))) (node (node (lf 918828891648401540) (lf 16980091061) (lf 3162395) (lf 918828891648401540)) (node (lf 1532059) (lf 14966972559) (lf 3539297) (lf 1532059)) (node (lf 1384489) (lf 14832804045) (lf 1384489) (lf 1384489)) (node (lf 132504104607913) (lf 13577312605488242360368) (lf 132504104607913) (lf 132504104607913))) (node (node (lf 82814444134824463330082835) (lf 1441187619047702560) (lf 3375413) (lf 82814444134824463330082835)) (node (lf 999903581619568790) (lf 14027432081) (lf 3506547) (lf 999903581619568790)) (node (lf 3288703013) (lf 1585320401457348688) (lf 3288703013) (lf 3288703013)) (node (lf 101167217803412) (lf 1007707) (lf 101167217803412) (lf 101167217803412))))))
set_option maxRecDepth 65536 in
private def p2612700 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14e6153836b0649 0x135e22b850309ad 0x2a40a1825b0405 0x14ee1fc841c8287) (w 0x3b229ec30f064d 0xcaa076c1910326 0x64e2298447097e 0x2440fa453f8196)) (q (w 0x150e28c84be8a83 0x13542a2c50d0a15 0x15261e0841a8a8f 0x114a208c3b50821) (w 0x1536193854b8a86 0xc622a7c3f5064d 0x146428b4551861e 0x9b4139817c8aa7))) (q (q (w 0x155608c80d484e7 0x155e25f85190965 0x156629981210a5d 0x14aa2adc50d0931) (w 0x134a2aec52f0442 0x158628b855f8a32 0x13ee22384fb07ed 0x13542b1c50d0969)) (q (w 0x157e2af84be8acb 0x120226dc4dd09b5 0x157429445678ab6 0x15a628184b68abb) (w 0xc5a2b5c3ed0831 0x146424b4317861e 0x15be08880d48adb 0x3ea227c44f0169)))) (q (q (q (w 0x74c0be45718222 0x15d608880fc8ae7 0x10622bbc305071d 0x1464277457987de) (w 0x15f628684f08af7 0xaec23c84d10959 0x10f423d457f82f2 0x564107447b82f2)) (q (w 0x97c20a458184e2 0x114621e84508b07 0x121a2c2c50d0901 0x161e0fb84bb09ba) (w 0x83a2c4c25f03f9 0x15b428b458b82aa 0x163626e84ba8adb 0xc6a270c51909c1))) (q (q (w 0x11e40bc451987ea 0x145e2bd851688f3 0xc7a2bdc56d0a91 0x156c285431f853a) (w 0xb6419b83768ab7 0xe5219bc10301f6 0x140c261458f853a 0x164e192851d0b23)) (q (w 0x11d42cac5010869 0xa541c845978006 0xe540ca83be8b33 0x6540b9459b8722) (w 0x5f22cec3bf031e 0x12a2125c24b04ba 0x97615d80030b2a 0x102a2cac4db0705))))) (q (q (q (q (w 0xdb419245478a8e 0x168607083388b3f 0x5f22d1c14503f5 0x10ea126c24d04c2) (w 0x150c284443b887a 0x169626e84c6887b 0x10c621884a3052d 0x7f2253c2bb094e)) (q (w 0x9ec29d45a78136 0x142428e83810816 0x130c223844109a6 0xfe41878325097e) (w 0xfe42054447868a 0x130e135828c897f 0x12dc220850f080d 0x159c13f45a98632))) (q (q (w 0x2442a8456783ea 0x151e2a383808b57 0x10222d6c55f0701 0x8e4141855b8ab6) (w 0x16c61d784088b5f 0x9ca22ec44508b9 0x16ce149829104aa 0xc622dac2eb0705)) (q (w 0x143c25d840b07da 0x120c24384410886 0x10dc21a80028887 0x110425b8318886b) (w 0x102c0fa850f07ea 0x155c2cf44378886 0x3fa220c30f0632 0x8e421b448381be)))) (q (q (q (w 0x111423844b78122 0x3ca25dc16708e3 0x111424445b781be 0x12262cb8178888b) (w 0x110e1f7844303e9 0x12de25b82390122 0xaea23ac47502f1 0x90c0be44a98952)) (q (w 0x96c124817c8487 0x13d627b84f48493 0x165e1c283e109b2 0x16e6240850d08a9) (w 0x7da0c8c19103f9 0x15c0cd45bb8122 0x16f61de83928337 0x3fa2dfc3ef0839))) (q (q (w 0x9c414545c181ba 0x10fc25a83188b87 0x11b627b846c8b8b 0x10c421745c788b2) (w 0x152c194442f8006 0x111e1b684468863 0x115a2e4c11d0515 0x31c22bc49b0a06)) (q (w 0xdb42d6859e8937 0x172e187859e8b5b 0x3322e6c2990721 0xfbc20545cf811a) (w 0x10fc240850b03ea 0x117e282845e887f 0xc8a240c1db00ed 0xa7418e42a38546)))))) (q (q (q (q (q (w 0x20e06e80828647 0x38407845d1813a 0xebc11e84088ba7 0x1be0d6806e8bab) (w 0x90a2ebc1c30505 0x5240ff4243849e 0x176e28b83da8bb3 0xe8a24dc49b0505)) (q (w 0x177619483a387e2 0x10622efc06500f1 0x145c1ef45e18782 0xc622f2c4190bc7) (w 0x139a2f3c53d0aae 0xe9e26383a709ba 0x916122825502f9 0x9561e583cd0afd))) (q (q (w 0x138c1ed850309e5 0x91426143cb874a 0x16cc0ec81cf02fa 0xf041d38324879b) (w 0x130e1fc85e4874f 0x34a263c4f709c9 0x8ba271c0d50022 0x37c078422f81be)) (q (w 0x104e1da841289cb 0x40a21dc43b0005 0x18403c44e780ca 0x13de2b6841e89e7) (w 0x12d61ed857d0969 0x83a0c8c19103fd 0xf6a0a6c14d04c6 0x15f41ed45038782)))) (q (q (q (w 0x128424f450b8a16 0x83c0d68102893f 0x69c107457d84ee 0x1796185807a8b67) (w 0x1732171c06705c5 0x91c0be45cd876e 0x16cc148425784ae 0xc3c2f345b384de)) (q (w 0x17a612981fc8bcf 0x1602037c02d00dd 0x10e40014581817e 0xe21980028873) (w 0x1fa219c44b00fd 0x11cc0bc407f889a 0x5e623b81788897 0xaea0f5c47d03d5))) (q (q (w 0x12b415d444d8956 0xaee25782ba88e7 0xfda19ac4cb0669 0x13fc1fb447789fa) (w 0x10ce286843287ef 0x11da19ac50d0669 0x137422d44778a1a 0x1fe250807e88b7)) (q (w 0x1192225c5050895 0x141c00144658a0e 0x119e28084668007 0x7aa234c50108d1) (w 0x13b425241eb8a02 0x5e6276817888fb 0x12c2226c4ed0899 0x134426744a189a2))))) (q (q (q (q (w 0x10e62688438894b 0x124a239c4d108e5 0x85c2c04493892a 0x7a40f38488892b) (w 0x7e40fa81350957 0x2ec05b8004895b 0x12be09f81fe816f 0xa42258c13d03fd)) (q (w 0x640fd429184de 0x158c28c81f48033 0x110c21b44cb8b0a 0x53c0a88488886f) (w 0x75c0e6817c8887 0xb9c17482ba899f 0x1376267852689a3 0x13ae23984eb0765))) (q (q (w 0xe02276c5610701 0x7ea1b4c33d06d2 0x5e424644fd8422 0x44c29241798482) (w 0x154023807a8483 0x13ce01f84f2891b 0x13fe13882110515 0x332174c2e90709)) (q (w 0xff4205416182c2 0x123427980048a03 0x67c0d0841a89e7 0x68610881fc833f) (w 0x7ae11481eb08e9 0x8a601b808f0199 0x7ea0d0c2530341 0xd32129c21104a6)))) (q (q (q (w 0x113421a84cd0112 0x171c0b445058952 0xbe403b4507819a 0x6ec23c42f980ce) (w 0x44c279450d8366 0x146611884be89e7 0xa0222bc4570199 0xd5416044f789ee)) (q (w 0xbf4160452586c6 0x15403b458185e2 0x13b6276853a8b8f 0x151a22bc4570501) (w 0x156c13f45eb87f2 0x7640e7817c8bdb 0x7660e88076839f 0x15961c085650631))) (q (q (w 0xa0200cc01903f9 0x160a2bdc3f90af6 0x158420c45838676 0xfe420c45618702) (w 0x74403280768bdf 0x17c60df828280ef 0xe322f9c2390811 0x107a2fac37505de)) (q (w 0xedc1f445f78a42 0xe042af83268bf3 0x17ee1e0841e8abf 0x17f6069802501ad) (w 0xee61dc81450725 0xc622fbc5a50bed 0x145c1ec45ff8122 0x176228bc3c10bc2))))))) (q (q (q (q (q (q (w 0x93c2d146018152 0x150c27085dc849f 0x180e0d3815c8bbb 0xe322d1c25b0b45) (w 0xccc18c438d860a 0x2ac151432f865e 0xc8614e83208547 0x802199c11f070d)) (q (w 0x1b408146058292 0x182617283868c0f 0x1812303c3750c0d 0x11fc0fa46058152) (w 0x4242da44fb89f6 0x1836139828a8c17 0xe1a0ccc199077d 0x8ec2d8460f8236))) (q (q (w 0xce61a883388b63 0xf72308c1c507bd 0x16403d461389ea 0x10406a43038606) (w 0x28c06940bb8176 0x185e10984ae8c2b 0x7ea30cc0470561 0xa9c2e5461b827e)) (q (w 0x15ce0e485728c3b 0xb8a00dc01b0295 0xfe42b042e385e6 0x105a310c3450c3f) (w 0xbec1604623849a 0x8ac0be462585de 0x12ae25581f48c4f 0x115e01c81c308ad)))) (q (q (q (w 0x4f609e801102dd 0x18a6185812d00f1 0x3322b5c56b064d 0x5142de462b8072) (w 0xfe41b684188b7b 0x15461a285508c5b 0xc7a306c1190c19 0x1084208462f8146)) (q (w 0x18c602980ce8823 0xaba174c34305d1 0x177a319c2a505ca 0xb0c1a641cb8396) (w 0x18de17283828c6b 0x115a0ccc2cd0331 0x14429342cd820e 0x10c00244578a56))) (q (q (w 0xd0c15d40438a56 0xc1c1c74639867a 0x31c2a5853c8c77 0x18f605883268a97) (w 0xc9405882a704b9 0xd6c20b425d8a7a 0xf7c0c184ea8c7f 0x41c2f8418387b2)) (q (w 0x6bc0cb86268be3 0x3fc2ba80ef01e2 0x6be2f1841e832f 0x106214fc29f0c31) (w 0x3f22bac3ff06de 0xdc42bf45e3823e 0x79c2a0461986de 0xc0417b82c08a83))))) (q (q (q (q (w 0xe0c16183808c4f 0x190e04a80048c83 0x191604a809f0009 0x18d4323c44d0999) (w 0x6540c583e48c6b 0x19261b8841e87cb 0x192e1b3833d0ac9 0xe6220fc36d083d)) (q (w 0xc2274147828e 0x7ee10981fa8007 0x113e05282150bb1 0x3222ecc3f90a91) (w 0xebc2bf464d88ba 0x19462bc81f48c9f 0x194e253800f03f1 0x6e1c9801b0721))) (q (q (w 0x34a32ac09f019d 0x5407840998132 0xd1425b465781e6 0x196e08582808cb3) (w 0xa0b2c44302c9 0xf142bf465d8116 0x164e2c985e08cbf 0x1764330c56d04f9)) (q (w 0x19960f381f28cc7 0x1742333c44b09d1 0xcfc26845d1817a 0x10ea334c3810706) (w 0x1022335c0b10166 0x15fc1fec3fd046a 0x19be1fc85e08cdb 0xd2a338c4d10705)))) (q (q (q (w 0xb1c339c44d099a 0x99c13284788ceb 0x17841f583a48cef 0x122c11f46798782) (w 0x12432a423f8896 0x68c0d283a48093 0x185609186148917 0x195601980b30191)) (q (w 0x19ac21d82a90651 0x192633b86488cf7 0xdc419282d50bdd 0x19f601c816885ab) (w 0x19fe05980b1085d 0x10ba340c2c7085d 0x34253442f801a 0xb4e19480c905a6))) (q (q (w 0xb4a341c0df01f5 0xc6c163853d065e 0x16fa169c30f0632 0x109420a432f84f6) (w 0x124e24982688d0b 0xfa22bbc11b0aed 0x8542c443e9876a 0x405a45898142)) (q (w 0xb1c31c84a708a2 0x5342fd40b5867a 0x8dc0fc414d8cf2 0x24c32e44518266) (w 0x1a1e138828c8cbb 0xe01180930005 0x89620082250839 0x107618c86810635)))))) (q (q (q (q (q (w 0xd2c266847d052d 0x864069447d858e 0x1a0616483b2899b 0x59611b823302c9) (w 0xa332c2350cc9 0x80a001c32500fa 0xd6c2bb407d843e 0x15de05f820e8407)) (q (w 0xa2a120c1150481 0x5ca344c2730ae6 0x4ee110860d0276 0xa4c146826b0ae5) (w 0x95c2b982908443 0x72110c221048e 0x84194424780aa 0xa461f781f284d7))) (q (q (w 0xa4e119823708f1 0x7ea148c2910815 0x37c0be41fb827e 0x3d4078805708f3) (w 0x9d40be4573849a 0x14c2b7427584ee 0x1836007841c8adf 0xba0cbc0e1032d)) (q (w 0xcd20abc15700d2 0x18340fb433587f6 0x24432e468b8636 0x18340fc468d8046) (w 0x1a2e2b1868a8c1b 0x5f21efc3c507bd 0xaea272c24d09ca 0xda4320866b05a2)))) (q (q (q (w 0xdb4060808f0706 0x40401580fe85a3 0x1a2606f86888057 0xae34482730055) (w 0x162a347c1590aed 0xffc339458b84ee 0xf32339c2a70bc2 0x120c0be43cd884e)) (q (w 0x3c09c448384ea 0x1a4e1e483da8d23 0x1a5605f80bd0009 0x5041cc81990039) (w 0xb44192401d8542 0xc3c2d284db0a7a 0x10c040820e8333 0x4f40b6816f0352))) (q (q (w 0x55409f861702be 0x20629b81fb0496 0xb0209ec2130a59 0x1e429342d186ea) (w 0x1a4e0cf86928c2f 0x193a326c64d0991 0xd64160464f875a 0x384160469786a2)) (q (w 0xedc14c83988d33 0x1a7606e80048d37 0xb4a2a7c54f03e9 0x121c2a1845b0b1a) (w 0x10f429e42d388fe 0x31a21ec36d097e 0xb4c0fa469f8b72 0x74c144802a8d43))))) (q (q (q (q (w 0x76026801c8057 0x74c144868901e5 0xd241a0857e8513 0xec633383b08d47) (w 0xfe431683d70b51 0x13541bf8345061e 0xc6425985630aa6 0x199e1b68345061e)) (q (w 0x532352c2e7094d 0x13142d284c70a42 0x15be05c856e898f 0x190a345c5850d15) (w 0x18c609186310092 0xafc1aa805f0511 0x1a242b882df06ee 0x74c0ee82850056))) (q (q (w 0x48c02482590276 0x65c160402b8c62 0x11ec32586708093 0x65e187823704f6) (w 0x14bc212836d0a65 0x130413580c8850b 0x1122135c0b308aa 0x2c01d813908ca)) (q (w 0xee06380c9020e 0xc6c18c800108f9 0xec22a85630d16 0xc3c0fa85bb046e) (w 0x3fa000c09105a6 0x98c17186950d32 0x15241e882990542 0x149c18381cb0566)))) (q (q (q (w 0xca40838031054a 0x150c2a980c70192 0x14d425e84b308ba 0x19d418c403b822e) (w 0xfbc01d80c98636 0xef40ea819a8273 0x115c18381cb0906 0x66e08b815f0a4e)) (q (w 0x932144c4390ced 0x115c0cd83070396 0x2c06681070a4e 0x2e08b815f0262) (w 0xd2c1e384a50c91 0x8dc328419b8cea 0xb1c33a819b078e 0x16942b185210636))) (q (q (w 0x14f42f382d30982 0x19d20cdc091061e 0xc9418d8319054e 0x11fc24385430b1a) (w 0x17820e5c091061e 0x42c2a542e387fe 0x7742e143298122 0xf4608281090a4e)) (q (w 0x3141c1800d0d49 0xf4610b83d0818b 0x158c269831b018a 0x1324260854308ba) (w 0x14d429e8343067a 0x14bc21182590bce 0x31618780910652 0xc415282e50569)))))))) (q (q (q (q (q (q (q (w 0x135406685cb0706 0x12cc2b1845d0a86 0xffe04882b5897a 0x112605980b1085d) (w 0x137c19286330705 0x334229845d0a86 0xb1c14a830f0892 0xffc18d831908cb)) (q (w 0xffe18780910216 0x132a208c35b0821 0x11f62c285630c1a 0xc6a230c43508c1) (w 0xffc194446588ca 0x454110432986da 0x114c0634221842e 0xffe05982a90bba))) (q (q (w 0x66c2d285210ae9 0x161c18c45498a7a 0xc9c057814c8b0f 0x5362a184e10aa6) (w 0x18aa2e1c1230d0d 0x16d426b860d8212 0x155c12e45b58212 0x15941148343083a)) (q (w 0x976048830f0c96 0x53c200849309a1 0x17842fd857506fe 0x13842a984d50cf2) (w 0xc3c18c84b30ac6 0x14f2249c3c106da 0x117c06d45578c9a 0x1fc25181f5044e)))) (q (q (q (w 0xc6c20e829703d2 0x130401b80330ac6 0xb4c1a1833d0992 0xc3c2f383270aae) (w 0xc6a03fc09106da 0xfbc28b40db8b32 0x111406685bb06fa 0x141214bc09108ba)) (q (w 0xba41b4803305ce 0xc3c065855f0706 0x134c264845d011e 0xba61b6853d0a86) (w 0x3d21b4c06902f9 0xe541c88017081e 0x117e10c8528881f 0x103a251c0b90b65))) (q (q (w 0x12207c2a1013e 0x5241ca45058082 0x13541bf45178542 0x14a422f85c28b33) (w 0xc6405a831a8b67 0x167c19382a90cba 0x14a405c84c70c3a 0x14cc187814d0966)) (q (w 0x108c29a845f084a 0x13842a98678816b 0x2d42c4852c88bf 0xcec31140b58a52) (w 0x134c1ee837f0756 0xf76262854309ea 0xf7419380af0055 0x7740e4852705d6))))) (q (q (q (q (w 0x14d4187813b0362 0x14c21285330846 0x2d41d4852b0aba 0x108c14285350782) (w 0x128a015c5290b66 0x96401540b58232 0x16d411784dc8057 0xd6c299413b86da)) (q (w 0x88429543dd8276 0x128e04285e88443 0x876295821d0c35 0x13fa0d0c0850341) (w 0x1316293811d09ba 0x16d4262826d045d 0x14ca0d0c1a1098b 0x14d2062c425018a))) (q (q (w 0x9c414784130276 0x1a1209dc52d0122 0xa3c209853507ba 0x24409d853304e2) (w 0x4ee015852d022a 0x9cc26285590519 0x94c20981450a6a 0x94e108802b0946)) (q (w 0x94c1b685590d0d 0x4ee110813b0422 0x13c412e837d07b1 0x148a110c3a908aa) (w 0xfbc2248419052e 0x11f4345831b03de 0x105c1d582210ac6 0xd0c03f80b30162)))) (q (q (q (w 0xc3c1d484930676 0x24421185350782 0x14cc142802b0a5a 0x119203fc13b084a) (w 0x3141e88565056a 0x14b4048807f0a56 0x14cc142802b061e 0x87203fc13b084a)) (q (w 0xa14015807f0342 0x109429984230a6a 0xc141f4402b8276 0xae12c802a80ff) (w 0x14ba062c5b903f1 0x7442ef402b8056 0x38402e82c08277 0x17629280f101ea))) (q (q (w 0x5f20d0c04b0a09 0x42c2b241d1845e 0x15b42df41ef8122 0x6c0c58392843b) (w 0x886130801a8317 0x105a129c3b50826 0x62c03c425d86aa 0x14a42938067009e)) (q (w 0x7bc1608105021a 0x14b419d83630aca 0x9742c084210a66 0x8841da8417076a) (w 0xac1b683b5061e 0xba086c4210a66 0x40c00282050082 0xb6c17082dd01ba)))))) (q (q (q (q (q (w 0x17406983e501da 0x2e400d8393081e 0xed412e85810222 0x4340488529010a) (w 0x94c1da82210a5a 0xbe22884ac8037 0x154c1b6832f0ac9 0x161c18783190966)) (q (w 0xc6425e844503f2 0x11142564041861e 0x179c25e81330046 0xc3c18c80410882) (w 0x2e406a402386da 0xef413a81d08083 0x11cc33b405d882e 0xa04114828881a7))) (q (q (w 0x35622e849f038a 0x3b605980330aad 0xc9c19884330981 0x7a405885e70336) (w 0x7a405886a0821b 0x114413384ac8317 0xaa41d3419b84fa 0x17da0a8c3a902a2)) (q (w 0x197421c83270cee 0x2440458093061e 0x15e40f941d186da 0x13242d284450a42) (w 0x19740e883270266 0x7be1b68091061e 0x134426c86810c25 0x65c325856509d2)))) (q (q (q (w 0x99c13d844b08f6 0x8dc1b68403061e 0x17120cbc02b0466 0x6bc27b851b06fa) (w 0x7141d483c10bf6 0xf1c31c8564840b 0x8dc0cb827b08f6 0x99c132836d061e)) (q (w 0xc3c08641978056 0x13aa086c02b0806 0x88630883db058a 0x10e414983c903a1) (w 0x74611b808b0126 0x5a2129c0330195 0x10e433b81850752 0x2cc06182810506))) (q (q (w 0x23c174849d08de 0x100c08581990112 0x6161b6802b038a 0x882130c24d0829) (w 0x12e422284f508a2 0x324110c1c5097a 0xa4a13dc37106de 0xf0c32f4285836e)) (q (w 0x132c29c86528513 0x125c24c85430b0a 0xa36187864b0506 0xd8c17f8059059d) (w 0x59214bc3bb0532 0x18740c1416583e2 0xa342a184f506fa 0xd0c19e847f090a))))) (q (q (q (q (w 0x99c0cb8023005e 0xea41e08151040a 0x714201830f06da 0x159a011c02b0a6a) (w 0xc3c13d402f843a 0x8820c1c02b0806 0x154c1928575054e 0xf041d484b30a86)) (q (w 0xecc2ed8574832f 0x112c25284e90696 0x59a102c2670cee 0x13a4018844b029e) (w 0xf6c15283b30562 0x11c42c884f5064a 0x148c28e851f05ca 0xb1c10285fb035e))) (q (q (w 0x65c18d8319052a 0xc3c11b82330306 0xea401581c50806 0x19cc19241af8782) (w 0x66a102c5430aa6 0xb1c102849708fe 0x5440cb831b0632 0x714201830f0306)) (q (w 0x6bc1e083a90056 0x14d4296852b0046 0x7440f740238036 0xc3c1b683c102a2) (w 0xac00d85350a56 0x14f20c1c52d0046 0x5a423585430006 0xc3c05c80d10062)))) (q (q (q (w 0x2442948091010a 0xbbc05c80488007 0x1261b2838705f6 0x14a409280850006) (w 0x182430840038122 0x11c422f84f906ca 0x8cc0b2844308d6 0xf041d481c5046e)) (q (w 0x19dc33085fa82cb 0x1240e281510872 0xea40b280030266 0x60c299835b024a) (w 0x244049808b0a52 0x14b41878023010a 0xac00d8535038a 0x16fc0fa40038a56))) (q (q (w 0x125c24c85530b0a 0x1084101401b84fa 0x126210807e8047 0x20203fc12b0799) (w 0x8421740818426 0x176126805c8043 0x22e14a82a5055d 0x17d2049c30f0ac9)) (q (w 0xf3c1f341518236 0xca4015416585e2 0x10440c1c5290a66 0xdcc16841978a5a) (w 0x3fc03686988337 0x18fc1dd819b0206 0xd6c08b805d04ee 0x72c0fa41af8462))))))) (q (q (q (q (q (q (w 0x146c2f082e307de 0x2bc05981af08fa 0xde41878549021a 0x43601584030782) (w 0xec13583ef0001 0x6bc06480af0ac6 0x100c1bc815f061e 0x17c425540018056)) (q (w 0x7e4032800b0a4e 0x67413b84450206 0x45c064805d097a 0x11541bc840306b6) (w 0x2bc059847d0932 0xdbc1b2802b061e 0x4e40fa400b86e2 0x40c5800b05a6))) (q (q (w 0x4341b2836f06e2 0xac1bc830f0806 0x14a400181830a6a 0x15ba000c1970a5a) (w 0x600080030436 0xc3c18b808b0b59 0xee19d84168017 0x97c12e85810016)) (q (w 0xdb415a83b50002 0x1592005c02b0216 0x42c005842d0b06 0x413c830f0a52) (w 0x2e015853306da 0x2c045c5890001 0x6ac12584128017 0xc1402483b507c6)))) (q (q (q (w 0x12600584210002 0x8a40c484b50839 0x127c22e80d50506 0x3261d483c1038a) (w 0x1074007800d0a0d 0xea406484bd0636 0x152c006c0b1038a 0xac0248535061e)) (q (w 0x100c040852b01da 0x120a064c5290002 0x16f406ac27509ce 0x1a52076c2970336) (w 0x149c12f80ed0c0a 0x32086c105020e 0xea41e083ff061e 0xb140c480d2801b))) (q (q (w 0x127430883db0502 0x126c22c845b09ea 0xf041d4800d018e 0x3241b78371038a) (w 0x100c040852b021a 0x14d400580010056 0x604585290092 0x5e2005c02f04fd)) (q (w 0x9fc0d981bb044a 0x16b2006c10b0cb6 0x105c0b1833b073e 0x30c05984390a1a) (w 0xec2af402f8216 0xac085836d061e 0x10e428681688077 0xec06180b3005e))))) (q (q (q (q (w 0x11bc044808f061e 0x1274290800d04ca 0x244201836d0332 0xac0c28535076a) (w 0x97c10081310002 0x21429480910a5a 0xa006c52b0002 0x36299800d0b12)) (q (w 0xe2a015c1170715 0xeec31f402f85ee 0x97c34a80ed00be 0xd6c08b80f5022e) (w 0x8040a2814904be 0x34000808504be 0x14a410d80038006 0x15bc000852d0122))) (q (q (w 0x429680910a52 0x84c001400d8006 0x404284af001a 0x11ea000c00d0006) (w 0xc92001c1c1036e 0x1534063400d873a 0x12626885948077 0x7a4058869f03ed)) (q (w 0xc4c058803a8103 0x22e0c980c68077 0xe1a061c67704fd 0x135c06340c985ee) (w 0xa1414040d38706 0x3d2076c67704fe 0x40a055c0550156 0x5f2086c37500ce)))) (q (q (q (w 0x70433b41398352 0x5e613f828302c7 0x3b40bc81750525 0x5e60f381f481db) (w 0x8dc0fc817f0505 0x61605982528307 0x15ca0c4c3610b41 0x18403a418b8226)) (q (w 0x65e10c85c28327 0x114c2c285430a9d 0x3320d4c0c708aa 0x86405a40c5818a) (w 0x17841f6814c816b 0x6ae323834c829b 0x173a0d7c0370cd5 0xf042ba41b3806e))) (q (q (w 0x234043843a836f 0x70614e82b28377 0xaba0a6c5530299 0xcaa014c2b70052) (w 0x18f20e5c0b30552 0xaa42ee41d18626 0x71c33e41ef8166 0x80e0ee85c8838f)) (q (w 0x2cc01982a90a7d 0xbf41e983e48067 0x322102c17b057a 0x76c0be40c986ea) (w 0x3f4314822d043b 0xbd409d810d00ce 0x7a423e4221825a 0x5402f422987ea)))))) (q (q (q (q (q (w 0x31a00ac0f301e2 0x175a004c0cb0012 0x714283405f820e 0x41c31540cb8216) (w 0x2240478438845b 0x8de01f8192811f 0x92e2c285450521 0xe1a126c3470709)) (q (w 0x5fc0fc425386ae 0xdb42f5417f8302 0x9762a985d88303 0xa3a049c3450125) (w 0xbf42fc426b848a 0xa6c02d82ce84f7 0x9fe04e832080b7 0x872140c3570545))) (q (q (w 0x87602a85c700ee 0x73426782450b6d 0x19dc1648472839b 0x106c204840b06e2) (w 0x154c28a85750bde 0xa161fc847f088a 0x4e6115818d0271 0x1a0a0c6c2ff046d)) (q (w 0x8ae08984cf04da 0x9b609483570c75 0xa3607083730bc5 0x13f2147c35d082d) (w 0x90e1398243028a 0xa4604d80a90009 0xada149c0010a61 0xafc1bb429b85fa)))) (q (q (q (w 0x6942f742b5857a 0x37c08041a58a76 0x7360e6807a857f 0x90a086c11f0219) (w 0x44c06a411f84de 0x206043808081ab 0x882043c2c30c69 0x4bc1c6422186ea)) (q (w 0xdcc015412f884e 0x342f7402b86a2 0x90e11d85f0801b 0x14740608591064d) (w 0xdb41e085e10ac2 0xd6c12f80f48183 0x63602c818c84df 0x140a0ecc30b03b1))) (q (q (w 0x84c25842c78752 0x38607083388427 0x332168c34f0645 0x9320d7c0c7035e) (w 0xdac1b382bb09a2 0x53c1d2424d8cd2 0x15c24042d3878a 0xdfc162840685b7)) (q (w 0x39c03b42c5868e 0x39e03281130202 0x166216ec3530ba5 0xc642d4856307ae) (w 0x9cc15f42e1868a 0x120ebc4cf03ae 0xdb4049409d813a 0x3861b980e08127))))) (q (q (q (q (w 0x3ea139c2ab055d 0x14b2155c0ff05be 0x9410742118422 0x61c0fc4025804e) (w 0x8ce1198540830f 0x18b2157c0910aa1 0xfbc2f942df8aa6 0xff400142e383ea)) (q (w 0x126428a824d0506 0x121c2c2844509b6 0x15da141c2390216 0xb8416f42e984e2) (w 0xc3c15780910966 0x14da16fc3f906da 0x19b2170c0010aa2 0xb0c14442ef8baa))) (q (q (w 0x16ba144c3db07c2 0xd5c13f42c387f2 0xe1c19d84b685eb 0x150c2a9800c85ef) (w 0xc3c0608666801b 0x51a060c3f9068a 0x9442964147831e 0x6600c852c831f)) (q (w 0x14b2056c0ad0a59 0x8e421b40a18142 0x87e10f852c84a3 0x14b212dc25b0a59) (w 0x50c29641ff83fe 0x7f60fe852c8287 0x14b2100c2010a59 0x26c29640a98152)))) (q (q (q (w 0x25e04b852c8137 0x14b2052c0a50a59 0x4fc2964215842a 0x5160a2852c827f) (w 0x88a0a4c1490a59 0x7b40a5422383da 0x7b612f852c8297 0x14b2124c2490a59)) (q (w 0x168c29641918322 0xbf6300852c84bf 0x14b217fc44f0a59 0x7ec29643138b4e) (w 0xc5e28b852c83f7 0x14b203ec07d0a59 0xee4296411f823e 0xa46148852c8653))) (q (q (w 0x14b2137c26f0a59 0x93c29642138426 0xcae34982ee849f 0xb3e02c8299059d) (w 0xb02197c13303f1 0x12198c35306be 0x1d201fc03f053e 0x6b403c429f808e)) (q (w 0x69e1248129034e 0x6b617282eb0c2d 0xbac0d6822b0a4d 0x151417141ad822a) (w 0x429b42e38b0a 0xade2c082b685d7 0xc7a19cc1b507bd 0xbc413940118022))))))))) (q (q (q (q (q (q (q (q (w 0x27418f42738582 0xd7c1a98273013b 0xada139c29d0646 0xc8c1a982730022) (w 0x2b418f4011853a 0x3ae075832084e7 0x32416082970855 0x149c168835704da)) (q (w 0x14bc08581070a66 0x41431785290022 0xbd401480048193 0xb44312829d0502) (w 0xfc15840298a66 0x19c27981d705b2 0xcc418e403f85e6 0x41414e85d1007e))) (q (q (w 0xa408485270192 0x166a01fc62f0a52 0x10c13f835f06c2 0x4c0ca814b02be) (w 0x4414e858f0722 0xf0430f404384e6 0x6140dd40c986da 0xa742cd4195835e)) (q (w 0xa8c0ddc35f0022 0x8f419c848884db 0x92c27a81850cca 0x135426c845d088a) (w 0xea412684d109be 0xcfc06442a38102 0x14d40148537007e 0x6cc15142b18022)))) (q (q (q (w 0x1cc0eb41b3832a 0xd9413f84f3039a 0x14bc293824105ca 0x8e40e383850702) (w 0x1174125846d09be 0xfc0d9845508b2 0xa40dd85370086 0xea4139862f0a52)) (q (w 0xac400885350a56 0x8f40da847a80e7 0x11b40fc81690cca 0x116404680370b0a) (w 0x2040ca843b08aa 0x13841d1832482d3 0xdac1e182a70a86 0x93415d84d30367))) (q (q (w 0x9fc002801f02d2 0x9b41588073068e 0x14a40148537007e 0xea4139862f0376) (w 0x1ce00885350a56 0x10342cb81f102c1 0x134415d8347075a 0x89c23080d882c3)) (q (w 0xd9c19a840b03a2 0x584188833f07f6 0x150c0c281950366 0x1354269845d0a8a) (w 0x36609a83a909be 0xe5a0b0c0c90a69 0xc9a0b4c3fd0756 0xb4c19c83f106f6))))) (q (q (q (q (w 0x5a423d41858752 0x138427a8161030a 0x114c22c85450a86 0x9340ca866b08aa) (w 0x4c4099813501b2 0xfc14e852b00e6 0x4429a853704e6 0x1ce31785290052)) (q (w 0x70206cc1310b1d 0x167415e82cb055a 0xa7410b83910022 0xe42098c0730086) (w 0x740024133853a 0xa0c0fc808504fe 0x14d4098852f0472 0x9cc31785290022))) (q (q (w 0x1cc0dd85370052 0x7609983ab01b2 0x10e42f681630b5d 0x7e40f9808d07de) (w 0x125429782390506 0x4cc1d5801d003e 0x20403980110a6a 0x36431785290052)) (q (w 0x7601f82730a6e 0x34a00fc08d0115 0x7c15281c105ca 0xa40468043007e) (w 0x7e317852904e6 0x162c24a842d04c1 0xde4008801f015e 0xd8413f80050052)))) (q (q (q (w 0x105200fc007003a 0x1a413b833701d6 0x44216826102ae 0xd8401483790086) (w 0x1a60578217003a 0xa9426f86370381 0x1a4004808b08ba 0x234021803f003e)) (q (w 0xa4317852904e6 0x741b0827f000a 0x89411f4007800e 0x114c0da81bd0aa6) (w 0x3142e785070196 0x14ac1d48037026a 0x234201803f000e 0x9cc00885350052))) (q (q (w 0xdb43178529003a 0xf042b540078052 0xd8400e400986da 0x150c2a98008803f) (w 0xfc06384530013 0x14a400885350052 0xc8201bc0af0c5e 0x7e01b801f010a)) (q (w 0x182c0bd80d50a4d 0xde4216836d04c2 0x14a400885350052 0xd84269801f0c5e) (w 0x18c0d64037803a 0xcb416080ab000a 0xb9c0438297024e 0xe0430583830a4e)))))) (q (q (q (q (q (w 0xd8413f825906da 0xfc18a84d3006e 0x14d401484030086 0x18bc294801d0022) (w 0x1b402e4037803e 0x62408a81030582 0x107c20b82630776 0x14d41b082590782)) (q (w 0x7400880290aa6 0xda00fc037003e 0x4429a80290012 0x15d4024849c8013) (w 0xdb4024c3c101da 0x2cc058866b0872 0x154c00f852f0012 0xa4003803f006e))) (q (q (w 0x14a413980110a6a 0x12429740098c5e 0x154c0088535007e 0x1c0e884390876) (w 0xd9413985430396 0x18bc29480290012 0x85c101830c803f 0xea4159852b05ae)) (q (w 0xa940ce848b04ae 0x1004131832504d2 0x178420f83eb07da 0x14d41bc82b50782) (w 0x154c270854306ca 0x10d4247801f04f2 0xa742a181cb03a2 0x4401480070086)))) (q (q (q (w 0xd943178529003a 0xcb416040078012 0x100c18a82970356 0xb9417381c105b2) (w 0x190430583830a4e 0xd9400384d30702 0x10c014801d0012 0x18bc29a8529007e)) (q (w 0x51410040078022 0xa1428a85d48013 0x3d200fc3f9088a 0x9d2014c0550152) (w 0xdd4017403784be 0xc4c00c8004805f 0x1a3c2c582490033 0x2a4109403f827a))) (q (q (w 0x1201fc03f0d2a 0xf62958045007a 0x15c2021c1fb0a55 0x11608882ab00de) (w 0x14aa024c13f0a55 0x52403e405d82e6 0x25c0fe4063814a 0x4642fe800480d3)) (q (w 0x18c10f8069043e 0x1a6003853080c7 0x2ea031c18f00c5 0x284031406d8232) (w 0x1be0b7852a80c7 0x40c07f80610d39 0x2f417e800480e7 0x64413a407d817e))))) (q (q (q (q (w 0x4c0ff4081804a 0x85408280a5019e 0x20c00240138172 0x2840678081010f) (w 0x4c05c8105042a 0x38c18081928027 0x9c08680fb0582 0x9e03080e1041a)) (q (w 0x4c299810b0a51 0x19418385c68103 0x14a408385268117 0x1640c9408d8026) (w 0x9d406a80250336 0x25e185806105b6 0x9240a183130009 0x12052c27704ea))) (q (q (w 0x57430180830116 0xa44052820f007e 0x9c0d381fc807f 0x189c01b820f004a) (w 0x23401f8061051a 0x9e082808100fa 0x62a009c0130a51 0x41c2938293015a)) (q (w 0xde0bd835b0026 0x181c16083bb051d 0xa4c05682dd09ca 0x9d405f835b03da) (w 0x3c400b869c807f 0x7b4148826f0402 0x41401b803f06b6 0x3dc34b80f2802f)))) (q (q (q (w 0x15c0ed82db05f2 0xc2c13b82750492 0x16403b817c806f 0x1840cd82db045e) (w 0xa4002869500e6 0x66a014c0370616 0x39c03281d900b2 0x87201fc30b0492)) (q (w 0x4340338695057e 0xc2c1ac86970336 0x37404d80f080c3 0xdc01f80610052) (w 0x81c07e40298a4e 0x41c01440378202 0x12014c1050026 0x3a403a8237008e))) (q (q (w 0x19c017803701ba 0x12017c30706ea 0x3bc06e80f9053e 0xe2c02c818d0522) (w 0xac01786970582 0xa42158105060e 0x149c13c8017004e 0x42c2998013020e)) (q (w 0x111c17540138026 0x9e089818c802f 0xbaa014c2af05d5 0xb7c175402f8126) (w 0xfe1d48338806f 0x66202cc23905c5 0x74c295406186da 0x1ce0ea852a80cb))))))) (q (q (q (q (q (q (w 0x14aa03ac1c90a55 0x77c295407783ba 0x20610b852a80fb 0x14aa041c1e10a55) (w 0x144295408b82d6 0x14e029852a80a3 0x14aa046c21b0a55 0x5542954093827a)) (q (w 0x2ae0a0852a814b 0x14aa026c04d0a55 0x5b429540ad82b2 0x2ee0b8852a8163) (w 0x52a062c15f02b9 0x57c0f240c782be 0x34e0af82228197 0x30a052c0a50489))) (q (q (w 0x1792061c1070486 0x15602a80830252 0x36602080250009 0xa6a063c205018d) (w 0xda400240e18532 0x3fc08180dd01be 0x39e1e0801e81c7 0x5e2074c04903fd)) (q (w 0xb241d840eb846a 0xaa4218865481db 0x4ac13540ef8166 0xe00182ba81e3) (w 0xb02020c08d0081 0xec402c406780ce 0x14c020408d81d6 0xa841234041824a)))) (q (q (q (w 0xd04202828880a7 0x3d603b85c881e7 0x14407a80a50175 0x1ea028c08100ee) (w 0x15e089805700e6 0x14a004c25b0011 0x62023c149008e 0x138c06c4019831e)) (q (w 0x1ce11a850080a7 0x13602680ab00b9 0x44c181806700f1 0x37c022405d8106) (w 0x161432984ca808b 0x115c02e852680cf 0x8f4197405d8b02 0x17540bf850a80ef))) (q (q (w 0x11e400a4079875e 0xe640a383be802b 0x1ee15080ab009a 0x38434d804b018d) (w 0x14dc00382928107 0x14d401b8068814b 0x154c27a832a8157 0x115422984590a8a)) (q (w 0x54c1d240bb87f2 0xbbc28484e103de 0x972063c4a908d2 0xa241e584ef0346) (w 0x31c0bb81750372 0xd041a483c107f2 0x1a5417d805a818f 0xa2c0328483002a))))) (q (q (q (q (w 0x79c2bf819d048a 0xeac20283af09f6 0x2441fc833b018e 0xd94040812b061e) (w 0xd0413880510a4e 0x100c00e85310692 0x3ac03c857e802b 0x16e1778515088a)) (q (w 0x158c0fb86910635 0xa2427c84f1088a 0x16c0bb81750372 0xd241a084a908ce) (w 0x121c2c680da80b7 0x16c1d5840503ea 0x144293801507e6 0x2441e083f904e2))) (q (q (w 0x100c00e8531061e 0x43c0dc80f2802b 0x8400780cd03f2 0xc6c0e8857f094e) (w 0x13bc2c885d501d6 0x1424229847f0966 0x19bc2c9814d0a3a 0x24429983f9002a)) (q (w 0x2042268463061e 0x7429883490682 0x176200ac52f0806 0x11142a980eb04d2) (w 0xfe417785150a12 0x195a010c44d0922 0x120c0be869501be 0x204122828b00ca)))) (q (q (q (w 0x13434a405184e2 0xd9402880750afa 0x22c1ca404d8102 0x8c4138820f0516) (w 0xc9c1148295015e 0x12cc2c884770636 0x146c28e839b0552 0x1343378593001a)) (q (w 0xfe419d8081002a 0x14c4095830f0122 0x14cc2978403003a 0xa9c1b88592801b) (w 0x14c4187800d002b 0x2ac1fc8403003a 0x362948535014a 0x43c27c80390975))) (q (q (w 0x6d40a781af0512 0x8405d817702ea 0x113423182bb0752 0x129c09a81c68043) (w 0x16340d7831b021e 0x1214243846d08b6 0x118c15d830f0122 0x4d421a4039889a)) (q (w 0xe40fa81f903d2 0xdc1d48021080a 0x12a4187809101de 0xc3c00a83490682) (w 0xfe4201801d0a62 0x14a4052800d0a6a 0x86201801c801b 0x19c09b84c10cf5)))))) (q (q (q (q (q (w 0xc0f486630cee 0x39c11981f503f2 0x11cc18780910472 0x14c41a483410576) (w 0x3405285290042 0x3c33f40038a6a 0x24429e84cb03f2 0x14742c8801d0a62)) (q (w 0xdc400f85ef0a36 0x8e400182b9078e 0x14a400680a50806 0x62431240038a6a) (w 0xdb4299811704a6 0x66c199400d86ca 0x16ac298400f804e 0x9e2ff8530803f))) (q (q (w 0x143c2b48021003d 0x120c03d8694803f 0x134145835900ca 0x43a010c3650102) (w 0xfc0d7816700e2 0x68c23180210752 0xaec131819d033e 0x1764337864f089a)) (q (w 0x150c2a984f505aa 0x12cc25c845d08e2 0xc642998559097a 0x14c40488037061e) (w 0x101c11883ad003a 0x14a400f80730816 0x29429783f90806 0x9a010c5350006)))) (q (q (q (w 0x6dc28d8563003a 0xc29480210622 0x7629a80a50806 0x7411c801f097d) (w 0xe2948003014a 0xa2a00ec0110a61 0x44001401f83c6 0x45428c828a8043)) (q (w 0xd14014858d0a26 0x204010853105d6 0x9c4001852900fa 0xb1412a40278a5e) (w 0xddc1fc862d065a 0x37415580ff06ca 0x47424684f30d2a 0x3ac293830903c6))) (q (q (w 0x1354289860d00ee 0x163422e84450aa6 0xa425e84b30ac6 0x84298809105d6) (w 0x14bc1388003004e 0xb02010c52906f2 0x109c078827b02ca 0x73c143822e804f)) (q (w 0xc1403f802b004e 0x14cc0018271084e 0x3b2010c52f0042 0x10fc02c849d0306) (w 0x33422a845b0b0a 0xf402a40278472 0x232014c0bd0d2a 0x154c03b82c9034a))))) (q (q (q (q (w 0x114c2c2843f00b2 0x352015c23908aa 0x44149403786e6 0x14dc00682928023) (w 0x94c17b8530801b 0x14cc1828365022e 0x14a4001800d06da 0x196400e400d8042)) (q (w 0xc00885368073 0x4401c80208023 0x61a01cc0030a52 0x6fc24c82c30b0a) (w 0x10d421c84750186 0xda01ac239006a 0x149c182805d00ae 0x83c04b80c4806f))) (q (q (w 0x149c09d803701a6 0x2cc0138031006a 0xf540d4803b015e 0x45c001830504f2) (w 0x99c13180390a66 0x8e4294800b04ca 0x2e010800d0022 0x149c22b8029006d)) (q (w 0xa6140809c804f 0x12dc19d8305070d 0x45c04b80290a62 0x149c13c802701a6) (w 0x14cc001800b020e 0x4401085290072 0x66c1db82ce8063 0x14c425b833b0062)))) (q (q (q (w 0x45c18280970052 0x41c01380d30a4e 0x14cc00885290016 0x8413c80030072) (w 0x111403b84ac8063 0x6c29e82670992 0x13cc01481b10a62 0xc405780bd017e)) (q (w 0xf54013802b0caa 0xe429983050472 0x149c008800d0006 0x84294800b020e) (w 0x2c048801c8017 0x2da001c0030a52 0x4642aa80d7014e 0x65c05a82448017))) (q (q (w 0x461a2843c801b 0x1a200dc2190005 0x1854298401d8022 0x7600e80a48043) (w 0x12c05b80990009 0x2e08c800b00da 0x8200dc01b0a5d 0x2c0014021868a)) (q (w 0xb8434685ca8017 0x150c2b4800b0a62 0x8420585090a1e 0x14bc00180a507f2) (w 0x2e00d801d015e 0xa2c0f18045039d 0x48c13880b9041e 0xde4214800c8037)))))))) (q (q (q (q (q (w 0x29420180030a5e 0x8c410c801a801b 0xc297800b001a 0x28c0d080d08017) (w 0x44405c85310ba2 0x443468250801b 0xbac00b8239068a 0x2e0058003001a)) (q (w 0xc00580410a65 0x39403580fc8023 0x254029401b8c8a 0x2e410c84cd04e2) (w 0x27c05b801a803b 0xe3c17d819a8037 0x10ac0a886970712 0x494006801d0002))) (q (q (w 0x600585330006 0x9f40d082630b81 0x145405c849f01a2 0x70c11c84bf0036) (w 0x183c297833b0d2e 0x4941828011025e 0x2c29980230a6e 0x20c008400d8006)) (q (w 0x14cc293800d0336 0x3600180010016 0x34434b800f0c89 0x13c18380b90442) (w 0x2c299800d025a 0x193a000c0010006 0xa9c2c9400386e2 0xc3c1a486a30c32)))) (q (q (q (w 0xc163400b87f2 0x154c27a866f036e 0x92001c5090a22 0x24c058806f0272) (w 0xfda006c001015a 0x8ec1d0826703d6 0x13b4310808900c2 0xdb40178181002e)) (q (w 0x4187810b07f2 0x460008046801f 0x84200bc00103f9 0x4100401b8002) (w 0x860008148803b 0x63a011c0010321 0x412f40278002 0xae00082fc8053))) (q (q (w 0xc5a018c00105fd 0x408f40358002 0xe60008328806f 0x93a01dc0010135) (w 0x410a403d8002 0x10600080a0807f 0x122022c0010151 0x403140478002)) (q (w 0x4e00080128093 0x10a025c0010125 0x407440438002 0x660008018809b) (w 0x21a000c0010011 0x14da004c041016e 0x1174116404f8526 0x6dc0198523011e))))) (q (q (q (q (w 0x101c1d6864f0c32 0xc2d886770d46 0x41c2bd826704ca 0xc3c1fc8015038a) (w 0x186417684c28067 0x12028c407075a 0x12c026802b0076 0x160218047001a)) (q (w 0x2006c0c10a65 0x11400e402b810a 0x8c400b401d8042 0xbc1a28547010a) (w 0x5e17583f906da 0x33c13a80250011 0x2dc08d80410046 0xc400980170a66))) (q (q (w 0x260348529007e 0x242998345001d 0x38a007c06905d6 0x66c0714023822e) (w 0x82c01a85cd0072 0x13ca012c1170412 0xb3401d852703b6 0x98c13a802b0002)) (q (w 0x156c02f4001800a 0xe6429382310756 0xa840228011003a 0x17340cd40118042) (w 0x44002401d8046 0x94014801c8023 0xc1400080110d2a 0x241fc800f0a6a)))) (q (q (q (w 0x322000c06905d6 0x142007c2eb068a 0x2401980150016 0xc2d886770942) (w 0x3c2bd826704ca 0x71400983c107f2 0x1a41d482eb061e 0x14ba000c0050002)) (q (w 0xe00085290092 0x7a000c0010a5d 0x4140848527004e 0xc03f8533002e) (w 0x14c4000801b006e 0x8ac0654009800e 0xba405f815b005a 0x1401380190516))) (w 0x48400d803d006e 0x13c0048535001a 0x400180070a62 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2612700 : (runProg 5 (evenMask 217) (s2612700,get4 s2612700 0) p2612700).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h15 h27 h28 h44 h58 h59 h64 h78 h79 h91 h100 h108 h114 h116 h122 h123 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4011 u60 60) u124 124)
  have u81 := (R (R Z4012 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u43 := (R (R (R Z4130 u60 60) u107 107) u124 124)
  have u51 := (R (R (R Z4151 u60 60) u115 115) u124 124)
  have u53 := (R (R Z4156 u60 60) u124 124)
  have u117 := (R (R Z4157 u60 60) u124 124)
  have u63 := (R (R (R Z4166 u60 60) u124 124) u127 127)
  have good : Claims4 f s2612700 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z1339 u89 89) u122 122),(R u63 (R u57 Z3118 57) 63),(R u1 Z5 1)⟩,⟨(R u65 Z434 65),(R (R Z1631 u28 28) u64 64),Z3564,(R u65 Z434 65)⟩,⟨(R u79 Z774 79),Z2052,Z3854,(R u79 Z774 79)⟩,⟨(R u21 Z1078 21),(R (R Z2458 u44 44) u64 64),(R u21 Z1078 21),(R u21 Z1078 21)⟩⟩,⟨⟨(R u1 Z92 1),Z1437,Z3304,(R u1 Z92 1)⟩,⟨(R u78 Z497 78),(R u114 (R u100 Z1754 100) 114),Z3620,(R u78 Z497 78)⟩,⟨(R u79 Z813 79),(R (R Z2168 u105 105) u122 122),Z3885,(R u79 Z813 79)⟩,⟨(R u21 Z1133 21),(R u51 Z2606 51),(R u21 Z1133 21),(R u21 Z1133 21)⟩⟩,⟨⟨(R u100 Z176 100),(R Z1525 u14 14),Z3333,(R u100 Z176 100)⟩,⟨Z566,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3718,Z566⟩,⟨(R u114 Z925 114),Z2335,(R u114 Z925 114),(R u114 Z925 114)⟩,⟨Z1197,(R u63 (R u51 Z2811 51) 63),Z1197,Z1197⟩⟩,⟨⟨(R u79 Z331 79),(R u78 Z1546 78),Z3445,(R u79 Z331 79)⟩,⟨(R u79 (R u78 Z648 78) 79),(R u101 Z2000 101),Z3784,(R u79 (R u78 Z648 78) 79)⟩,⟨Z1001,(R u78 Z2374 78),Z1001,Z1001⟩,⟨Z1227,(R Z2885 u64 64),Z1227,Z1227⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u123 (R u91 Z1374 91) 123),(R (R Z3180 u58 58) u64 64),(R u1 Z37 1)⟩,⟨Z463,Z1647,Z3570,Z463⟩,⟨Z795,(R u100 Z2056 100),Z3873,Z795⟩,⟨(R u21 Z1085 21),(R Z2484 u108 108),(R u21 Z1085 21),(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1458 21),(R (R Z3311 u124 124) u127 127),(R u65 Z118 65)⟩,⟨(R u78 Z502 78),(R u51 (R u43 Z1785 43) 51),Z3665,(R u78 Z502 78)⟩,⟨(R u78 Z818 78),(R (R (R u43 Z2194 43) u44 44) u59 59),(R (R Z3937 u60 60) u124 124),(R u78 Z818 78)⟩,⟨(R u85 Z1157 85),(R u51 Z2654 51),(R u85 Z1157 85),(R u85 Z1157 85)⟩⟩,⟨⟨Z181,(R u78 Z1532 78),Z3352,Z181⟩,⟨(R (R Z589 u28 28) u44 44),(R u37 Z1913 37),Z3724,(R (R Z589 u28 28) u44 44)⟩,⟨(R u114 Z929 114),Z2346,(R u114 Z929 114),(R u114 Z929 114)⟩,⟨Z1213,(R u63 Z2815 63),Z1213,Z1213⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z1574 u15 15) u27 27),Z3501,(R u79 Z343 79)⟩,⟨(R u78 Z706 78),Z2025,Z3810,(R u78 Z706 78)⟩,⟨(R Z1015 u28 28),(R u63 Z2385 63),(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨(R u57 Z1245 57),(R Z2911 u116 116),(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u91 Z1421 91),(R (R Z3205 u122 122) u125 125),(R u65 Z63 65)⟩,⟨Z475,Z1657,Z3610,Z475⟩,⟨(R u79 (R u78 Z804 78) 79),(R u57 (R u43 Z2076 43) 57),Z3877,(R u79 (R u78 Z804 78) 79)⟩,⟨(R u85 Z1107 85),(R (R (R u114 (R Z2588 u113 113) 114) u116 116) u122 122),(R u85 Z1107 85),(R u85 Z1107 85)⟩⟩,⟨⟨Z141,Z1500,Z3318,Z141⟩,⟨(R u43 Z516 43),(R (R u100 Z1866 100) u108 108),Z3694,(R u43 Z516 43)⟩,⟨Z883,(R u37 Z2285 37),(R (R Z4121 u60 60) u124 124),Z883⟩,⟨Z1182,(R (R Z2776 u50 50) u53 53),Z1182,Z1182⟩⟩,⟨⟨(R u100 Z186 100),(R u78 Z1538 78),Z3430,(R u100 Z186 100)⟩,⟨(R Z613 u108 108),(R u37 Z1959 37),Z3756,(R Z613 u108 108)⟩,⟨(R u51 Z946 51),(R u78 Z2359 78),(R u51 Z946 51),(R u51 Z946 51)⟩,⟨Z1218,(R (R (R Z2854 u115 115) u117 117) u127 127),Z1218,Z1218⟩⟩,⟨⟨Z371,(R u91 (R u79 Z1585 79) 91),Z3515,Z371⟩,⟨(R u78 Z720 78),(R u100 Z2043 100),Z3827,(R u78 Z720 78)⟩,⟨(R Z1040 u116 116),(R u63 (R u43 Z2399 43) 63),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1305,(R u57 Z2926 57),Z1305,Z1305⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u91 Z1426 91),(R (R u63 (R Z3232 u59 59) 63) u64 64),(R u65 Z69 65)⟩,⟨Z489,(R u114 (R u100 Z1750 100) 114),Z3615,Z489⟩,⟨(R u79 Z809 79),(R (R Z2140 u44 44) u58 58),Z3881,(R u79 Z809 79)⟩,⟨(R u85 Z1112 85),(R (R (R u114 Z2593 114) u116 116) u122 122),(R u85 Z1112 85),(R u85 Z1112 85)⟩⟩,⟨⟨Z158,Z1513,Z3325,Z158⟩,⟨(R u91 (R u79 Z544 79) 91),(R u37 Z1873 37),Z3712,(R u91 (R u79 Z544 79) 91)⟩,⟨(R (R Z906 u17 17) u50 50),(R (R Z2325 u105 105) u125 125),(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1192,(R u114 Z2792 114),Z1192,Z1192⟩⟩,⟨⟨(R u78 Z288 78),(R u78 Z1542 78),Z3436,(R u78 Z288 78)⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u101 Z1995 101),Z3761,(R (R (R Z639 u5 5) u14 14) u15 15)⟩,⟨(R u91 Z970 91),(R u78 Z2370 78),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1223,(R Z2880 u64 64),Z1223,Z1223⟩⟩,⟨⟨Z404,Z1606,Z3524,Z404⟩,⟨(R u79 Z765 79),Z2047,Z3832,(R u79 Z765 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2435,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R Z1314 u28 28) u58 58),(R u63 (R u57 Z3106 57) 63),(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R Z1340 u122 122),Z3158,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R (R Z455 u89 89) u105 105),(R (R Z1632 u28 28) u64 64),Z3566,(R (R Z455 u89 89) u105 105)⟩,⟨(R u79 Z775 79),Z2053,Z3861,(R u79 Z775 79)⟩,⟨(R u21 Z1080 21),(R (R Z2460 u44 44) u64 64),(R u21 Z1080 21),(R u21 Z1080 21)⟩⟩,⟨⟨(R u1 Z103 1),(R Z1446 u124 124),Z3305,(R u1 Z103 1)⟩,⟨(R u78 Z498 78),(R u114 Z1758 114),Z3632,(R u78 Z498 78)⟩,⟨(R u78 Z815 78),(R (R Z2169 u108 108) u122 122),Z3886,(R u78 Z815 78)⟩,⟨(R u21 Z1140 21),(R (R u51 Z2615 51) u59 59),(R u21 Z1140 21),(R u21 Z1140 21)⟩⟩,⟨⟨(R u100 Z177 100),Z1527,Z3337,(R u100 Z177 100)⟩,⟨Z567,(R u37 Z1907 37),Z3719,Z567⟩,⟨Z926,Z2340,Z926,Z926⟩,⟨Z1199,(R u51 Z2812 51),Z1199,Z1199⟩⟩,⟨⟨Z333,Z1553,Z3472,Z333⟩,⟨(R u78 Z702 78),Z2009,Z3787,(R u78 Z702 78)⟩,⟨(R Z1010 u28 28),(R u78 Z2375 78),(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨Z1228,(R Z2906 u116 116),Z1228,Z1228⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u123 (R u91 Z1377 91) 123),(R (R Z3181 u58 58) u64 64),(R u1 Z38 1)⟩,⟨Z469,Z1653,Z3598,Z469⟩,⟨Z796,Z2057,Z3874,Z796⟩,⟨(R u85 Z1103 85),Z2485,(R u85 Z1103 85),(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z125 65),(R u85 Z1475 85),(R (R Z3312 u124 124) u127 127),(R u65 Z125 65)⟩,⟨(R u78 Z503 78),(R u100 Z1798 100),Z3666,(R u78 Z503 78)⟩,⟨(R u78 Z819 78),(R (R (R u43 Z2195 43) u44 44) u59 59),(R (R Z4031 u60 60) u124 124),(R u78 Z819 78)⟩,⟨(R u85 Z1159 85),Z2753,(R u85 Z1159 85),(R u85 Z1159 85)⟩⟩,⟨⟨(R u100 Z182 100),Z1533,Z3403,(R u100 Z182 100)⟩,⟨(R (R Z590 u28 28) u44 44),(R u101 Z1934 101),Z3735,(R (R Z590 u28 28) u44 44)⟩,⟨(R Z930 u81 81),(R Z2353 u14 14),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1214,(R u63 (R u51 Z2823 51) 63),Z1214,Z1214⟩⟩,⟨⟨(R u79 Z344 79),(R u91 Z1580 91),Z3508,(R u79 Z344 79)⟩,⟨(R u78 Z709 78),Z2031,Z3816,(R u78 Z709 78)⟩,⟨Z1016,(R u43 Z2387 43),Z1016,Z1016⟩,⟨(R (R Z1256 u17 17) u27 27),(R u57 Z2923 57),(R (R Z1256 u17 17) u27 27),(R (R Z1256 u17 17) u27 27)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u91 Z1422 91),(R (R Z3206 u122 122) u125 125),(R u65 Z64 65)⟩,⟨Z479,Z1658,Z3612,Z479⟩,⟨(R u79 (R u78 Z805 78) 79),(R u57 (R u43 Z2080 43) 57),Z3878,(R u79 (R u78 Z805 78) 79)⟩,⟨(R u85 Z1108 85),(R (R (R u114 (R Z2589 u113 113) 114) u116 116) u122 122),(R u85 Z1108 85),(R u85 Z1108 85)⟩⟩,⟨⟨Z149,Z1501,Z3319,Z149⟩,⟨(R u43 Z521 43),(R (R u100 Z1867 100) u116 116),Z3707,(R u43 Z521 43)⟩,⟨Z894,(R u37 Z2287 37),(R (R Z4138 u60 60) u124 124),Z894⟩,⟨Z1187,(R (R Z2778 u50 50) u53 53),Z1187,Z1187⟩⟩,⟨⟨(R u100 Z187 100),Z1539,Z3432,(R u100 Z187 100)⟩,⟨(R Z614 u108 108),(R u37 Z1969 37),Z3758,(R Z614 u108 108)⟩,⟨(R (R Z957 u17 17) u27 27),(R u78 Z2362 78),(R (R Z957 u17 17) u27 27),(R (R Z957 u17 17) u27 27)⟩,⟨Z1219,(R (R (R Z2858 u115 115) u117 117) u127 127),Z1219,Z1219⟩⟩,⟨⟨Z382,(R u79 Z1587 79),Z3517,Z382⟩,⟨(R u78 Z721 78),(R u100 Z2044 100),Z3828,(R u78 Z721 78)⟩,⟨(R Z1041 u116 116),(R u79 Z2412 79),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R (R Z1310 u28 28) u58 58),(R u57 Z2927 57),(R (R Z1310 u28 28) u58 58),(R (R Z1310 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u91 Z1428 91),(R (R u63 (R Z3233 u59 59) 63) u64 64),(R u65 Z71 65)⟩,⟨(R u78 Z491 78),(R u100 Z1751 100),Z3616,(R u78 Z491 78)⟩,⟨(R u79 Z810 79),(R (R Z2141 u44 44) u58 58),Z3882,(R u79 Z810 79)⟩,⟨Z1128,(R u51 Z2597 51),Z1128,Z1128⟩⟩,⟨⟨(R Z164 u36 36),Z1515,Z3327,(R Z164 u36 36)⟩,⟨(R u91 Z546 91),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3713,(R u91 Z546 91)⟩,⟨(R u114 Z922 114),Z2329,(R u114 Z922 114),(R u114 Z922 114)⟩,⟨Z1193,(R u114 Z2796 114),Z1193,Z1193⟩⟩,⟨⟨(R u78 Z291 78),(R u78 Z1543 78),Z3437,(R u78 Z291 78)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u101 Z1996 101),Z3762,(R (R (R Z642 u5 5) u14 14) u15 15)⟩,⟨(R u91 Z979 91),(R u78 Z2371 78),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1224,(R Z2881 u64 64),Z1224,Z1224⟩⟩,⟨⟨Z405,Z1609,Z3525,Z405⟩,⟨(R u79 Z771 79),(R u100 Z2048 100),Z3833,(R u79 Z771 79)⟩,⟨(R u85 Z1060 85),Z2437,(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R (R Z1336 u89 89) u122 122),(R u57 Z3111 57),(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u91 Z1372 91),Z3178,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z459,Z1641,Z3568,Z459⟩,⟨Z777,(R u100 Z2054 100),Z3866,Z777⟩,⟨(R u21 Z1081 21),(R (R Z2461 u44 44) u64 64),(R u21 Z1081 21),(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1449 21),Z3306,(R u65 Z116 65)⟩,⟨Z499,Z1765,Z3637,Z499⟩,⟨(R u78 Z816 78),(R (R (R u43 Z2191 43) u44 44) u59 59),Z3903,(R u78 Z816 78)⟩,⟨(R u21 Z1144 21),(R (R u51 Z2616 51) u59 59),(R u21 Z1144 21),(R u21 Z1144 21)⟩⟩,⟨⟨Z179,(R u78 Z1529 78),Z3339,Z179⟩,⟨(R Z587 u44 44),(R u37 Z1908 37),Z3721,(R Z587 u44 44)⟩,⟨(R u114 Z927 114),Z2341,(R u114 Z927 114),(R u114 Z927 114)⟩,⟨Z1200,(R u51 Z2813 51),Z1200,Z1200⟩⟩,⟨⟨(R u79 Z334 79),(R u63 Z1557 63),Z3489,(R u79 Z334 79)⟩,⟨(R u78 Z704 78),Z2011,Z3789,(R u78 Z704 78)⟩,⟨(R Z1011 u28 28),Z2382,(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨Z1231,(R Z2908 u116 116),Z1231,Z1231⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u123 (R u91 Z1385 91) 123),(R (R Z3184 u58 58) u64 64),(R u1 Z39 1)⟩,⟨Z473,Z1655,Z3602,Z473⟩,⟨Z797,Z2061,Z3875,Z797⟩,⟨(R u85 Z1104 85),(R Z2486 u108 108),(R u85 Z1104 85),(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1487 85),(R (R Z3315 u124 124) u127 127),(R u65 Z126 65)⟩,⟨(R u78 Z504 78),(R (R (R Z1817 u97 97) u107 107) u115 115),Z3668,(R u78 Z504 78)⟩,⟨Z821,Z2276,(R (R Z4047 u60 60) u124 124),Z821⟩,⟨(R u85 Z1167 85),Z2767,(R u85 Z1167 85),(R u85 Z1167 85)⟩⟩,⟨⟨(R u100 Z183 100),(R u78 Z1536 78),Z3410,(R u100 Z183 100)⟩,⟨(R (R Z591 u28 28) u44 44),(R u101 Z1941 101),Z3746,(R (R Z591 u28 28) u44 44)⟩,⟨Z936,(R Z2354 u14 14),Z936,Z936⟩,⟨Z1216,(R u63 (R u51 Z2824 51) 63),Z1216,Z1216⟩⟩,⟨⟨(R u79 Z346 79),(R u79 Z1582 79),Z3512,(R u79 Z346 79)⟩,⟨(R u78 Z718 78),(R Z2033 u36 36),Z3823,(R u78 Z718 78)⟩,⟨(R Z1037 u116 116),(R u63 (R u43 Z2388 43) 63),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1288,(R u57 Z2924 57),Z1288,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u91 Z1423 91),(R (R Z3207 u122 122) u125 125),(R u65 Z66 65)⟩,⟨(R u78 Z486 78),Z1712,Z3613,(R u78 Z486 78)⟩,⟨(R u79 (R u78 Z806 78) 79),Z2117,Z3879,(R u79 (R u78 Z806 78) 79)⟩,⟨(R u85 Z1109 85),(R (R (R u114 (R Z2591 u113 113) 114) u116 116) u122 122),(R u85 Z1109 85),(R u85 Z1109 85)⟩⟩,⟨⟨Z152,Z1507,Z3321,Z152⟩,⟨(R (R Z533 u15 15) u27 27),(R (R (R u100 Z1869 100) u108 108) u116 116),Z3708,(R (R Z533 u15 15) u27 27)⟩,⟨Z897,Z2299,(R (R Z4162 u60 60) u124 124),Z897⟩,⟨Z1189,(R u114 Z2790 114),Z1189,Z1189⟩⟩,⟨⟨(R u78 Z284 78),(R u78 Z1540 78),Z3433,(R u78 Z284 78)⟩,⟨(R Z616 u108 108),(R u37 Z1970 37),Z3759,(R Z616 u108 108)⟩,⟨(R u91 Z967 91),(R u78 Z2365 78),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1220,Z2859,Z1220,Z1220⟩⟩,⟨⟨Z401,(R u91 (R u79 Z1591 79) 91),Z3521,Z401⟩,⟨(R u78 Z723 78),Z2045,Z3829,(R u78 Z723 78)⟩,⟨(R u21 Z1044 21),(R u79 Z2417 79),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R (R Z1311 u28 28) u58 58),(R u57 Z2928 57),(R (R Z1311 u28 28) u58 58),(R (R Z1311 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨Z87,Z1431,(R (R u63 (R Z3234 u59 59) 63) u64 64),Z87⟩,⟨(R u78 Z492 78),(R u114 (R u100 Z1752 100) 114),Z3618,(R u78 Z492 78)⟩,⟨(R u79 Z811 79),(R (R (R Z2164 u105 105) u108 108) u122 122),Z3883,(R u79 Z811 79)⟩,⟨Z1129,(R u51 Z2600 51),Z1129,Z1129⟩⟩,⟨⟨Z173,Z1518,Z3328,Z173⟩,⟨(R u91 (R u79 Z550 79) 91),(R u101 Z1889 101),Z3715,(R u91 (R u79 Z550 79) 91)⟩,⟨Z923,Z2330,Z923,Z923⟩,⟨Z1195,(R u114 Z2797 114),Z1195,Z1195⟩⟩,⟨⟨(R u78 Z293 78),Z1544,Z3439,(R u78 Z293 78)⟩,⟨(R u79 (R u78 Z645 78) 79),(R u101 Z1998 101),Z3763,(R u79 (R u78 Z645 78) 79)⟩,⟨(R (R Z985 u81 81) u115 115),Z2372,(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨Z1225,(R Z2883 u64 64),Z1225,Z1225⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z1628 u28 28) u64 64),Z3557,(R u1 Z408 1)⟩,⟨(R u79 Z772 79),(R u100 Z2049 100),Z3835,(R u79 Z772 79)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2450,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R Z1337 u89 89) u122 122),(R u57 Z3112 57),(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨Z35,(R u91 Z1373 91),(R (R Z3179 u58 58) u64 64),Z35⟩,⟨Z462,Z1643,Z3569,Z462⟩,⟨Z794,(R u100 Z2055 100),Z3868,Z794⟩,⟨(R u21 Z1083 21),(R Z2483 u108 108),(R u21 Z1083 21),(R u21 Z1083 21)⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1455 21),Z3310,(R u65 Z117 65)⟩,⟨Z500,(R u51 (R u43 Z1782 43) 51),Z3661,Z500⟩,⟨(R u78 Z817 78),(R (R (R u43 Z2193 43) u44 44) u59 59),(R (R Z3915 u60 60) u124 124),(R u78 Z817 78)⟩,⟨(R u85 Z1156 85),(R (R u51 Z2619 51) u59 59),(R u85 Z1156 85),(R u85 Z1156 85)⟩⟩,⟨⟨(R u100 Z180 100),Z1530,Z3341,(R u100 Z180 100)⟩,⟨(R (R Z588 u28 28) u44 44),(R u37 Z1910 37),Z3722,(R (R Z588 u28 28) u44 44)⟩,⟨(R u114 Z928 114),Z2343,(R u114 Z928 114),(R u114 Z928 114)⟩,⟨Z1201,(R u63 Z2814 63),Z1201,Z1201⟩⟩,⟨⟨(R u79 Z335 79),(R u63 Z1562 63),Z3491,(R u79 Z335 79)⟩,⟨(R u78 Z705 78),Z2019,Z3791,(R u78 Z705 78)⟩,⟨(R Z1014 u28 28),(R u43 Z2383 43),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨(R u57 Z1242 57),(R Z2910 u116 116),(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u91 (R Z1388 u89 89) 91),Z3198,(R u1 Z45 1)⟩,⟨Z474,Z1656,Z3609,Z474⟩,⟨(R (R Z801 u14 14) u15 15),(R u57 (R u43 Z2067 43) 57),Z3876,(R (R Z801 u14 14) u15 15)⟩,⟨(R u85 Z1106 85),(R Z2487 u108 108),(R u85 Z1106 85),(R u85 Z1106 85)⟩⟩,⟨⟨Z139,(R (R Z1496 u89 89) u125 125),Z3317,Z139⟩,⟨Z512,(R (R (R u100 Z1865 100) u108 108) u116 116),Z3670,Z512⟩,⟨Z822,(R u37 Z2278 37),(R (R Z4076 u60 60) u124 124),Z822⟩,⟨(R u85 Z1169 85),Z2768,(R u85 Z1169 85),(R u85 Z1169 85)⟩⟩,⟨⟨(R u100 Z185 100),Z1537,Z3424,(R u100 Z185 100)⟩,⟨Z612,Z1957,Z3747,Z612⟩,⟨(R u51 Z943 51),Z2356,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨Z1217,Z2842,Z1217,Z1217⟩⟩,⟨⟨(R Z349 u69 69),(R u91 Z1584 91),Z3514,(R Z349 u69 69)⟩,⟨(R u78 Z719 78),(R u100 Z2042 100),Z3826,(R u78 Z719 78)⟩,⟨(R Z1039 u116 116),(R u63 (R u43 Z2394 43) 63),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1293,(R u57 Z2925 57),Z1293,Z1293⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u91 Z1425 91),(R (R Z3209 u122 122) u125 125),(R u65 Z67 65)⟩,⟨Z488,(R (R (R Z1735 u33 33) u36 36) u50 50),Z3614,Z488⟩,⟨(R u79 (R u78 Z807 78) 79),(R Z2139 u44 44),Z3880,(R u79 (R u78 Z807 78) 79)⟩,⟨(R u85 Z1110 85),(R (R u114 (R Z2592 u113 113) 114) u122 122),(R u85 Z1110 85),(R u85 Z1110 85)⟩⟩,⟨⟨Z155,Z1511,Z3322,Z155⟩,⟨(R u91 Z541 91),(R (R (R u100 Z1870 100) u108 108) u116 116),Z3710,(R u91 Z541 91)⟩,⟨Z900,(R u101 Z2317 101),(R (R Z4165 u60 60) u124 124),Z900⟩,⟨Z1191,(R u114 Z2791 114),Z1191,Z1191⟩⟩,⟨⟨(R u78 Z287 78),Z1541,Z3434,(R u78 Z287 78)⟩,⟨(R Z617 u108 108),(R u101 Z1986 101),Z3760,(R Z617 u108 108)⟩,⟨Z968,(R u78 Z2368 78),Z968,Z968⟩,⟨Z1222,Z2862,Z1222,Z1222⟩⟩,⟨⟨Z403,(R u91 (R u79 Z1596 79) 91),Z3522,Z403⟩,⟨(R u79 Z764 79),Z2046,Z3830,(R u79 Z764 79)⟩,⟨(R u21 Z1050 21),(R (R Z2429 u107 107) u127 127),(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R (R u57 Z2929 57) u58 58) u59 59),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨Z88,Z1432,(R (R u63 (R Z3236 u59 59) 63) u64 64),Z88⟩,⟨(R u78 Z496 78),(R u100 Z1753 100),Z3619,(R u78 Z496 78)⟩,⟨(R u79 Z812 79),(R (R (R Z2167 u105 105) u108 108) u122 122),Z3884,(R u79 Z812 79)⟩,⟨(R u21 Z1131 21),(R u51 Z2604 51),(R u21 Z1131 21),(R u21 Z1131 21)⟩⟩,⟨⟨(R u100 Z174 100),(R Z1524 u14 14),Z3331,(R u100 Z174 100)⟩,⟨(R u91 (R u79 Z555 79) 91),(R u101 Z1891 101),Z3716,(R u91 (R u79 Z555 79) 91)⟩,⟨(R u114 Z924 114),Z2332,(R u114 Z924 114),(R u114 Z924 114)⟩,⟨Z1196,(R Z2803 u117 117),Z1196,Z1196⟩⟩,⟨⟨(R Z296 u69 69),(R u78 Z1545 78),Z3441,(R Z296 u69 69)⟩,⟨(R u79 (R u78 Z647 78) 79),(R u101 Z1999 101),Z3764,(R u79 (R u78 Z647 78) 79)⟩,⟨Z989,(R u78 Z2373 78),Z989,Z989⟩,⟨Z1226,(R Z2884 u64 64),Z1226,Z1226⟩⟩,⟨⟨Z429,(R (R Z1629 u28 28) u64 64),Z3563,Z429⟩,⟨(R u79 Z773 79),(R u100 Z2050 100),Z3840,(R u79 Z773 79)⟩,⟨(R u21 Z1077 21),(R (R Z2456 u44 44) u64 64),(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨(R (R Z1338 u89 89) u122 122),(R u63 (R u57 Z3117 57) 63),(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2612700 ok2612700)
