import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2733144 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539303) (lf 57349) (lf 57349)) (lf 55528894275589) (lf 1477224663142154308) (lf 893035)) (node (node (lf 92918464454791) (lf 16644243480) (lf 92918464454791) (lf 92918464454791)) (lf 1925295) (lf 1712209) (lf 2056419)) (node (node (lf 15944596496389) (lf 12080144436) (lf 15944596496389) (lf 15944596496389)) (lf 1387137825643986964) (lf 14698569883) (lf 1157564759124410592)) (node (node (lf 720660063086346376) (lf 16644833376) (lf 720660063086346376) (lf 720660063086346376)) (lf 69823216705591) (lf 1153045214564942032) (lf 3424567))) (node (node (node (lf 2483101701) (lf 3187075) (lf 2483101701) (lf 2483101701)) (lf 30239724216359) (lf 1044949476249731208) (lf 16980484301)) (node (node (lf 7379454317793297612932) (lf 15771861020) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1433647) (lf 15101206733) (lf 8523833435)) (node (node (lf 12147957909) (lf 123157516910646) (lf 12147957909) (lf 12147957909)) (lf 105015777091751) (lf 15101305037) (lf 3383707)) (node (node (lf 121506840682651) (lf 16912449643) (lf 121506840682651) (lf 121506840682651)) (lf 680003) (lf 1603340847750348836) (lf 3211591))) (node (node (node (lf 1105927) (lf 85771570872336) (lf 1105927) (lf 1105927)) (lf 100617059360903) (lf 5436448781) (lf 17114718415)) (node (node (lf 13892722831) (lf 14362001443) (lf 13892722831) (lf 13892722831)) (lf 8781505959783715618958) (lf 14832787653) (lf 1153060609606910172)) (node (node (lf 10256777044238822162438) (lf 15435874371) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 136901614280857) (lf 69825498701903) (lf 3293467)) (node (lf 14966546575) (lf 125907571875973) (lf 1612349146650951718) (lf 3359063))) (node (node (node (lf 7305658333200028598407) (lf 139647641436176) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1333091880732491784) (lf 6376005711) (lf 17248886993)) (node (node (lf 7674638256168252850312) (lf 17046986878) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3691421747) (lf 122060220809414) (lf 140204578693311)) (node (node (lf 7896026202252887867526) (lf 15772221512) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 483357) (lf 140202699579599) (lf 3244331)) (node (lf 123705863938193) (lf 127007486189767) (lf 15638257865) (lf 3440993)))) (node (node (node (node (lf 1106053) (lf 3211631) (lf 1106053) (lf 1106053)) (lf 95119098552453) (lf 1477224663142137864) (lf 1941739)) (node (node (lf 110512261111943) (lf 10940022812) (lf 110512261111943) (lf 110512261111943)) (lf 1417261) (lf 44535388905489) (lf 1859763)) (node (node (lf 10182728842672787832836) (lf 123157382692916) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 101167217918100) (lf 68725987057755) (lf 3227907)) (node (node (lf 828750302635262088) (lf 15301697636) (lf 828750302635262088) (lf 828750302635262088)) (lf 140200551866551) (lf 1153045214564843680) (lf 3277117))) (node (node (node (lf 4630814725) (lf 3441021) (lf 4630814725) (lf 4630814725)) (lf 56627600613383) (lf 1794253) (lf 139104127590573)) (node (node (lf 42333143965709) (lf 11274616867) (lf 42333143965709) (lf 42333143965709)) (lf 4228243495) (lf 15101206673) (lf 16980599003)) (node (node (lf 12147925125) (lf 15772074038) (lf 12147925125) (lf 12147925125)) (lf 855785096552530070) (lf 123709890863261) (lf 3277077)) (node (node (lf 990879889489084564) (lf 16913465468) (lf 990879889489084564) (lf 990879889489084564)) (lf 1728707) (lf 130307497435301) (lf 3408201))) (node (node (node (lf 2617434119) (lf 98965710602256) (lf 2617434119) (lf 2617434119)) (lf 6715398561535624495238) (lf 14027432133) (lf 140203773452463)) (node (node (lf 927837190414786694) (lf 15301640227) (lf 927837190414786694) (lf 927837190414786694)) (lf 3288703017) (lf 14765670548) (lf 140754468831452)) (node (node (lf 10268893319) (lf 1925315) (lf 10268893319) (lf 10268893319)) (lf 1116994424628641944) (lf 123710025195735) (lf 3211559)) (node (lf 999903581619568790) (lf 8412634141899923931268) (lf 127008828350631) (lf 3490135))) (node (node (node (lf 22541666164743) (lf 92369177608216) (lf 22541666164743) (lf 22541666164743)) (lf 101716168335497) (lf 7449862223) (lf 1153052362330144944)) (node (node (lf 10403094675) (lf 13087604776) (lf 10403094675) (lf 10403094675)) (lf 3691405331) (lf 999917328870719638) (lf 1153061708313116862)) (node (node (lf 153933305790484) (lf 123159664394326) (lf 153933305790484) (lf 153933305790484)) (lf 1024053) (lf 9371954918371161194702) (lf 3178801)) (node (lf 303139) (lf 127007083520135) (lf 128108608430249) (lf 3539297)))) (node (node (node (node (lf 1204359) (lf 3342703) (lf 1204359) (lf 1204359)) (lf 125905424130181) (lf 114912455614601) (lf 1941613)) (node (node (lf 92919001325701) (lf 10469531676) (lf 92919001325701) (lf 92919001325701)) (lf 892973) (lf 123709085573321) (lf 17181909224)) (node (node (lf 99516339626131) (lf 15772057652) (lf 99516339626131) (lf 99516339626131)) (lf 1499191) (lf 68725987057693) (lf 3318163)) (node (node (lf 14698127515) (lf 139653278580836) (lf 14698127515) (lf 14698127515)) (lf 17114325175) (lf 15504023779) (lf 3408193))) (node (node (node (lf 11074084997) (lf 3359103) (lf 11074084997) (lf 11074084997)) (lf 88859811084653856798556166) (lf 1925327) (lf 69826438291535)) (node (node (lf 95118293049477) (lf 12214255651) (lf 95118293049477) (lf 95118293049477)) (lf 11879702695) (lf 5839151123) (lf 16846119099)) (node (node (lf 47830433718291) (lf 13422362691) (lf 47830433718291) (lf 47830433718291)) (lf 101717107974313) (lf 16980353181) (lf 3277079)) (node (lf 10805797015) (lf 42336097181701) (lf 1062975421309026468) (lf 3539273))) (node (node (node (lf 10134560903) (lf 109960827043856) (lf 10134560903) (lf 10134560903)) (lf 1384489) (lf 15906480325) (lf 16040960233)) (node (node (lf 10035389090457605750792) (lf 1925155) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 11879702697) (lf 1761367) (lf 1720444884832075838)) (node (node (lf 118207768879239) (lf 16913031292) (lf 118207768879239) (lf 118207768879239)) (lf 483379) (lf 140202833862871) (lf 3375401)) (node (lf 10805813401) (lf 56630687899719) (lf 1044962122311188646) (lf 3178845))) (node (node (node (lf 22541666164741) (lf 13087473688) (lf 22541666164741) (lf 22541666164741)) (lf 8560081976655523119240) (lf 14027448463) (lf 1153051262549885104)) (node (node (lf 12013723795) (lf 125355600674856) (lf 12013723795) (lf 12013723795)) (lf 12148170899) (lf 6376087635) (lf 141304359002337)) (node (node (lf 101715094462613) (lf 15772336214) (lf 101715094462613) (lf 101715094462613)) (lf 8389042205) (lf 193520556818524) (lf 3227955)) (node (lf 1351843) (lf 127008023044231) (lf 136904835899593) (lf 3457381)))) (node (node (node (node (lf 1597587) (lf 3506547) (lf 1597587) (lf 1597587)) (lf 6641602578041397330052) (lf 936859236700815496) (lf 13429788191944845393964)) (node (node (lf 110511187435657) (lf 123155772080156) (lf 110511187435657) (lf 110511187435657)) (lf 11611185293) (lf 14027448465) (lf 140754200363192)) (node (node (lf 99516339658901) (lf 12214362166) (lf 99516339658901) (lf 99516339658901)) (lf 1396149973036711958) (lf 123709890977949) (lf 3457285)) (node (node (lf 981886983818403986) (lf 138553901154406) (lf 981886983818403986) (lf 981886983818403986)) (lf 21475344432) (lf 1603340847750594628) (lf 3547567))) (node (node (node (lf 11074183301) (lf 3473791) (lf 11074183301) (lf 11074183301)) (lf 127005338443943) (lf 1679437) (lf 13503584176538449985582)) (node (node (lf 1216014783430647814) (lf 1335363) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 16040452263) (lf 1728659) (lf 1711436586065690716)) (node (node (lf 47832446984211) (lf 15033172035) (lf 47832446984211) (lf 47832446984211)) (lf 136901614297257) (lf 53332690034775) (lf 3424537)) (node (lf 12819112079) (lf 13758963909) (lf 61029808136231) (lf 3260747))) (node (node (node (lf 13355835527) (lf 126453501706256) (lf 13355835527) (lf 13355835527)) (lf 10920688686960707141640) (lf 15906480269) (lf 15906709713)) (node (node (lf 6493974569610265067656) (lf 2031779) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11879686289) (lf 1540282755446259734) (lf 141304358985951)) (node (node (lf 12282159239) (lf 123158724870216) (lf 12282159239) (lf 12282159239)) (lf 12550824091) (lf 17114603743) (lf 3506473)) (node (lf 15100813465) (lf 98530627489893313900199942) (lf 136904835916005) (lf 3211615))) (node (node (node (lf 40133852274697) (lf 125354526933016) (lf 40133852274697) (lf 40133852274697)) (lf 1433773) (lf 16040845519) (lf 811091)) (node (node (lf 7748434236364146507923) (lf 16644374568) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1482805) (lf 16846135515) (lf 17249050873)) (node (node (lf 101715631349909) (lf 125359358771296) (lf 101715631349909) (lf 101715631349909)) (lf 8523341883) (lf 123710025212065) (lf 3506485)) (node (lf 1351717) (lf 8486466157489704943750) (lf 16712016041) (lf 3408231))))) (node (node (node (node (node (lf 548869) (lf 3178861) (lf 548869) (lf 548869)) (lf 88253503491431971867082756) (lf 12101424440460528091144) (lf 909419)) (node (node (lf 110510650499207) (lf 138548666662936) (lf 110510650499207) (lf 110510650499207)) (lf 1532067) (lf 53331750412361) (lf 2056403)) (node (node (lf 29139004497941) (lf 13087703092) (lf 29139004497941) (lf 29139004497941)) (lf 101716973740197) (lf 16846119067) (lf 3162371)) (node (node (lf 828750302635278484) (lf 138553498501216) (lf 828750302635278484) (lf 828750302635278484)) (lf 69823216672815) (lf 1013431976714698912) (lf 3473719))) (node (node (node (lf 4630585349) (lf 3219847) (lf 4630585349) (lf 4630585349)) (lf 56628003282983) (lf 12175328519692063703106) (lf 16980484269)) (node (node (lf 7379454317793767399558) (lf 16644276252) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 3288719399) (lf 14027432081) (lf 8523833403)) (node (node (lf 99516339626117) (lf 125356540198966) (lf 99516339626117) (lf 99516339626117)) (lf 105015777091735) (lf 16980386013) (lf 3293455)) (node (node (lf 121506572230797) (lf 16913358972) (lf 121506572230797) (lf 121506572230797)) (lf 811075) (lf 130307766132963) (lf 3227975))) (node (node (node (lf 1543577607) (lf 9663963152) (lf 1543577607) (lf 1543577607)) (lf 127005875364007) (lf 6241755205) (lf 17114718383)) (node (node (lf 11745222791) (lf 14362632278) (lf 11745222791) (lf 11745222791)) (lf 1450033) (lf 14161584277) (lf 140754468946156)) (node (node (lf 10268893331) (lf 15436636262) (lf 10268893331) (lf 10268893331)) (lf 136901614182553) (lf 69825364451415) (lf 3178789)) (node (lf 14966841499) (lf 15369609413) (lf 128108608643271) (lf 3408215))) (node (node (node (lf 1122313) (lf 85772107743256) (lf 1122313) (lf 1122313)) (lf 101716168335525) (lf 7449747535) (lf 17248886961)) (node (node (lf 7674638256168252833928) (lf 98967321215016) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3959857203) (lf 122060220809366) (lf 1153061709118554334)) (node (node (lf 1253401) (lf 16644636744) (lf 1253401) (lf 1253401)) (lf 1024059) (lf 14967038159) (lf 3260715)) (node (lf 123705863905425) (lf 113812943986823) (lf 15638257833) (lf 3473761)))) (node (node (node (node (lf 1204357) (lf 3244399) (lf 1204357) (lf 1204357)) (lf 125905692598437) (lf 114912455614661) (lf 1958123)) (node (node (lf 84122371432581) (lf 92369446043676) (lf 84122371432581) (lf 84122371432581)) (lf 3288703013) (lf 53331750395921) (lf 1728691)) (node (node (lf 10182836931262867980292) (lf 125356405981236) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 828761849185206420) (lf 53332555816989) (lf 3252619)) (node (node (lf 1270046982634954770) (lf 15772450916) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 17114325179) (lf 1153045214430625952) (lf 3277119))) (node (node (node (lf 78582687194285503361908741) (lf 3473789) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 56628540203047) (lf 1925325) (lf 130307497500845)) (node (node (lf 86321394720901) (lf 11275624488) (lf 86321394720901) (lf 86321394720901)) (lf 7449468967) (lf 8265082710607389065360) (lf 16980598971)) (node (node (lf 6641530511650192507012) (lf 16644489270) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 828762948696850582) (lf 139103322218653) (lf 3293461)) (node (node (lf 990879889489084556) (lf 17047683198) (lf 990879889489084556) (lf 990879889489084556)) (lf 1859779) (lf 1062977070778040516) (lf 3424585))) (node (node (node (lf 4764917767) (lf 100065222246416) (lf 4764917767) (lf 4764917767)) (lf 8486322024707362447522) (lf 14832771277) (lf 131407143362735)) (node (node (lf 1187857) (lf 15302156388) (lf 1187857) (lf 1187857)) (lf 3288670225) (lf 14094467220) (lf 2089087)) (node (node (lf 12282175639) (lf 2031683) (lf 12282175639) (lf 12282175639)) (lf 1116994424494424216) (lf 140202833862875) (lf 3227943)) (node (lf 999903581619568782) (lf 1630279) (lf 131407143297191) (lf 3539287))) (node (node (node (lf 40133852209159) (lf 98966247473176) (lf 40133852209159) (lf 40133852209159)) (lf 97318121808009) (lf 14027448519) (lf 1071986469257216176)) (node (node (lf 12013707411) (lf 109962437656616) (lf 12013707411) (lf 12013707411)) (lf 92484965266054652776169490) (lf 1794139) (lf 1148555359906676926)) (node (node (lf 1261021641035644936) (lf 125358687682646) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 368669) (lf 1843297) (lf 3211569)) (node (lf 319523) (lf 127008023109831) (lf 16712016101) (lf 3375461)))) (node (node (node (node (lf 1335431) (lf 3482023) (lf 1335431) (lf 1335431)) (lf 99517413499013) (lf 114912455598217) (lf 68726792429645)) (node (node (lf 110511187370117) (lf 13087506460) (lf 110511187370117) (lf 110511187370117)) (lf 11879686309) (lf 14027448521) (lf 140754200363192)) (node (node (lf 10537312403) (lf 16644472884) (lf 10537312403) (lf 10537312403)) (lf 30239992635415) (lf 12839492372788972978204) (lf 3326211)) (node (node (lf 120407060603027) (lf 15435915366) (lf 120407060603027) (lf 120407060603027)) (lf 17114325167) (lf 8634112179769926238370) (lf 3440961))) (node (node (node (lf 13221568645) (lf 3383707) (lf 13221568645) (lf 13221568645)) (lf 88859811120685952352403462) (lf 1794243) (lf 69826438291503)) (node (node (lf 112711552966797) (lf 12215148598) (lf 112711552966797) (lf 112711552966797)) (lf 12819243183) (lf 6107586579) (lf 9372081034554964132026)) (node (node (lf 30238247673863) (lf 13423370312) (lf 30238247673863) (lf 30238247673863)) (lf 101717107974297) (lf 139103053652125) (lf 3293463)) (node (lf 12819112091) (lf 55530236715013) (lf 1062977070777794724) (lf 3162443))) (node (node (node (lf 11208302727) (lf 117657408552976) (lf 11208302727) (lf 11208302727)) (lf 26940786663461) (lf 13758931085) (lf 17248936173)) (node (node (lf 10035389090457605734408) (lf 1335403) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 11879702673) (lf 1540282755446358086) (lf 1720444884831944766)) (node (node (lf 12282159251) (lf 17046683715) (lf 12282159251) (lf 12282159251)) (lf 4228341811) (lf 15101321431) (lf 3408169)) (node (lf 10805813393) (lf 47833655336967) (lf 1071984270166769830) (lf 3277149))) (node (node (node (lf 40133852209157) (lf 109961363914776) (lf 40133852209157) (lf 40133852209157)) (lf 8560118009301034123400) (lf 14966972615) (lf 1007715)) (node (node (lf 14161207443) (lf 126455112319016) (lf 14161207443) (lf 14161207443)) (lf 12550856883) (lf 104576584825608357357961242) (lf 17249067257)) (node (node (lf 88520954929289) (lf 16644751446) (lf 88520954929289) (lf 88520954929289)) (lf 11658900732827557789724) (lf 1585320401457348688) (lf 3375413)) (node (lf 1368227) (lf 8486466157489772093634) (lf 136904835899561) (lf 3506533)))) (node (node (node (node (lf 873787397950718084) (lf 3539315) (lf 873787397950718084) (lf 873787397950718084)) (lf 8412490009117514285188) (lf 8560226109437932765320) (lf 16980484325)) (node (node (lf 110512261177481) (lf 125354795368476) (lf 110512261177481) (lf 110512261177481)) (lf 15906218149) (lf 123709085556937) (lf 2056315)) (node (node (lf 10537345173) (lf 13087719478) (lf 10537345173) (lf 10537345173)) (lf 1396146124410372118) (lf 16980353243) (lf 3482023)) (node (node (lf 1286173) (lf 139653412798566) (lf 1286173) (lf 1286173)) (lf 1597507) (lf 1603340847750594596) (lf 3227973))) (node (node (node (lf 13221666949) (lf 3506559) (lf 13221666949) (lf 13221666949)) (lf 100616656707719) (lf 5436448837) (lf 17114718439)) (node (node (lf 9731956871) (lf 1597603) (lf 9731956871) (lf 9731956871)) (lf 12819226767) (lf 14698602707) (lf 141304224768221)) (node (node (lf 47832446984199) (lf 15033983072) (lf 47832446984199) (lf 47832446984199)) (lf 136901614297241) (lf 69825498701915) (lf 3473689)) (node (lf 14966595727) (lf 125907840344261) (lf 1612349146651181126) (lf 3293515))) (node (node (node (lf 11208417415) (lf 15771762704) (lf 11208417415) (lf 11208417415)) (lf 1333091880732508196) (lf 8707854109071898083468) (lf 15906709681)) (node (node (lf 7674566190327676371080) (lf 16912449571) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11879653521) (lf 12617996332616565440534) (lf 141304358985919)) (node (node (lf 14429642887) (lf 125357748158536) (lf 14429642887) (lf 14429642887)) (lf 16845856923) (lf 140202699612375) (lf 3522857)) (node (lf 15100813457) (lf 98531217785703672605851654) (lf 128108608659657) (lf 3318163))) (node (node (node (lf 40134926016521) (lf 126454038577176) (lf 40134926016521) (lf 40134926016521)) (lf 1532077) (lf 14966972559) (lf 811059)) (node (node (lf 1220629) (lf 138549740404776) (lf 1220629) (lf 1220629)) (lf 3557187621) (lf 14832853147) (lf 141304224751841)) (node (node (lf 101715094446217) (lf 126458870415456) (lf 101715094446217) (lf 101715094446217)) (lf 4228309039) (lf 141302345490593) (lf 3522869)) (node (lf 55528357437477) (lf 1646665) (lf 15638012073) (lf 3424615))))) (node (node (node (node (node (lf 548883) (lf 3309933) (lf 548883) (lf 548883)) (lf 88255274414894044026257412) (lf 1477220814650114056) (lf 876643)) (node (node (lf 92919001325703) (lf 139648178307096) (lf 92919001325703) (lf 92919001325703)) (lf 1925307) (lf 53331750412305) (lf 2056371)) (node (node (lf 29138736029701) (lf 109963242962996) (lf 29138736029701) (lf 29138736029701)) (lf 101716973625493) (lf 9224371956933029675162) (lf 3187075)) (node (node (lf 828746454143238280) (lf 139653010145376) (lf 828746454143238280) (lf 828746454143238280)) (lf 11732696719070832541742) (lf 1153045214564941984) (lf 3506487))) (node (node (node (lf 2483200005) (lf 3391869) (lf 2483200005) (lf 2483200005)) (lf 30239321546759) (lf 1695949) (lf 15906480301)) (node (node (lf 7379454317793767399556) (lf 138548935098396) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 4228259887) (lf 15101206729) (lf 8255135803)) (node (node (lf 10537312389) (lf 126456051843126) (lf 10537312389) (lf 10537312389)) (lf 101717107859607) (lf 15101304989) (lf 3522833)) (node (node (lf 720662262378037388) (lf 17046683755) (lf 720662262378037388) (lf 720662262378037388)) (lf 1614019) (lf 125909316706469) (lf 3260743))) (node (node (node (lf 2617319431) (lf 10939924496) (lf 2617319431) (lf 2617319431)) (lf 127005338427527) (lf 7315497029) (lf 16040714415)) (node (node (lf 13892706439) (lf 15033172003) (lf 13892706439) (lf 13892706439)) (lf 3288719401) (lf 14832672917) (lf 140754468946140)) (node (node (lf 100615582834835) (lf 876611) (lf 100615582834835) (lf 100615582834835)) (lf 833265998702641304) (lf 69825364418639) (lf 3227941)) (node (lf 855771900466610318) (lf 13758931077) (lf 131407277777095) (lf 3424599))) (node (node (node (lf 13745036271623) (lf 10200834072) (lf 13745036271623) (lf 13745036271623)) (lf 92919941079177) (lf 6375989319) (lf 17248690353)) (node (node (lf 1543675923) (lf 100066832859176) (lf 1543675923) (lf 1543675923)) (lf 3557187603) (lf 118211594469526) (lf 1153061709118554302)) (node (node (lf 13745439023113) (lf 138551887888456) (lf 13745439023113) (lf 13745439023113)) (lf 434221) (lf 17114587351) (lf 3309867)) (node (lf 1008894837687255184) (lf 127008023060679) (lf 136904835915977) (lf 3490145)))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 1335429) (lf 1335429)) (lf 99517145063557) (lf 128106595147973) (lf 1925347)) (node (node (lf 92918464454789) (lf 98966515908636) (lf 92918464454789) (lf 92918464454789)) (lf 401453) (lf 53331750363153) (lf 137454121795762)) (node (node (lf 86321931657363) (lf 126455917625396) (lf 86321931657363) (lf 86321931657363)) (lf 99517749035156) (lf 68725987057741) (lf 3260675)) (node (node (lf 10537361555) (lf 16644866148) (lf 10537361555) (lf 10537361555)) (lf 12819292335) (lf 1859683) (lf 3350935))) (node (node (node (lf 9463472261) (lf 3506557) (lf 9463472261) (lf 9463472261)) (lf 56628540137479) (lf 1695939) (lf 9298226494919463764140)) (node (node (lf 95118293082253) (lf 12080021539) (lf 95118293082253) (lf 95118293082253)) (lf 4228243471) (lf 1728595) (lf 17114816731)) (node (node (lf 1237015) (lf 138550679928886) (lf 1237015) (lf 1237015)) (lf 855785096552431766) (lf 16980353229) (lf 3211543)) (node (node (lf 990878240020267148) (lf 139654889193596) (lf 990878240020267148) (lf 990878240020267148)) (lf 1613893) (lf 1062977070778040484) (lf 3457353))) (node (node (node (lf 4765048839) (lf 9664225296) (lf 4765048839) (lf 4765048839)) (lf 8486285992611741450374) (lf 15906513101) (lf 140203773255855)) (node (node (lf 44533509398537) (lf 15435874339) (lf 44533509398537) (lf 44533509398537)) (lf 11215841098488869093392) (lf 120960373522580) (lf 69826438225983)) (node (node (lf 14429659287) (lf 2031811) (lf 14429659287) (lf 14429659287)) (lf 1531963) (lf 15101321435) (lf 3309863)) (node (lf 999903581619536014) (lf 47834058006599) (lf 1071984270166999238) (lf 3359067))) (node (node (node (lf 40134925950983) (lf 100065759117336) (lf 40134925950983) (lf 40134925950983)) (lf 101716168319113) (lf 14966989007) (lf 1153052362329948336)) (node (node (lf 14161191059) (lf 117659019165736) (lf 14161191059) (lf 14161191059)) (lf 12282405043) (lf 6241869907) (lf 141304359002361)) (node (node (lf 153933305790472) (lf 126458199326806) (lf 153933305790472) (lf 153933305790472)) (lf 1024045) (lf 53332690051153) (lf 3244337)) (node (lf 417827) (lf 118211393151111) (lf 15638241481) (lf 3391845)))) (node (node (node (node (lf 1597575) (lf 3359091) (lf 1597575) (lf 1597575)) (lf 125906229502117) (lf 128106595131529) (lf 68726792429613)) (node (node (lf 110512261111941) (lf 109961632350236) (lf 110512261111941) (lf 110512261111941)) (lf 11879686285) (lf 114912858284177) (lf 17181909176)) (node (node (lf 12147925139) (lf 138550545711156) (lf 12147925139) (lf 12147925139)) (lf 34638307581975) (lf 15101305051) (lf 3350935)) (node (node (lf 120409073885339) (lf 15772467302) (lf 120409073885339) (lf 120409073885339)) (lf 1144019321196298414) (lf 1876069) (lf 3506497))) (node (node (node (lf 11074117765) (lf 3408255) (lf 11074117765) (lf 11074117765)) (lf 100617059377319) (lf 1925339) (lf 69826438094895)) (node (node (lf 918828892453732493) (lf 548899) (lf 918828892453732493) (lf 918828892453732493)) (lf 12819226791) (lf 1761491) (lf 2072701)) (node (node (lf 47830433718279) (lf 14362001475) (lf 47830433718279) (lf 47830433718279)) (lf 136901614297269) (lf 9298167940976811278492) (lf 3375385)) (node (lf 10805764239) (lf 11953832472922519257092) (lf 1892455) (lf 3195211))) (node (node (node (lf 13355786375) (lf 123154966773776) (lf 13355786375) (lf 13355786375)) (lf 26940786663433) (lf 15906611405) (lf 16040960209)) (node (node (lf 114909770817679) (lf 1925283) (lf 114909770817679) (lf 114909770817679)) (lf 97318390276241) (lf 1540282755446358038) (lf 1720444884026638398)) (node (node (lf 14429642899) (lf 17047249022) (lf 14429642899) (lf 14429642899)) (lf 12819325083) (lf 140202833862863) (lf 3424553)) (node (lf 15100813469) (lf 56630687948871) (lf 1071983720075411622) (lf 3293533))) (node (node (node (lf 40134925950981) (lf 117657945423896) (lf 40134925950981) (lf 40134925950981)) (lf 8560118009301034107016) (lf 16040714439) (lf 1007699)) (node (node (lf 12013756563) (lf 11275165736) (lf 12013756563) (lf 12013756563)) (lf 12282388627) (lf 14967087323) (lf 141304358969569)) (node (node (lf 101715631349911) (lf 138552827412566) (lf 101715631349911) (lf 101715631349911)) (lf 1564735) (lf 193520556818512) (lf 3391797)) (node (lf 1466531) (lf 7896134315035445444742) (lf 128108474212521) (lf 3539301)))) (node (node (node (node (lf 1089541) (lf 3252619) (lf 1089541) (lf 1089541)) (lf 8412526037914533249156) (lf 1044945627757707400) (lf 15906676941)) (node (node (lf 110512261243017) (lf 126454307012636) (lf 110512261243017) (lf 110512261243017)) (lf 15906218125) (lf 14027432137) (lf 8523849851)) (node (node (lf 99516071190661) (lf 109963377180726) (lf 99516071190661) (lf 99516071190661)) (lf 1396149973036613654) (lf 14832853149) (lf 3514795)) (node (node (lf 6241361941) (lf 2031723) (lf 6241361941) (lf 6241361941)) (lf 565315) (lf 1603336999258325028) (lf 3293509))) (node (node (node (lf 13221798021) (lf 3539327) (lf 13221798021) (lf 13221798021)) (lf 127005875314855) (lf 6241787981) (lf 16040911055)) (node (node (lf 96216999387271) (lf 13422362659) (lf 96216999387271) (lf 96216999387271)) (lf 16040583343) (lf 14430134419) (lf 139105067180253)) (node (node (lf 10256632912558071889926) (lf 15301640259) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 101716973658265) (lf 53332690001999) (lf 3490073)) (node (lf 14966841505) (lf 15369576645) (lf 1612349146651181094) (lf 3342667))) (node (node (node (lf 13355901063) (lf 16644177936) (lf 13355901063) (lf 13355901063)) (lf 1333088032240467976) (lf 1695823) (lf 17248919761)) (node (node (lf 7674638247921714299016) (lf 16912769148) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 797232803100295312) (lf 118211661586583) (lf 141304358887647)) (node (node (lf 14429905047) (lf 126457259802696) (lf 14429905047) (lf 14429905047)) (lf 1126004372998078618) (lf 14967070935) (lf 3162411)) (node (lf 88521223381137) (lf 98531217821735768159698950) (lf 128108608659625) (lf 3375457))) (node (node (node (lf 40134926082057) (lf 10201423896) (lf 40134926082057) (lf 40134926082057)) (lf 1925293) (lf 16040714383) (lf 679987)) (node (node (lf 15944596496403) (lf 139649252048936) (lf 15944596496403) (lf 15944596496403)) (lf 29140480991253) (lf 16846151899) (lf 17249050849)) (node (node (lf 101715631349897) (lf 15033262176) (lf 101715631349897) (lf 101715631349897)) (lf 8523341879) (lf 141302345474257) (lf 3359031)) (node (lf 55528894308389) (lf 44535120453701) (lf 136904835670185) (lf 3457383))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3342701) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 99517413531813) (lf 1477224663142154248) (lf 1007723)) (node (node (lf 110511187370119) (lf 10469269532) (lf 110511187370119) (lf 110511187370119)) (lf 1053944579064430754) (lf 53331750395977) (lf 1859795)) (node (node (lf 29139004465157) (lf 117659824472116) (lf 29139004465157) (lf 29139004465157)) (lf 101167217918116) (lf 1810525) (lf 3195139)) (node (node (lf 828750302635278472) (lf 126459138850916) (lf 828750302635278472) (lf 828750302635278472)) (lf 12819325111) (lf 9445746397716005126304) (lf 3522871))) (node (node (node (lf 4630683653) (lf 3416479) (lf 4630683653) (lf 4630683653)) (lf 56628540153895) (lf 1679555) (lf 139104127590605)) (node (node (lf 1155085) (lf 139648446742556) (lf 1155085) (lf 1155085)) (lf 7449485359) (lf 14027399313) (lf 17114833147)) (node (node (lf 12147990677) (lf 12214689846) (lf 12147990677) (lf 12147990677)) (lf 855785096552530086) (lf 139103322218701) (lf 3178773)) (node (node (lf 8117288054694580748428) (lf 17047576702) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1630403) (lf 128108474179749) (lf 3375433))) (node (node (node (lf 4764803079) (lf 92368640737296) (lf 4764803079) (lf 4764803079)) (lf 127005875298439) (lf 7315628109) (lf 140203773452495)) (node (node (lf 13892968591) (lf 15033720928) (lf 13892968591) (lf 13892968591)) (lf 3288719377) (lf 14765670596) (lf 139105000063196)) (node (node (lf 118207768879251) (lf 1925187) (lf 118207768879251) (lf 118207768879251)) (lf 1116994424628740264) (lf 12913288357382577635406) (lf 3309861)) (node (lf 999887088542466190) (lf 15369543813) (lf 128108608413863) (lf 3473751))) (node (node (node (lf 22541129293831) (lf 10939990040) (lf 22541129293831) (lf 22541129293831)) (lf 101716705222823) (lf 7449731143) (lf 1153052362330144976)) (node (node (lf 10134659219) (lf 11274838056) (lf 10134659219) (lf 10134659219)) (lf 3959873587) (lf 122060220711062) (lf 1153061709118423230)) (node (node (lf 1261021641035644936) (lf 139651399532616) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 434205) (lf 17114587343) (lf 3326251)) (node (lf 1335331) (lf 118210990497927) (lf 136904835915945) (lf 3514795)))) (node (node (node (node (lf 1597573) (lf 3309935) (lf 1597573) (lf 1597573)) (lf 125906229469349) (lf 110514274869385) (lf 2056427)) (node (node (lf 110510650499205) (lf 100066027552796) (lf 110510650499205) (lf 110510650499205)) (lf 7315267629) (lf 12396576851988690042896) (lf 141303956185273)) (node (node (lf 10268876947) (lf 12080472116) (lf 10268876947) (lf 10268876947)) (lf 101167217803412) (lf 53332555702301) (lf 3293443)) (node (node (lf 12550643867) (lf 138553766936676) (lf 12550643867) (lf 12550643867)) (lf 140200551833775) (lf 6913040483) (lf 3375425))) (node (node (node (lf 10000343173) (lf 3539325) (lf 10000343173) (lf 10000343173)) (lf 88858040197222780681601030) (lf 1794255) (lf 1957999)) (node (node (lf 112710479126669) (lf 12080930868) (lf 112710479126669) (lf 112710479126669)) (lf 7449600047) (lf 6107619411) (lf 17114816699)) (node (node (lf 30238247673875) (lf 139650191573046) (lf 30238247673875) (lf 30238247673875)) (lf 855784546461073558) (lf 14832738461) (lf 3227927)) (node (lf 990879889489035404) (lf 55530505183301) (lf 1044961022799544484) (lf 3490121))) (node (node (node (lf 9597689991) (lf 13087408144) (lf 9597689991) (lf 9597689991)) (lf 8486322021408760414342) (lf 14832738501) (lf 9372022478413690945710)) (node (node (lf 10035389090457605750796) (lf 15436374118) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 97318524493969) (lf 14765555860) (lf 1720444884832075870)) (node (node (lf 100615582834823) (lf 16912449603) (lf 100615582834823) (lf 100615582834823)) (lf 516155) (lf 123710025162959) (lf 3326247)) (node (lf 999903581216882830) (lf 56630151028807) (lf 1071984270166999206) (lf 3391835))) (node (node (node (lf 13745036271621) (lf 10201096216) (lf 13745036271621) (lf 13745036271621)) (lf 128105521160357) (lf 16040730831) (lf 1153052362061512880)) (node (node (lf 10403111059) (lf 123156577386536) (lf 10403111059) (lf 10403111059)) (lf 12550840499) (lf 8255152219) (lf 17249067261)) (node (node (lf 153933305774088) (lf 14362173526) (lf 153933305774088) (lf 153933305774088)) (lf 1024029) (lf 1585320401457348688) (lf 3326257)) (node (lf 811043) (lf 127007486173319) (lf 15638241449) (lf 3424613)))) (node (node (node (node (lf 1335443) (lf 3391859) (lf 1335443) (lf 1335443)) (lf 125906229436549) (lf 1044949476249747652) (lf 13429720636300764741676)) (node (node (lf 92919001391241) (lf 117658213859356) (lf 92919001391241) (lf 92919001391241)) (lf 15906250925) (lf 15101206735) (lf 16712007864)) (node (node (lf 86321931657349) (lf 139650057355316) (lf 86321931657349) (lf 86321931657349)) (lf 1396149973036711974) (lf 139103322218715) (lf 3449251)) (node (node (lf 14698111123) (lf 16644882534) (lf 14698111123) (lf 14698111123)) (lf 516145) (lf 55531981545509) (lf 3522881))) (node (node (node (lf 13221601413) (lf 3441023) (lf 13221601413) (lf 13221601413)) (lf 96218610196615) (lf 1053962173398220994) (lf 13503516619794991923246)) (node (node (lf 918828892453707908) (lf 1597475) (lf 918828892453707908) (lf 918828892453707908)) (lf 11745419407) (lf 1794259) (lf 8389501021)) (node (node (lf 47832447000599) (lf 14362894422) (lf 47832447000599) (lf 47832447000599)) (lf 101717107875993) (lf 1826911) (lf 3408153)) (node (lf 12819112087) (lf 11953940559313576148996) (lf 61029808365607) (lf 3244363))) (node (node (node (lf 11208351879) (lf 125353990062096) (lf 11208351879) (lf 11208351879)) (lf 26940786647049) (lf 14832738445) (lf 17248936145)) (node (node (lf 97317584773257) (lf 2031651) (lf 97317584773257) (lf 97317584773257)) (lf 11879686313) (lf 1540278906820018198) (lf 14093884496544365527102)) (node (node (lf 118209782145171) (lf 117661166649416) (lf 118209782145171) (lf 118209782145171)) (lf 16845889723) (lf 15101321423) (lf 3457321)) (node (lf 10805780625) (lf 56630687883271) (lf 15638257893) (lf 3342685))) (node (node (node (lf 22541666230281) (lf 123155503644696) (lf 22541666230281) (lf 22541666230281)) (lf 10994736881380318609442) (lf 13893165199) (lf 1007667)) (node (node (lf 14161240211) (lf 15771959336) (lf 14161240211) (lf 14161240211)) (lf 6863008549520194945170) (lf 14832853203) (lf 17249067233)) (node (node (lf 101715094462601) (lf 139652339056726) (lf 101715094462601) (lf 101715094462601)) (lf 4228341815) (lf 193520556802128) (lf 3473717)) (node (lf 1859747) (lf 8486430125394151096454) (lf 16712016073) (lf 3359079)))) (node (node (node (node (lf 1409359877) (lf 3449251) (lf 1409359877) (lf 1409359877)) (lf 1368103) (lf 1044949476249747592) (lf 15906676909)) (node (node (lf 6198790635083801870468) (lf 10469859356) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1062946280693858444) (lf 114912724066449) (lf 8389615707)) (node (node (lf 10268876933) (lf 117659958689846) (lf 10268876933) (lf 10268876933)) (lf 101717107957927) (lf 139103053766813) (lf 3547567)) (node (node (lf 88521223397525) (lf 2031851) (lf 88521223397525) (lf 88521223397525)) (lf 581699) (lf 13134568224772871192612) (lf 3342661))) (node (node (node (lf 7231862348606289805445) (lf 83572547584016) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 127004935774343) (lf 7315529805) (lf 16040911023)) (node (node (lf 11745239183) (lf 13423108168) (lf 11745239183) (lf 11745239183)) (lf 16040452239) (lf 14698569875) (lf 141304224653533)) (node (node (lf 10256777027746147745798) (lf 15302418532) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 136901614280873) (lf 69825498701911) (lf 3522841)) (node (lf 12819062935) (lf 13490495621) (lf 1612345298024710182) (lf 3178833))) (node (node (node (lf 13356032135) (lf 138548129792016) (lf 13356032135) (lf 13356032135)) (lf 1333091880732508168) (lf 5436465223) (lf 17248919729)) (node (node (lf 7674638256168252850316) (lf 17046683683) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1466419) (lf 122609976533143) (lf 141304358887615)) (node (node (lf 118209782145159) (lf 13422649416) (lf 118209782145159) (lf 118209782145159)) (lf 483381) (lf 17114587355) (lf 3195179)) (node (lf 123705863938201) (lf 118211393167559) (lf 16712016103) (lf 3408225))) (node (node (node (lf 84122371432583) (lf 15771828248) (lf 84122371432583) (lf 84122371432583)) (lf 1532079) (lf 8781650092566125265038) (lf 1666398938913718322)) (node (node (lf 29138736029715) (lf 100067638165556) (lf 29138736029715) (lf 29138736029715)) (lf 3557072917) (lf 14967070875) (lf 17249018081)) (node (node (lf 6789122479188201341064) (lf 15772418144) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 8523341871) (lf 141302345474209) (lf 3408183)) (node (lf 55528088969221) (lf 40136939708425) (lf 9150634525732254580904) (lf 3506535))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x228a4d7c3d109a5 0xd9c36389b18a62 0x1fc045801a9367 0x26de40f87e0936b) (w 0x26ee2b889b98e72 0x26f60918213061d 0xc3a4dfc2ed0651 0x1b4a4e0c123041a)) (q (w 0xa640d249c38d3a 0x271e33a86d2938b 0x272604380930035 0x13623f6c8270fd9) (w 0x272e39a87210f82 0x158427049cd82da 0x274641987c0939f 0x19ec18d49d38f4e))) (q (q (w 0x1c743fe87850b7e 0x13643e387c90e36 0x1df238dc3d1044e 0x275e39a89d59066) (w 0x276617081690632 0x1f7c412c8271049 0x14344edc5710d72 0x1c400349dd8c26)) (q (w 0xafc06449df80d2 0x278e34485ce93c3 0xf224f2c6830dc5 0x131c264861b0076) (w 0x279e25b86a90d82 0x13544f4c9d10e69 0x1b4c33b831893d7 0x1c7441b878513db)))) (q (q (q (w 0x27be3e287c90e2e 0x27c62ab854d086d 0x6a4f9c67d09a9 0x131c264803b0226) (w 0x27de34184c893eb 0xb8418c49f98d82 0x27f635386c093f7 0x20c24ffc14d09c5)) (q (w 0x4440d24a019066 0xf7c2734a03831a 0xefc2654a058a9e 0x1a5a504c129140f) (w 0x163c2dd4a0b867e 0x283e09084c8941b 0x1b12508c8230f69 0x20cc3ee4a138d4e))) (q (q (w 0x15d450bc831142b 0x1c8440a867e9433 0xcf41a088f8902b 0x28761c982869437) (w 0x138a50fc6ed0d21 0x1f1a510c4b50aca 0x1672511c7fd1026 0xe441944a258cf2)) (q (w 0x285650a87c0944f 0x1f9c3f24a2989a6 0x15ca516c7951457 0xf9427245739456) (w 0x28c62a984e2945f 0x131a519c6750d9d 0xd0c4894a358772 0x1b0a50dca1b11c6))))) (q (q (q (q (w 0xf9c2734a378d4e 0x1b4a51dc5651473 0x20cc3c74a3d86fa 0x29063788a12947f) (w 0x1e3a09ec72d0279 0x17dc34c472d93aa 0x2916090888c9487 0xc5a523c3b9099d)) (q (w 0x12942c54a498efa 0x29362fe86969497 0x1b22527c1211225 0x1c443994a518c36) (w 0x1cce39683988e23 0x245a529c1211229 0x1f6c3dd4a558242 0x295e13b84230eca))) (q (q (w 0x29663058643050d 0x296e08a82f10611 0x6a52ec1150035 0x1c543b34a5f87ce) (w 0x12d4264476784ee 0x298e4e384d294c3 0x27fa532c67b0b39 0x7440c049ff8aca)) (q (w 0x1cbe40e872e94cf 0x1322522c11b1489 0x14bc21b4a698a62 0xbb41844a6b8a3a) (w 0x1074224841e94db 0x29c6149828694df 0x6a539c8270ee9 0x1b224a6c8d9129a)))) (q (q (q (w 0x29de2998a758c42 0xa1a53cc3e709c9 0x28fc41843898712 0x29ee19f8692947f) (w 0x1b1252fc3a714bd 0x18443644a7d8af6 0x764291858494ff 0x2a0e2a984e69503)) (q (w 0x1fac542c8330fed 0x2a2635086d2950f 0x1412545c68b0655 0x149c2c04a8d8d52) (w 0x1d963b28276951f 0x1b12548c5231481 0x49c184452b8a56 0x13d422784369527))) (q (q (w 0x2a5e4e384d4952b 0x7cc0fa832b1165 0x2a6e14d86689533 0x2a761f583e112ad) (w 0x2a7e44a836f12c9 0x113c21b851d0a36 0x2a864b084c90996 0x2a8e390877d0635)) (q (w 0x2254552c3671209 0x39c00d81250252 0x12d40f984e31542 0x27d653589f49543) (w 0x2972535c56512cd 0xdc44828a5d8252 0x14b422789650996 0x27d444a84f5086e)))))) (q (q (q (q (q (w 0x2a9e0f98961096a 0xec00d81151549 0x225455384c9098e 0xfd425a8aa113ea) (w 0x17c0f983a712c2 0x1084018830c9543 0x6c1dc84cf0896 0x1a2c25b84b9086e)) (q (w 0x2a9e27c868c954b 0xee400d843705e2 0x2a9426584c9077e 0x4942674aa594ba) (w 0x10dc00d852f0772 0x2aa64fa84b70972 0x133a555c52f148d 0x27241dc84210896))) (q (q (w 0x272625b84b9086e 0x146c556c62d0cd5 0xee41de840b086e 0xe9c4e484cb0992) (w 0x47c087801a8817 0x102e1d3840b1393 0x138a557c0990301 0x2a542644ab1896a)) (q (w 0x27264e48a958996 0x9fc27e86d90d65 0x6344da46d98502 0xf1c1e28aac936b) (w 0x55400d81290996 0x218a559c4b5074e 0x12d44fa8ab586de 0x138a55bc2811106)))) (q (q (q (w 0x21b24e4c4b51392 0x23fa55cc86b066a 0x2ae655c833b0682 0x132417b86bb0d19) (w 0x12d44e48171028e 0x92413f82811577 0x2afe1be8316957b 0x2b0608b810d0035)) (q (w 0x2b0e3aa881f0f25 0x1322562c4ff0ad1 0x102a563c68d0d76 0x171c02f81f307c2) (w 0xef42d7440b8b96 0x2b2e358868c9593 0x220a552c1f31549 0x2b3e4358acd86d2))) (q (q (w 0x18dc2118a111011 0x12d44fa4ad186fe 0x17c0f983a707ea 0x2b561a2869695a7) (w 0x171c34886f9159d 0x20dc3e48a62959f 0x1e043c287170e3a 0x1c761be853f062e)) (q (w 0x1f12531c6f30d21 0x2b5e41b87c5903e 0x19f451e8ad989a6 0x1c7629f871d0cee) (w 0x21d41f586f9156d 0x92453188850e3a 0xbe419f83351572 0xe9c34b8691159e))))) (q (q (q (q (w 0x17c10f81f30796 0x207c3d54ab78b8e 0x101c567c7e10f57 0x1b8a56ec57515b7) (w 0x207c3c04adf8d4e 0x1b4c18b8781906e 0x2b8e03d883e95c3 0x1d84572c81d0e11)) (q (w 0x207c3aa4ae7800e 0x1c57287b695d3 0xd6c3594ae58846 0x2bb634286ea95d7) (w 0xc2a577c6730b35 0x14fc2694af185da 0x64428f850495e7 0x2bde31385aa95eb))) (q (q (w 0xc5a57cc37d0731 0x7f42ce4afb85c2 0x2bfe50b86d295fb 0x7340e383550729) (w 0x1c4e38a87129603 0x1f2238ac2f101f1 0x2c0e3c287c98fce 0xa1a582c1fd04b5)) (q (w 0xdf457d4b0785e6 0x2c2e1be8ae09613 0xc02586c6a90d19 0x28a42b84b0f83f2) (w 0x11ac31284369453 0x2c461d3866f0cd2 0xa5e33782970ccd 0x1a42589ca150ae1)))) (q (q (q (w 0xa5c3164b158b8e 0x99c1244b178cce 0x1abc1434b198562 0x2c0e581831a9637) (w 0x2c7609b82e109b2 0x74c4484b1f8a7e 0x2bac3464b21909a 0x2c8e3f387ae95d7)) (q (w 0x2c9612f84070eb2 0x5bc39fc71f0e7d 0x1c2c3848006964f 0x29263908a489653) (w 0x5ba595c73702dd 0x113431649bb9376 0x722596c6690cde 0x1dc0b64b2f831e))) (q (q (w 0x2b2e25d8aca9663 0x2042599c07d0809 0x12043354b358ece 0x222c03e8894966f) (w 0x90c58383289673 0xbb41834b0783e6 0x1d564db87549677 0x1e1a3adc71f0eb5)) (q (w 0x26de18b87878e3e 0x2cf62bb8acf0805 0x1dea59fc18f050d 0x2b9c13b471f8e3e) (w 0x2b9e19a8af08ef7 0x2cf2578cacf0aed 0x1d8413b4b3d891a 0x2d0633d83168ec3))))))) (q (q (q (q (q (q (w 0x108a5a1c6730b31 0x1be44d64b458f6e 0x6442824b478de6 0x5ba5a4c6ad0abe) (w 0x209c39b4b4b80c6 0x1fb43d447758eea 0x2d3e0e980e2969b 0xc225a8c7ed0ea5)) (q (w 0xc40504b538072 0xdf43998abe96ab 0x1eb640987ac8e67 0x3d417b4b578e76) (w 0x2d6e5ab816e96b3 0x20c455f86771479 0x1f745aec7210efa 0x2ac0d74b5f8aea))) (q (q (w 0x2d8e19a8b3a96c3 0x211a5b2c7930731 0x15da5b3c07d00f2 0x2dae0b78b699372) (w 0x2db6385870913bd 0x16b24dfc335137d 0x19dc3694b6f8c52 0x5b25b9cabf16e3)) (q (w 0x1c0c0034b7593ae 0x204c3ab47038e0a 0x135a3abc73b0e0b 0x4dc1708b039606) (w 0x2de609684d896ef 0x5b258dc60f1635 0x277c0038b7b8266 0x1ce2385c70b0e12)))) (q (q (q (w 0x2df63c989df903e 0x2bca5bfc39902d2 0x1b925c0c53f1626 0x7cc58c4b838d4e) (w 0x18dc1bc8b349633 0x2cd636786d3055e 0x2e160b787750601 0x15c25c3c07302dd)) (q (w 0x18c0b64b89833a 0x2e360e981ae9717 0xd9c4534b8f815a 0xe9c1f08aa49723) (w 0x2a962e485c700be 0x1324227851b086d 0xe9c1fa84b50996 0x2e5619a86969727))) (q (q (w 0x1be458a4b978492 0x2e6e2e38a0a9733 0x1a5a5cec7dd0ae1 0x1bcc47e4b9f8b8e) (w 0x2e861e588ed0e3a 0x27d45d1c36f1115 0x7cc1d383eb096a 0x23945d088f700be)) (q (w 0x23ec58a8b9f066a 0x2e7e5cc8b9b043e 0x2ab45d0c3c70b5d 0x2ab25d2c2f10036) (w 0x2e9e00d8aad842e 0x2aca5d4c67d09ad 0x1c5c3f085770902 0x141c096816d0e72))))) (q (q (q (q (w 0x2a8426484e300fa 0x171c1f584b5152a 0x29745cc8ab70b96 0x2e7c1d381f300be) (w 0xa0455282b104f2 0xc3401e801a8e2f 0x1324267868b0972 0xbc45d3473994ba)) (q (w 0x2e9254ac309061e 0x16a43354aa18606 0x86c25c84cb1567 0x2a841868aad0036) (w 0x17242e585c7152a 0x2e645cd81f314ba 0x11ac21282b104f2 0x2a941d3871707ea))) (q (q (w 0x5b238bc05f0502 0x1c5c5cb4a9580fa 0x171c02f81f31736 0x2a861c886ea8e2f) (w 0x972552c10502dd 0xda44964aad83fa 0xd9c4fa88a4972f 0x7cc1d383691346)) (q (w 0x22924fac4b500be 0xfac4fa4b9b86ce 0x2c7c49649f59732 0x2aa41fa4b1f92ea) (w 0x2aa602f81f3074e 0x2c7a5cfc18d0351 0x2adc5cc89f506d2 0x37a4fac3cb043e)))) (q (q (q (w 0xf945694b1f815a 0x2b4e5cd8aa99552 0xda45a34ba587d6 0x15d24fac9f5174f) (w 0x5b25d5c4d9142a 0xb6406f4bad96ae 0x2ec61e384ce975f 0x5bc55680fb131e)) (q (w 0x141c39087350ea2 0x2bcc5c0801b0f82 0xf2c1d384ad0972 0xc7c0e78aeb00fa) (w 0x273409686970642 0x1f43798b470a7e 0x11dc1f0847312ca 0x87c0f983cb085e))) (q (q (w 0x2adc2e485c700be 0x27d411e88fb1346 0x268c5698b9912ea 0x2e644d18ba51732) (w 0x1f4445432186d2 0x73c0d081cc8e43 0x2b4e03e8aac8f83 0x2bae476853f11f9)) (q (w 0x2e9625c82f50d19 0x2ece28484af1701 0x1f9c1b6883b1669 0x14fc34e85710fca) (w 0x2ede0c680f8976b 0x12e417a8bb98226 0x1c24003801d0036 0x223421187b7103a)))))) (q (q (q (q (q (w 0x2ecc5da85110a1a 0x27340968131026a 0x245c38e853f11fe 0x2414471807d0de6) (w 0x24544568901121e 0x7cc10f8321120e 0x17c1d383cb0b6a 0x117438b8b99156e)) (q (w 0x1baa384c3e107d6 0x1bcc48b47b78716 0x241c47f8ab78e3a 0x87c384823d13ea) (w 0x2c541f587170796 0x3ec59387e88e13 0xdbc48a49f58ae2 0x24445548b27911a))) (q (q (w 0x1a4438b8b990642 0x2232190c5c70e12 0xfac55d470986de 0x9fc48b871d120e) (w 0x245448882490dda 0xcec55c83410686 0x7cc10f86970d22 0x171c02f83a70796)) (q (w 0x1c5e19081630b92 0x28b61cc8a2d0aed 0x171c554c33b0d2d 0x20cc3a84abb8642) (w 0x1a441a18abc9733 0xe9c0f983eb0d2e 0xc842e485c700be 0x172655d871705f2)))) (q (q (q (w 0x171c55ec3430d2d 0x1be43374bb38642 0x7cc5d982490562 0x11ac55d85cb0b8e) (w 0x17c1d385c907ea 0x2ece25c8a688b93 0x6a25dacb470d21 0xa042054bbb8322)) (q (w 0xd0c58c824904f2 0x17c0f985c90d2e 0x102e55d83210b8e 0x5340e289b50301) (w 0x2b041cc82cb10be 0xdf402f83a703e6 0x1e3c1e5871d12ea 0x87c584877d1066))) (q (q (w 0xe64165885e8b93 0xd9c45285c903ba 0x92447d82b7056a 0x20cc34b878f0686) (w 0x87c1be8b090efa 0x1726496805f03e6 0xc842e486f31359 0x1c5c55d840b0b8e)) (q (w 0x60a205c5c70d22 0xfac4e445c983a2 0xda42054717874e 0xd6c1ac868c8817) (w 0x12343f28576936b 0x28443ec47e58fce 0x1eda2a3c5470846 0xadc06447b78d5e))))) (q (q (q (q (w 0x27261a086968fb3 0x2724488814d0e2d 0xc842e3805f03e6 0x2adc48347178816) (w 0xf2c10f8ab90682 0x1c5c205832102c6 0x171c34885c70d2e 0xe64396831c8643)) (q (w 0x171e19a86928817 0x26b238bc5530b05 0x261437d872d86d2 0x2ac2508cb150642) (w 0xeb42674ab78aa6 0x229c29287389577 0x17c1d381f306de 0x284448b86fb135a))) (q (q (w 0x1ce658a8321130a 0x1ce2508c4b50995 0x1faa39ccb150de6 0x1df63be8ac19066) (w 0x2c56180867b0b35 0x1b5a5dec75702dd 0x38236bc5bb0ce6 0x2b044184bbf817e)) (q (w 0x2b0640f88369063 0x177c5e0c6ff0d25 0x17642c885d09787 0x2f1e2a784e0978b) (w 0x2d4e1768b5316c5 0x55c5e4c4bd09c9 0x2f3625a84e49797 0x21425e7c1571299)))) (q (q (q (w 0x1a5a5e8c07d00ee 0x86c1834bd38be2 0xcaa5eac27b05de 0x6ba5ebc05d00be) (w 0x18cc52b4bd98532 0x19e42df4bdb8c62 0x29761d38a5c97bb 0x173a5efc9d30809)) (q (w 0x179434b4be18b22 0x624018830a97c7 0x19f426d4be5823a 0x2fa6090830a97cf) (w 0x1fba5f5c49b0b15 0x17dc4b047ef903e 0x2fbe3f387f297db 0x1fea5f8c6110d85))) (q (q (w 0x1f1c2694ac19582 0x240c48889f097e7 0x1ff640987fc93e3 0x16225fac4970b11) (w 0x153c2c44bf78aa6 0x14a42c54bf9892e 0x1fde5cc87f697f7 0x18bc5ccc3cb0ba9)) (q (w 0x87c096832a97fb 0x1fc640987f097ff 0x30060c3802f0305 0x133a601c0330995) (w 0x176434b4c058066 0x30262ef8698980f 0xc3a605c1210611 0x2fc1604c0d8232)))))))) (q (q (q (q (q (q (q (w 0x30461e585be981f 0x1b221aec18f06b9 0xeb42ce4c138a46 0x305e30d86c2982b) (w 0x1742538c2b314e1 0x1ebc2034c1980aa 0x48426547af8fce 0x307634086e49837)) (q (w 0x306a60fc6890615 0x1c4c0034c21896a 0x308e2a484e68e27 0x1022612c55109cd) (w 0x2fc0e64c2780f6 0x30ae05d80e09853 0xc9a1c4c38f0711 0x1a9c1c786e50572))) (q (q (w 0x30b651f86d4871f 0x138a617c58f0b79 0x15fc0c44c318aa2 0x1e5e3cc87969867) (w 0x6ba61ac4a901c5 0x163c2df4c37806a 0x2fbc39e4c3987a2 0x30ee02d832697df)) (q (w 0x1fea61ecac10da9 0x148c26447fb903e 0x18741dd85aa903f 0x31062c885cc987f) (w 0x1b42621c14b0305 0xdbc4474c458d3a 0x2c6a624c92d188f 0x312e37486e70c86)))) (q (q (q (w 0x2664626c36f1139 0x31461b78894989f 0x289a629c3750dcd 0x312a62ac2ed0296) (w 0x18ec3db8a1d943a 0xa1c1c586e698af 0xa6410d4c599636 0x11f44f04c5b806a)) (q (w 0x1f6602b87d893c3 0x93a62dc1f118b5 0x7cc125424f83e6 0xbde0fa82f68497) (w 0x193a359c60f0d65 0xe9c1fc464f8c16 0xfce1d383f287f3 0x164a1fbc3a707ed))) (q (q (w 0xe9c1fa45938756 0xf261d283c887eb 0x932124c1f30491 0x1824316424d83e6) (w 0x86e0f8821a8c5b 0x87210cc1f10431 0xd645ac421d83e2 0x31561998c5496b3)) (q (w 0x290a538c1f114e1 0x180430c4c5d8dfe 0x185e30086168c33 0x8ca117c1eb045d) (w 0x7ac118423383d6 0xbae0f682ea8463 0xf621dbc39d076d 0xe7c1ee43d9873e))))) (q (q (q (q (w 0xf6e1cf83da87bb 0x18e2101c1e90405 0xe741da46398c06 0x18de3018636876b) (w 0x28ea102c1e90409 0xcd45a94a3b82b6 0x317e19c8a4c96a7 0x2c42630c6fb0d29)) (q (w 0xa0c5ea4b1184fa 0x279e21989e68507 0x1a5eac60317b5 0x1c1c003470f8e1e) (w 0x1e38680068e0f 0x9da015c7190055 0x1d7c13b470d8eba 0x9de3b182768e33))) (q (q (w 0x108a175c77105d5 0x1ed4211475d8f66 0x1d8e3dc84228ebf 0x108a3b8c7bb0845) (w 0x1f3427944238f7a 0x13ce3e784f28f67 0x19fa3dac8170cfd 0x206433f47b99036)) (q (w 0x1ece41987b28cff 0x1ed2279c82709e5 0x204c01547b5904e 0x1cf63f3873c8057) (w 0x1c32392c7990e49 0x20843ae470d9042 0x1c1e41187068ebb 0x1d7a38cc8230e31)))) (q (q (q (w 0x20743a2475f9046 0x1d2e40e874a8e8b 0x1e8a3ccc81d0f35 0x2074175479b903a) (w 0x1e8e40687a485d7 0x9da003c80d000d 0x20343b14277901a 0x1c8e3ed87228ec7)) (q (w 0x1d02395c7db0e55 0x1f6c3ce47418fb6 0x1e963ed87d48f3b 0x1dc2387c7db0e1d) (w 0x1e343a747718fb6 0x1dbe3c6876e8e9f 0x6a3c6c9490035 0xea400d442d885a))) (q (q (w 0xe961d2801a8753 0x6a3ddc8b70035 0xe9c00d439b8736 0xeae1d5801a874f) (w 0x6a213c4270035 0x23a400d44338866 0x1f3649f801a8f7b 0x6a3e7c9330035)) (q (w 0x255400d47d592a2 0x1f9e49b801a8fb7 0x6a406c91b0035 0x21c400d48139286) (w 0x206649d801a902f 0x6a40dc9030035 0x224c00d481d909e 0x6600c84368037)))))) (q (q (q (q (q (w 0x10da410c8bb086d 0x5421b400f801e 0x10de46a8820802b 0x164a3c6c8d50f19) (w 0x7d45ac459383ee 0x79e0f387ba9043 0xeaa1cdc8b90735 0x22ac3de43ab83ee)) (q (w 0x1ef646587cc8f77 0x1f523e6c8bf0f9d 0x23843ed47cf91ba 0x1f6e46187e68fab) (w 0x204a3f3c8b31019 0x219c40b480d919e 0x205e46388189027 0x207240cc8af1035))) (q (q (w 0x222400d481b908a 0x2076583832c8037 0x2c52411c42913cd 0x3c1d4482783fa) (w 0x12e44f28641002a 0x21160fe85a09067 0x133c25c83bf0751 0x2292427c5230992)) (q (w 0x1082438c36706d2 0x224e25285ed077a 0x3c00a80191299 0x5141d248b7933e) (w 0x8f42e848bb829e 0x23a63c3831891ab 0x155400a4903907a 0x1a0c362491b8a96)))) (q (q (q (w 0x148c49bc4c91267 0x24fe34283089277 0x1804147844514ad 0x24324a1c59b0b3a) (w 0x2ca24a4c90507a2 0x135426c84b107a6 0x25561b4870892a3 0x15544f3c4970b01)) (q (w 0x2c5625c83a4960f 0x173a5acc4cf141e 0x1b225edc63b047a 0x14c43624c638a62) (w 0x319e09684e498cb 0xbbc634c039060d 0x316c0d742838506 0x1ae2636c30f18d7))) (q (q (w 0x1fb4412859b0ce6 0x2bc6578840898df 0x31c611182290ef5 0x86a639c6a70dcd) (w 0xc1c18480390536 0x31d636486c50d0a 0xa0e17782830611 0x2a2263bc12f1651)) (q (w 0x1a143634a898a76 0x31ee34184e498f3 0x30ba63ec10102dd 0xbbc1ae4c7f844e) (w 0x5b418a825e9903 0x2b960978ae4862b 0xc5c0ff82e70ef5 0x7a412d4c8384ba))))) (q (q (q (q (w 0x12ec57a4c8583d6 0x3e257ac6a90aba 0x63417884bd02aa 0x1cfc18a4c878222) (w 0x1c39843158eb6 0x322602487318282 0x322e03880690e25 0xc62646ca170ae1)) (q (w 0x1d9c38982e7025e 0x7fc0fd82250442 0xc62647c26104be 0x324e0978c9185d2) (w 0x322e6498c8b191d 0x1ed2647c53b0ae1 0x98412f83130b2e 0x156c45b431382da))) (q (q (w 0x2e0c63984790b2f 0x325e33e8318992b 0x3ec64cc1f90619 0x327635586c49937) (w 0xdce1b982770f11 0x4cc003c0070e51 0x98464980250216 0x1e1c18a816f02da)) (q (w 0x323a3c4c75b0e7e 0x114c05b4c8f8a16 0x3f40808c88993f 0x1cfc0b7816d04be) (w 0xf41e44c898eb6 0x328e09384c89943 0x329e25a8ca58a62 0x32a609780fd02d1)))) (q (q (q (w 0xdec18a8b6d0ec1 0x1e5c1b5839906ee 0x1cfc654875b190a 0x32a611385be96db) (w 0x32ae08a81290735 0x322a656cc8b0845 0x27b2657c7870eb6 0x13842728537025a)) (q (w 0x32ce22788b69963 0x32d618a807d12c5 0x32de25a8ca51145 0x325465cc4550d89) (w 0x273a64ac6a7146e 0x14b451a4cbb87be 0x32fe09484c8997b 0x33062b1855d116d))) (q (q (w 0x3f43874cc389c6 0x331e33b8316998b 0x269c00780150fa9 0x2ac04780e29993) (w 0x30ae0418c2a9997 0x7a40f7859b1191 0x31de0998c76999b 0x253451cc15b1471)) (q (w 0x13241df8115199f 0x27b2668c4b5098e 0x1f743c389ed9402 0x3ec2644cd38fd2) (w 0x114c01b83c899ab 0x335e09381af099a 0x328a66cc6070d71 0x56c53c4cdb896a))))))) (q (q (q (q (q (q (w 0x33762b184e694f3 0x30ae6658c2b1299 0x141c2888cdb1145 0x147429788b69997) (w 0x49c25a84c91976 0x5540ad894c99bf 0x2f3e0af8bce99c3 0x338e15282a70da1)) (q (w 0x339615282a70da9 0xd22673c0fb02dd 0x33a6187830d05da 0x1a40b6804904b9) (w 0x1392675c75b0e7e 0x200c30c4ced82ba 0xa3c21f88038eba 0x18044014cef8c02))) (q (q (w 0x972678c28f1007 0x331c6714cf383f2 0x1da2663c2a50546 0x9c2d04cf58e1a) (w 0x123c3ae87be99ef 0x1efe1f284e0891f 0x1e7a67cc28f0c31 0x9c67dc3b50e26)) (q (w 0xe346074cfd873a 0x33fe3778ade981f 0x2ac2680c39118e5 0x95418d4d0382ba) (w 0x95639f878702da 0x2cca682c02702dd 0x166a683c39f073a 0xbac3b04d098c0a)))) (q (q (q (w 0x19ec2df42eb86a6 0x1dbe3b7842286a7 0x342e15282a30639 0x1ed266cc60119b1) (w 0x7a412e4d0d8b1e 0x2d0c35c4d0f83d6 0x42a5a1c6130876 0x7e46744007800e)) (q (w 0x344e02585be9a23 0x345615382a3185d 0x1194234c4690b75 0x5bc03e83b488cb) (w 0x345e38980070f3e 0x1c4a682c0711a09 0x7fc0b7816d01ca 0x124689425784ae))) (q (q (w 0x1db6594876c9a27 0x166268cc43b0769 0x1f412e4d1b8b1e 0x33de0ff8cf69a3b) (w 0x168268fc4831689 0x144a690c443088e 0x1d8c59487d301fa 0x5741974d23968a)) (q (w 0x341457282549a4b 0x166c2d0867b0c0a 0x33ac6908cf1199a 0x1a1436242558e7e) (w 0x1d9c4034ae5861a 0x1b3a678c60119f2 0x1b4a67cc6070c06 0x1662690c3790d46))))) (q (q (q (q (w 0x163c6894d27888e 0x34ae25a84cc9a53 0x1f42034d2d875a 0x15d423186ce9a5f) (w 0x18046844d318a82 0x34ce24184069a13 0xe9269ac0e5000d 0x1f40b74d37807a)) (q (w 0x34ee24684089a73 0x1a46758c9b02dd 0x1a45bd4c9b8e7e 0x33ae012825c96f7) (w 0x3c00c80150f79 0x34fe31d86ea9a7b 0x35060ff807104c1 0x34d26a1c4b5145d))) (q (q (w 0x97c0b6816f0092 0x1d5c1304d45990a 0x18ec2e94d4782de 0x352e3398d309a93) (w 0x5bc13080fb1a21 0x12d409384cc9a23 0x31ae6358ce89a9b 0x34da6a7c3750da5)) (q (w 0x1d6c6884d3783e2 0x344612881630e7e 0x1b4a6a8c80b0c6d 0x1cbc0a04d538a82) (w 0xd8c18a82a90ec2 0x336464287970732 0x3943ad825f0092 0x336639f816d02de)))) (q (q (q (w 0x14d26aac6a30da1 0x2b7a6abc4cb089e 0x188c51b4d598c82 0x357614182869ab7) (w 0xe9a6afc2d905a6 0x68c06f4d6182aa 0x542b18499038e 0x37a6b1c15b0176)) (q (w 0x11fa6b2c0c10932 0x30424c863d07d6 0x1bbc5094d678ac6 0x4b410f832e9ad3) (w 0x35b600c83a69ad7 0x108a6b7c8110c6d 0x39469a8713191e 0xb1416487649ae3))) (q (q (w 0x18fc12185ce9ae7 0x35de3778d5a9aeb 0x6400780150fb5 0x74c42e4d7992e2) (w 0x15d456784089af7 0x35f66658972959f 0x42a6bfc1d31855 0x5b40b78d0501ca)) (q (w 0x337c4b1807d15e2 0x1fa439f82f90336 0x15dc1b18d730e56 0x25ca6c0c8d7133a) (w 0x360e49585371a06 0x72416c82d3167d 0x217425381d31856 0x3364643815d00ee)))))) (q (q (q (q (q (w 0x20944b9899f11b2 0xe641ba836d0fbe 0x1fa43cb836f1146 0x228c66f8972967f) (w 0x1f46a24c2b86de 0x1e2c1c24d8592c6 0x504000810a870b 0x1f40b6816f01ca)) (q (w 0xdbc4518cdf12c6 0xbe46b9872b0e22 0x26ac4b9899d11ae 0x15c41b187e90e7e) (w 0x30ac6c241419b06 0x1d6c0a08d4106de 0x360c2b887e90e7e 0x26344a582f91356))) (q (q (w 0xe64561825e8283 0x1d6c6448d448e23 0x2bc43f483b30e7e 0x270a3c5c07d0aee) (w 0x48c0d24c2b872e 0x36c05d81c1129a 0x129c0e98cc1015e 0x1dc4b1885d167e)) (q (w 0x3364643806300fa 0x209450088a31856 0x1f7c3ee836f06da 0x5046c185710fd2) (w 0x5064b9892b1afa 0x5bc69a86b719ed 0x1cfc3f68b7b02da 0x1f420487b10f52)))) (q (q (q (w 0x337c6a68963075a 0x141c288856d1146 0x7064a588d705f2 0x337c59fc36f1145) (w 0x30ae4d5897312c6 0x38a644cd81167d 0x14bc6b18c5b16aa 0x74c0938c6b19d2)) (q (w 0x13ac1b788a316ab 0x120423084870a8e 0x217461583fb1912 0x267c4ce82c30596) (w 0x7040b182511296 0x26344b981411356 0x2db466f88a299b3 0x33a64a5899d0fd2))) (q (q (w 0x1cfc3ad8b6d1a89 0x15dc57887e90766 0xdec3884b6d80fa 0x357c5aa4d458442) (w 0xdbc451854709d6 0x1184243848d10ba 0x30ac1fd8b6d0902 0x236417c81c119b2)) (q (w 0x25cc4a5899f133a 0x5041888349131a 0x7064d5816304a2 0x35cc6a2836d0ec9) (w 0x2b3c241877106c6 0x34ac4b183ad00fa 0x1424451812719be 0x235c28385110a1a))))) (q (q (q (q (w 0x13ca5aac94b133a 0x62c0ff8d05144a 0x1dc4097869f1652 0x258c03e848302da) (w 0x2d0c3a088a319be 0x32246b9836f0ec2 0x267446b82c50592 0x1cfc5bd87ed1296)) (q (w 0x1f7c41283630fd2 0xe62279cb550ae2 0x1e5c2798ce9196a 0x7045aa85710fd2) (w 0x5044b9898d1356 0xd8c6b98cae8383 0x1dc421184090f62 0x14341be85410ada))) (q (q (w 0x35ca279c07d0a12 0x120c3c4877106c6 0x289651e8acf107a 0x7fc0388cf70055) (w 0x15dc594843b0882 0x1fbc5158c9316f6 0x20ac41687870e7e 0x184c35c882f1052)) (q (w 0xb14164876114ae 0x322c30984228057 0x27544128ae90d72 0xe643c787910f26) (w 0x1a742a0853b0056 0x28f2015c36306fa 0x332c21dc02b191a 0x235c0a081c10d3a)))) (q (q (q (w 0x25cc4c6894b133a 0x70634086ea8283 0x333a220cbcf09c5 0x14dc220834914b6) (w 0x13923f7c4b51412 0x32ca414c3e702be 0x132426584ff07be 0x55c08a80f91796)) (q (w 0xbb42208829129a 0x1b9a220c4b51412 0x1a9c3778d5b0712 0x143c1b08a569057) (w 0x267446b8ca71146 0x20b616282c91296 0x101c1e584b509d1 0x15b44168d110f62))) (q (q (w 0x150429b896300fa 0x2b6c2bb482f8a76 0x329c1b088a295b7 0x2b6c2438b4394ae) (w 0x235c25a84e90796 0xb1403e894b133a 0xdac3b24b558592 0x2db61cc837906fe)) (q (w 0x5bc12f80491ae1 0x1e4c4ef8ae902da 0x329c1d988a316da 0x1ec43f48771080a) (w 0x1e2c68883cb090e 0x20bc25a8b5509d2 0x26ac2a0853b02ba 0x236417c85371056))))))))) (q (q (q (q (q (q (q (q (w 0x252c4cf899d11ae 0x1f44c681411352 0x1e2e4b9892b12c6 0x1bbc6ad83891929) (w 0x20ae4d4899f11b2 0x295c3e883610a25 0x142c65b482f8eba 0x10f4241882f16ab)) (q (w 0x1cfc6738d2a9797 0x15d456787e9075a 0x267446b8bcb1857 0xb2428389a91296) (w 0x2f2e4b1807d058a 0x350412f80491a45 0x277c574816d02de 0x1f442898b6d0f26))) (q (q (w 0x1f4603e875d0ee2 0x252c4ce88d716aa 0x10f4241898d1352 0x2f2c68887e90aea) (w 0x20ac4d5896300fa 0x2f2e6908a5696db 0x252c46b8c9b0e61 0x5bc072892b05da)) (q (w 0x40403e873f02da 0x32dc03e873f02de 0x1e2c5b685710fd2 0x5044d489731256) (w 0x112c360478b92c6 0xacc45b86210cda 0x2b7c372855b0ac2 0x1bbc6ad8d5d0c86)))) (q (q (q (w 0x26a44cf88d90d4e 0x2d6e07d8b5a8567 0x1ec420484430fa1 0x235c2b6882d1a22) (w 0x26344d4894b133a 0x20b629d854100fa 0x1cfc5a28c930e15 0x1fa41d983af0f0e)) (q (w 0x1c2e03e857715e2 0x235c16282c91685 0x322a5a1c94b133a 0x1e3c3c989d515d2) (w 0x121c2118b430732 0x150429d882d0e16 0x26a44a5899d11ae 0x20ba416c37d131a))) (q (q (w 0x235c5aa82c9058a 0x2d0e4d4894b133a 0x2a244ea8ae91959 0xe6441e878f0f26) (w 0x10f42418b431a22 0x267446b85071856 0xdf403e898d1296 0xd2415989ab105a)) (q (w 0x2d0e12881630622 0xdcc6b981010e1d 0xb141648a3d0d46 0x28046498b7b02de) (w 0x1f743c3873f1a22 0x20b45a185710fd2 0xd2415989ab06fa 0x258c03e878b0622))))) (q (q (q (q (w 0x235c12882f902c6 0x5044b9894b133a 0x20ac1a482b28f17 0x20ae50086d48567) (w 0x22da416cc2d0731 0x1b1a299c5330a3e 0x11044954b438d56 0x35ca220c78b12e6)) (q (w 0x58c3f74b558e1e 0x330466847ef84a2 0x28046584b6d8a0e 0x15c43f487dd0f0e) (w 0x32f44a683e716da 0xdf425a8a5b1412 0x110418883490fde 0xacc4d589a90f16))) (q (q (w 0x58c12889730282 0xace61e8c7e8283 0x11066708cc109cd 0x97a3c5c9d513d9) (w 0x1eb420447ef8fee 0x5b424689ed8e76 0x30b634184c696db 0x97261ec3b30809)) (q (w 0x163c113859d16a2 0x322e20283dd1913 0x31fc3cd8b7b07b9 0x1b345a2873f150a) (w 0x1c2c1d787e90fba 0x1f456d8af10aee 0x22da366c53b0a82 0x89c12e470b8a5a)))) (q (q (q (w 0x2dd65ba831c992b 0x163c63f84670b7d 0x12d43df4c9b844e 0x329e31786ce8f7f) (w 0x6d607181b501b9 0x32b62f083e5083d 0x32ce249849d116d 0xcd465ac5df0d2d)) (q (w 0x55c5a983a6996f 0x12d427184e102be 0x333e03e88bf1997 0x1a3427e82830d65) (w 0x1be437985df0b26 0xa0e34a84b50d2e 0x9441768335199e 0xf22667c07d12c2))) (q (q (w 0x334626484cb089e 0x36a005c00b022a 0x30424c853503a6 0x147454f4cd9885e) (w 0x15ac35a8cd9001e 0x1aac3614cdf92c2 0xb4c32d828719d3 0x30424c80dd05b2)) (q (w 0x259437c8b930d22 0x132c227803719be 0x2c3e681290992 0x12d427184e100ba) (w 0x270a5c9c961117e 0x275c6494c8d991a 0x18c5c9814093af 0x2d525c9c07d17a2)))))) (q (q (q (q (q (w 0x1e1c1b183991926 0xdf44e1883d0f2e 0x142c287848e96ab 0x28046088cb099bf) (w 0x1fa43ee8787150a 0x2d7c3188cdf0ae2 0x25742c782270566 0x32943488b390bbe)) (q (w 0xdf403b8251096a 0x24c45aa89650df2 0x1c403488bd12be 0x14dc2b2896700fa) (w 0x504667891d1726 0x332a159c07d12b6 0x247417683350506 0x2ce612888bf12c2))) (q (q (w 0x86a5aacbef02dd 0x2e4e19a8b3b16a6 0xa1c5f7c6230d85 0x57454c8cca9823) (w 0xeb42024a99866a 0x1cec09487ad0996 0x56c1e5816d074e 0x2c27184e1025a)) (q (w 0x2a644598cb1896a 0x2a660a082b31672 0x2ce63828cf315cd 0xa0c307860d0d19) (w 0x94419a82ed096a 0x27d628389f48507 0x34da665c4c70996 0x3c1e44ccf802a)))) (q (q (q (w 0x132c0938c4899bf 0xc342278ca099e7 0x113c2644cf78992 0x33cc6248cdf024e) (w 0x113c66f4cf39252 0x29d2682c4c90996 0x4a43f380150a5a 0x158c67986f91a0a)) (q (w 0x24a425a800b0aba 0xa0e0a08a990506 0x89c4ae88cf1961 0x19043748375063a) (w 0x1bcc34885df07ee 0x1cd44ea815b09c2 0x12d4271812d02da 0x259c4708cb09533))) (q (q (w 0x16741ce894299e7 0xb9c11082531a62 0xe640f686770cf6 0xdf418c831d1512) (w 0x275439b87ed19e6 0x1f843c987351402 0x138c096816d13be 0x32c44ad4943896a)) (q (w 0x250e54c89431196 0x18ec37186810b9d 0x173254cc5df0de6 0xc84658c6e30d02) (w 0x1bcc2ef8a990c76 0x33ce3c388009533 0x18bc16f8c2f062e 0x312a688c6e30d1a))))) (q (q (q (q (w 0x14ec3b84d218726 0x13cc0154d238a82 0x2dec12b825c8057 0x95e39f875b195e) (w 0x2d12279c2c51a89 0xc4a6a0c5410a76 0xb9c39f875b1ae6 0x2b8441e88350cfa)) (q (w 0x120c5a286a11512 0x31dc3878d4116be 0x4cc09783b3075e 0x320a189c37d16ea) (w 0x1e243c3875b0592 0x1b34204850f0f62 0x4cc09784f3090e 0x3516189837d16ea))) (q (q (w 0x95c0ff87b11915 0x3504211879b18ee 0x4cc2a0853b1a8a 0x95e189837d16ea) (w 0x1fb42ce81fb1905 0x20d433d87870eb6 0x320e3698ae1107a 0x1a84399828d14ad)) (q (w 0x121c64186770d46 0xc4c12b8b5f0906 0xdf45ba812f0266 0x275c0b6425789e6) (w 0x345a4ebcc771652 0x28ac649816f1712 0x20f441d87870e7e 0x119c2418adc96bf)))) (q (q (q (w 0x2d7c54486d5168a 0xecc1d789d71a82 0x35546b949d786fa 0x1ec43d38caf1402) (w 0x1e6c31b83dd1666 0x348c6a08423101e 0x2d7e29d854106fa 0x1e243f6825304a9)) (q (w 0x102428787b10f52 0x14ec5af84870d9a 0x275c11384f30a82 0xdca129c257044a) (w 0xd345158a57191e 0x18fc36a82871076 0x19c433786230c5e 0x9561cc828d0586))) (q (q (w 0xa0c15989430281 0x1a8c1738ae0869b 0x18f454e85d28d9b 0x250e52487508f13) (w 0x3322524cb510b39 0x1f7254ec9a70032 0x12d4665482b9056 0x2d7e1d6853716a3)) (q (w 0x13943d683cb0809 0x109c0b7815b0e76 0x341466f80fb0252 0x23844d3855d0ac6) (w 0x2d440058a6b0aca 0x29ae29b837d096a 0x15745998b5b1a09 0x259c4d383cb08e6))))))) (q (q (q (q (q (q (w 0x2d6e25a856509ca 0x2dce4ea8a0116e5 0x2e2607d850714c1 0x1cd43ee816f0ae2) (w 0x2dd40968b5b16e6 0x2d7e5af853714d6 0x29aa5b9c3cb18cd 0x29ae29b8b51075a)) (q (w 0x3412633c5df0d21 0x15742b187d50252 0x12d40058b5b02b6 0x269c29b8b51075a) (w 0x49c54f4b5b8aca 0x158c3488d050df2 0x25844ae85df0aba 0x253c4174961896a))) (q (q (w 0x270c67c85710592 0x28043f183991512 0x1ec43d387ad0f2e 0x320e41e86d4905f) (w 0x202c0b6873f0c6e 0xf74272879b025a 0x6741b943dd8796 0x33e42b882c90d46)) (q (w 0x1ad41cc816f0da6 0x1e5c39f8a010fc6 0x1ec43d387ad105e 0x120c24383dd1666) (w 0x2d444b083ad159e 0x14dc0a082f9096a 0x7ac110822516b6 0xdce5af822714d6)))) (q (q (q (w 0xf763d683cb1665 0xd3414182b306e5 0xace2b289528507 0x163c11387ef0b7d) (w 0xdce3768a36869b 0x1d5e12f875702d9 0x1baa3cdc5070ae1 0x122c2bb47ef88ea)) (q (w 0x25862888570905f 0x29ae30786e3134d 0x2d460fa81f1060d 0xc2a535c60b14d5) (w 0x26e42ba4b5b8d0a 0xc22645c16f16bf 0xfc42724caf8d16 0x6a665c15b1993))) (q (q (w 0x56c68bc1270252 0x10ee34e843a9a8b 0x356e1ef83e71ad9 0x35761868c5b0349) (w 0x28226afc9d50631 0x158c2704d63896a 0xee46ad4d6d87be 0x132c55884e509fe)) (q (w 0xbc408a815501f2 0x107a6b8cd63096a 0x10dc1d24d7d8106 0x5546a284cb0772) (w 0x358c27084e50aba 0x345a6a2c4b51ada 0x147421b4d17822a 0x35c26c0c01b074e))))) (q (q (q (q (w 0x360e00b8c871142 0x132c53083b91b01 0x35b46b18d451a2e 0x1f3a6a2cd83096a) (w 0x13940aa836f0df2 0x360e1b787ce9b03 0x2ac427f842b0a69 0x55407c8d7114c2)) (q (w 0x360c00b82f1022a 0x35140cd8d630ad6 0x10da215c4b514f2 0xeac1d381f5161a) (w 0x35c43068ac6961b 0x2c3400b82f1022a 0x35146c0842b197a 0x12d46b18d6d14f2))) (q (q (w 0x1e2e1be878a8857 0x17442e682b90491 0x2d964ef8b64961b 0x20c6a2c4a7083d) (w 0x360630685929ae3 0x360e20f8033082d 0xdf43c5878f0731 0x361e3aa825e9b0b)) (q (w 0x10ae0a0842b0505 0x1c426c4c1150995 0x31a41844d8b844e 0x10346c483a698d3) (w 0x10366b184b507ce 0x1a4265cccb906e5 0xa0c2158d8d8bee 0x13e435942838282)))) (q (q (q (w 0x364625e83a89b1f 0x285e2b88a170d9d 0x1b3a6c9c15b0fa9 0x190458b4d958d3a) (w 0x366605781ae9b2f 0x151a629cc531a21 0x14b44fe45478a12 0x298c0a049fd8c42)) (q (w 0x1cec0948b389a23 0x54c10f816d0fb6 0x289c193812d02b2 0x1f417683350722) (w 0x289e0a0828312ae 0x2ce616980bf01bd 0x366e32183930dc9 0x314c265868519ed))) (q (q (w 0x133c1d68c8898a7 0x20cc186852f03f2 0x89c629868b096e 0x32646444833824e) (w 0x14bc34584cf075a 0x159c2af8d791a0a 0x230c4b881271066 0x247c1b7889712d6)) (q (w 0x1bcc03e8975144e 0x177c4b68d8112ae 0x20ce1418d110282 0xe2c1b986510dc9) (w 0x20cc3538d9b1822 0x344437988c312e2 0x225a328c1410506 0xbb419a836f1526)))))) (q (q (q (q (q (w 0x289e14181411067 0xdbc03e802b1449 0x10ec284850d0d3a 0xc4c11289d68057) (w 0xbe4513891f0056 0x1f44b789351182 0x19444bb896b12ae 0xb243e8402b8506)) (q (w 0x28ac5448bcb0ae2 0x9543c787951402 0x2b3c2408483090e 0x89c112896d13ae) (w 0x230c4b8825304ae 0x25d44b789351182 0xdf44b5807d09e6 0x25d437c85c7123e))) (q (q (w 0x255c0a082f90056 0xae141865112ee 0x5041418833123d 0x95637c869484a7) (w 0xcd4129831392ea 0x94e1418141123e 0x25b4129822704ad 0x50417c802b0bbe)) (q (w 0x1f44b789351182 0x19444bb896b12ae 0x2ec06c402b8506 0x1b0c14d8b6284af) (w 0x13ce37686a71726 0x316c328c68b0619 0xea41f18d788fa3 0x20ce46184b9096e)))) (q (q (q (w 0x20cc26485070875 0x108420f83b9077e 0x18c03b8853094e 0x214e4b789351182) (w 0xf643c4834d12d9 0x107c3d08d7300a6 0x1174249875f0ee2 0x1f6c6bc88330082)) (q (w 0x12dc1dc83bf06c6 0x142426484cf0972 0x24d446085070a1a 0x214c21d83fb12de) (w 0x25bc49a88c1024e 0x25ac1b788970056 0x34444bb828304a6 0x5042fb828312ea))) (q (q (w 0x1be434842538056 0x17dc129814107b3 0x34ea015c1410056 0x1034270414180f2) (w 0xf3c234440d896a 0xebc30985988877 0x1e2622883c888d3 0xb32232c4650ae9)) (q (w 0x8ac18b47a199ea 0x8b418d483386f6 0x1d943b0870f18ee 0x118c22f85ba90a7) (w 0x202431c446588ca 0x38401680de93af 0x289e31d866a944b 0x2f6a629c55b09c1))))) (q (q (q (q (w 0x1ce42e74bdb8bc6 0x326636585cd0e73 0x33d62e2847507ed 0x1b6e36d83570d65) (w 0x15d267bc3bd0435 0xb405b4d11891a 0x622016c0df01c2 0x32206fc093023e)) (q (w 0x3260e481c70576 0x1a5215dc7b51069 0x43c0c14d3b8dea 0x367623983f89af3) (w 0x367e0a181490f75 0x1b0253ec57914f9 0x148c2674da18dfa 0x369630d86c09b47))) (q (q (w 0xcc6d3c68b1835 0x33d43714be597ca 0x36ae0a68a309b53 0x2b7260cc0531831) (w 0x14c0c24dad87a2 0x144447d4daf8656 0x36ce33a84d49b63 0x28562b88a1509a9)) (q (w 0x138c02f81bd0659 0x16626dac4b509ca 0x22c0c44db78c22 0x36ee37986989b73) (w 0x2b726dec0870751 0xfda6dfc4e50796 0x370627284e308e6 0x5240c34dc3897a)))) (q (q (q (w 0x371e03f81d71b8b 0x86a6e4c5071429 0x6226e5c03d0b4e 0x33da6e6c18300a2) (w 0x2b40714cf7877e 0x374625b84cc9b9f 0x16b25eecbdd135d 0x173a6e9c61f042a)) (q (w 0x16b26eac5cd0642 0x17ac3494dd78b22 0x5fa6edc6f31bb3 0x16aa6eec1170116) (w 0x1eea6efc5d90b22 0x133a6f0c15302b2 0x30ec4df4de399ee 0x1be46ec49bf85da))) (q (q (w 0x1a9c37686c49877 0x379e02d824c9bcb 0x375257fcaff0ae1 0x1c4a6f4c5d90b22) (w 0x108c4a88131026a 0x288c2dd4deb968a 0x288c2df4ded89b2 0x4b410f84d91bdf)) (q (w 0x105a6f8c329064e 0xeb42634df387ca 0x37de25a84c69beb 0x1b426fcc3bd098d) (w 0x57c5e64dfb9582 0x37fe2c7859a9bfb 0x142429c84af1429 0x380e25285889c03)))))))) (q (q (q (q (q (q (q (w 0x38160f581ed062d 0x2132703c13709ad 0x1a32704c16d00f2 0xec2644e0b8b22) (w 0x179c1fb4e0d898e 0xbc469b4e0f8bfa 0x239a708c30f0612 0x384e19f816d00fa)) (q (w 0xe6a70accab0991 0x140470684c901d2 0xdf44f74e1789f6 0x1bb44a98e198a7e) (w 0xe7c1d08e07026e 0x250465488e69c37 0xe8c1cf85df0bf2 0x18bc6f44e1d8ffa))) (q (q (w 0x38860ec85849c3f 0x1602711c6430dd1 0xefc2674e25894a 0xd9c4484e27824a) (w 0x38ae25485869c53 0x191c716c3e10b99 0x38c606381cc9c5f 0x27fa719c63b0dc5)) (q (w 0x155437449ff896a 0xe6a71bc6411c6b 0x125c71cc019001e 0x38f62468af09c77) (w 0x38fe1d1839d15f9 0x32a2720c29b0431 0x38ea721c3a3073e 0xbc41cd4e3b8942)))) (q (q (q (w 0x39161878309042e 0x38c2723c3bd0995 0x15643744e318aae 0x392e1f2841c9c93) (w 0x393632085670dd1 0xe6a727c5310d8d 0x1f2a728c0e9024a 0x1bb463248e991d2)) (q (w 0x159c0074e538d4e 0x9ec13f8c591972 0x1bb44a388b90332 0xe6c7298e558d4e) (w 0x2bcc29f89ee9ca7 0x395e1d0839f026e 0x240439a82e11abd 0x132c07d8cab02d2))) (q (q (w 0x4b41f58593078e 0x26d42b184e309c2 0x14c42968199001e 0x395c49a84b51c1a) (w 0x254c1be839b128e 0x24cc70645939ca6 0x357e1cd86fb0a46 0x133c01b81d1035d)) (q (w 0x2402729c11f0a62 0x47c69b830d06ce 0x2e0449a4e578736 0x132c26784b50a0e) (w 0x224472a89531cae 0x164c437811f1ca6 0xe841cf8d5f1272 0xd0c52645938736))))) (q (q (q (q (w 0x385c2c98918949b 0x1bec29545939296 0xe7c03c8b3c8a57 0x10ac4734b3d873a) (w 0x24d40918e451382 0x6bc0d884e28857 0x16bc00780370ac6 0xcfc473802b0c4e)) (q (w 0x24d421583030d1e 0x48c34489471c36 0x1a2c632852b1272 0x6c634285310d8e) (w 0x74472289c118d9 0x14c40d8886f0682 0x20841ac81990246 0x252c70b89190b26))) (q (q (w 0x1c7c3fa41b18736 0x17c434843598602 0x138c23984e48857 0x164e29189388a57) (w 0x6407780f70a55 0x3a45304821928e 0x254a410c8210a5a 0x115449c83731702)) (q (w 0xe841cf85070a4e 0x1b1c22884cc9383 0x75c55749c19382 0x31b61a08308955f) (w 0x36026afc5f714c5 0x1a4437185a30c8e 0x254c37683730d1a 0xe7c5148b810a6e)))) (q (q (q (w 0x141c07a80f70742 0x3a407b84c90b26 0x208449a89c10032 0xdce07b80e9128e) (w 0x164e07480f7103d 0x1be42f584a30ce1 0xb2c141884d0c4e 0xcfc63688e710de)) (q (w 0xd9c16189010612 0x6441e87970732 0x251c29b85630da6 0xdf449a84e3126a) (w 0x14fc56c86d28507 0x24e40c688910506 0xe841cf837d0b26 0x3d407780f701d2))) (q (q (w 0x3d634d86a712a6 0xdca07bc53114c1 0x1bb463940f581ea 0xdce2f286908507) (w 0x6c22c9c75304c1 0x252c70b891901ea 0x132422784ca81eb 0x168e6ab84c88363)) (q (w 0x2086448836f129d 0x22c4988e3d1099 0x27061ce80630126 0xd0456cc3691201) (w 0x27040e881891aaf 0xe6c72880f5129e 0xdc0d749c19296 0x7444e08507099e)))))) (q (q (q (q (q (w 0x16724e0c39b1ca2 0x336270dc7770fe2 0x6c400780330346 0x141c59e884d128e) (w 0x24c44e0886f0992 0x208472884cb077e 0x24e41cd8e1701ea 0x1a5c7098ad88347)) (q (w 0x1f2c39f87c71c3a 0x4dc1cf83a11c0e 0x250472188e6967b 0x106421083e10bfa) (w 0x14bc2bb800f0902 0x24c41df84cf0a0e 0x1f740b68063167a 0x1f1c4e8873f0ffa))) (q (q (w 0x24d409b8e070f96 0x251c1cf81a3096a 0xe6c728894f0742 0x3d441089c110de) (w 0x24e448c8e171296 0x27063f68e3e8347 0x3d4410818d0345 0x251c45c8a1c8347)) (q (w 0x287616583989043 0x1b9a59ec9471c75 0x28f21adc35b06aa 0x12d46d54e3b8d3a) (w 0x38f63d684049b57 0xaee34e82bb1c75 0xe8429b855912a6 0x16ea722c2e10746)))) (q (q (q (w 0x1bfc34a4e519582 0x253c0d18d571ca7 0x2cca6abc94b01ea 0x390c72ac7ff1646) (w 0x17dc2fc893111ce 0x38ea72bc39d073e 0x240272cc7fd1072 0x390c473833f1c8a)) (q (w 0x395c34c85371cb2 0x38fc4734e458dfe 0x391463389409caf 0xdbc4484e458dfe) (w 0x16242c081a11cb7 0x68659e8e450dfe 0x1a42722c37d0da1 0x6844374e5d8bb2))) (q (q (w 0x253c70b81a31aae 0x3d648c894b01ea 0x24d40d0c13709b5 0x38ec41b87c50aa6) (w 0x136e4a783a1073e 0x6861d0839f0341 0x68472fc5531269 0xe84170867f0f92)) (q (w 0x398629b869d0746 0xe8c1d082e10cfd 0x1484267467f8d3a 0x399637a86909cc7) (w 0x252c0d180f512a6 0x16ec31d89409ccf 0x1a6c1ba86e50c5e 0x1e1c3da87fd0632))))) (q (q (q (q (w 0xe7c3e587c30f8e 0x4dc70383a30742 0x2982734c3a1073e 0x3ec08188910a4a) (w 0x6642928e0c9cd7 0x12d461880ef0736 0x38fc0fe835881df 0x39b62fc88e686b3)) (q (w 0x39ac2f5893d06b2 0xb847338e69126a 0x355c43789191202 0x68c07a89530dea) (w 0xd6c07743599296 0x381a077c6f50aa2 0xe841cf87ff0f92 0x239c19f8d3a9ccf))) (q (q (w 0x399c2ef89411c86 0x1bd434880ef126a 0x399e2f5869081df 0x3d44a980ef06b1) (w 0x252c0d18d5710de 0x1622077c9191c2e 0xb2c42684a903b6 0x3d649e839f069a)) (q (w 0x138a0d1c4b509c1 0x25021acc4e100ba 0x2a146abce430bbe 0x1f470bc4050f4e) (w 0xe7c25a8a791262 0x39b40778919073a 0x26d42f58d809cd7 0x540d8811b0332)))) (q (q (q (w 0x139427f83f107da 0x21bc0a884b506b2 0x3bc00889471cd6 0x56c1f684e69cd7) (w 0x39be25a83589cdb 0x14dc1598e591c85 0xb8415d82b29cb3 0xace29b83a30742)) (q (w 0x239c1598a0b1201 0x1392159ce6f1cb2 0xf644a74e5980aa 0x39ac07789190566) (w 0x11b425d80148567 0x107c53784e509ce 0x13a2738c05300b6 0x1bfc3484e7382b6))) (q (q (w 0x39de3438cca9ceb 0x2f3273cc61b0b59 0xfc473b85d100b6 0x3bc73582b31282) (w 0x39ae02d84e48567 0x162429484970029 0x251c0cc81d50b0a 0x39de37a835b0022)) (q (w 0x13ec37381b30b09 0x3bc37a8e770a06 0x272456c45038ab2 0x39ee31582189cef) (w 0x140e2818a991271 0xe841cf8e1d17e5 0x140c29b8a6317e7 0x140e15989351232))))))) (q (q (q (q (q (q (w 0x240233fc67f1201 0x27241a1893d1cae 0x4dc317886f1bd2 0x20ec1be89ef0daa) (w 0x1a5c3e187c90fda 0xe7c579853f17e6 0x274c7034bf38742 0x24e272bc07d080a)) (q (w 0x2fce4a98bf30dfe 0x319a73ec1d50b09 0x24d448c850317e6 0x1a0464c45038566) (w 0x39fe29b858097e7 0xf22740c5570b01 0x1a42741c61b0c42 0x128400a4e858bf2))) (q (q (w 0x16142c584ff08da 0x7640a481cc89ff 0x3a2603c816c9d0f 0x1002704c1db1c11) (w 0x38242c48e8b8902 0x1f2c3e3873f0f5a 0xe741d0839f1c0e 0x3a1c43781370aae)) (q (w 0x6642ab80c506aa 0x13ec2908525002a 0x24e437f8011128e 0x3824745858a9d0f) (w 0x1f2c3e3873f0f5a 0xe841cf81371c0e 0x76427f4e09873a 0x3a1c4a38e0910de)))) (q (q (q (w 0x13fe49a89390dfe 0x38264008787157d 0x24c4743c6ff1b19 0x3bc159893909fe) (w 0xe7c70344ff9232 0xa544104e8b8742 0x75c06d80e106b6 0x21bc4a9884d0176)) (q (w 0x120424680630a6e 0x10144d78e8b15e6 0x1ffc59187c90802 0xe741d0839f1c86) (w 0x21bc1a18694852b 0xb6c337435b9d16 0x1204246862f109a 0xe741cf84010b76))) (q (q (w 0x1eb43fe8e1d0746 0xa54473835b0f8e 0x24d40778d8d1262 0x140c4a089190566) (w 0x14fc71d40ef89fe 0xd6e3798953052b 0x254c4a78af315ae 0xe841cf86f30df2)) (q (w 0x24d427f80ef0a07 0x306a077c9190566 0x12d465e42b3995e 0x20861f684e889ff) (w 0x12d4746c11b14d1 0x3a4624984209d1f 0x140628084fb0991 0xd62749c3e90839))))) (q (q (q (q (w 0x154c51c4e958d06 0x3be077894a9d2f 0x133a59ec0151679 0x3a6e0908e99877a) (w 0x132274ec5510b01 0x5471c4e9f8972 0x33a630d8ce89c73 0x2cf624b89471679)) (q (w 0x391a4a3c9471c71 0x155c2c14e398972 0x152c35685049d43 0x11b423786e89d47) (w 0x3a9e2a689469d4b 0x12d45e34ea98aae 0x131c34186c0978f 0x2a32755c449089a))) (q (q (w 0x2a367558947096e 0x148437f81d90b15 0x3ab61b4894e9d57 0x4dc4744eaf8df6) (w 0xdf472f82e10342 0x2464437855912a6 0x3aac29385810a6e 0x24d2474c94b1d5e)) (q (w 0x39844a985511cd2 0x24644a58eaf05c2 0x23a42908581129e 0x252c755886f1d5e) (w 0x24c4709869491d3 0x5a407d84cf0772 0x4dc3e5873f0a42 0x397c755886f0342)))) (q (q (q (w 0x136c4a941a18a6e 0x14dc0d086f50df6 0x160a0d0ceab10de 0x253c72d852903aa) (w 0x23a448081a10df6 0x160226dc9191296 0x24040d084db0a42 0x6864a5891911d2)) (q (w 0xc6226dc5250b15 0x384e17088e986fa 0xd0c437813711d1 0x3d403e893091d3) (w 0x21bc34885f70bd6 0x3d619f834111ce 0x3d448085231d59 0x319c4a08ea90b02))) (q (q (w 0x1a5448c894b0342 0x3d64a586ff1296 0x3a8c70a867f12a5 0xe7c2018b23096e) (w 0x14540778919073a 0x68607a848100fa 0x100a33fc4bb06b1 0x19fc49a8e0713a6)) (q (w 0xe841cf807d0342 0x3d42408919073a 0x24047578e208343 0x252c28a84b7141e) (w 0x3886087839a9c2b 0x24c40d08e1510dd 0x3d459e80f5094a 0x385634086c48343)))))) (q (q (q (q (q (w 0x148c59e842f1519 0x253c37d80f501de 0x3a9a0d0c94b0342 0x68607a81a108da) (w 0x2a364a586ff1d09 0x239a59ec5e70d2d 0x3d425081a1151a 0x6861a0869481eb)) (q (w 0x1742546c7871905 0x17941f28b0d1ce2 0x224408c81829907 0x396e50c86d48233) (w 0x32aa710c11f1c41 0xac25a8e4714f2 0x1a5c437833f11ce 0x17dc07a89391392))) (q (q (w 0x1be47564cab89a2 0x17dc65589010d22 0xe8429f82ba9957 0xb8407a89390746) (w 0x298c4a942bb9232 0x32ac49a85f70576 0x3a2c4e4886e8577 0x14fc71d88370f8a)) (q (w 0xaec4808a6312a6 0x24d42fb80f51272 0x363215dc9191956 0xaec4a78cab8df2) (w 0x2bf40d089008577 0x24646ab87f90fda 0x24f42fc88e70746 0x2ac272fc39d0bd6)))) (q (q (q (w 0xd6c29b8935029a 0x1bcc4a789531c76 0x1ff441c8e5f0df2 0x24642fc88e71aae) (w 0x29821adc0f51272 0xd6c73b4d578236 0xd6c34886f9129e 0x397e113871c86b7)) (q (w 0x3a2c3e38e1d0d25 0x246407a89390a06 0x38a730c35b10de 0x251c734c4a3015e) (w 0x271462585670abe 0x213459082db04e2 0x40c03180791122 0x254c0b4816d01f6))) (q (q (w 0x87c1ba8e6111d2 0x24041708b770632 0xe8445c839f14f6 0x1e1c09b850301de) (w 0x1f1c70e87cb0e7e 0x24c41ad886f1d16 0x246407a89390576 0x3bc68388e681df)) (q (w 0x246474587c70f5a 0xaec498835b10de 0x140e1ad8ad481df 0xdbc6b9872b0215) (w 0x1cfc1b1839902de 0xc4a288b50f2e 0x387c4a04003800a 0x200441e8e430da2))))) (q (q (q (q (w 0x1be44a7869d06fa 0x140c01586f312a6 0x3d449c82510d22 0x24641ad886f01de) (w 0xdf428182f90006 0x1be4379894f12a6 0x24c403e82510d22 0x24641ad886f0576)) (q (w 0xe741cf807d1c2e 0x24c41ad886f1232 0x2b644a740038576 0x1a4434b86f9067e) (w 0xe00188e70bf2 0x164a288b50f41 0x105a001c0031295 0x124c2f680ef877a))) (q (q (w 0x191433440f587be 0xd6e12885fe8577 0x2982281c3f709c1 0xef46fb472b8242) (w 0x22d61ba832e8f43 0x16aa474c4bb09c5 0x39042d549198d0e 0x271634389458b5e)) (q (w 0xc56cc33b1295 0x2dde0878e389643 0x61a683c14f1b5d 0x53c6fe80551b6a) (w 0x36d61c8832e9b5f 0x1b0270bc6fd14a1 0x3876353861b0dde 0xc9a70fc6ed0d29)))) (w 0x1bcc34a4e398722 0x1c83 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1491011),(2,20251647521559262446026768),(3,163423802475829895813851561988),(5,1026936177184645267),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(21,8412530502476195242009),(22,515044718053547161499015979150),(100,67102983767830900373586054),(111,905324690909896837),(119,1044961021591625926),(122,125908511482057),(123,139102650605716),(140,55617266144287687979851804),(158,14462490561363849658374),(160,12101501001654058819601),(208,140754199945369),(209,14899929286),(216,14094540948),(218,7674638251220450508936),(224,1148548762098712766),(243,80273342496803),(257,10773132750418941878276),(258,10773348927599370608644),(268,810742502202318980),(269,1026915284316102788),(270,1026919682362613892),(279,10846928735012546469894),(280,10847144907794660253702),(281,10847144912193109417990),(292,819750800968704134),(293,1035927981531660455),(294,1035923583082487942),(295,1035927981128999046),(297,76170739166224114201731097),(298,16980582584),(299,6493974569610130817159),(315,14794766160564486242338),(321,1148557009912316094),(330,14093884498192760496183),(331,1153052362061512877),(345,882806694182330516),(349,9445795942808591663279),(373,2150091414754444278743078294274066),(379,837769598330101906),(393,1121513967308472406),(394,130868544510761266101559304),(400,1121523314164293729),(422,31133566412661804285370376),(425,1612345296145506342),(428,122060220809351),(429,9150634525732254580777),(430,1126004372998078621),(441,140754200355017),(450,14757962747159199006766),(452,9408893424920318804130),(455,77380661434325732129390767),(461,80273342496835),(466,887298196832829572),(467,896305396087570564),(468,950348591616016516),(469,124804368744580),(474,1459208065542299652),(475,1459221259681832964),(484,1026932878649892996),(492,16980582632),(493,12027736546106405347334),(494,15680628719115703754777),(505,1035945575865450695),(506,963883583378350214),(507,1035941177416278150),(508,1035945575865442438),(517,279253416688271382),(518,8597182655676917653666),(529,15053020595190753755202),(531,923326993851793540),(533,140754200338633),(534,932334193106534532),(537,986377388634980484),(539,119860593524899),(541,13208332681420103868489),(544,1117010918779699332),(562,13209454080476299665487),(564,13134644785966536564809),(583,262470492148165809933201719312),(621,1153045213624926365),(633,77078356174455570743861416),(639,139102650998985),(640,14698111124),(641,69521425950599287018160262),(661,118211594543254),(665,1139547059999326365),(675,20937876497285489741964483696322510914),(697,1932097572764876880),(713,1873523836016951304),(715,9408956492909435797708),(721,9298167939327006572692),(739,1153058409375260853),(740,828748653367836820),(779,1639370194458083372),(780,1639378441399271468),(790,1135037413527748780),(795,1648378493358686254),(796,1648386740299874350),(807,1144045712428351662),(808,116010624778388),(831,122060489285767),(857,1144052860663316666),(870,4685896367176019271718),(875,945894393560854486646461612094),(876,1157563659545469103),(877,1157563659545428159),(897,14351864145614343290884),(898,3481897),(899,14499438098204019703812),(900,98966516506676),(901,1139547059999424718),(902,14352044302795457003554),(903,14942159955973048942596),(904,279249567927812104),(905,15089733908562725355524),(906,7748447747163028619411),(907,1013430876867526816),(908,14499618255385133416482),(909,31133308234815862091358230),(910,4685909891719534927910),(911,3547445),(912,6198808610442332807177),(913,3318031),(914,3547409),(917,120960708944025),(918,139654889193525),(919,3252503),(920,212945636025510543657585917956),(921,571987392601653286),(924,75264413966151874183225470),(926,3514649),(927,3547417),(928,3318043),(930,3252517),(933,3252519),(935,3350823),(938,2892073),(939,1771072099553237975048),(941,3547433),(942,14352044320389790793794),(943,14499618272979467206722),(944,14610298719827390726178),(945,14794766178158820032578),(946,14905446625006743552034),(947,15089914065743839068194),(950,11252811141231138619396),(951,11252991316006586122306),(952,14942340130748496445506),(954,2531609),(957,2150098843603384418178676142686212),(958,2924855),(960,3137847),(963,3547447),(964,1067478469435760772),(965,1860056471401062422),(966,129202415255684),(971,3547457),(972,3252549),(973,193528878342238),(974,3318085),(976,125908847091913),(977,3285319),(978,3318109),(981,3449161),(982,3481929),(983,1932088225506574344),(985,124826092304153396034289690),(986,1878068121400131634),(987,140203706269883),(988,1945622115810689074),(989,756685010740740136),(990,1026900988382969956),(991,127008492937417),(992,8191349768708831756430),(994,3449175),(996,3514711),(998,900800198816596040),(999,1134987379439861884),(1000,8412665656650008526989),(1002,1143994578694602878),(1004,113260906021007),(1005,963850593599782998),(1010,1932097572630503441),(1011,819735405523927094),(1014,3416421),(1015,9408965499558397796542),(1016,3481957),(1019,2941225),(1021,3449191),(1022,3481959),(1025,37480722203628425615786028),(1030,1035908187637710950),(1033,684627416702812184),(1034,1860053722890649650),(1035,1008886589873487968),(1036,810728206269186100),(1037,657604719426961424),(1038,70730683699002957085638806),(1039,139103322128532),(1040,8191322758109539254407),(1041,1153060607593504968),(1042,3416445),(1043,107605761626495690282967060),(1044,968389382095954055),(1045,1589840494832894014),(1046,572017632124321840),(1047,1585320401323008017),(1048,3137893),(1049,1396172513025081391),(1058,13134568224770857803817),(1063,9335065921724982919302),(1065,28317776302989068642130713059196548773031746617348),(1080,16912711733),(1097,125909182521480),(1114,824256599484973119),(1115,136354073264332),(1117,7268841412844082880644),(1130,8560329705973257527465),(1140,122060489285782),(1153,1724912745834758166),(1164,1062977070777917636),(1165,9408893443614701092999),(1177,140754468700371),(1179,140754468700308),(1181,140754468741268),(1183,138001058799764),(1185,1337603177880895526),(1186,70126147164355531113824388),(1187,119860593524803),(1188,8486403092793753395252),(1190,136349240836228),(1192,8052963392049551181626759792738308),(1194,12080873597),(1200,1585335794821480477),(1239,12618036868861838114889),(1240,139104865722396),(1241,1139548161323139125),(1242,124258908332187),(1243,1950092727203282982),(1244,2892057),(1245,3579091739243838603272),(1246,828761848849604741),(1247,9187334333803909259399),(1248,1878056574447427625),(1249,1720444885033271358),(1250,70126147096801536703266948),(1251,1720444882952806462),(1252,136904768397465),(1253,1265563178176659478),(1254,3468379737509561810952),(1255,1148536116574019782),(1256,3383639),(1257,2810185),(1258,3383607),(1259,1765480330611507246),(1260,2287643992258225815572),(1261,4612235516962065334364),(1262,4612235513113774637133),(1263,3449113),(1264,131401304367238),(1265,1071984270166614182),(1266,1153061708313116883),(1267,1153045214564942031),(1268,2810137),(1269,1265563178176757782),(1270,1265555480655724552),(1271,12655038443398636167190),(1272,1013432525396541492),(1273,1540282755446104086),(1274,8154131970256722403336),(1275,16846127252),(1276,1153060608667254932),(1277,1396149973036736534),(1278,140754603188429),(1279,17114521753),(1280,3383679),(1281,815239504021577868),(1282,1013428127551529110),(1283,115462211010693),(1284,115462211281029),(1285,136904768397481),(1286,1612349146651205702),(1287,120960373399705),(1288,14430011540),(1289,140754603188444),(1290,3579091739247999860758),(1291,4686022494356415168604),(1292,210562987049040),(1293,101715093651496),(1294,175926021529617),(1295,140204713124072),(1296,17114521750),(1297,2941271),(1298,7674638256168252850309),(1299,9408902454662783434928),(1300,3579091739247999860806),(1301,3514721),(1302,436899746759032880),(1303,1040449725517078678),(1304,123709488251030),(1305,1720444884026638419),(1306,120960373596361),(1307,140754603188460),(1308,122060220735623),(1309,140202162593927),(1310,1720444884831944759),(1311,3137857),(1312,140204712927452),(1313,140754200109240),(1314,84122639171612),(1315,120960038019220),(1316,1337624621243465764),(1317,1153045214430568608),(1318,136902687924377),(1319,136349710721076),(1320,140754468774108),(1321,1134991228737126452),(1322,1143998427991883828),(1323,2150158270771006118241827568320546),(1324,1148549309102653602),(1325,12349513875),(1326,896315842521899142),(1327,7933005284632488460420),(1328,14765711508),(1329,17114800360),(1330,1603336997244919844),(1331,707149264204234888),(1332,139102315061396),(1333,140753260757118),(1334,101167352160404),(1335,1044947826982305928),(1336,1053947328648847525),(1337,3416373),(1338,140754468700365),(1339,140754468577437),(1340,118211594494087),(1341,1153058409375244457),(1342,1139548159779528865),(1343,140754468700269),(1344,1153060607929073817),(1345,123709488152726),(1346,3383655),(1347,2941285),(1348,1720444883154198590),(1349,950360688727212182),(1350,1400689310483333182),(1351,9445872500154973159629),(1352,17114833121),(1353,101167217918109),(1354,1261048030589820950),(1355,115465033918152339079282710),(1356,1148554809681100897),(1357,9445804950005766004901),(1358,1144034165945630846),(1359,138551888150600),(1360,1148555359906676919),(1361,1860016886029533206),(1362,1261037034399662085),(1363,1017935026519163058),(1364,136904768413849),(1365,112713432014996),(1366,10920927384338228887560),(1367,905307647808536721),(1368,14899929238),(1369,71939646587759314225987749),(1370,85772108537880),(1371,15101255830),(1372,1121498015665127448),(1373,14765162565),(1374,136904768299161),(1375,1396185707164614694),(1376,3137895),(1377,2629929),(1378,9371954918370892693659),(1379,9482765988851342524564),(1380,1044961022799585444),(1381,1017933926738911410),(1382,138548666081304),(1383,3579091732649990455304),(1384,2576140874392781259207890914787391),(1385,89464237222577360865640473),(1386,9187523483888545759384),(1387,3137879),(1388,101717107744835),(1389,3579082725450735730696),(1390,3579091732649990471688),(1391,1153061709319880926),(1392,38387896201690914952200230),(1393,5608458756888971116553),(1394,9445872497403442266260),(1395,1121496924677243028),(1396,3449129),(1397,9371909852130196578344),(1398,1148548761762906291),(1399,1603349094557589540),(1400,3579082725450735714312),(1401,12618144956902162448454),(1402,139102919516317),(1403,9335097462319832735940),(1404,175930383720496),(1405,1396149973036736550),(1406,13134536697924198768681),(1407,4686022487209388245054),(1408,76774980719648480066453646),(1409,26297162157928486757777430),(1410,10920927384338698674214),(1411,1153061707440685263),(1412,1396185707164639270),(1413,4686022485557503213606),(1414,70126220951332925597876358),(1415,1387199398496583700),(1416,77380034150470326601253037),(1417,188572754493532),(1418,950367834143244420),(1419,633901471222454571343560704204),(1420,833265998501306502),(1421,1148555905367113890),(1422,28412966809694825110355993),(1423,62870636653085369849487502),(1424,12416393283),(1425,3514697),(1426,24181209932205710035435528),(1427,138550545973300),(1428,14647012050793696116740),(1429,228700096462856),(1430,633901471222454571343560442028),(1431,8191210155471317213334),(1432,1261030437330010129),(1433,12101392913613734617113),(1434,7748194942241065255946334895439906),(1435,1071986469256953937),(1436,936844940499099788),(1437,101167352160420),(1438,136904701313193),(1439,16644276349),(1440,1396170314471628838),(1441,139104060407995),(1442,14610298737421724516418),(1443,141303955308668),(1444,1148538865957093533),(1445,153940822007828),(1446,2924873),(1447,7674638254518985392264),(1448,12349513891),(1449,136901480063109),(1450,196264503443464),(1451,2695449),(1452,66497598529826549673279620),(1453,1130504673687797908),(1454,1860056471401062438),(1455,154487894032464),(1456,8117288054694178070661),(1457,136901480063140),(1458,18858098736),(1459,756683907134595081),(1460,154487894016080),(1461,3579082725447514095624),(1462,29319144656548039114235912),(1463,9335097462319832473764),(1464,1720444882952634419),(1465,118211593429015),(1466,2287643984011888607240),(1467,125907571515539),(1468,1540314091997552710),(1469,1261038134985170951),(1470,2629913),(1471,279249566853939220),(1472,4685909894469455069254),(1473,1153061709319880894),(1474,1955580071587468181512),(1475,1261048029516038149),(1476,14429167637),(1477,153940822007830),(1478,990878239617589388),(1479,990887036314615953),(1480,139648446742581),(1481,9187505470039859232936),(1482,136904768413877),(1483,138550679355445),(1484,1071983720075149383),(1485,138548935098421),(1486,226505905651804),(1487,990879889489035411),(1488,1044961022799282309),(1489,92369446740008),(1490,137454121574547),(1491,141303955308597),(1492,1540278906014556182),(1493,3579091736498750930966),(1494,180871340670984),(1495,7674624745369370738828),(1496,125908846542981),(1497,139098758217875),(1498,136904767946876),(1499,7748434238013413949587),(1500,945853788819996819),(1501,990912325283455124),(1502,163279154610184),(1503,7674638264415596716168),(1504,136904768757944),(1505,136904701649080),(1506,1121523316177813670),(1507,123709488226502),(1508,118210788769939),(1509,519972560299795235629690440237427221430306),(1510,14430027926),(1511,1117010917370028164),(1512,900799093062967305),(1513,136904567234744),(1514,2576140873485644109582156943425570),(1515,896317493198864519),(1516,8117346605888185802900),(1517,1148544913740587177),(1518,886468435086361993005006110758),(1519,1544774809060671496),(1520,1071984270167023782),(1521,136904701452472),(1522,6789217058628868055173),(1523,12617996332615759978518),(1524,828761849185206425),(1525,9445746396615486808224),(1526,136904970149960),(1527,140754468946093),(1528,140754468946029),(1529,9408970018003512787175),(1530,1153045214564835488),(1531,1153045214095081632),(1532,1153045214095073440),(1533,9445746390018416705693),(1534,1040455769877504071),(1535,828762948695810071),(1536,828750302635278469),(1537,115458654150789),(1538,120956212289669),(1539,136904701681848),(1540,140754200355000),(1541,101167217918105),(1542,828761848245624985),(1543,8781474434586324025489),(1544,77380587633866126401061026),(1545,140754468831457),(1546,1603389776018030628),(1547,140754468946149),(1548,1044962122310688903),(1549,115461875736729),(1550,1153061708313157822),(1551,1022418282630906004),(1552,118210654806169),(1553,1013430327111630998),(1554,1148541614467629206),(1555,12101424440460393652241),(1556,8191210148874247389329),(1557,544758600627463339923745218568),(1558,16846127300),(1559,1612349146651205670),(1560,1148541614467727510),(1561,77681785940469776760602760),(1562,8301827554674377588872),(1563,8117310574342186369157),(1564,13208332683068834390054),(1565,139104932896952),(1566,12101519016052702380037),(1567,1044961022799618249),(1568,1071984270167023814),(1569,828762947488784532),(1570,1720444885033402430),(1571,100066028134454),(1572,138550680191030),(1573,9445881505702812680354),(1574,126454307201126),(1575,138553901416550),(1576,109961632784456),(1577,1148538315932844230),(1578,140200014946457),(1579,77380661348783180349800610),(1580,77380661348778229326250146),(1581,125355601207437),(1582,136904298799288),(1583,136902688039081),(1584,139104932864184),(1585,140754468831389),(1586,140754468946077),(1587,17181909223),(1588,101167217918085),(1589,5030602148861126955396268651905172),(1590,1121495824964198548),(1591,15385147566807594008612),(1592,17614360195764927671581866039235985412),(1593,1153061709319749822),(1594,77380587534779237883355304),(1595,119988322814686348131360772),(1596,139104060407987),(1597,138003139313814),(1598,1261023840260128773),(1599,13208364209366676987945),(1600,1126004372998103197),(1601,616564870247980526487073112232),(1602,162730942472227),(1603,118209647976595),(1604,31133566403654604560826376),(1605,3579091732646768836616),(1606,4686035998008270356542),(1607,1585336894333083677),(1608,1396149973036482579),(1609,1396149973036507155),(1610,10920936392636995239944),(1611,1396161518378606614),(1612,9408961004756541432034),(1613,13208332683068297371689),(1614,140754468700347),(1615,887303695062114436),(1616,1026932878649893029),(1617,120960373399709),(1618,139102315258013),(1619,1720506457818873950),(1620,13208332681418425950249),(1621,16980582601),(1622,1040449725382860936),(1623,116010826244244),(1624,77380661366798129219485894),(1625,136354073288905),(1626,16711999672),(1627,136904701305013),(1628,9445881522749270073549),(1629,1148536116574019785),(1630,139102315454665),(1631,120960373399685),(1632,136354408882380),(1633,1117010919182401686),(1634,1002751380351690879196421210116),(1635,14094708658021262041135),(1636,1040449725516660871),(1637,127008023134343),(1638,195728371449891),(1639,70730204155725630730969234),(1640,1026936177184374916),(1641,13023973324872827199510),(1642,14765670421),(1643,68916889231292180219560093),(1644,623989487800123315645347627144),(1645,120960708944029),(1646,118211393142934),(1647,70730573144651400432124101),(1648,136353871487108),(1649,1720444884831576111),(1650,1720444882952527919),(1651,153941627314184),(1652,140754468774075),(1653,10920657160112907026437),(1654,118211594469559),(1655,37480722203630075017445425),(1656,307042075775525141743355133986),(1657,2941239),(1658,1076488417469587590),(1659,905331838540906661),(1660,210015244607582),(1661,188188649182078803550041849860),(1662,22972247214591635890520070),(1663,140204713033950),(1664,1153061709319749815),(1665,14899929271),(1666,70730573144653599589597332),(1667,6789226075723727536263),(1668,195720251220004),(1669,1396146124343336982),(1670,15385134053259932745778),(1671,162730472661000),(1672,1585320401457192977),(1673,1612345298024325127),(1674,1612345298225864751),(1675,99515802632220),(1676,1459210814321369092),(1677,1603340847884836932),(1678,10920801276951391404057),(1679,980480551227314684194674253890),(1680,9445881505701806047394),(1681,122408425186410819356295234),(1682,968378385771675814),(1683,13134536697925876686916),(1684,1612345298225651719),(1685,120960709066900),(1686,120960708673605),(1687,12101424440460527869977),(1688,14094897809210108289103),(1689,12101501004952929615880),(1690,163423802475829896913564516356),(1691,108312969494662),(1692,1261048030589820948),(1693,140204444491960),(1694,8634103167071704154212),(1695,1148555359436914878),(1696,119688342092277903713206338),(1697,127008023060630),(1698,1044945627757289608),(1699,1771072098453726330888),(1700,1148545463832068262),(1701,14094897809208564785231),(1702,990910128676315293),(1703,1720480069539807326),(1704,1783486482179801134),(1705,14093884496543492988990),(1706,1720444884026376251),(1707,120960708747417),(1708,1153061709319749839),(1709,579421832775745762476176982148),(1710,564555368375268550273622294676),(1711,17114800329),(1712,7932996257091530309764),(1713,118210990350469),(1714,932341890627543180),(1715,127008023109777),(1716,17114833116),(1717,855784546460033047),(1718,118211594543305),(1719,1837529677708247086),(1720,1044945627757289607),(1721,14905446625006944854050),(1722,1044962122311065775),(1723,17114833069),(1724,828750302635278483),(1725,136350247657488),(1726,8560226109437932347527),(1727,74961075566961964667256977),(1728,15436906723),(1729,1044949476249747589),(1730,572008833413939222),(1731,1589797059492626440),(1732,115461875736723),(1733,3800308532600855928840),(1734,17181909193),(1735,1144052860663341242),(1736,968389929234120836),(1737,9371914346387263750270),(1738,1720444885033402462),(1739,5192928284125823929379300795080908),(1740,8117490718327281189009),(1741,140754603163823),(1742,1035950524204638342),(1743,756688860172288040),(1744,1139548160517742812),(1745,139103322013844),(1746,1153060609606852828),(1747,107764287692953),(1748,633902378359536630985406341254),(1749,15101255833),(1750,31133418946813199999639560),(1751,968375087236587655),(1752,9297915671219567656989),(1753,1540298698834763798),(1754,1148518522240155798),(1755,1603411766250586180),(1756,6789122479188067098757),(1757,140204444549304),(1758,63778253305456582278062212),(1759,532377691032703409197431726088),(1760,8486470663288422318214),(1761,8486470657787508711558),(1762,828750302635163783),(1763,101165338599559),(1764,8153897781426362400790),(1765,1049447026616762533),(1766,828750302635262087),(1767,62870636653085369849487496),(1768,120960977502356),(1769,1044961022799421613),(1770,9187550532977523703905),(1771,1062977070912282788),(1772,140754200338616),(1773,140204444524728),(1774,55616491367525793297211525),(1775,1121526065091354820),(1776,824251100920053800),(1777,8117472710526579810452),(1778,140204713124060),(1779,1035923583082487959),(1780,1121527164602982497),(1781,3813571724292565617873350145786860462323998724),(1782,33249260510085932839911446),(1783,1544791303614152742),(1784,3854113441943198152675309963108422),(1785,8560329699926614810820),(1786,14765670469),(1787,14765711556),(1788,125908847050953),(1789,1616862093402554430),(1790,118210789040263),(1791,1603340847884836900),(1792,563003285842878486),(1793,1153045214564786336),(1794,170428463505443),(1795,12617964804669589348377),(1796,1616862088905768998),(1797,1126026915805282482),(1798,14765670533),(1799,9187528000683587739782),(1800,887310293809660038),(1801,1396185707164639254),(1802,140754468757724),(1803,139103590686940),(1804,12655038445049581330454),(1805,1391667816771911716),(1806,140204712960220),(1807,140204713124024),(1808,84122639843395),(1809,1153061707239112879),(1810,1153045214564942025),(1811,120959769223301),(1812,10469531701),(1813,9445746397716004733073),(1814,8781695141208057831625),(1815,9408884439714182586569),(1816,8301967182757513920662),(1817,1153061709118496990),(1818,9445881514501254799550),(1819,1153061707440578750),(1820,1148519072331612326),(1821,1720444885033271351),(1822,1914069978505052168),(1823,1603336997177827369),(1824,17114800312),(1826,1720444884832075831),(1827,125908175888532),(1828,1153061708313141438),(1829,8560329699926145007752),(1830,140754602811582),(1831,139105000063133),(1832,1724939137335443526),(1833,16711950520),(1834,13245091046183726817305),(1835,215426352508498191853126230041),(1836,968389378673025159),(1837,4685968444013859700798),(1838,140754200355045),(1839,38387195238940657773371433),(1841,123708817047700),(1842,140204444549345),(1843,17181909221),(1844,7563957791726800871560),(1845,968389381894496391),(1846,122060220784775),(1847,14899929223),(1849,999917328870719623),(1850,16712007905),(1852,1139538264443338916),(1853,71637304344289428509073540),(1854,1153045214564941981),(1855,1153045214430625887),(1856,1153045214430625999),(1857,1139541011276013700),(1859,16711950537),(1860,1261048029516054545),(1862,139102315061401),(1863,139102650605721),(1864,1044948926493917320),(1865,8560329692229227577479),(1866,138003609215111),(1867,123709488177287),(1868,125908846977172),(1869,1031445274437263513),(1870,9445881507354093740240),(1871,14765162643),(1872,1013430876397756576),(1874,1153061706366836926)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2733144,get4 s2733144 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2733144 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdd43da82df1be1 0x1be44a789c30d3a 0x1f0c3e4883b0d2a 0x39044a9853f15e6) (w 0xc1d183a1073e 0x390e37c86929be3 0x252c6f88cb51281 0x388256cc00315b2)) (q (w 0xc25a84cb1b5e 0x2b6656c89351642 0x52c0ec81191201 0x31844a7836906de) (w 0xc19d8ad91272 0x2b6602f8e208233 0xcaa6d7c523098d 0x4644a54df1847a))) (q (q (w 0xcc01d81848233 0x388425c81b09cc3 0x179412383c90736 0xe7c10f85bf1282) (w 0x39c608c80030746 0x29b273bc5f90d2d 0xda41b78901148a 0x1a5a742cb210006)) (q (w 0x146c4a34e8b8bd6 0x139426481b108e6 0x3a144a784b509c6 0x3a347148900928f) (w 0x253c001868b05da 0x301c4a04e299d0a 0x1f1c3fe85bf1ce2 0xe8c1d0839f15e6)))) (q (q (q (w 0x87c001833b0d2e 0x139456c89469ce3 0x39847388935096a 0x254c63089390232) (w 0xcec742894f1c3e 0xcaa4a3c0031296 0x252c19d89471c52 0x2c8473b49478006)) (q (w 0x1ec4264ad99296 0x1fcc591840503ae 0x240456c88e71c7e 0x2c844a58ae70312) (w 0xcc1df893d1262 0x22ec69b8e21078e 0xe7c4a3814f028a 0x464001839d1172))) (q (q (w 0x5162ef8e428233 0x8ca0a7c5551ab1 0xa6410c484d8e96 0x64e0c980f89177) (w 0x87c3178aed1b69 0x10624a3c5bf0b76 0x125c6cb4ad9811e 0xc6a576c6f7084a)) (q (w 0xe2c6404b2193e6 0xb4c1438c819636 0xfc46c84d5985b2 0xfe26c8c4e709c6) (w 0x105c210847500aa 0x387e01e82189b2f 0x8ba710c6f914a1 0x8be2dd85bf0556))))) (q (q (q (q (w 0x204a5a1cb43050d 0x21fc00780150032 0x12e408a87149c53 0xd561aa81989c7f) (w 0x39c6248849b0029 0xc62742c3891705 0x27444ea813713e6 0x314e25d8c529d47)) (q (w 0x71a753c14914cd 0x159c639835586aa 0x18ac2d84ea9885e 0x28d62908a348c57) (w 0x2a5a1edc45f07b5 0x22b2755c37d0a7e 0xdc44434ead86d2 0x60c53681d1115a))) (q (q (w 0x2ac44604eaf8676 0xdf457085370a7e 0x7b40f58eaf1162 0x1be446d4eaf8d3a) (w 0x221a757c0fb1d5e 0x60c46d836f03a2 0xd047564eb181f6 0x237c37688db1d62)) (q (w 0x1bfc4624eaf9d5e 0x2c2c4584eaf9d5e 0x534460853f0296 0x236c46288df0d3a) (w 0x7ac37c86ff0de6 0xdbc4434eb183da 0x3abe7588eae9d67 0xf4461c8a2309b1)))) (q (q (q (w 0x3ad62fb86969d63 0x3ec5364eb7866a 0x1cf475dc16f1d73 0x22a403e825d0eb2) (w 0xcd40f481eb0bf2 0xcd41768a929d7b 0x390a759c8db1d66 0x22f275ec3351d7a)) (q (w 0x21947598ebd1d6e 0xcd417683090242 0x3ade19a86949d67 0x7bc0f583d10b7d) (w 0x12b41d68c1a9d7b 0x7b43f687b50b3a 0x347275fc1ef03d2 0x235a68ec1e903d6))) (q (q (w 0x30542664eb39d66 0x2f861218be0982b 0x3b0625481e301c1 0x5ba519ca3309a9) (w 0x17dc45e4ec380ee 0xc2a763cebd1d8b 0x318446b4ec98d16 0x237c2ac8a809d97)) (q (w 0x7ac3a889d5157e 0x640f34a8183da 0x115c27a800f002a 0x38c2c4858b08f6) (w 0x210c0f184a91d82 0x321403182c30596 0x1bf44688a811a1e 0x22c4765833d1152)))))) (q (q (q (q (q (w 0x1bec46b41e39d66 0x235a19ec8d70d22 0x381219ec33d0bee 0x237c2ac828306ea) (w 0x275446b81ed157e 0x22f403e825d0ea2 0x21940f481eb067a 0x78e75988b103c6)) (q (w 0x318219ec1370635 0x235c0f188a9067e 0x2a0619f869483c7 0x974760c07d1d89) (w 0xc6c3c187051d8b 0x7a40f681eb026e 0x22c43488a811152 0x6844324ecb9d66))) (q (q (w 0xaa765cecb1d9b 0x1a541a088650bd6 0x2a0445486911d96 0x391a0f1c1e3118a) (w 0x1a1c5644a81896a 0x3b3e31d8b829d97 0x235a0f1c1e311ad 0x39d20f1c1e30df2)) (q (w 0xf2c6124ed18bbe 0x2afc2df812d11be 0x7ac4ea8a850636 0x3b12769c1ef03da) (w 0x1bfc3488ed30ea2 0x7a40f58ed1119a 0xcfc4548eb31162 0x22f2762c34110ca)))) (q (q (q (w 0x18c03e83cb1a8a 0x1ff4421825d0b7e 0x1ccc3c182cb0e0a 0x1a4437988df157e) (w 0x7bc0f481ed03d6 0x13440f182530bd6 0xd044328ec5118a 0x3acc458833f1152)) (q (w 0xdf43c086d08e67 0x7b40f5869d157e 0x78c46d8eb31162 0x210c31d88de9087) (w 0x1ccc4668de90c5e 0x219476288c504a6 0x78c19f83411152 0x17cc34b425389a2))) (q (q (w 0x1bac34184e88e67 0x35161298e409087 0x23240158ebf10c9 0x1a5c2fc85eb1152) (w 0x237c34e825309a2 0x2afc3bf81e311b6 0x3acc4588d4511be 0x23126a2c1eb03da)) (q (w 0x94e1298d451ca6 0x7ac69d8abf11bd 0x351675988b103da 0x1a5c2ef8ec71199) (w 0x23046a287830ffa 0x3b046874d4584a6 0xc6c3c187051cea 0xd044548865026e))))) (q (q (q (q (w 0x7b40f58d45067e 0x94c4608eb31162 0x1bcc09b8ecc9a1f 0x1c743c388df0636) (w 0x233475e83d11002 0x22c40f681eb0bbe 0x23142fb88bd1d66 0x1c7612988c11a1e)) (q (w 0xcf60f681eb0679 0x351634e853f0d9d 0x237c34e853f1615 0x22c40f681eb14c6) (w 0x1c7412988c11d66 0x78c46d8d0f118a 0x123456e41e391ae 0x1c76246857684a7))) (q (q (w 0x173c462c47507e9 0x343e0f18eac9617 0x1a5a64cc63b1931 0x120420b4ead8672) (w 0x1bec3484eb38796 0x3afe29888869d7b 0x2c7629f83d11639 0x393c760c6830999)) (q (w 0x2bca762c8870a62 0xf6446d4ec78796 0xcec12a4ecd9a1e 0x3b5668788db1da7) (w 0x30e276bc5eb1d99 0x22f44668d1d0fee 0x3b5c46485f70bbe 0x3b544328ecd03d6)))) (q (q (q (w 0x18441d68ec49a3b 0x33342ce80fb0206 0x1fe438f87ed0602 0x23244668c391002) (w 0x17f42f985e7117a 0x7bc0f481ed03d6 0x343c46d81e3115a 0x3afc3644ccd9d9a)) (q (w 0x166c18086110206 0x333468e88a89d7f 0x1a5268eced510ca 0x200438f83011d5e) (w 0x23344328c390686 0x179c66688bd1192 0x7b40f585fd0be6 0x3b340f188ad03d2))) (q (q (w 0x38141cb8c84999b 0x347445887870eb6 0x1b0a642cccd1152 0x343c46d86f90d06) (w 0x32143fa859b0c22 0x237a666c1e903de 0x1a5458481791d52 0x4b437c81e3115a)) (q (w 0x3140f681eb0636 0x79c3b9801513aa 0x43c296851b0602 0x132c26380fb023e) (w 0x16741d68ccd1d1a 0x23440f68c850fea 0x347445881ef03d2 0x78c4568d0f11b6))))))) (q (q (q (q (q (q (w 0x29cc3f68ebe83cf 0x79c432833d0efe 0x22b40f781e903da 0x347445886f903c6) (w 0x23220f3cd0f11b6 0x162a0f3c1e71dae 0x1a843da433d88da 0x219621e85128f6b)) (q (w 0x34c422f867515e5 0xd76179835c9163 0x28ca0f3c1e711ad 0x3022468c4d917fa) (w 0x177c64c48df8de6 0x1be41b488da97fb 0x16fa604c1e3115a 0x1fc412e859d07fe))) (q (q (w 0x1dcc3bb8a850e0a 0x7ae0f781e903d6 0xd9c07d8a69110d 0x7ac1b4830111b6) (w 0x177c46488bd119a 0x302434885eb0bee 0x78c45681e903da 0x78e0f388c1096a)) (q (w 0x78c45485f91d99 0x79e31186c883c7 0x7a631084a10ce1 0x2cda0f5c4b5103d) (w 0x78c46b41ed8c5e 0x46608c886e83c7 0x3b3a0f7c335137d 0x1bdc583486f8dde)))) (q (q (q (w 0x208e28d8822910f 0x32e2454c0111b85 0x10c457648ad8d4e 0x23060908b58917b) (w 0x292464c42519b1 0x2a051c0a30012 0x1bb4456400b8972 0x23e404d885c814b)) (q (w 0x23e4044894c8137 0x23360738bc8915b 0x331246bc58f15f9 0x333a46dc1e30202) (w 0x49c49b49bf8032 0x2b8c43949378a62 0x344c3bd4ae397a2 0xc04152834f01ca))) (q (q (w 0x1c7c57d831b04b6 0x89c17087870eb6 0xa3412d42a583c6 0xa96113875b054a) (w 0x3454157894304b5 0x1c3a1a7cc7f044e 0xc6c0138d1301ca 0x1fb44ea83010b3a)) (q (w 0xb843a9875114e6 0x7f42c783110006 0xc023bdc1e3044e 0xb8438f82a5003e) (w 0xed2152c3110006 0x166c01183ff088a 0x97415287f50b3a 0x16fc3b2879d0ef6))))) (q (q (q (q (w 0xb841a7858f044e 0x78c63f860303fa 0x1a9425987b8869f 0x2d143cc83b48967) (w 0x33ea3bdc4450d4b 0xa3c1a7877b0966 0x16742cd83ff088a 0xc4400182a50fea)) (q (w 0x96c63f86031936 0x89c2df825d008e 0xc02152c1e30b1e 0x1a412e43ff8402) (w 0x1bdc71544b38452 0x1e6619c86928ef7 0x1a323cec5f91c85 0x114436447b99b02))) (q (q (w 0x27544e88b209287 0x27a64f48e0695db 0xf44258813109ad 0x2c862fc8798960f) (w 0x1db259bce1b0601 0x160f182cd000a 0x16f21a8c351062d 0x169c1e4476d9682)) (q (w 0xf442dd4b41807a 0x5aa5e4c58f16b3 0x262c69e4c09826e 0x5b40728cfc990b) (w 0x135264cc1e302de 0xf4426b4c9b8262 0x30e4679831a9973 0x333652e84c8998b)))) (q (q (q (w 0x7340e781d10331 0x4e4174831a999f 0x816145820499b3 0x3ac2145c11d1b71) (w 0x157c45b4cfb825a 0xfcc0304d0f8ace 0x347615f86451a2b 0xb0269ec6490dd5)) (q (w 0xcf42c24db98c5e 0x370e3768ade867b 0x381625085290b0d 0x1b3a56cc3bf15b1) (w 0x295a70dc6a10a86 0x38ae0f185430a8a 0x15c2754c6870999 0x2cd2757c575087a))) (q (q (w 0x78c5ea4b3583c6 0x31c60f18c7097ab 0x1c1a381c1e30e05 0x78c389470783c6) (w 0x2ca60f18b288e27 0x1d92387c1e30e1d 0x78c3b3476583c6 0x1d860f187608ecf)) (q (w 0x1c62386c1e30e19 0x78c13b471983c6 0x25460f1895084ef 0x2f2a398c1e30e61) (w 0x78c52b4bcb83c6 0xbae0f182ea94af 0x33f26b9c1e31ae5 0x78c0034cfd83c6)))))) (q (q (q (q (q (w 0x34d60f18d34800f 0x31da678c1e319e1 0x78c4294c7783c6 0x78e0f18dea90a7) (w 0x3ab26f5c48314ad 0x1be45904ebf8be6 0x3b161df841c9643 0x8c2766ceaf0845)) (q (w 0x1f4a767c70f0e9a 0x21964328ed58ec6 0xf4c31b8b291015 0x202e4d78af308ce) (w 0x23b276bc5e71d59 0x217a76cc96b03fa 0x19aa76dc965091a 0xa4c3354edd8c9e))) (q (q (w 0x14fc36a4edf8536 0x3c00a88169dc3 0x108a771c97f0032 0x146c7144ee58e26) (w 0xc6c33d85bc9dcf 0x55c2714ee9950a 0x113c4a144bd897a 0x3bae0fe83009287)) (q (w 0x1b02776c44b0831 0xa740d74eef8d0a 0x4f6383813c9de3 0x2cea13bc2770709) (w 0xfc42e843858662 0x14e45a24ef3847e 0x47c2674ef58a7a 0x4a42664ef7877e)))) (q (q (q (w 0x3bee10f8b989df3 0x3bf617081370631 0x3bfe304860f0d85 0x173a780c05507e9) (w 0x38446d34f038bae 0x369e0908dcd0612 0x3c162e7805f0b99 0x268a739c3f11ce5)) (q (w 0x39c0c44eff9dfe 0x89c57d4f07830e 0x4e409d8ee49e13 0x61c0a8878c9e17) (w 0x12d4281478d9e0e 0x19ec5ac45039cde 0x62408f878c9e0f 0x43c0a381828f1b))) (q (q (w 0xe04148834e9e1b 0x1d4454289d51e12 0x7f43a987ed0b36 0x379c1944f0f8b1e) (w 0x5741964de7864e 0x3c3c12d4f119252 0x3c4e09b84d89e1f 0x2de619783cb16f1)) (q (w 0x393c4504f158baa 0x19f470348a19346 0x37547714f178636 0x16b470f85aa9e33) (w 0x1834304827d1c3f 0x3c7609c84d49e37 0x4402e8059199d 0x3c7e02d8248999f))))) (q (q (q (q (w 0x25fc37f84a90ccd 0x1834304860b1baa 0x160e29285829e43 0x3c8e01d80e9074d) (w 0x361629f81371b09 0x3c9629f8e1909b1 0x60408b810d074d 0x3c844cf4f2783ba)) (q (w 0xb76140827d05ba 0x3c86176833317d1 0xcce17683331815 0x267a77fc3691dfd) (w 0x381a16ec2dd0bbe 0xd9c4504c97992e 0x2286304860f06d2 0x179c2e782670d2d))) (q (q (w 0xb74306860b133e 0xb7625a8dae84cf 0x3ca629184b51c19 0x80a795c37b14ad) (w 0xd943b34f2d804a 0x271c4d74f2f86be 0x2442798c9d11402 0x267c50588a19142)) (q (w 0x3cce25a89709417 0x1a3437f897f1b0a 0x36140154f358d22 0xd1434886ff12fe) (w 0x23dc18882c310fe 0x89c0fe8f0e9e6f 0x3ce604c841e9e1f 0x244434b83411e6d)))) (q (q (q (w 0x2654161898b1e1e 0x21fa79bc8f704ce 0x1a5c18183411e6a 0x183c79b85ad1e36) (w 0x3c6e161860d0c12 0x3cd617182e518e1 0x244437c83691345 0x3c6c49483350d22)) (q (w 0x1c42505ca0b0d2e 0x14fc6d64f1b80fa 0x3cee1b68a569e6f 0x18cc3b04f3d86c6) (w 0x282e505899e9e7f 0x25c25eec3d117b9 0x24a41138bdd0aca 0x274413389950a6e))) (q (q (w 0x298c4cf4f41950a 0x3d02505ca0b134e 0xb0c1cc878f0722 0x183c37286e306ea) (w 0x2fb44cf4f418c16 0x267a7a0ca0b1e82 0x282c7a088f70bf2 0x3d0e09384ce9e83)) (q (w 0x3d0650586631e81 0x1b8a1a9c353062d 0xcd44504f458ab2 0x228650586630d2a) (w 0x3c6c48881a110fd 0x24a4113837d1e1e 0x99c4ca82c31142 0x262c5f6866311ee)))))))) (q (q (q (q (q (q (q (w 0x3d044d38a0b0bd6 0x3c42133ca0b0bf2 0x982450c37506fa 0x99c4cf4a0b80fa) (w 0x92c02f8dfc84cf 0x17c735424b849a 0x27445428bdc9cd7 0x3c4602f83f697bb)) (q (w 0x16b27a0c33b0d29 0x3d127a3c60d0c12 0x1b527a2c60b0c1e 0xdf470c89f31206) (w 0x24427a4c53f026e 0x1a5c1a08f4b86d2 0x1d327a6c3d91346 0x2b823a6c22f0e1e))) (q (q (w 0x386479289f30b72 0x4dc1be8f490a7e 0x24a447b802b1e9f 0x3d3443f8335067e) (w 0xf644d1869d0d2e 0x18343058dd5132a 0x2f527a8ca63134e 0x3d447a54f538a12)) (q (w 0x3d461ec89a30b2a 0x24a43468f4f1e65 0x21fc30783350606 0x268c34e86971e9a) (w 0x182c6ea899507b2 0x3d1c3068a63134e 0x268c7a58f511316 0x1bfc4bf460d87b2)))) (q (q (q (w 0x1322306c6910c1a 0x1ebc3ff460f8d16 0x26bc33c8b588f5f 0x351441b87c50ff6) (w 0x46c29a4f338a7e 0x23da7a3c4c70996 0x24427a6c60d0bf2 0x94413e83691726)) (q (w 0x268c30685eb1e9a 0x397c49486950df2 0x26545f68f4d07a2 0x269c37f897f0bbe) (w 0x9f630686950de6 0x25fc7a6802b1e95 0x1a5437c89a30dfe 0x2e4e13e860d0bd6))) (q (q (w 0xfdc5eb8395199d 0x53427184e70d16 0x10c414282810a6e 0xcb44944285886a) (w 0x16fc3c68227037a 0x1fec1e583f700aa 0x1b4c0a6883709ca 0x12d412585031142)) (q (w 0x25c45c9887f050a 0x269c4d1869d04fa 0x163c34a86f30df2 0x17ac2fb89951316) (w 0x183421882810bbe 0x3d12125cf4d04a2 0x27cc481427d8dea 0x4dc140ce3b13de))))) (q (q (q (q (w 0x24421cac37d050b 0xf4401584359dfe 0x17ac535853715ba 0x19b424085df132a) (w 0x92c34782670c12 0x23dc5f6807d0c16 0x25fa3c6c60d0bf2 0x9f64d3878d04fa)) (q (w 0x21fc3c6c3410869 0x1834125868f04fa 0x12d429b8dbe84fb 0xac1a2815d0a06) (w 0x17dc2188f3712e2 0x1a3c305866d0902 0x1f413386090496 0x177c4ca85eb10fe))) (q (q (w 0x18345f685f911ee 0xdf46c5443184fa 0x24a419a84349143 0x12a442d82cb1142) (w 0x265403e843112fe 0x17e42ef866d11ee 0x99c304860b17da 0x9f4306824b0d1e)) (q (w 0x1641fb426790fe 0x1a3c3c6826684fb 0x214a125c60d0496 0x14fc789426781fe) (w 0x10d61ba8a888863 0x18262a086310d9d 0x34ba305c0271a69 0x149438b460d8796)))) (q (q (q (w 0x12bc2a184d28e2f 0xb24130478d87a2 0x54c5dc485b83f6 0x15da43fc4b905ea) (w 0x23de24384090886 0x121c1d78d270aed 0x1ac383876a9207 0x35523b5c2cd00e6)) (q (w 0x1c4387491186f2 0x1f4204492982de 0x25fe2588b2892e3 0x262e09881350e25) (w 0x3c5a4cac15d156d 0x268e09b8047008a 0x8c44d3c7190e91 0xdfc1bc876493e7))) (q (q (w 0x92e125899e94d7 0x2ec24cfc0330311 0x87c18e4b93824a 0x16f633985bc9773) (w 0x2ca2417c50d105d 0x1c9c0844bed8276 0x46c55741098e06 0x2abe02c81c68e4f)) (q (w 0x5ae034813502d5 0x2052667c13b0e25 0x119c6ca44ef89de 0x1dea40ac54509a6) (w 0x1bdc374477b8ab2 0x349e31d85590722 0x97413082a30465 0x362e026825c9aab)))))) (q (q (q (q (q (w 0x81612e820504bd 0x1d826dfc0870f9d 0x1a24197484d909a 0x3c4e12385d09dff) (w 0x3c5e34d8d4f0651 0x982675c01f19d5 0x3522012c01f004a 0x1d246aa4d498bc2)) (q (w 0x3cde35084229aab 0x31027a2c0bb00c1 0x16ca7a5c5d70c76 0x8ca7a6c61b0bda) (w 0xf341e884230e9e 0x2e615680b88e9f 0x972023c0471b15 0x11c26b80490086))) (q (q (w 0xd601a88ba808f 0x18ec78142ad8b62 0x1b420248bb8b22 0x89c2e04d8b87a6) (w 0x3c0e34085aa8b83 0x32427a8c5d70b55 0x18a410c4c918272 0x3d462c88f509eab)) (q (w 0x2072143c24b050d 0x92c596481d8496 0x2c5e1258b16965b 0x29c262bc24b18ad) (w 0x92c1c44a718496 0x31661258c588713 0x52007c24b001d 0x92c00c40158496)))) (q (q (q (w 0x246e125891a8033 0x3412608c24b1821 0x92c66f4d058496 0x356e1258d5a99bf) (w 0x3a12641c24b1905 0x92c6ac4e858496 0x39c61258e709ab3 0x26fa5a1c24b1685)) (q (w 0x39409e424b8496 0x50c3e740e58232 0x3d5e0078818937f 0x1f9a7acc37b0ec9) (w 0x303a7adc00f0032 0x3d7612182d30c7e 0x3c7afc0190f9d 0x3d8624d84911ce2))) (q (q (w 0x3c00c80151019 0x17a62f484169ec7 0x647abc0151ead 0x3d9e30f85ac9ecb) (w 0x1eea7b4c12d0305 0x31627b5c00f0032 0xe4c7114f6d9b36 0x1a9c6bb8f6c9c47)) (q (w 0x3dc61c982869edf 0x52406283550399 0xbbc52c86ea86ab 0x344c1174a598d0a) (w 0x344e055803e845f 0x3d7e00780151ebd 0x3dce1af83650ec9 0x16727b7c6ef1edd))))) (q (q (q (q (w 0xe4c69e4f758b1e 0x7440eb88409a7b 0x3dde0e8888a9083 0xa1a7bcc36314ad) (w 0xa1a7bdc2d105ae 0x6bc0d480ad031e 0xe1610783849efb 0x3dfe1c68387050d)) (q (w 0x6a7c0c4750dc5 0x6e0078019002a 0x178c31d82d70cd1 0x3dae00a8f6a9f07) (w 0x8c27adc0151eb5 0x56440b4f858552 0x125c2c34f8782a6 0x3dfc59782869f13))) (q (q (w 0xf445ef84d2965f 0x17bc30d8f0297bf 0x54c4a64f039b4a 0x2c2c2e84f8b82b2) (w 0x288e5118cb89617 0x2dba0d2c0b10349 0xb9c7154b6f8416 0x50c0a4894c85cf)) (q (w 0x3e3e31f85ce9f1b 0x381a640cc81050d 0x4dc0b44def9bde 0x3e4e1158a569f23) (w 0x16b27cac557116d 0x1f9a7cbc61b0bde 0x17e45e04f998286 0x2f7e29b8bde9783)))) (q (q (q (w 0xa1a7cdccf3185d 0x1bb453d4f9d8542 0x3e861ea8baa9f3f 0x627d1c1431031) (w 0x2aba294c5190a52 0x2d940b64aaf80ba 0x193632686ea96cb 0x101a4f6c9ed02d9)) (q (w 0x348462c4fa58f5a 0x1ff441d86d69a43 0x18c426987c70f92 0x16ca36bc3d50a8a) (w 0x3d5a7d3c61d0776 0xc62294c5190a52 0x1f1c3c387fd1e0e 0xdd43178cb90f96))) (q (q (w 0x26fa783c2831b86 0x11ac1fc49bf8292 0x174a7abc41d0842 0xf042d94fa98c5e) (w 0x3e627d5c5f50422 0x50c3ea4f998292 0x1dd40b44fad8292 0x30be6fd8c2e9f5f)) (q (w 0x22da5ebcbd7074d 0xe341974dfb892e 0x3ece250858a9f63 0x39f25e0c3431781) (w 0x6440d34e7d8ab2 0xf5c1ea8ee49f6b 0x3ea61e58fa89f6f 0x382010c0210809))))))) (q (q (q (q (q (q (w 0x1ed441a4fb98182 0x3eee3878a6a8f6b 0xb1c4164fbd80de 0x145c29388b69f7f) (w 0x3f0e1fa85d49f83 0x2e0a7acc3771eb1 0x26aa7e2c6490726 0x3f1e29b853f1a02)) (q (w 0x2d827e4c48d080d 0x3d6a5b0cf99022e 0x3e5a7e5c55f0ace 0x2a141524f9783e2) (w 0x1d563aa82609f9b 0x192c23c847d1601 0x309e2468c269f9f 0x3f462ef85eb130d))) (q (q (w 0x3f327e9c5eb1245 0x166c3fa87eb0eb6 0x3f36170858f03fa 0x1a9c372847918e5) (w 0x23164628b0c98e7 0x174a7eaca7f104d 0x31744824fd78c7a 0x13d445b4fd99212)) (q (w 0x16ac7aa85ae9fb7 0x3f76043894c9eab 0x3f7e1e082170b5d 0x2b827f0c05b0ba1) (w 0xf842e94fe38d36 0x3c00a87cc9fcb 0xf847eb4fe78032 0x3e0e3118f829faf)))) (q (q (q (w 0x2a7257bc3bb15ed 0xa1a7f4c63b0c7a 0x35d43648feb8c46 0x3fb636286810d56) (w 0x258a7f7c38b050d 0x2efa7f8c5df0bc2 0x24c7ee4ff385a6 0x38b631e8e2c9fbb)) (q (w 0xc027fac2b10cd1 0x190c7424ff796e2 0x3fd615c8ff49ff3 0xe243208fdb0dcd) (w 0x1b1431186211d0a 0x28de35388d9146e 0xa4c2d64e858dde 0x147c3634e1f9c3e))) (q (q (w 0x87c7d44fdb8d52 0x1b3c1bc8bd49f53 0xe2c7b84ffb8da6 0x3ff61e88e5e9ee3) (w 0x1a043558d75050d 0x40067bf81cc9fff 0x20726ebc5d71bad 0x12142ba481d9efe)) (q (w 0x33e44188d08a007 0x401e03b8d46a00b 0x310a804c70f1ee5 0xa8452b4c438676) (w 0x3f9a806c45d2017 0x29aa807c55f0ace 0x1a40b650118ee2 0x405603e8c8aa027))))) (q (q (q (q (w 0x1b1280bc55f1ec5 0x90c7d850198d36 0x19263248be0a037 0x3f0a80ec07f1299) (w 0xafe06380c3057e 0x3e6264fc037193d 0x17b47d34f998296 0x3f0e2f08fd69f4f)) (q (w 0x7a20a7c6f1029d 0x76c3bd41e98dfa 0x1c5e0ea87168de3 0x380a3bdc1f71f2d) (w 0x17847164f978dfe 0xa3e1478cf09c5b 0xd5209ec1190279 0x191c7e743558022))) (q (q (w 0x3ede1cf8fb699e3 0x347215fc2b7057d 0x1a1478b4d1d8c7e 0xa960fe82a49e2f) (w 0x2d823a7c3d30e9d 0x33e459a4b6183a6 0x183e3078308966b 0x29627e7c1270a62)) (q (w 0x10bc1aa4a5983ea 0xae615c8d1c86ab 0x2d823a7c39f0e9d 0xd045f14b618296) (w 0x302603e8c089a3b 0x379a7ebc5f71c85 0xcd4376838f0722 0x2d1c34a438f85da)))) (q (q (q (w 0x3f2e7e58f6c9bcf 0x62280fc38b1821 0x11ac2e6502183ba 0x1b243558feaa047) (w 0x1e40b74feb8d8a 0x409e0a2890ca04b 0x2f6c46a8ec71355 0x40a6342832e9d8f)) (q (w 0x3faa7cac54d1f29 0x21c20f502b9c46 0x34e669c88f8a05b 0x2cbe7bf8c29165d) (w 0x1862614ccf30b7d 0x407c4374807900e 0x3f1637786a71f8a 0x3fda551caa30e69))) (q (q (w 0x1e3c3c88a0114e6 0x407e1b388a29fef 0x4dc6f7867b1605 0x2d9603b8b649bdf) (w 0x1cfc0d78b311af5 0x135450a87cb0a0e 0x40be22981ae9af7 0x1904321843718b1)) (q (w 0x190e29b86ed15be 0x1a9c7b680a5201d 0x1932807cd770dda 0x6021c9c5670726) (w 0x3e545fa464d8116 0x3e52293c5271f82 0x149c2c585850942 0x3e542c3452783b2)))))) (q (q (q (q (q (w 0x1ff41a9458783aa 0xd4e3e587c70f0e 0xdf43198a8d1065 0x2a3637c8c668f8f) (w 0x1bbc4378bef0711 0x12447504bef8d4e 0x21bc7c183889d43 0x7dc5ed4f838dde)) (q (w 0xdd436a4bdb9f06 0x174c344862f065e 0x13541e5812d0ba2 0x14fc4e88a0115e6) (w 0x3f064598fc49f07 0x173a64ecc9d050d 0x7cc0fb88e10c76 0x6400783aaa063))) (q (q (w 0x5247d15033802a 0x40d65da89aa9f47 0x106c32a86570d85 0x1a6c39f816f00c6) (w 0x18bc2b88a170fd2 0x194c76086c68cab 0x195632a85071fd6 0x22da81bc5311fd9)) (q (w 0x19543298fdb0772 0x195637c8e2d0b9a 0x4c40388fbb16e1 0x5bc0b5830106ca) (w 0x1cfc38f883b02d2 0xf2c57987cb0f92 0x26340fe86551296 0x1be44ce891311f2)))) (q (q (q (w 0x5ae29f8d75206e 0xd2c72786231039 0x195609690370df2 0x5a27ddc53f09aa) (w 0x3eec3e5873f0caa 0x228a0b5c16b0d02 0xf644c0465587b2 0x3abc24785749f77)) (q (w 0x1cf45158d311d86 0xc043b987791402 0x244c47c898d03fa 0x1a043635039933a) (w 0xfa42e985d10ca6 0x44c092894d048e 0x40ee37c85e10a62 0x40f62f083d911b1))) (q (q (w 0x244a81fc3d91101 0x40dc32a869106ce 0x3fb2820c5e1207a 0x40ec0b550438a46) (w 0x40f45f79035207e 0x178437e8fbb0d6a 0xd9c32a416ba082 0x410437c891302d6)) (q (w 0x12bc81c416b8bc2 0x14fc0b5867d0cea 0x1be437e894b1f76 0x2fbc81f90352082) (w 0x1ad41fd85e1207a 0xa3e1af828e82d7 0x1eb43f4882711ee 0x1cfc1628a730fda))))) (q (q (q (q (w 0x5bc6a387370e76 0x245c32ac07d03fa 0x209e4b388fd1322 0x241481b83671129) (w 0x5bc1b387209f77 0x2b4281cc73f0e43 0x33e44e386cf1a62 0x2b463f4883d1d5e)) (q (w 0x3fb281dc3671115 0x1cfc3f485710a0e 0x2f2a390c53f0e42 0x216c12f8c8f058a) (w 0x3e0c38287e9043e 0x1cd439d873f1402 0x40540b78483090e 0x242c480888d00fa))) (q (q (w 0x40dc39088e3121e 0x19d456847218a7e 0x1f44714ad18742 0x2b4439f903902de) (w 0x3eec39084af206e 0x2fbc413853f0b6a 0x19dc59a47218d6a 0xb245398a010602)) (q (w 0x120c6a387370e6a 0x1f480a81fd02de 0x244c47c898d12c6 0x209c29f87210df2) (w 0x1c865f785b50d6a 0x2132413c69112c5 0xc04556804705c6 0xb2453989d10e0a)))) (q (q (q (w 0x1cdc39a873b058a 0x1f40fe816f1a8e 0x410c477897912fa 0x1a4448940478b6a) (w 0xb4c6074047808e 0x2e160fe8b84909b 0x25e44848fbb80fa 0x11c33e904311de)) (q (w 0x1bf44c04047904e 0x1c8402386f9206f 0x29cc3f68fd4808f 0x1c8439b8d388e43) (w 0x19544c086fd0a46 0x3fc448988f9131a 0x5ac35a80470bbe 0x11c54688d8808f))) (q (q (w 0x5ae5468880808f 0xd140a24047808e 0x11e023892b1a73 0xe624f5c9eb02d1) (w 0x3ebc1804fd59fee 0x3dca172c2e50262 0xb947ea870f06fe 0x3ebe03880690a7e)) (q (w 0x27ae258813113d5 0x5a25dbc4b9176d 0x7f46a349cb9396 0x256437d88269fab) (w 0x3fde3908b2a904f 0x1b12119c0450465 0xe46f150398d52 0x16ac7aa829b0d7e))))))))) (q (q (q (q (q (q (q (q (w 0x3d561de8ac90d22 0x1b5475784832021 0x280429f8e1b202a 0x5bc39f87e90e6a) (w 0xb1452b501180fa 0xef430d85aaa07f 0x4052820c5910bb6 0x26ac29f901103da)) (q (w 0x175c30d8bef1c3e 0x23644a5899d0b22 0x24ac820896306ca 0x26042918e1683db) (w 0x11c54681ed17df 0x146c2968f6a808f 0x11c54688f883db 0x11c5468912808f))) (q (q (w 0x44c5d9404782d6 0x5640418f4482d7 0x1e6a5d9c24707d2 0x26e40b44e178fd2) (w 0x3d1601c84ce9c3f 0x2bca808c3c71742 0x14c44445041895e 0x411632386eaa087)) (q (w 0x411e1c88367122d 0x2074824c6230d8d 0x7d40f9832a903b 0x22c64588574a097) (w 0x41361cf83a115e5 0x6ba827cc6510c5 0x2b22828c0ab024a 0x382829c5910bb6)))) (q (q (q (w 0x415606081cd08da 0x407c3ccc5e70f31 0x1afc76b89b2a0af 0x415e29890570d76) (w 0x411282cc7991f8d 0x3dfa822c9ab208e 0x37c419c88d90c46 0x1a1411e812d2052)) (q (w 0x274450088d09be3 0x1e644d581690e6a 0x1b1482c86a71be2 0x234611e8e150d92) (w 0x1c3c100861b1319 0x188c14382a11ee6 0xb7c17986c70602 0x252c4ce832f2052))) (q (q (w 0x19f45874df191b2 0x1f140598ec7053e 0x1b4c23a8837116e 0x1a6c35488d50b9e) (w 0xd9c36388a30d02 0x14fc31185e31ef6 0xe447bf83871356 0x4c409a8df106ea)) (q (w 0x235646c823d025a 0x1354568c4af15a1 0x2f6c4d58df18a7e 0x5a439a873f13a2) (w 0x16d482b8ed711aa 0x146c38548d5808e 0x15c428388d08e17 0x14fc82248d1a0b2))))) (q (q (q (q (w 0x1c2c2b888a30a6e 0x1aee28385310d76 0x26ac2f18ad11f05 0x2b465ed823d0b6a) (w 0x34f41799049050d 0x14fc4d586a71b6a 0x4b435d8ad10a6e 0x234476b88d902d2)) (q (w 0x1de438f873d1456 0x11c11e88d50ee6 0x1aec76b89808d77 0x3b5c48946bb808e) (w 0x1a4235dc0470d76 0xd9c44747798bce 0x24ac37c877891a3 0x1e6235dc0470d76))) (q (q (w 0x32f445b47798df6 0x1e6636286830d52 0x1de429188d91fd9 0x2c47ce47798bc6) (w 0x6a40d78f73031e 0x235600e81250e1e 0x1de2568cfa50e75 0x179c75e47798dfa)) (q (w 0x1aec3bc892b17b7 0x14b400d46bb808e 0x1de6298801b8a36 0x3b1e2c882111741) (w 0x18bc2e989e316f1 0x19d44e386cf06ea 0x28044e8853f1f06 0xd841b5876493c7)))) (q (q (q (w 0x29961d98a6496f3 0x16727c1c3b91eb5 0x1a0c6d04f9d8046 0xe6265ec621197a) (w 0x3b5c4404da1858e 0x11e02386bb10da 0x10c45768fa91465 0x1aee08988188863)) (q (w 0x2532576c113173d 0x3e440234b9f8226 0x1cd44ea8e129f4b 0x3fb602381371f4a) (w 0x148c5ed8a411355 0xdd443789aa9483 0x1cd44ea8bdb9dfa 0x41160238fed1f22))) (q (q (w 0x31cc2af80a51dc5 0x2964c286ed0506 0x15dc1e984430805 0x295c3a584870462) (w 0x254429c853d0ec2 0x1d2c11880011346 0x4dc18880030ec2 0x8c443789a48463)) (q (w 0x4dc18d85b506ca 0xdec1bb837505c2 0x3bf41ba80a51dfa 0x27443d687e9208a) (w 0x1cd439d873f13aa 0x3fb452082511f22 0x384c5ed4231808e 0x40d24d1c73513aa)))))) (q (q (q (q (q (w 0x2f6e09b8e130d6a 0x144c1ed87a30fa5 0x15d42578367009a 0x135426c85711d5e) (w 0x2945ed82830a6e 0xdd452090450bce 0x1fa477e831b1c26 0x1cd439f89d513a2)) (q (w 0x4dc2da86b51f4a 0x296118804705c2 0x4dc4e88a010861 0x20f436942318a7e) (w 0x287c48b43db8f0e 0x24240b487350462 0x29448985e71d7a 0x5a2052c047026e))) (q (q (w 0xd140a281371346 0x51605280470622 0xc442da8345204d 0x11c05281451226) (w 0x221429f8a3c814b 0x22020a2c69b0d4e 0x179c1a24431814a 0x1e8e1888c611d7a)) (q (w 0x5143e9c367209d 0x3b3c1518398828b 0x268e00185b507fe 0xc444d18a5110f1) (w 0x324438f879704a2 0x384c09d82e106fa 0x51441e87871612 0x51441d8a2b0f36)))) (q (q (q (w 0x21dc1888d390a7e 0x29443584310f46 0x11e21886f9008e 0x1bb435387d310d5) (w 0x2942188047110a 0x14c44998a68808f 0x1a6c6538f14814b 0x28046a786810d0a)) (q (w 0x9820a2c69b13a2 0x641d244318596 0xf1c1e18437002a 0x641d484cc8f47) (w 0x10dc00a800f19be 0x268e1218fea9267 0x40c07d80a51145 0x7cc4d140a5808e))) (q (q (w 0xe7c1d084d29347 0x25442338d50873f 0x27321d0c4d91466 0x2924a8c06b07a6) (w 0x194c3634a1fa06e 0x29a434186870b9e 0x178c11e88a30a62 0x290608180fb1256)) (q (w 0x386c544837f1015 0x78e24181e3095e 0x4b47c580371af5 0x1a0c25688d9103a) (w 0x23e429884cf0992 0x14fc08180fb1146 0x78a405ca411256 0xd2c40541e38a7e))))) (q (q (q (q (w 0x11c0528a1f1482 0x1c1e3838d54814b 0x1fa2405cabb159d 0x404a40ec0d30e4a) (w 0x4d44a84a1f826a 0x135415789c69483 0x244a1d0c3a11466 0x4dc75540a5814a)) (q (w 0x1aa46fd85869467 0x1bf4528c6c514ee 0x1f2441e8a331302 0x14c470987850f0e) (w 0x28ce09b81031146 0x244a112c225000d 0x29605280471466 0x982519c53f1739))) (q (q (w 0x78c2ba42ff85fe 0x33e45918a2b11ee 0x10dc1d34abb8a7e 0xefc1dc84b9096e) (w 0x108426483e107d2 0xea25cec5e5083e 0x12e42e88c1903e6 0x133c019840f0d0e)) (q (w 0x2e762f28b9d0992 0x384c70c8781152d 0xe823c0c53f06fa 0x2921d0c9d11402) (w 0x1cd40b640a5951a 0x1e8a5edc3a1152f 0x1a9c6324c91896e 0x228c653c6ef18cb)))) (q (q (q (w 0x11c08180a51356 0xbfe3ad82fe808f 0x5b2023ca8d008d 0x159c6e14b5f96be) (w 0x3d9269cc64719bf 0x11c4894d4f8a5a 0x355650989169aa3 0x35546a7c51b1a9d)) (q (w 0x354448b86ed1a72 0x1352052c0a5008e 0x35462a18d39895e 0x3c72084c1190211) (w 0x74c7be4d558962 0x15d46478d1e9af7 0x2944404d1f9d5e 0x39425884d4814b))) (q (q (w 0xd9c43140e58212 0x2926fdc5310213 0x143c52b40a5951a 0x3c5608d901e9d9f) (w 0x5206dc0bb01b5 0x36ba78ec44908de 0x6421b83a9074a 0x208c2508015001e)) (q (w 0x148c525858b067a 0x3df60ec833d8dfa 0x375a6b7c7671add 0xf246d74fa58c36) (w 0x404e1a18b3c9fdb 0x26c61b389b10d89 0xef42f689191c8d 0x12dc26349198c36))))))) (q (q (q (q (q (q (w 0x305281ac51b204f 0x73260ac4ad0cf2 0x2fc82a81c5158a 0x40de09b8b30958b) (w 0x258a822c38b1c99 0xa1a823c85d00f2 0x35a4711870b208a 0x23644fe8d771a1e)) (q (w 0x412625b868ca08b 0x413e0fa81f7086e 0x6a82ac7731dd5 0x284c2988e4d06ce) (w 0x41663208cdea0af 0x415c1c5839105ed 0xeac21b83a90d1a 0x64353800f002a))) (q (q (w 0x27f4509851b20b2 0x38343c484c685ef 0x33ac775438b8d82 0x37fc3fa875b0e3e) (w 0x89c17081fd1f9a 0xca410f8cfa9f9b 0x2b440b74cfb864e 0x2fc65f88fcc95a3)) (q (w 0x2ab282bd0290d89 0x415a3fbcc390fee 0x229c2988feb071a 0x23844e68367025a) (w 0x1f43fb821f07a2 0xb8409b8cc4a0b7 0x3316497888512ce 0x256c4c88b1d10f1)))) (q (q (q (w 0xd0c3ce4b1d9246 0xd941bb8266a0bb 0x1e1c39f8efd02d2 0x13644e687cb00e6) (w 0x99e1e8813705c2 0x1e8a5d6cbad080d 0x3c0e6d28f030d52 0x2c0c18d86791851)) (q (w 0x14dc33e8f069607 0xf44113871b1606 0x284c82c8ee68e37 0x68444281a113fa) (w 0xb7c8248f6a9853 0xdd431c831908ba 0x236c3c38b83101e 0x3ac43e5862f0556))) (q (q (w 0x254426c8ded1396 0xc4400181370d4e 0x163c2da8d8107a2 0x14dc7b6495191e2) (w 0x305c4a84b839156 0x1a9c38d888b1706 0x4dc49b8d7713fa 0x22fc807471b9852)) (q (w 0x23ca38dcd8d0e36 0x31cc80b4951951a 0x1ee2141c28310de 0x190c16f8a99096e) (w 0xdd475183190a6e 0x5b439a89d50506 0x27f4353895100fa 0x298a141c1371aee))))) (q (q (q (q (w 0x2ff446746438bd6 0xa0c80747b983ee 0x1c6c141c7b91b1a 0x3f2a38dc6431852) (w 0x1a9c2da838f1166 0x3f04492438f9aee 0x190c38d838f09e6 0x19f4581438f93fa)) (q (w 0x79c7bf471b9bde 0x13341d6884490df 0x304c36286830c22 0x1fb4291872101f6) (w 0x25460969028908b 0x30e25c1c54b1c65 0x159c7114c73844e 0x413c7fc8c9c9bdf))) (q (q (w 0x1a9c29181e7029e 0xecc2ce414f93fa 0x2ffc61c4ee783fe 0xf444e88a8509b2) (w 0x146c2968ee297ff 0x3dec15d82869e0f 0x186c34086ab16de 0x188449942bb8bde)) (q (w 0x3fb25b7c82313f2 0x1c6a7b6c5231c1a 0x3dee113871b826e 0x3f0611383d10e35) (w 0x192c12283ef0ba9 0x17562568cb8848b 0x4aa325c4af1dc9 0x126c2c04fcb81ce)))) (q (q (q (w 0x3fe63418f6c9fdb 0x1b143c486831b5d 0xd12807c1291826 0x412663083111efa) (w 0x18847b686830fa5 0x162c3418a7c8fa7 0x188432c8f6d0b02 0x19663488c130a46)) (q (w 0x125c1d68bdf0b01 0x207c5b78da3095a 0x125c7404a7d8a46 0x2f7e291900e96df) (w 0x36bc29b84ad135d 0x101424083ad0b02 0x1cec4e887ad1a5e 0x29f407d816f0e6a))) (q (q (w 0xf447be887900fa 0x256c29186911fa2 0x17ac75e4d2f91e2 0x10de21b83a89b5f) (w 0x325a740c67d1971 0x174c4ea89d10796 0x2dd40b6821f0e6a 0x37bc7f74c97826e)) (q (w 0x14c444e4def9c9a 0x405a7b6c3670d8a 0xb4c0164fef8ace 0xa845bc402d84f2) (w 0x142c3b881e7193a 0x15c475784830a0e 0x143c2bb4c9d8aea 0xb141cc500f890e)))))) (q (q (q (q (q (w 0x2de4827c37b202f 0x10c603d8430a0bf 0x16842048cef04c1 0x362c38781ff00ea) (w 0x36f2204c771075e 0x3bdc26481810972 0x1b0407d8ec08b43 0x50c1d24cef8e42)) (q (w 0x3bdc2d084cf0292 0x3b0609388628b43 0x159c4538d01111d 0x6e298801b114e) (w 0x1682680c58f08c9 0x24a22d0c11b0a62 0x405a494c8db13d6 0xb4c143501786fe))) (q (q (w 0x72e06081caa0c3 0x22ba616cc2d0d89 0x484266506396a2 0x175609685d4a0cb) (w 0x1f4666b87d1035d 0x5fa76aced50a25 0x1c44c5506780fe 0xe7c6aa8ccea0d3)) (q (w 0x31f60388c7c999f 0x22c2835c0711549 0xb2458ca0113a2 0x49c635402d817e) (w 0x1f145794c6b8a62 0x15d4698845f106e 0x2ac1e44d318a7e 0x1b3c1578636a0db)))) (q (q (q (w 0x1b3e08d84ce8c6f 0xf442568df50809 0x8bc26c4df5935e 0x8be4d783d10cf2) (w 0x2b122d0c1d10b41 0x22c3e6506f85a6 0x1d2c3048b44a0e3 0x26bc1178675095e)) (q (w 0x280467c8a8513a2 0x2742fa8420845f 0x4e45f6474b877a 0x41ce0228b2897db) (w 0x41d63018bc91325 0x30e43af82ab13ad 0x3dca3afd0751792 0x3fc38950758ee2))) (q (q (w 0x1bbc8155077820a 0x17d41de841aa057 0x2a941008f9c8837 0x41e62fa8ac89f3b) (w 0x16aa83dc51b1ec9 0xea2226c44d0892 0x7dc83c507d801e 0xf44599507983e2)) (q (w 0x4206258813ca0ff 0x2de2635c1d318d5 0x148c65e50838e1e 0x421646d8b78997b) (w 0x105a5a4c4b71691 0x2212843c42100aa 0x564197508994aa 0x100421f8802a117))))) (q (q (q (q (w 0x4a4409443f9a36 0x124c24e800e9007 0x30f60398c3ca11b 0x423e09a83d709b1) (w 0x1d3264dc4b11935 0x2d623a6c3d1160e 0x9b42104ac19582 0x173c02f83f496b3)) (q (w 0x2e1c38750918b9a 0x91c8454b8791b6 0x42562d4830ca127 0x26ac84bc6a717e1) (w 0x23e44cb89131ffa 0x42664c08963131a 0x2fc44bc8ffd1321 0x23ac5f88904a137))) (q (q (w 0x426284ec95d12b6 0x1bbc4d5509f8d22 0x258c47c89971ffa 0x427c850c6f91302) (w 0x428e35389b0a13f 0x136410f837512a1 0x27445ee8f311362 0x25467e383d10fd6)) (q (w 0x26bc26c8d292101 0xf4467787c30ff2 0x4296298901e99df 0x37fc1d6861119de) (w 0x26ac4a8859d1dce 0x24ac0b18fc72146 0x23e44cb81fd0b1e 0x34a403a908092a3)))) (q (q (q (w 0xe5c13089af09b2 0x1d6c4e88a851e62 0xf440fe87f50fd6 0x1a0c4d950818a7e) (w 0x228c298811b099a 0x37fc1d6861106ce 0x1bbc4d590810b3a 0x244c2c781fd12a2)) (q (w 0x258c4c688f9132e 0x427c1ec81631302 0x26ce37c82f692a3 0x27f44d990591ec9) (w 0x17fc37c88230df2 0x1ed4544509f92a2 0x117478547b5895e 0x346c7b58201075e))) (q (q (w 0x23d430886210b36 0x14c481d50a38b1e 0x1fac3da90a30d92 0x163c1be87811e62) (w 0x23cc57588f111fa 0x40ee17084d111de 0x229c3cb870f20bd 0x1fdc746880100ea)) (q (w 0x1a0c09d813918e6 0x426c5818991134a 0x4641e882271ffa 0x28f284dc2e102c6) (w 0x1ddc50087f115de 0x1af466a47778ee6 0x1ddc7b68eeb0d06 0x1dde0fe82e10c22)))))))) (q (q (q (q (q (q (q (w 0x3a343f8c3671139 0x14fc3bb86c30d06 0x1dde84d89871336 0x89c6398cf31611) (w 0x1ddc4bd8979130a 0x1dde0b181192076 0x238c4a48e5f122d 0x208c3bb890d1212)) (q (w 0x427c4a885ff0df2 0xdf429f8fe28eef 0x259c84e822705c2 0x25744ac88eb120a) (w 0x17fc37c909f0eee 0x14c4468477792a2 0x3b9c1d6861119de 0x14fc84088d71bfe))) (q (q (w 0x163c0fe89b3125e 0x249447f88e5123a 0x58c3bb8fd31242 0x25442ff86f91e82) (w 0x24147e088e28bff 0x25623bbc90d10d6 0xbdc84c49519f82 0x23f43e382669367)) (q (w 0x23cc47a886915d6 0xb84188800309a2 0x3ff46628b1c84cf 0x1e02577c311044e) (w 0x266c43d8b1d826e 0x21da133c26715de 0x99c4bd88ef1f82 0x427434d8f4e84cf)))) (q (q (q (w 0x25744ac887312ce 0x42842ff89b304ce 0x1d32133c5ff0eee 0x1f743a6c9d1150a) (w 0x2b742ba806b00e6 0x28dc495477787a2 0x1da24d9c26705ee 0x201a51bc2cd0e1a)) (q (w 0x346c0b483651316 0x131c26483ad01f6 0x1b14341858f1f3a 0x1f743f585710a0e) (w 0x1ddc243822f0e6a 0x21a457588fd0b1e 0x1ad447988f111ce 0x37ec677422f89a2))) (q (q (w 0x16747738611075a 0x7f429f90811bfe 0x2bbe43c88850b1e 0x41411482232011) (w 0x19543fb80ff198b 0x1f40018923124e 0xe641478dfe99ab 0x7f4798878f0fd6)) (q (w 0x2b7424387f70446 0x192a147c07d07a2 0x141c2988b811122 0x4014147837520ae) (w 0x120c243812d20b6 0x7f41e88add139a 0x195408280ff06ce 0x1fdc114821f0d6a))))) (q (q (q (q (w 0x4b45d6428f80fa 0xe345a29057090e 0x269400d8feb1652 0x14f429c88e112a6) (w 0x87c114828f0a7e 0xd9c3fb80ff020a 0x1f41e886b50caa 0x28412090568037)) (q (w 0x2fc1698ff3144a 0x14c40e98feb071a 0x215c1b3889b051f 0x2734240848d025a) (w 0x232c4c8853f15ba 0x2bbc03e8cd50036 0x402200dc6b507a2 0x14c47f581350542))) (q (q (w 0x3fc082889d17b6 0x195429f807d06ce 0x233c4c3899b10f6 0x8bc00d89411326) (w 0x305465c401b8d6a 0x1cdc39a87ed13a2 0x4b47c3812502da 0x231c7f5838d20ae)) (q (w 0x14c43fb821f03fa 0x21dc03e83671132 0x25ec4bc88ef1242 0x99c2ff89b30036) (w 0x8be37c88808037 0x87c0968a8b14d1 0x1fdc07d89cd1146 0x1f432a853f06ce)))) (q (q (q (w 0x23e449589ab0696 0x1ad437c86ef131a 0x4022117c22f07a2 0x195607f864b820a) (w 0x6c13385ff045d 0x8bc37c8996845f 0x1be44c0422f8036 0x195200dc01b045e)) (q (w 0x3fdc150893112be 0xd9c44a85311fd6 0x2ac3e6422f917e 0x2b1406c815302b2) (w 0xb4c1c681d3017e 0x40c44a85311fd6 0xb148044153917e 0x2b8c0a98faf05ca))) (q (q (w 0x1344117806300e2 0x21cc0fe893112be 0x27320a9c95912ce 0x54c09a806907ae) (w 0x258c17b89670a7e 0x99c48e895910e6 0x17fc4ad88eb12ba 0x6c4b186f90036)) (q (w 0x284c82c907a8037 0x28a2034c6f913fa 0x262c21184af0a16 0x323c5ea41538202) (w 0x1fa45e4837910b6 0x1cfc5428f310e0a 0x54c0b787350e76 0x2124147888d045f)))))) (q (q (q (q (q (w 0x120c243848d025a 0x14fc56e89cd0902 0x244c37c8069122e 0x1f448088af121e) (w 0x23fc435890511c6 0x243448589091292 0x6e2ff82670036 0x2114165807b0b25)) (q (w 0x1bf44c6885d03fa 0x3df43e98c1280d3 0x23e2133c01b0dfa 0x2caa147c6fd0cb2) (w 0x34bc53e884501f6 0x303a17bc07d0dfa 0x2f247f582c30c5e 0x1d4c3fc821f04c2))) (q (q (w 0x7f442287f700d2 0xbdc46c898d1256 0x1bf4147807d1f82 0x1a6133801b0a46) (w 0x265c133c6fb0cb1 0x258a034c01b00d2 0x1a600d806904ce 0x1eb42508e7f1be9)) (q (w 0x1cd439d8f6513a2 0x29f407d816f16de 0x41244118ab900fa 0x241447186fb18c2) (w 0x148c0348913121a 0x684434401b8036 0xccc495406991f2 0x41144d58e5f051f)))) (q (q (q (w 0x1a41e889811102 0x141c43742f78036 0x33ec5ff87dd0ae2 0x397c55c886d05da) (w 0x21e44338c290a7e 0x1a417b81a110ee 0x1a600d83d105f2 0x27445008ee703c5)) (q (w 0x5bc39b87350fda 0x121c4e6813102a6 0x3f1c4d58add0906 0x1f47bd892b1d0a) (w 0x263447c88a30b1e 0xf444c0894b133a 0x78e034801b126e 0x3c9217bc38f11f9))) (q (q (w 0x1e6c63a4593826e 0xcd41768bff0fba 0xbdc29f859311ca 0xbde1e888ef11e2) (w 0x3dec1c78eb7125d 0x8bc44745ff87a2 0x27347bd8003124e 0x14fc56e84870906)) (q (w 0x17fc75b807d07a2 0x2482117c01b126e 0xf447bd822f1d6e 0x6c0f1806905ee) (w 0x8bc75b8922845f 0x1a40f182f71ef6 0x37d2034c3d10036 0x1cd439d89d10f5a))))) (q (q (q (q (w 0x54c0b7873f1c2e 0x123442e8c6b1146 0x273456e8483090e 0x24ac199888100fa) (w 0x23e44d5853f1cbe 0x1bbc4c0894b133a 0x1a41e8801b0df2 0x38645008eaa80d3)) (q (w 0xa0c0b6899b0e6a 0x265c0d0887b026e 0x8be2418bca83c7 0x1fa442d9017191e) (w 0x121c50087050f2a 0x1cd439d873d0e7e 0x14fc75c816f1916 0x249419a84f31336))) (q (q (w 0x261c4c9894103c6 0x1f449b889d12f6 0x23cc4cb81a110f6 0x29b20f1c0690036) (w 0x1be40f14283866a 0xe3a034c069132e 0x38646d941e38d96 0xbde29f81371e9e)) (q (w 0x259c17b8eb71239 0x258c0d0887303c6 0x1a44ae801b12b2 0x1a603489630df2) (w 0x1a400d8bdf1275 0x15d200dc0690dfa 0x343a034c07b0eaa 0x78e3538e3313fa)))) (q (q (q (w 0x235449982451299 0x7447f58a7715da 0x1aa445185310236 0x252c4d883670d02) (w 0x4ec09c88d9133a 0x5144d842458f02 0x213442e41458fba 0x18fc0a28575091a)) (q (w 0x228c29889a31fd6 0x24ac29f88d906ce 0x258c0528913048a 0x51600d81e31356) (w 0x1f7450090191479 0x10220f1c53f193a 0x1eac09c905f1512 0x1e5c3ad87ed1402))) (q (q (w 0x1f7c3ee87e119a6 0x1c2c2b8845d0fd2 0x1ad41be81e30a0e 0x228c46c899d1296) (w 0x3faa0f1c53f126e 0x236431e863f0e16 0x1cfc4e88df0848b 0x2de21c7c16d0e6a)) (q (w 0x1e5c39f90171252 0x3fac28385710fd2 0xe3c09681352036 0xbb4199888100fa) (w 0x26ac29f81e31256 0x26744a585b5208a 0x228c47c898d11b2 0x258c00d8145126e))))))) (q (q (q (q (q (q (w 0x3d746bd41459302 0xb2c246806883c7 0x8cc1b289a680d3 0xe641308b0506f2) (w 0x1e5c80b875b03fa 0x2dc40728eea8467 0x1c7c29f8367072e 0x1f7450089d10fd2)) (q (w 0x2cd2072c06d00ea 0xebc1e6874f0d42 0x3945678add155a 0x14fc80b82330592) (w 0x28043f4875b0f2e 0x46c0f140e58fba 0x14fc07285748813 0x2cd43508bca81cb))) (q (q (w 0x280480b82c909e7 0x1fa43ee87970466 0x141c46c84088467 0x120c24382330ae2) (w 0x2674188816301ca 0x1a442e85b51296 0x258c4c6853f03fa 0x39680f82f9014a)) (q (w 0x13340d380af0791 0x1fc4a684b9031a 0x14c408d817f0116 0x4b40eb83671146) (w 0x39449583470f02 0x7f4052806910ba 0x23e44c6801b05f2 0x202a072c53f12c6)))) (q (q (q (w 0x74c42e848d00f6 0x23e429881270fa2 0x13ca0d3c53f12c6 0x8ce3cb8a01202e) (w 0x1fa43ee83af079a 0x14fc2ba8acf15ba 0x1fa411987dc8813 0x13ce80b8b788467)) (q (w 0x27441d08ccf051d 0x1dc421184f30f1e 0x120c2438233191e 0x14fc0ff81fb0812) (w 0x252c4ce898d11f2 0x323c162822e83f7 0x98442d900f0aea 0x1e545008ae91456))) (q (q (w 0x13ca117c78f0f26 0x121c1198c8f0ee2 0xdac29f84090906 0x252c0fd822f0467) (w 0x14fc47c898d133a 0x35545f68e1883f7 0x13cc38783610ec2 0xa3e29f901706d6)) (q (w 0xe845158bed1a3d 0x24ac147878f0f2a 0x7ec03a806d0666 0x23e44ce894b0b6a) (w 0x2aea036c9ab0a7e 0x8bc4e88a0103fe 0x1f429f878f0f2a 0x1f41c781310466))))) (q (q (q (q (w 0x69c451806d1102 0x26744a5801b0b6a 0x26ac47c898d12c6 0x1bbc4d580e51226) (w 0x6a036c981028a 0x1b4072c6f918ce 0x5161b3889a80db 0x6c465041a79216)) (q (w 0xc3c636868b1836 0x60a0fdc3410242 0x196c160422f8676 0x3ffc15f82431efe) (w 0x31d43628e150692 0x79c12284d11826 0x6c29380a51fd6 0x1b429180e511b2))) (q (q (w 0x1b4a00dc06d0dfa 0x10fa119c6a30702 0x1b5436b8bd5075e 0x1e9c1e88233138e) (w 0x3c2a119cf310fd6 0x18c421f83af0766 0x8cc41b87fb1792 0x3cc43d387eb06ca)) (q (w 0x14fc1be87810f6a 0x8ce2c783d105c2 0x298a122c3691341 0x18f4620428f8bbe) (w 0xe0625a8cec857f 0x285a1c7c5371a05 0x180c3038e210a0e 0x10fe7288cf88813)))) (q (q (q (w 0x44c1d283f11326 0x12d45308e0d098e 0x276c2888507113e 0x234c30084091342) (w 0xf2c30286030c0e 0x33e44188d1a8813 0xeb41d283f11326 0x298470684c70226)) (q (w 0x1444283889f096a 0x181c469860113b6 0x1814301843e89e7 0x10fc5468992887f) (w 0x10244c484f31342 0x26741c083cb071e 0x28345438d088703 0x17321c7c60303fa))) (q (q (w 0x12f41fc44098bca 0xbc21784f50866 0x105c210853500aa 0x1a1c32e8e47098e) (w 0x2b247d385b303ee 0x14d221fc3bd20a6 0x1a1c25b85ab0c3a 0x12f61de8e47099e)) (q (w 0x109424e864f1dbd 0x79406444f384f2 0x13d43278edf094e 0x377c2798535085e) (w 0x3a426382790c3e 0x271410c801101ce 0xd1421f80390256 0x12f41de86f30d2e)))))) (w 0x193 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1491011),(2,1176501089039917271056484411686916),(3,19949194611137382822494212),(5,125357748822163),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,1139536063473451095),(16,12101392913613734584325),(18,1333091880732368901),(21,8412530502476195242009),(22,7674764365205163180177),(26,98967322140813),(35,76473081297118850762317849),(52,3579091728799552012305),(54,9335079445170799050839),(77,1117003217700716560),(81,900812294652559497),(82,1139537711398584407),(92,1216014784571498502),(100,349852148927486429997108137977709870678168),(109,7674566190327542120583),(111,905324690909896837),(114,9335174022961997086807),(119,1044961021591625926),(122,125908511482057),(123,139102650605716),(132,85772107948056),(140,548888),(158,1992356458997280194564),(160,12101501001654058819601),(162,125354795368501),(167,1153061709319774391),(169,1182071540700682063875114361678087732961927189),(181,16979828883),(201,66196437058138960729112723),(208,140754199945369),(209,14899929286),(210,6383294111765882896517),(211,125356406440036),(216,14094540948),(218,7674638251220450508936),(224,1148548762098712766),(229,8191286718314249928849),(241,69823583474385069829947537),(243,140754468700333),(244,1139538264174731440),(245,139103322169492),(246,1139532215585407016),(247,1121500773102297223),(253,1121521664964075673),(257,10773132750418941878276),(258,732948758531360015135107252228),(268,810742502202318980),(269,1026915284316102788),(270,1026919682362613892),(274,1338775222962880103470760982626308),(279,9187302795410364612756),(280,1022608598670229528097451335705),(281,172884047579961869799550168332800952295477),(290,16912310325),(292,819750800968704134),(293,981897982156251301),(294,1035923583082487942),(295,1035927981128999046),(297,3579091728801498013704),(298,16980582584),(299,6493974569610130817159),(307,1139547610225057992),(315,38085074311363111413989420),(318,1035941177416278159),(320,38388006882169101574660118),(321,136901480063124),(322,38388006882169101574660121),(323,102266259734690),(325,6789217058628868120709),(327,17114800359),(330,14093884498192760496183),(331,1153052362061512877),(338,7261835529744121302002566739337220),(342,71335072983970160288530573),(345,882806694182330516),(348,72241213829253783685759111),(349,77380587638366978658607266),(351,1044962122512588998),(366,139103322169540),(370,3209972179398599802899),(371,21103644603738430964414112925221240876),(373,262462330902642123870004674578),(379,4685936918815998140441),(383,15975119085003753037832),(393,1121513967308472406),(394,130868544510761266101559304),(400,1121523314164293729),(409,12282405017),(414,16980385952),(422,31133566412661804285370376),(423,886396201694690895436865437737),(424,1396149973305188390),(425,12654930343813439741990),(426,8191286701821307068551),(428,122060220809351),(429,9150634525732254580777),(430,1126004372998119581),(441,140754200355017),(448,968374533722300513),(450,125906363785385),(452,1148522920622260386),(453,77380587633862830148174024),(455,3948067158065498464297),(457,140204511453359),(458,4686035996358532849689),(461,80273342496835),(463,188022797295683),(464,8376949633909195151592244694401028),(466,887298196832829572),(467,896305396087570564),(468,950348591616016516),(469,124804368744580),(474,1459208065542299652),(475,1459221259681832964),(484,1026932878649892996),(492,16980582632),(493,1400689311288639550),(494,15680628719115703754777),(505,1035945575865450695),(506,963883583378350214),(507,1035941177416278150),(508,1035945575865442438),(511,11363649242107861958661),(516,9187550532427432140998),(517,279253416688271382),(518,8597182655676917653666),(525,8449545644995675234440),(529,15053020595190753755202),(531,923326993851793540),(533,140754200338633),(534,932334193106534532),(536,1333105624627838993),(537,986377388634980484),(538,1720480069539602523),(539,65894242622850078675615876),(541,13208332681420103868489),(544,1117010918779699332),(550,1044961022799651021),(562,13209454080476299665487),(564,13134644785966536564809),(583,262470492148165809933201719312),(601,10920936384940078211079),(606,76170886956419312698753172),(621,1153045213624926365),(631,15237452008780970213426),(633,76775349870719781553152165),(639,139102650998985),(640,14698111124),(641,1035949974515990728),(660,68010231742057156204273716),(661,118211594543254),(665,1139547059999326365),(675,20937876497285489741964483696322510914),(697,1932097572764876880),(705,1013431975908999325),(707,77380403053827703516528797),(713,4685909891719534927897),(715,9408956492909435797708),(720,1139521217516249241),(721,9298167939327006572692),(734,1612356293946564646),(736,13208364209364596613161),(739,1153058409375260853),(740,828748653367836820),(746,12618523288958749302857),(756,8523332621290513662121),(772,14093884496543895789647),(773,20856405592772658254225414),(774,12101960372664676982809),(775,120958628569236),(779,1639370194458083372),(780,1639378441399271468),(789,8449626711987856973988),(790,1135037413527748780),(795,945896811412547758550583722047),(796,1648386740299874350),(801,17114800357),(804,9408884439714383716527),(805,262463237560086310801373282310),(806,5903647236803349586053),(807,1144045712428351662),(808,116010624778388),(831,122060489285767),(850,262470492037476336092465086468),(857,1144052860663316666),(861,6641535013599545688116),(870,4685896367176019271718),(871,120959433679001),(876,1157563659545469103),(877,1157563659545428159),(888,140202833838225),(897,1751936540138848260),(898,3481897),(899,49183504813245866964854251157456994308),(900,98966516506676),(901,139104865722574),(902,1751958533056086060),(903,1823994134176776196),(904,279249567927812104),(905,1842008532686258180),(906,7748447747163028619411),(907,123709488234653),(908,1769972931565568044),(909,3800421130838347137049),(910,1585320401322975249),(912,1032519373351505834276999733268),(913,3318031),(914,3547409),(915,905309847033135249),(917,120960708944025),(918,139654889193525),(919,3252503),(920,25994340335139282386731012),(921,136904567095465),(924,75264413966151874183225470),(926,3514649),(927,3547417),(928,3318043),(930,3252517),(933,1031438677367398553),(934,562163585951727637223389267108929155940356),(939,1771072099553237975048),(941,3547433),(942,14352044320389790793794),(943,487322567291501352247799435107966036549698),(944,1783483730447679532),(945,14794766178158820032578),(946,1819512527466643500),(947,1842030525603495980),(949,12130544221903226470881691335905116169),(950,108210298332287599078989862),(951,11252991316006586122306),(952,14942340130748496445506),(954,2531609),(955,140212620182001502745039476981979731525657),(956,139103053660188),(957,139103590228131),(958,2924855),(960,4685909891718528278550),(963,3547447),(964,1067478469435760772),(965,1860056471401062422),(966,12618144960200965808201),(971,3547457),(972,9445872512799222644937),(973,193528878342238),(974,139104932528297),(976,125908847091913),(977,125908712800453),(978,3318109),(981,3449161),(982,3481929),(983,1616836251590639624),(985,124826092304153396034289690),(987,140203706269883),(988,140204443983974),(989,756685010740740136),(990,1026900988382969956),(991,127008492937417),(992,8191349768708831756430),(994,3449175),(995,4685936917164583174191),(996,3514711),(998,900800198816596040),(999,1134987379439861884),(1000,564567156213725083344699629716),(1002,1143994578694602878),(1004,113260906021007),(1005,963850593599782998),(1010,1932097572630503441),(1011,819735405523927094),(1014,3416421),(1015,9408965499558397796542),(1016,126454307012661),(1019,255046176679795866753950859272),(1021,3449191),(1022,3481959),(1025,6678405983749633261592),(1027,1837536825003573292),(1030,1035908187637710950),(1033,684627416702812184),(1034,115465033918169381509677135),(1035,1008886589873487968),(1036,810728206269186100),(1037,657604719426961424),(1038,13023761630398553096200),(1039,139103322128532),(1040,8191322758109539254407),(1041,140754468692168),(1042,3416445),(1043,9335174025161019752520),(1044,968389382095954055),(1045,1589840494832894014),(1046,572017632124321840),(1047,1585335794821341201),(1049,1396172513025081391),(1056,88520953921552),(1057,77077802650529023699435670),(1063,9335065921724982919302),(1065,3456759802610970293228846808983953707041439748),(1069,1333121018059104264),(1074,2515281262251981717995589676318748),(1080,16912711733),(1087,12282208403),(1091,140202833838287),(1097,125909182521480),(1104,4685936895723636596744),(1108,1035946125218201747),(1110,9150490364358582894632),(1112,124834577955048839111696463),(1114,824256599484973119),(1115,136354073264332),(1117,140203236565158),(1118,9408974512256620175567),(1120,8117382633035467374724),(1122,4848070369274782622717381442863238),(1124,76170591772475986719899784),(1126,118210788761747),(1128,100066027552821),(1131,13134545706772720951337),(1133,14942159953224739758086),(1135,140204444541112),(1140,122060489285782),(1147,12987985061900783788040),(1153,107607384908447333017559113),(1160,210015244632123),(1164,139103590490260),(1165,1148541615004549255),(1177,68916889267324277317238932),(1179,140754468380829),(1183,138001058799764),(1185,140754468577477),(1186,70126147164355531113824388),(1187,7261734054629727131314445433454662),(1188,8486403092793753395252),(1190,136349240836228),(1192,554657587691292767194385293337),(1194,12080873597),(1200,1585335794821480477),(1208,12101424440460393652249),(1215,14647106653327127003140),(1221,15089828501747556081668),(1226,15101255863),(1231,7268845915344198598789),(1239,12618036868861838114889),(1242,124258908332187),(1243,1950092727203282982),(1244,2892057),(1245,3579091739243838603272),(1246,828761848849604741),(1247,1134991228871409788),(1248,1878056574447427625),(1249,1720444885033271358),(1250,70126147096801536703266948),(1252,136904768397465),(1253,3468379737509561810964),(1254,3468379737509561810952),(1255,1148536116574019782),(1256,3383639),(1257,2810185),(1258,3383607),(1259,1765480330611507246),(1260,2287643992258225815572),(1261,4612235516962065334364),(1262,4612235513113774637133),(1263,3449113),(1264,131401304367238),(1265,1022608598670481767612419940439),(1266,1153061708313116883),(1267,1153045214564942031),(1268,10367462027677024051225),(1269,423386195406520339),(1270,2951807851951399550984),(1271,12655038443398636167190),(1272,1013432525396541492),(1273,262474118076930293647676858374),(1274,8154131970256722403336),(1275,16846127252),(1276,1153060608667254932),(1277,1396149973036736534),(1278,140754603188429),(1279,17114521753),(1280,3383679),(1281,815239504021577868),(1282,1013428127551529110),(1283,115462211010693),(1284,115462211281029),(1285,10920801280799883427865),(1286,1612349146651205702),(1287,120960373399705),(1288,14430011540),(1289,140754603188444),(1290,3579091739247999860758),(1291,4686022494356415168604),(1292,210562987049040),(1293,101715093651496),(1294,175926021529617),(1295,1261055727171215367),(1296,17114521750),(1297,13245226163519336554518),(1298,7674638256168252850309),(1299,9408902454662783434928),(1300,3579091739247999860806),(1301,3514721),(1302,436899746759032880),(1303,1040449725517078678),(1304,123709488251030),(1305,1855552871975321687),(1306,123709152665801),(1307,32038674262801896899411984),(1308,122060220735623),(1309,140202162593927),(1310,1720444884831944759),(1311,3137857),(1312,423386198627786759),(1313,140754200109240),(1314,84122639171612),(1315,120960038019220),(1316,1337624621243465764),(1317,1153045214430568608),(1318,136902687924377),(1319,136349710721076),(1320,9445872512799558303901),(1321,1134991228737126452),(1322,1143998427991883828),(1323,262470492037476332793191841836),(1324,9408839381174900383916),(1325,12349513875),(1326,896315842521899142),(1327,7933005284632488460420),(1328,14765711508),(1329,17114800360),(1330,13134536684179162431493),(1331,707149264204234888),(1332,139102315061396),(1333,1819524075560099884),(1334,101167352160404),(1335,1044947826982305928),(1336,105015844151461),(1337,3416373),(1338,140754468700365),(1339,140754468577437),(1340,118211594494087),(1341,1153058409375244457),(1343,140754468700269),(1344,125908511432852),(1345,123709488152726),(1346,3383655),(1348,1720444883154198590),(1350,16980582631),(1351,9445872500154973159629),(1352,17114833121),(1353,101167217918109),(1354,1261048030589820950),(1355,226501073223688),(1356,1148554809681100897),(1357,9445804950005766004901),(1358,1144034165945630846),(1359,138551888150600),(1360,1148555359906676919),(1361,1265541735216627734),(1362,1261037034399662085),(1363,1017935026519163058),(1364,136904768413849),(1365,112713432014996),(1366,10920927384338228887560),(1367,999908529421893767),(1368,14899929238),(1369,71939646587759314225987749),(1370,85772108537880),(1371,15101255830),(1372,1121498015665127448),(1374,136904768299161),(1375,1396185707164614694),(1376,14130701413051953504329),(1377,2629929),(1378,42207532655818064223487422742362464392),(1379,9482765988851342524564),(1380,1044961022799585444),(1381,1017933926738911410),(1382,138548666081304),(1383,3579091732649990455304),(1384,2951807853050911162376),(1385,89464237222577360865640473),(1386,9187523483888545759384),(1387,3137879),(1388,936859236700397701),(1389,3579082725450735730696),(1390,3579091732649990471688),(1391,1153061709319880926),(1392,38387896201690914952200230),(1393,900803498021822473),(1394,9445872497403442266260),(1395,1121496924677243028),(1396,3449129),(1397,9371909852130196578344),(1398,120957017759891),(1400,3579082725450735714312),(1401,12618144956902162448454),(1402,139102919516317),(1403,9335097462319832735945),(1404,175930383720496),(1405,1396149973036736550),(1406,13134536697924198768681),(1407,4686022487209388245054),(1408,76774980719648480066453646),(1409,31133049903827740552118294),(1410,10920927384338698674214),(1411,12618036865012607426579),(1412,1396185707164639270),(1413,70126220951341722898841734),(1414,70126220951332925597876358),(1415,1387199398496583700),(1416,77380034150470326601253037),(1417,188572754493532),(1418,950367834143244420),(1419,77380550686333686760734924),(1420,833265998501306502),(1421,1148555905367113890),(1422,4685909891718528278553),(1423,62870636653085369849487502),(1424,139104932520105),(1425,3514697),(1426,24181209932205710035435528),(1427,138550545973300),(1428,1787965337157812228),(1430,77380550686333686760472748),(1431,549700692145365843807141281937),(1432,1261030437330010129),(1433,12101392913613734617113),(1434,115457101795687044351639596),(1435,30528992813381748808515604),(1436,936844940499099788),(1437,101167352160420),(1438,136904701313193),(1439,16644276349),(1440,1049450876786745509),(1441,9335115471767049961634),(1442,14610298737421724516418),(1443,141303955308668),(1444,140202498285725),(1445,153940822007828),(1446,2924873),(1447,7674638254518985392264),(1448,12349513891),(1449,136901480063109),(1450,196264503443464),(1451,2695449),(1452,70125372288514444963946661),(1453,1130504673687797908),(1454,1860056471401062438),(1455,3579091732646768853000),(1456,8117274541696474030134),(1457,136901480063140),(1458,2287612460463764455441),(1459,756683907134595081),(1460,154487894016080),(1461,3579082725447514095624),(1462,29319144656548039114235912),(1463,140752589652175),(1464,1720444882952634419),(1465,118211593429015),(1466,2287643984011888607240),(1467,125907571515539),(1468,222108462727197),(1469,1261038134985170951),(1470,2629913),(1471,279249566853939220),(1472,4685909894469455069254),(1473,9445881521098727366875),(1474,30527332525343722908581896),(1475,1002816059322052934992117514246),(1476,14429167637),(1477,153940822007830),(1478,990878239617589388),(1479,990887036314615953),(1480,139648446742581),(1481,125908846616709),(1482,136904768413877),(1483,138550679355445),(1484,1071983720075149383),(1485,138548935098421),(1486,9187519001181518635156),(1487,1116979029250982020),(1488,1044961022799282309),(1489,92369446740008),(1490,137454121574547),(1491,141303955308597),(1492,1540278906014556182),(1493,3579091736498750930966),(1494,2951807853050911178760),(1495,7674624745369370738828),(1496,125908846542981),(1497,1040442027123286151),(1498,136904767946876),(1499,801727055402270867),(1500,1396207697866973206),(1501,990912325283455124),(1502,163279154610184),(1503,7674638264415596716168),(1504,136904298537113),(1505,136904701649080),(1506,1121523316177813670),(1507,123709488226502),(1508,13208364209366677250121),(1509,63473212927221098099327446318045315116),(1510,14430027926),(1511,1117010917370028164),(1512,900799093062967305),(1513,136904567234744),(1514,314470321470415540720478142508),(1515,60150848751903525773131908),(1516,8117346605888185802900),(1518,15237474527328594370598),(1520,8781695141208258961583),(1521,136904701452472),(1522,6789217058628868055173),(1523,12617996332615759978518),(1524,828761849185206425),(1525,9445746396615486808224),(1527,139104865788000),(1528,633901773896041289189075361833),(1529,9408970018003512787175),(1530,1153045214564835488),(1531,1153045214095081632),(1532,1153045214095073440),(1533,9445746390018416705693),(1534,140204444541154),(1535,8377090783557520657217196267331657),(1536,828750302635278469),(1537,115458654150789),(1538,120956212289669),(1539,136904701681848),(1540,84628017435285879810891796),(1541,101167217918105),(1542,828761848245624985),(1543,8781474434586324025489),(1544,9445872513896452309154),(1545,140754468831457),(1547,140754468946149),(1548,1044962122310688903),(1549,115461875736729),(1550,1153061708313157822),(1551,1022418282630906004),(1552,118210654806169),(1553,1013430327111630998),(1554,1148541614467629206),(1555,12101501001654058950673),(1557,544758600627463339923745218568),(1558,140754468700356),(1559,38387896273771052065603622),(1560,1148541614467727510),(1561,77681785940469776760602760),(1562,8301827554674377588872),(1563,8117310574342186369157),(1564,13208332683068834390054),(1565,139104932896952),(1566,12101519016052702519301),(1567,1044961022799618249),(1569,1121496923267866772),(1570,1720444885033402430),(1571,100066028134454),(1572,138550680191030),(1573,9445881505702812680354),(1574,126454307201126),(1575,138553901416550),(1576,109961632784456),(1577,140202431144134),(1578,140200014946457),(1579,9445881510652762488994),(1580,9445881505701738938530),(1581,125355601207437),(1582,136904298799288),(1583,136902688039081),(1584,139104932864184),(1585,140754468831389),(1586,140754603188381),(1587,17181909223),(1588,101167217918085),(1591,15385147566807594008612),(1592,2150190453584585897409895756611588),(1593,108202661339699891323461673),(1595,14647012062339038109700),(1596,139104060407987),(1597,138003139313814),(1598,1261030437598470149),(1599,13208364209366676987945),(1600,9408654724793481052317),(1601,75264155684704446714396840),(1602,1026940575633997924),(1603,118209647976595),(1604,31133566403654604560826376),(1605,3579091732646768836616),(1606,4686035998008270356542),(1607,1585336894333083677),(1608,125908243038405),(1609,1396149973036507155),(1610,10920936392636995239944),(1611,589329584920166268654061821960),(1612,84627611602420354080899078),(1613,1540282755445891091),(1615,108313439338637),(1617,120960373399709),(1618,139102315258013),(1619,17114833053),(1620,13208332681418425950249),(1621,16980582601),(1622,1040449725382860936),(1623,116010826244244),(1624,77380661366798129219485894),(1625,136354073288905),(1626,16711999672),(1627,136904701305013),(1628,12618036865013211799574),(1629,1148536116574019785),(1630,139103322087625),(1631,120960373399685),(1632,136354408882380),(1633,1117010919182401686),(1634,2150190453584401416457259327856658),(1635,14094708658021262041135),(1636,1040449725516660871),(1637,127008023134343),(1638,8117513257767505510534),(1640,1026936177184374916),(1641,13023973324872827199510),(1643,68916889231292180219560093),(1644,1396163716931960851),(1645,120960708944029),(1646,118211393142934),(1647,1148557009912447183),(1648,136353871487108),(1649,1720444884831576111),(1650,1720444882952527919),(1651,153941627314184),(1652,140754468774075),(1653,1333088032240345093),(1656,8818584112558756855958),(1657,2941239),(1658,1076488417469587590),(1659,905331838540906661),(1660,210015244607582),(1661,3854113441943198152676959230550089),(1662,2804229396311583113222),(1663,140204713033950),(1664,13209454080476500992079),(1666,8412697197792869286036),(1667,6789226075723727536263),(1669,1396146124343336982),(1670,15385134053259932745778),(1671,140204377366732),(1672,1585320401457192977),(1673,59243416400319521383055493),(1674,4665484109443757495728421985124487),(1675,99515802632220),(1676,1459210814321369092),(1677,1603340847884836932),(1678,1121523314298626201),(1679,8032705751221024315005589015511069),(1680,1153061707238965410),(1681,122408425186410819356295234),(1682,968378385771675814),(1683,140203236532407),(1684,1612345298225651719),(1685,120960709066900),(1686,120960708673605),(1688,106390158148574576292544591),(1689,12101501004952929615880),(1690,19949194611138482535448580),(1691,108312969494662),(1692,1540282755714834454),(1693,140204444491960),(1694,1148555359436914863),(1695,1148555359436914878),(1696,119688342092277903713206338),(1697,127008023060630),(1698,14093884498193632993367),(1699,1771072098453726330888),(1700,1148544912062988454),(1701,14094897809208564785231),(1702,990910128676315293),(1703,1139532215585505332),(1704,1540300897656692758),(1705,14093884496543492988990),(1707,120960708747417),(1708,9408654726442077364369),(1709,65894390187793823386845316),(1710,564555368375268550273622294676),(1711,17114800329),(1712,7932996257091530309764),(1713,118210990350469),(1714,932341890627543180),(1715,127008023109777),(1716,17114833116),(1717,855784546460033047),(1718,118211594543305),(1719,33551602663459632861003820),(1720,1044945627757289607),(1721,1819512527466668073),(1722,1044962122311065775),(1723,17114833069),(1724,828750302635278483),(1725,8117351107838344331409),(1726,8560226109437932347527),(1727,74961075566961964667256977),(1728,15436906723),(1729,1044949476249747589),(1730,4685909891718528237593),(1731,1589797059492626440),(1732,115461875736723),(1733,12101455965657785245703),(1734,17181909193),(1735,1144052860663341242),(1736,8523395679379461947524),(1737,9371914346387263750270),(1738,1720444885033402462),(1739,72241878047169870420320452),(1740,8117490718327281189009),(1741,140754603163823),(1742,1035950524204638342),(1743,756688860172288040),(1744,175926021578769),(1745,139103322013844),(1746,1153060609606852828),(1747,101167217770649),(1748,633902378359536630985406341254),(1749,15101255833),(1750,31133418946813199999639560),(1751,139104932896993),(1752,9297915671219567656989),(1754,1148518522240155798),(1755,1603411766250586180),(1756,7010555477762455486575),(1757,140204444549304),(1758,63778253305456582278062212),(1759,76169742915970285777748092),(1760,8486470663288422318214),(1761,1148557009912447198),(1762,828750302635163783),(1763,101165338599559),(1764,8153897781426362400790),(1765,1049447026616762533),(1766,828750302635262087),(1767,62870636653085369849487496),(1768,120960977502356),(1769,1044961022799421613),(1770,9187550532977523703905),(1771,129757876101284),(1772,140754200338616),(1773,140204444524728),(1774,55616491367525793297211525),(1775,1121526065091354820),(1776,824251100920053800),(1777,8117472710526579810452),(1778,140204713124060),(1779,136901546721404),(1780,1121527164602982497),(1781,17614238560735380151456110419145769004),(1782,33249260510085932839911446),(1783,1153061706232332450),(1785,8560329699926614810820),(1786,846850126905439822500034322440),(1787,14765711556),(1788,125908847050953),(1790,118210789040263),(1792,563003285842878486),(1793,1153045214564786336),(1794,9445746397714998100125),(1795,12617964804669589348377),(1796,1616862088905768998),(1797,1126026915805282482),(1798,14765670533),(1799,9187528000683587739782),(1800,887310293809660038),(1801,1396185707164639254),(1805,1720444884026613847),(1806,140204712960220),(1807,194065480204308),(1808,139104932896988),(1809,140754602934447),(1810,1153045214564942025),(1811,120959769223301),(1812,981897982155882520),(1813,2576128491667288936085707345477676),(1814,127008761307337),(1815,9408884439714182586569),(1816,8301967182757513920662),(1817,1153061709118496990),(1818,9445881514501254799550),(1819,1153061707440578750),(1820,1148519072331612326),(1821,1720444885033271351),(1822,1914069978505052168),(1823,99516138307731),(1824,17114800312),(1825,139104932921528),(1826,1720444884832075831),(1827,125908175888532),(1828,1153061708313141438),(1829,8560329699926145007752),(1830,140754602811582),(1831,139105000063133),(1833,16711950520),(1834,13245091046183726817305),(1835,215426352508498191853126230041),(1836,968389378673025159),(1837,4685968444013859700798),(1838,140754200355045),(1840,887310291930628229),(1841,123708817047700),(1842,140204444549345),(1843,17181909221),(1844,7563957791726800871560),(1845,118211594215559),(1846,122060220784775),(1847,14899929223),(1848,1013429776953188487),(1849,1040453574143393927),(1850,16712007905),(1851,16711614633),(1852,1139538264443338916),(1853,71637304344289428509073540),(1854,1153061707440685213),(1856,12618036865012607639574),(1857,1139541011276013700),(1858,140204713115831),(1859,16711950537),(1860,1261048029516054545),(1861,16711983288),(1862,139102315061401),(1863,139102650605721),(1864,1044948926493917320),(1865,8560329692229227577479),(1866,138003609215111),(1867,123709488177287),(1868,125908846977172),(1869,1031445274437263513),(1870,9445881507354093740240),(1871,14765162643),(1872,1013430876330598560),(1873,15237433991081979469849),(1874,1153061706366836926),(1875,707149264069918855),(1876,124809335308436),(1878,136904768413865),(1879,193520556818509),(1880,31133566520765789206003734),(1881,1044945627622547527),(1882,16711753912),(1883,140754199961781),(1885,10331005444226245926920),(1886,139104932921569),(1887,136904567087273),(1888,815235105437220888),(1889,1261030437329993745),(1890,1044945627757215877),(1891,1044962122512277637),(1892,950360688592978068),(1893,1044961021792952484),(1894,1010265461440143036158426333250),(1895,17614238568165740544017971682778382365),(1896,16711999713),(1897,139104932520089),(1898,307041169708493860410606764060),(1899,136904701305001),(1900,8412679160296561352741),(1901,9298059812248247607377),(1902,628944875140655635248625090734),(1903,1071984268623061157),(1904,14093884489946423287870),(1905,1008926177124515936),(1906,262470492037476332790507159556),(1907,13134536697924534214661),(1908,124833028351988749761298454),(1909,11363649242107862130708),(1910,8154384229017440518280),(1911,1153060608667254963),(1912,8744747577974843482260),(1913,8560329705974398263431),(1914,119687567288493311217205314),(1915,120959769190533),(1916,990907379897245829),(1917,1071983720074371111),(1918,11437373172956055117849),(1919,1022421581300023446),(1920,963883583378350217),(1921,9445872502353862181033),(1922,1071984270166999175),(1923,1139533865859792992),(1924,11437445230550093045801),(1926,968375085693083795),(1927,38387195256937462955900969),(1928,1035941177416278183),(1929,8560329705973257527431),(1930,136349710721077),(1931,115461676867485035196833886),(1932,5050909320894186727920939218616524),(1933,2693503884329522348057),(1934,1076480171736342663),(1935,819750800968704151),(1936,100617461989529),(1937,7342691439533838475398),(1938,4685909891719534927894),(1939,492749102924242514252317917318),(1940,139103322169477),(1941,2150158270771006118244577152786476),(1942,10773132750418941878293),(1943,224857241853998),(1944,124826276812127629019258942),(1945,38388006954235494054682697),(1946,2150190453584401461496005454520324),(1947,123315119627687931564097602),(1948,8560226109437932413073),(1949,309517049676330112222436474926),(1950,37782842978067640652152878),(1951,119688342114800850189107244),(1952,140754199961753),(1953,120959433875613),(1954,120959433744517),(1955,76170591758966841065111705),(1956,4685968444013389733913),(1957,140203236565190),(1958,1139536613296603300),(1960,129757876101316),(1961,21104030009139818081447655068085469228),(1962,626472924070994128539286405288),(1963,70126184003803232857030790),(1964,1819512527802261548),(1965,981897982156128310),(1967,1135026966690889852),(1968,9298172442926567202940),(1969,1035947774888738918),(1970,981897982156111924),(1971,1044961022799356068),(1972,828750302635261975),(1973,981897982156013608),(1975,140204712902818),(1976,140200551743650),(1977,222108462784558),(1978,1603338098971279396),(1979,756693258352263196),(1980,309517049676330112222436376620),(1981,3800421130838347161625),(1982,16980385945),(1983,105015642783906),(1984,9445881521098123239623),(1985,8043708268174743355446),(1986,10847144917140509089798),(1987,1008906931979452512),(1988,9445746397716005118112),(1989,136351724003460),(1990,136349710737540),(1991,1044962122311000230),(1992,1261055728110739476),(1993,17614360255192095367082413535133007911),(1994,136354543165644),(1995,1121520017173192864),(1996,84122774044726),(1997,1400679964164792358),(1999,9408979025202364457129),(2000,31133418946813199999688726),(2001,810732055700734004),(2002,139103724937380),(2003,125907840344228),(2004,1044962114592628775),(2005,1062975419631083653),(2006,1143998428126150782),(2008,824256600089084054),(2009,1153045214430601376),(2010,8117553768722064375948),(2011,262474421489161483201370275844),(2012,7674777876553801015432),(2013,30528070408622419048865812),(2014,21103644531930653950168080560643186694),(2015,4685968442362444505105),(2016,3800421132487614603289),(2017,127007486189734),(2018,140204712976546),(2020,12101501001654192971784),(2021,6641530511650326749316),(2022,3984960646211910934569),(2023,139100570427549),(2024,136904834859108),(2026,30527332516336523653840904),(2027,139104932667576),(2028,9187307310001282416692),(2029,139104060399773),(2030,1117003218775326857),(2031,8560320698774204096645),(2032,8560329705973257265287),(2034,8781695141206782714022),(2035,981897982156275784),(2036,1076487319165960318),(2037,1153060607593136290),(2038,9445746397716005101769),(2039,1148544363783618662),(2040,15638257736),(2041,936844940499099784),(2042,1153051262549614759),(2044,9335183030162929844424),(2045,7748194942240954539450896461873196),(2046,38387195238940657974698025),(2048,67102135271651103980306574),(2049,1585320401457242129),(2051,1771072098453726330897),(2052,32038969428721473016610820),(2053,433311053604868139712348897324),(2054,512560070679870683213390626860),(2055,1585320400316342301),(2056,1044961022799741061),(2057,136904701190297),(2058,29319919473868719998050324),(2059,175930383654953),(2061,1040432131183337622),(2062,9150274191577006022788),(2063,16644276277),(2064,6789108968389184987272),(2065,8781695141208057848015),(2066,1261048029516038161),(2067,14765744324),(2068,1130507972356915350),(2069,1148557008100360354),(2070,8560226109437932413063),(2071,8117490738668447703188),(2072,127558852305022),(2073,124809201172684),(2074,16980336836),(2075,10330568524684251570193),(2076,140754468700379),(2078,139103724708003),(2079,2150158270771006118241827769647145),(2080,12618144956902430924870),(2081,139103053307932),(2083,1117002668414541833),(2085,101167352012950),(2086,1540300898059345987),(2087,175925551816745),(2088,990879889489010821),(2089,127008962584740),(2090,15200572009439448866836),(2092,140204713124047),(2094,139104932405401),(2095,14906410421715883859997),(2096,837766849014022289),(2097,12349366324),(2098,990907379897245849),(2099,55616491349509745386070151),(2100,123615875086324775648419849),(2101,1261037035473543173),(2102,68916298890444174362026125),(2103,5152286701149666038394332898271368),(2104,60451936342023283242221640),(2105,14647012053542475210756),(2106,32039854985043497655377966),(2107,15089733919008555704326),(2108,125907571646627),(2110,65894242622850079749456006),(2111,99135717629532080812924953),(2113,32038969397186929776181252),(2114,32038969397186930246066182),(2115,1044949476249731207),(2116,1143996227424518168),(2117,855784546461073543),(2118,119860794826885),(2119,12618036868861837647879),(2120,71939646596776410226475208),(2121,1040435979809603719),(2122,8744788123567038808212),(2123,633902378469631560945920024617),(2130,139104865722421)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2733144 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13e45588e0b07f1 0x131c29a842f09ea 0xe9c25c80e701d6 0x105c210809500aa) (w 0x12f41de865d0c3a 0x138a074d0790dfe 0x127400c83f909ea 0x39c20e842108d6)) (q (w 0x131c095826d0022 0x1a1c1078697149a 0x3eac6ef85ab0b66 0x1bfc25e83bd01d2) (w 0x16427a8b0081d3 0x13cc1d5841d0a6a 0x5e40bd817104f2 0x32410c833b021e))) (q (q (w 0xe434b84c7060a 0x377c2d585b30d0e 0x1bfc25e83bd0de6 0xd0459340c981d2) (w 0x10fe37f898281d3 0x30ba222c4450c2d 0x9221c1c3830456 0x12f62e785cd00be)) (q (w 0xcba28bc5172071 0x170c6c0452780be 0xfda2e1c4e10d1a 0x2d222ffc46b002a) (w 0x17d42d946018a3a 0xfac2e645f5877a 0x55c1d246078c8e 0x7c0b4461782be)))) (q (q (q (w 0xf5c38d401f82da 0xd8c7154655845a 0x3342ba465986da 0x3a8c39a87dd02da) (w 0x41cc0b646a3826e 0x1cfc649831d003e 0x108c41787e90f0e 0x1d843b386a30a7a)) (q (w 0xe641b68363058e 0x3b92351c1371c02 0x7c0b6882f008a 0x28ac649831d0a7a) (w 0x1e544ea8ea313be 0x3804351878f0f26 0x17642e64045826e 0x13dc29a46a38b22))) (q (q (w 0x241236bc4cf0996 0x206a38fc8490132 0x1d3e04c80930286 0x1d3c428814320e1) (w 0x1d3e0c481831b9a 0x1d567a5805f1175 0x2e823dac68b0361 0x108a3e9c217183e)) (q (w 0xea4270480b8a12 0x17642d7481b874e 0x32e4278875e9063 0x1fb44e88a8508d2) (w 0x2eb439b873508c2 0x163c2da89cd02da 0x17e4756446187a2 0x10942248edc89e3))))) (q (q (q (q (w 0x213601588ec908b 0x215e0f981f70ba1 0x2512437c8c307ca 0xda446e48d58bd6) (w 0x24ee3798a429253 0x22bc4a2c34116a1 0x3a3c44449a386d2 0x4c4a2881906ce)) (q (w 0x268c46e8017001a 0x3c246798c729113 0x231c1b482329347 0xdf44d188ab1782) (w 0x412a119c8d31172 0x5c3f3833b1f32 0x24a245cc013001a 0x234e45f8a430df2))) (q (q (w 0xb241af87fd069d 0x1eec7848f0f0f06 0x5c11988d30686 0x22e41be8013001a) (w 0x206444488c311c2 0x5c0068013128a 0x363407289288467 0x8cc3798e410686)) (q (w 0x20642ca88891186 0x5c0068013128a 0x233c81e89288467 0x17442e7863d07ea) (w 0x7cc11988cf0bbe 0x251440c888903ee 0x5c006801311b2 0x16b430d89288467)))) (q (q (q (w 0x232c0fb81f10bd6 0x23644a288190466 0x219c00b800d0026 0x219e3d183c88467) (w 0x7dc0f980131615 0x7dc0f885ac9113 0x232e0d883c89173 0x233e35386ef182d)) (q (w 0x7dc0f8861b0b61 0x11dc23e884291a7 0x17b4564447d839a 0x13a20fbc1f703e2) (w 0x1ba4341864107ee 0x11ac1fb48438dce 0x25162908bea9253 0x133a4d3cd170619))) (q (q (w 0x112c2c249b18a4a 0x7d41b789a69367 0xda4457801303e2 0x1bd42928e7c83e3) (w 0x269e28a858483eb 0x2cba4e3c52519b5 0x5345414a7d82ba 0x2a1e2a884e09507)) (q (w 0x1332545c5e51619 0x2aee28385111a2e 0x16c2577c33f1679 0x2922d8cef117b2) (w 0x7641aa4b0ba026 0x153c1ac43558aae 0x2cae2a48358964f 0x182e0b6860b02dd)))))) (q (q (q (q (q (w 0x2d2603e8e3d0e75 0x132432b86871ba9 0x132a5a8c5df173a 0x3d0c48b4bc1823e) (w 0x2f6e1b788a697b3 0x132a5efcfc1125d 0xc3c5a0c1b11682 0x2fb61b889ac97d7)) (q (w 0x7ec20a8fad0309 0x2724159803d0b4e 0x232c60d41fb8682 0x245c52a81fa8567) (w 0x169e19f8e7683f7 0x1d36039806b0e99 0x169e4d585a7122d 0x232e29e83cd1399))) (q (q (w 0x2956243850d0aed 0xafa5afc07d16bd 0x39bc3ea4c1587d6 0x168c3d18c870ac6) (w 0x1a443468ac709f2 0x85c2658dcb0b4a 0xac53084b5042a 0x2b1e2b588fd12ee)) (q (w 0x14dc43081d30395 0x1fa42bb8571091a 0x1b6c3d1873f031e 0x13e40b686b30b46) (w 0x13044b3868d00fa 0x15ac47e8cf70b4a 0xf2c7bd41cb8a0e 0x544cd80c508fe)))) (q (q (q (w 0x1974329861d1baa 0x28542d587d50a6e 0x12b434384b9096e 0x23f428381cb0996) (w 0x3fa46f441cb826e 0x1cd44e88cb91336 0xf0c4b3807d02da 0x133c6f184ad096e)) (q (w 0x85410b81cb0992 0x72e563813711fa 0x306443080bb01b9 0x27b42248845091a) (w 0xeb41fd807d0792 0xf8c031841e8b4b 0x266c1258c890926 0x16944b38b510772))) (q (q (w 0x86c13c82930536 0x12dc1d6803d0faa 0x132426786870972 0x316c4c888fd03f2) (w 0x3fa42498ede8537 0x14745ed424b8496 0x1a346c0824b0b4b 0x86c1e4827b1b1e)) (q (w 0x26b401e844f0982 0x108425388608497 0x15da422c06300ee 0x27443f484d71d66) (w 0x21140b687350e7e 0x184c81f826089af 0x1cec637870506c6 0x1f40b6836d0e6e))))) (q (q (q (q (w 0x285429e84d712ce 0x141c12584cb095a 0x1a3c0e589910536 0x23f40fc8953134a) (w 0x24bc4d681371c02 0xc0c1828ac7066a 0x266c7e089668397 0x9866338d8d0497)) (q (w 0xcd449788fd0396 0x72e1818305158e 0x1b44cd8b471cb9 0x15ac47e83fb1f82) (w 0x2d1c6c6406d8d6a 0x1ad4036829b92ce 0xc144978ac70396 0x7ec44283350606))) (q (q (w 0x17dc5f5406d922e 0x72e18486970d16 0x49c453836f1bcd 0x1b448b89ab0396) (w 0x25da036c9ab0b4e 0xfec5a084b504c2 0x72c2fb89668397 0xcd4182868f125e)) (q (w 0x261473a88fd1ca6 0x7ec44285a700da 0x872036c9ab122e 0x72e2678e99007a) (w 0x17c41de89c51bf1 0x72e0e58039043a 0x7ee5c885310e59 0x2712130c03d1e89)))) (q (q (q (w 0x388439644d7877a 0xbe40fd8261043a 0x18742d541fb9356 0x391a422c5eb0b4f) (w 0x157447444d789ae 0x2c343d18f01158f 0x16440be8c1919e2 0x4234210417d877a)) (q (w 0x89c1e88b0296a3 0xc461982609607 0x17e455e4bdb823e 0x30a62c78b36983f) (w 0x2eaa137c26f0d29 0x5b2617c53d0906 0x8b6035822d1546 0x364a137c26f0d21))) (q (q (w 0xe42654aa382aa 0x9ba619c4b5007a 0x26ac03681fb174e 0x13d423987a280db) (w 0x7ee25a8d9109ca 0x9be2e6847909c1 0x5b2620c07d1929 0x2c32635c06b0092)) (q (w 0x14740074c6d9fc2 0x6ec0714c758a5e 0x14847d941bb81ba 0x327625c8d88992b) (w 0x30a2650c4b90995 0x15244744c2983fa 0x125c37f8580999f 0x20c62c8883099ab))))))) (q (q (q (q (q (q (w 0x2f02676c55d0f45 0x14742644bc1877e 0x229c74689ac99df 0x16ba681c36906ce) (w 0xef42f88e470d0e 0x34be2f583d89a13 0x13224d8c11b1361 0x1a8a6aac4b9022a)) (q (w 0x267a39cc5910e72 0x267e70684cb0afe 0x318408d887114a5 0x13240198b149b13) (w 0x14944d88dcd0312 0x36244388b1583be 0x6226c4cc6111ba 0x2d045f44d9383b2))) (q (q (w 0x6241d2841501e2 0x306c2bf81831b9a 0x267a20accaf0992 0x1a5c20a8bdb1d92) (w 0x362448a8a530342 0x309220acc6111ba 0x1b9c37183230b8a 0xc8c37445c58aa2)) (q (w 0x3a546188a8719ea 0x1bd41b985c50d06 0x14d22e2cd3b0aa2 0x3ba4cfc425085e) (w 0xf7c00740ef8be2 0x112c7b24a539ab6 0x13225edc4f508da 0x2fa62838511148a)))) (q (q (q (w 0x3d92612c3c31cc5 0x16242c284970a2a 0x1bfc0ec8c9513e2 0x36260d189069ab7) (w 0x36ce0a881471031 0x3a628d851d01d1 0x2124246807b15e1 0x242448380e51192)) (q (w 0x53447189050a0e 0xf1c01b83bf1eca 0x132c0d880e9075a 0x3e8c8098d5b1c1a) (w 0x1082072c69702ee 0xfd41e28ef70896 0x31b46ea84751eca 0x39434384b5096e))) (q (q (w 0x242434b8aa902ee 0x3e8c00490131ab6 0xfe477640e58bbe 0x372e2fe869081d3) (w 0x23fa6f1c6ed1ccd 0x19046a74de78722 0x24546a78cdf122a 0x337e48a86ed1426)) (q (w 0x24126f8ca2b0fe5 0x21aa6fdc9151956 0x37fe1288a1b05ee 0x245261dcc3b1229) (w 0x30ec00d4e158f3a 0x24546fd83fb1c2a 0x2454697801a9877 0x397270acdfb07f6))))) (q (q (q (q (w 0x37fc4864e178df2 0x385419c8b0b11fe 0x337c48b89151876 0x30ee2fc83d89617) (w 0x35943274cdf922a 0x12345b490248c9f 0x56c0aa881a9bff 0xf2c5d6481b9b22)) (q (w 0x12d455884e1025a 0x2d7c5b98adc9b23 0x4aa5b9cd910a6e 0xfdc6828d918012) (w 0x12d4272852b1152 0x89c0ae88fe9153 0x242c2c783cb0b7e 0x2a5439a8a85121a))) (q (q (w 0x1be441188a9025a 0xfec0b18a8d1a5e 0x241c66f88e31bf6 0x383270ac9151616) (w 0x2c2c48384b50f36 0x1e6c7e58cd08f37 0x1fa470a84e10a6e 0x22a40968a950e7e)) (q (w 0x1be45468d2f1046 0xfec48a8163096a 0x238c58589071bf6 0x534435479b99be) (w 0x1e6e58589070f36 0x15747b286f91285 0x2ac42958d4f098e 0x241c48a84b50f36)))) (q (q (q (w 0x3a3c435479b9616 0x1e1c3fd876c9153 0x5340ae83448edb 0x385669789149a9f) (w 0x5bc63d83dd0e75 0xe2c07d83ad0c2e 0x14c453084c71c1a 0x58c03e8345096a)) (q (w 0x337c47183fb115e 0x1be470a8dfb0f36 0x2454585890704aa 0x2c2c483879b1152) (w 0x39542df438b922a 0x12847b243dd8b1e 0x55c40c479b892e 0x2adc794834502be))) (q (q (w 0x94400d8c61120e 0x24246ad8dfb07f6 0x22a62ca89150716 0x238c55bc5f91d79) (w 0xe2c48489151152 0xe2c70a890a8717 0x138449485888717 0x1612454c54f164e)) (q (w 0x7545fc8e050a52 0x14a61c589550aa6 0x1a0c74a8cf5150d 0x3992585c551150f) (w 0xfc46fe4c7b8bd6 0x307660e8dd499bf 0x1b4441e876d106d 0x3ec1d68a108edb)))))) (q (q (q (q (q (w 0xa1629f82849ab7 0x17342e7805f1631 0x38560cd8a449bf7 0x3ac27184fd0d19) (w 0x3c434640eb81ce 0x132426584f903f6 0x7ee2c884b501d6 0x1e8c27ec61d1ea1)) (q (w 0xf945ed84169c33 0x387c2bb4e218f7e 0x36ce77b8db29c3f 0x19fe629867f07ed) (w 0x2ca2629c15d09d1 0xfd271ec07300d6 0x23a2728cf4b0eaa 0x14747b24e55829a))) (q (q (w 0x398e4f289ce9cbf 0x379a73bc5151211 0x39dc3cd4de7826e 0x11ac731479b9212) (w 0x14744aa4e6388de 0x244c73ec38b1cef 0xa547a088fe9cff 0x1f74500886b0716)) (q (w 0x39fc24c8f649d57 0x287450d4eb38896 0x245c752869506ea 0x3d943f48eab0f2e) (w 0x244c225879b1cfe 0x141c240857710d6 0x3acc4244ea58f36 0x11ac5ed8d891d4a)))) (q (q (q (w 0x36262258e7f1eca 0x1f450f860b12e1 0x182c2fc88e28c17 0x14d40cd8901120a) (w 0x1f843d587e90e7e 0x11ac0d189070aee 0x112c2b58e7f1eca 0x12042838bdb0d6a)) (q (w 0x244c1c5879b1b12 0x39fc7b286910926 0x3d426c4c9130896 0x111435c4e7f8c3e) (w 0x19cc2c7880506da 0x1ac039874d0e1e 0x1f7c4128adb0802 0x274458387e10f56))) (q (q (w 0x24344a485770fba 0x11163308d888803 0x97c012836d18e1 0xb2c76180771936) (w 0x245c424853f06c6 0x243c4808a63094e 0x27443f4875b0e7e 0x141c2bb84450fba)) (q (w 0x244c1c5879b0902 0x244c47f8c5f11c6 0xdd43ec81ce804b 0x287427d89e3025a) (w 0x21247b289171662 0x2f6c25384931532 0x1fa439f87970896 0x141c2bb84450fba))))) (q (q (q (q (w 0x2434489879b0902 0x23fc62f88e3004a 0x1f044cf40259226 0x3540e4444588e2) (w 0x3d9425584fb039e 0x14fc4e18375088a 0x2a5409686f3122e 0x15ac35a844b17b6)) (q (w 0x28043f4873f1b12 0x120428385770fba 0x2414489838b0f36 0xce459e840081ab) (w 0x9448280d511c6 0x1e6c28384811202 0x9647f89130716 0x23fc6c486611551))) (q (q (w 0x96489802510d6 0x14fc14a85731075 0x141c24086f3122e 0x3624489838b0f36) (w 0x11ac0d14025804a 0x35473e8f6481ab 0x2f6c01289070896 0x152428140259226)) (q (w 0x15747b240d5885e 0x139c23684c70772 0x100625a80251b66 0x11162ae85631ec9) (w 0x33fa238c0931b79 0x3052255c6410ac2 0x18dc36945738bae 0x1b4e03f80da8c6f)))) (q (q (q (w 0x29f23a6c6ef13f9 0x120c2b7479b83a6 0x1774779456f8a82 0x942c247c18b22) (w 0x55c1954a7d8b12 0xf8c20d4bdb85ea 0x25fc5a2441b8112 0x25fe29f8631135e)) (q (w 0x6c4263852f0255 0x4427384450772 0x56c25a83e70012 0xee42224c15920a) (w 0x54420084e70832 0x24141f38c15010e 0x300e08f8c028803 0x219a602c11f1809))) (q (q (w 0x28440d884f5081e 0x15440c810f14c2 0x2ac460184e50a56 0x3e4a433c14d096a) (w 0x11a41b185bf0c2a 0x1f743f68a851a36 0xd3230ac58f0fbe 0x2914533434d8596)) (q (w 0x244c1c5836f111a 0x353a433c867029a 0x1a543488ab10bf2 0x15c42848ffa94cf) (w 0x280438287e910b6 0x277439a873b0e7e 0x13d46824c158d3a 0x4b407d852b0992)))))))) (q (q (q (q (q (q (q (w 0x1f460a8a9502de 0x241448688e31216 0x363463385f90bd6 0x1a441c584b51202) (w 0x219c43585291212 0x36a294ca670a6e 0x114c0ad81d31cb2 0x131c08983c91032)) (q (w 0x12042838e0d14c2 0x15d42b88849111a 0xe2c25a8d1112c2 0x299e48489050a6e) (w 0x111403e8ce70361 0x38ec47f84f111c6 0x1fa43ee873f1402 0xe2c25a890514ce))) (q (q (w 0x219c43585290dfe 0x14bc3844a678a6e 0xe2c25a83b9098e 0x49435d470994ce) (w 0x1c2638484448d77 0x1d142ce8b330405 0xd8c3b087ed0f56 0xa4431987df0fc2)) (q (w 0x1a744ed8a170ae2 0x185438e42038b1e 0x57446488ff1092 0xcc01b82030a76) (w 0x11744828cd1003a 0x243c4808f6514a6 0x24241c586b5115e 0x219c43585290dfe)))) (q (q (q (w 0xeb40d883cb1216 0x12d426485070996 0xefc07888188407 0x10bc27c85030d1a) (w 0x12d426584c90406 0x39bc0d18d81121a 0x1082101c7091562 0x944cf85030bee)) (q (w 0x3f2c706803b005e 0x39bc55882030d76 0x1ad443384b50e12 0xee29486ff0716) (w 0x14d47e584f511d1 0x3242108455005e 0xef420086bb004a 0x219c1fd8a810f42))) (q (q (w 0x17ac37f838b0d6a 0x2ac407383a68193 0x238a101c1a31cde 0x28f403e88ff09e2) (w 0x1f7439f8a0102de 0xe2c34e85710fd2 0x140c35d899e8523 0x3ec14885371cde)) (q (w 0xe2c35a886710d6 0x32448286ff1212 0x32628385290076 0x68c7378d611561) (w 0x132c1e38445115e 0xec25a80c90362 0x80c1e184448193 0x3247068a61098e))))) (q (q (q (q (w 0xee25a88af0076 0x2412064c4b51995 0x3f2c2888d430522 0x383406486bb111a) (w 0xe2c433886b096a 0xec29486ff1212 0x2412200c53701f6 0x141c26282911c42)) (q (w 0x219c43585370802 0x177c29486ff1212 0x2552148c0fb0076 0xe2c1488e6f0d76) (w 0xfac73b8f648523 0x1324222838b0346 0x12d401d82910362 0xa460088d908077))) (q (q (w 0x10062638f230a09 0x3ed201dc03b1225 0x324c11244458a3a 0x350468f4225863a) (w 0x14a61e28d2a89f3 0x245a30ac3c71a55 0x2982384c03b0aca 0x1d1625a8e0d0406)) (q (w 0xd12410c15b1041 0x1a3c37483230bf2 0x298c48b48e999ea 0x3902533c03b13b7) (w 0x39bc5588a6711d2 0x245c43389130346 0xdf450e48678076 0xefc30b8d4291d3)))) (q (q (q (w 0x23ec1a188828c2f 0x22c629f88b094cf 0x1d7a156c2ad08b5 0x34a44bf475f8b6a) (w 0x26bc26c83b3095e 0x1f143fd84690b3a 0x14fc41a88370fda 0x167679983d10b1e)) (q (w 0x12bc4bf83b30041 0x2f2426c84690092 0xf442ce8c39135e 0x1f1441a87ed0a7e) (w 0x163c41b87fb0f56 0x8e01183b48043 0x1261fa84730fdd 0x2a9a1dac3e91e25))) (q (q (w 0xc9438a459d897e 0xcba3f7c2ed0612 0xaf61218be1057a 0x55c00c8c3f07e9) (w 0x17442e7832f08ea 0x1a341ab86b10022 0x25fe2c882ed0972 0x26d44bf81150fdd)) (q (w 0xc323f7c5910972 0xa1c10a897f822a 0x1fbc00b82ed0486 0xa1c1828f66935f) (w 0xbb407382bd0656 0x16444d787ef002e 0x2a9e10a830c936b 0x2f8657b86a90031)))))) (q (q (q (q (q (w 0x1a345f08d8f1999 0xaf40ab80f307ea 0x26d455382870c92 0x26bc2e885cf08ea) (w 0x164400880170fde 0x7dc44440f385da 0x1e8c2d38014857b 0xcbc1ab868d096e)) (q (w 0xbb42e583f500ba 0x16446ba8dd3050e 0x25321abc63d057a 0xe922d3c247042e) (w 0x169a2e5c5af1742 0x91c2e586530b8e 0x164407983570ba2 0x172c69b85ab057a))) (q (q (w 0x16441ab85d1048e 0x172a1abc2bd01e6 0x173412383a7042e 0xaf407985910b9e) (w 0x194c2e3894c857b 0x3f7c1de85ab0b4f 0x164415e8357076a 0x169c2e642bd81e6)) (q (w 0x85c69b83a70b56 0x3ce2c880f30b96 0x173c32985c711b1 0x164407981f31172) (w 0xd5e1f88f1281e7 0x3ce2c882bd01e6 0x3ca15ec123007d 0x85431540f38bae)))) (q (q (q (w 0x172e3d185aa8b4f 0x132c263851d0521 0x39ec418462b896e 0x17642c887a30b96) (w 0x1fbe37a8eb68c93 0x26be087811f0859 0x132a4dac2f314e1 0x27c0178dd50d0e)) (q (w 0x105c20e84a70cae 0x4544014a718bc2 0x2f861de8e7e9007 0xe9c1d285e10839) (w 0xee424e8420987f 0x339e081816e98bf 0x10a621284290ad1 0x31f663e8a1f1651))) (q (q (w 0x419a39cc5d90e71 0x14246f54cff8292 0x353e75785710aea 0xc6a6b0ca5514ad) (w 0x36526c4c3191f0a 0x22da157c9c3055e 0x9226c8c5150a42 0x148c7834db3856e)) (q (w 0x37ae2ee8ec69b7b 0x1aea710c55d1ca9 0x48440146bb824e 0x39562908fec9007) (w 0xafa3e9c1290fa5 0x12ec59542bf8bae 0x39662b08e629657 0xaea0a7c6ef029d))))) (q (q (q (q (w 0x159c23e42bb8ef6 0x9be1f5826e88fb 0xa923bdc6031add 0x74c59742a585c2) (w 0xace09082b2965f 0x401a617c3cd185d 0xb2c5b24d6f8596 0xb9607f82e496cb)) (q (w 0x1f4221ec43d10c9 0x4cc11647d1824e 0x13f61dd84fc845b 0x19ac2e782b10979) (w 0x1bdc3568b8290cb 0x312e1c48c4a9707 0x1a0458d82b10b9d 0x39de24b847e9cc7))) (q (q (w 0x204421185430c6d 0x189422d45439e6e 0x25444bd48118166 0x28444188d0912d2) (w 0x254610b83c70252 0x211400a83ef057d 0x2c5454f42bf8b22 0xd0437d88bf0242)) (q (w 0x22fe48281a1120a 0x3a7a58ac6fd1825 0x17ac73a4d098226 0x154c4d98bf69cf7) (w 0x12bc1d887709367 0x18dc26a83a1101e 0xe8650089d1073a 0x269a1d8c1a10715)))) (q (q (q (w 0x21c448a44d58a9a 0x6dc45446378682 0xd6467a8e0f0dd2 0x154437a8c3109c2) (w 0xd1425a8e650bce 0x58c17c83111a76 0x22a64ff8882901f 0x1622407ce87101d)) (q (w 0x3d7c3748e59036e 0x1034290851519ea 0x1d140d18ab11cde 0xe2c2a886f511ba) (w 0x15440d1440d9cca 0x39947378cf4934f 0x269c37a85510dc6 0x203c2064c319abe))) (q (q (w 0x1bd472a440d9152 0x1034496480f8aa2 0x203c1fb85c5081b 0x269c6188e951cca) (w 0x13822e2c551084a 0x1a0c3568b0b14a6 0x34ec19186e70dd2 0x10342a886f51cca)) (q (w 0xc8e46e85511562 0x10362c2844b0b11 0x1a42191c5c50645 0x23ec2fc856b087e) (w 0x46c81789b08b8b 0xd0448a852110e2 0x15342ab8f5f082a 0x3a8c54b480f83b2))))))) (q (q (q (q (q (q (w 0x203c441813700fa 0x14dc2ac89ad06fa 0x3b444cc480f8b8a 0x1612454c8831f82) (w 0x18dc0ef85250dfe 0x18de2e288a9101e 0x220c7e08bc31331 0x18de2e28637082a)) (q (w 0x3d7a407c5211ebd 0x38844d98bf708d6 0x24b2454c1d91506 0x259420a833b0c6e) (w 0x135445489751ec2 0x155c407441583b2 0x10542c585890a9a 0x10562b5843f03b2))) (q (q (w 0x3d7a2c5c12d1461 0x32545fc8e8701aa 0x203e2b5843f18ce 0x3d7c2158479162d) (w 0x12945258f970a2a 0x25d431b89650bee 0x15ac21f8c95101e 0x26647e089648857)) (q (w 0xc8c4ba828f1abe 0x15fc3a24323935a 0x15e4264457b8af6 0x59c1e580fb0346) (w 0x1e143fe873d0b7e 0x89c2c7831d0f06 0x319c2f58999131e 0x12d42c5857b0d22)))) (q (q (q (w 0x23741be863712ea 0x220c2e2807d0856 0x220c2e28323082a 0x10fc6c64167882a) (w 0x59c4b283238ad6 0x10ae03b875682cf 0x29cc77581050549 0x1e0c3fe87050efe)) (q (w 0x41fa2bdc31b0af3 0x25d41d68afd169a 0x22942928a61099e 0x266448a858f0206) (w 0x15ac21f8ed11d6e 0x24b420a88830b8a 0x3ec4c7896502ce 0x3adc7ea89148b17))) (q (q (w 0x263c20a888300fa 0x59c49689650b8a 0x12a426d44158b16 0xd9c42f88a503c2) (w 0x3adc20a89150596 0x59c49685c5087e 0x10fc73341678ad6 0x59e191856b02ce)) (q (w 0x2f8a191c5251c4d 0x14642824415866a 0x14546fc443f8322 0x1fa445844db896e) (w 0x2c32282c7350e7e 0x24c6df451987ea 0x171616587108b17 0xec617c8b470761))))) (q (q (q (q (w 0x18de379863b1839 0x1c46356855f0dcd 0x26fa407cc1f1351 0x60c0c488a997ca) (w 0x1ac425b8e0a922b 0x38b41438f5f05e6 0x2f842c888dd1aea 0x51c3e749a789fa)) (q (w 0x1a2c60549b182a2 0x28c65f18c070566 0x283a525c3411351 0x60a541c4b70a2a) (w 0x4840ec8d931152 0x2452454ca4b1306 0x6342d149158242 0x65e25c8715032e))) (q (q (w 0x162a38aca4b1229 0x162e090818514b6 0x417c06887230171 0x1fa43cb8725143a) (w 0xb2c5d5857507a6 0x2d1a068c07b185e 0x259476d80d10a7e 0x34642f88a51342)) (q (w 0x2f8c4cf80e90dad 0x6840688ef7077e 0x4b40eb88a90ad6 0x26fc0b981750292) (w 0x203c47d814b125a 0x744090814d12ea 0x3b22068c9a90e2a 0x3a60908c030062)))) (q (q (q (w 0x28c44cc8ffd0761 0x162c4b289a901d2 0x23ec06888a9030a 0x3465258121101e) (w 0x34606883331259 0x25d425a8e210b45 0x48438a81d101a2 0x2872068c8a90ad6)) (q (w 0x75c67f41738f2e 0xec6176832a82eb 0x1d5a1e9c5311a99 0x1f44dd458b8596) (w 0x5a4834816e8daf 0x24146af89128e2b 0xec454c917101f 0xa7422c862c8077))) (q (q (w 0x116629f82ae853b 0x35f248ac6f71c49 0x17946f949bb87d2 0x1c543cf8022937f) (w 0x8e50f8cfd1932 0x27c238ac1d512a9 0x2f244864955992a 0x34ca4f8c62f0c76)) (q (w 0x3b444844a31879a 0x237c48b83950a7e 0x23fc1c58fc1121a 0x292e0b18251068a) (w 0x3f6454bc53f0729 0x58c128834511fe 0x292c454838b1496 0x27445d483189497)))))) (q (q (q (q (q (w 0xf142674b0b93aa 0x2d365f38318962f 0x25525d4c2d920c1 0x255637f838b0e2a) (w 0x255453e87150715 0x7545fd47158dfe 0x1a3e3478da892ab 0x80e25a820319a1)) (q (w 0x3c9a53ec5f914c5 0x23a25e1c3e70132 0x28425e4c83d0f2e 0xfec01d4be1805e) (w 0xec38488668077 0x5ce0b987e88077 0xec4838b8113b5 0x182a384c7151212))) (q (q (w 0x1f8439f87ab06de 0x24041fe85770fd2 0xff638a89090716 0x3ec36b853f13b5) (w 0x241c38484ad0996 0xff438a89090076 0x182e01d8907075a 0x54c0988c7d1de9)) (q (w 0x287c0b78a951a6a 0x1c544848901121e 0x31c461c415380fa 0x27445428363160e) (w 0xdb41d981530e6a 0x17ac2ef890b121a 0xff456d84870906 0x241c480890f0c16)))) (q (q (q (w 0x1c54484838b0076 0x177c486415380fa 0x141c203856d1bea 0x1cec3d6873513a2) (w 0xec483807d02de 0x25221fec7151212 0x3ec1fd83fd0bbe 0xeb40a98507099e)) (q (w 0xe821fec03b120e 0x245c65c869d0a7e 0x28c42118a631316 0xff44e2890b0766) (w 0x1cd439d89d10f5a 0x12b407d812502de 0x144426384cf111a 0x54c28385090a1a))) (q (q (w 0x241c480890f00fa 0xe2c01d8251075a 0x1a920a9c7151212 0x8c2828c1500e2) (w 0x298c48b853f13d6 0xed44e2890d1216 0x292c1288901121e 0x1a1c2868509120e)) (q (w 0x133c35d80fb098e 0x14444468e27075a 0x1c54484838b0076 0x8e2838153120a) (w 0x11ac24f90271ec9 0x108420e8849004a 0xe862fb806300ee 0x72e26381cb1d95))))) (q (q (q (q (w 0x1a1c4e280311591 0x27743cf83b6876b 0x5b464c80271316 0x1fa439f8a1f02de) (w 0x245c34e853f0ae2 0x17dc01183a114c6 0xe2c4808153120a 0xec48387151212)) (q (w 0xdb43b34023875a 0x2a5c53e891682a7 0x1c54484838b11fe 0x238c1dbc03b120e) (w 0x8c47184f10046 0xede27883b68047 0x119c3bd82eb1a19 0xd8c1bf81310fbe))) (q (q (w 0x2bfc50a85711452 0x14fc34e8a1706da 0xdb440a8bca85d7 0x1e5c4e88a01202e) (w 0x405a1fec7e90fba 0x3de44e184f1947e 0xff4698877114d6 0x240448782eb0a12)) (q (w 0x14fc4ee8a4b0622 0x1c54484869d06da 0x28fc22c460b8716 0x28ac4584459a02e) (w 0x397a352c78f0f2a 0x5bc07d84c90362 0xd8c3b08b2900e2 0x3de422e8505143e)))) (q (q (q (w 0x12b425784b108b2 0xdbc446836d0c16 0x243c34e853f13ba 0xedc47189071202) (w 0xe2c38a89090076 0x40a44f886e48c17 0x87c0968de7150a 0x2ccc1ee84610f4e)) (q (w 0x203c486894900fa 0x245c379828f1abe 0x292c01189010c16 0xec1db88e3120e) (w 0x121c79d43dd8716 0x2bcc257853f15ba 0x391c4fa81ca8c17 0x12b43058905077a))) (q (q (w 0x1164480890f15e6 0x18244e1837913a2 0x36543178de9121a 0x280434e89070a7e) (w 0x242c2f58a63122e 0xec1db88e307ba 0x182e38a89090716 0x3bc1de80250395)) (q (w 0x37a430583cb1292 0x14fc5008d950c5e 0x242c2f58a63122e 0x24241c583b707ba) (w 0x9601d89070e2a 0x41fc486863d1bd1 0x206425b8905002a 0x342426483bd0786))))))))) (q (q (q (q (q (q (q (q (w 0x141c44684cf003a 0x15c44b080fb1a6a 0x1f7450f816d02de 0x240401287350f4e) (w 0x298c48b853f0046 0x238c1ee890b0bd6 0x1c54484838b076e 0xe82011c03b120e)) (q (w 0x8c03e8905077a 0xedc47183dd1216 0xf2c0968b4c8047 0x129c0ee841f0302) (w 0x223452288e91092 0xdbc3cb87870f8a 0xa541be883d106e 0x203c47f89170a7e))) (q (q (w 0x1c5448485f71552 0x8c435803b120e 0x238a012c38b07f6 0x8c4358025149a) (w 0x7440c441cb80c6 0x286c031888d148a 0xe2c1b7802310d6 0x223452290208743)) (q (w 0x2124031838b06de 0xe840e5890500f6 0x32a21dbc02310d6 0x2c0c33d867d1446) (w 0x394486894907bb 0x29140ee8181025a 0xedc55c836f111a 0x24141d0807b1092)))) (q (q (q (w 0x241c1c580630396 0x72e011886b0076 0xe867808c191619 0x22a41dbcbc90529) (w 0x2ae438a89090e3e 0x21ac50d803b120e 0x2414012838b0046 0x96011886b1436)) (q (w 0x31642f5861f0cd1 0xb0c485862f1c46 0x97c61c85c10a6e 0x1e9c3ad8a8517ba) (w 0x1bcc0e588af0f62 0xfec01d89071292 0x2ae4147890d044e 0x182e011886b1436))) (q (q (w 0x132c0c087c90ba9 0x242c6398a450ffe 0x212453181dd0bd6 0x101c202848d075a) (w 0xa3c48689490c16 0xec48387151212 0x2ae44358a1b0396 0x941fd888d0046)) (q (w 0x210407281808bab 0x3ff41db8a45121a 0x1c5448485d5122e 0x286c01d89070716) (w 0x940118ab910d6 0x132c0be8de881cb 0x1fc40c84b919a2 0x243442485df0116))))) (q (q (q (q (w 0x1c544848ffd076e 0xd0c01d89070716 0xfec55c833b1436 0x8c435817b02ee) (w 0x1fc650881882fb 0x12341d688490116 0x182c4a48407080a 0x5ec0be8917051e)) (q (w 0x242401283fb01ca 0x72c01d89070e2a 0x2412012c02310d6 0x8ba072c0251d6a) (w 0xa5447f814b03a2 0x243c65a890d0042 0x94446838b1202 0x242401d890701ca))) (q (q (w 0x8c4358a450e2a 0x8472089168043 0x94745890b004a 0x2b72010c38b06de) (w 0x3de4011c483079a 0x14e42578a28804b 0x3960568bae8077 0x15d201fc3bf007d)) (q (w 0x45c326417d8906 0x136400f8fb68397 0xe2e1bd870c845f 0x9f2010c0211225) (w 0x15545fa427d88ee 0x101e2aa8f88879b 0x5223bc3b30b31 0x374a2eacb2b164e)))) (q (q (q (w 0x2a3a305c5910bae 0x14745dd464d8dfa 0x128c310845a8d77 0x1b9639287b088b7) (w 0x33222cbc5610b2d 0x24fc010470982a2 0x1c7e0d080208e2b 0x281a392c0871b89)) (q (w 0x89c2bd47c9824a 0x2b2401c88d48af7 0x1ffe2fb83bd1c8e 0x3c22407c0ff18e1) (w 0x35022bcc2e10af2 0x3634439481598ee 0x285433a8afe9033 0xb842bd48498a7e))) (q (q (w 0x10fe2a6843e8af7 0x291a2a6c1551561 0xf8c20b48678a42 0x22367088a1090d7) (w 0x712454c56318a5 0x18b20e4c1c908f6 0xf7c5e3447b88aa 0x18b613c862c915f)) (q (w 0x82437c5e110dd 0x2f416043338666 0x34444140bd8482 0x238e7578ed49163) (w 0x8247fc50d1ea5 0x1be45cb4901972e 0x301c72e833f0042 0x241e1b48020920b)))))) (q (q (q (q (q (w 0xc1426484b70b95 0x18f450b85ad0a0e 0x14fc6ea862f0ca6 0x1bfc49789210d3a) (w 0x164448f89010de6 0x24b472e8c070bb2 0xfc46368cc89203 0x1e8c64e86489213)) (q (w 0x22cc3f381fb1eb6 0x241425a890904de 0x2e82482c5910bb2 0x17642c889051866) (w 0x240672e86f91202 0x1d9a482cdfb0cdd 0x150c1b28911202e 0x14142438a010f2a))) (q (q (w 0x5bc80a87350e7a 0x3dca485c53f00fa 0x17644d3490da02e 0x242c1ab8974921f) (w 0x132468480fb1a6e 0x22942e584b70a3a 0x18f431785b506ce 0x2ff44d689a1129e)) (q (w 0x16ac2d6890f12ca 0x16446ea8e5d0ca6 0x23ec07980210bb2 0x176455488831d7e) (w 0xd5e079802106d2 0xd5a487caa91105 0x34da1abc901151a 0xc94272491183f6)))) (q (q (q (w 0x245e0b389829227 0x13de35884f71c15 0x2a34358c369122d 0x24040798021127f) (w 0x2c4c26c435786ae 0x252619f89069203 0x1ec24d3cc9b18f9 0xbfe03d8c2705fe)) (q (w 0x59a4edcc0b0041 0xdbc00349f186d2 0x1fa439f801f02d2 0x15c43ee89d11936) (w 0x7e1b488fa800f 0x15d428384811739 0xda44c749f58ae2 0xfac2b184e8940f))) (q (q (w 0x28c61b380209447 0x2dca51fc36912c9 0xac0104a4580fa 0x292e0e88896948f) (w 0x28ba53ec36912e9 0x32dc0104a2f8d0e 0x177c73a8921127e 0x2724015886c927f)) (q (w 0x34c2589c021151f 0x27742848f7907fa 0x14fc175845906da 0xa5c64042eb8d3a) (w 0x22cc56e84811b36 0xc3454d8b2c87fb 0x174c10f8f1b0586 0x1f409383fd0796))))) (q (q (q (q (w 0x31241fec3750c76 0x18dc29b86e10d12 0xbac4978a9917fa 0x249c00181a110da) (w 0xd5c58986b51246 0x24fc2ef83690042 0x249c00182ea9537 0x2c9e55c8cb485d7)) (q (w 0x2a6c379892f05d6 0x24fc2ef83691626 0x92175c3571246 0xdb429f845913ba) (w 0xdbc1fe888e804b 0x18dc29b86e10d12 0x24bc54c86f317fa 0x12bc593807d004a))) (q (q (w 0x24fc2ef80211626 0x248c35a89270006 0xda4175867506ae 0xbae0898c46804b) (w 0x23941fec9491969 0x12747ad4025804a 0x2a3c1a246758926 0x3d6c7e1826911ca)) (q (w 0x26fc65683b902ee 0x1a5c49f83570cea 0x247c48e8d430bbe 0x247448f87bf0aba) (w 0xf847c14177804a 0x36ca4dfc421083e 0x3f0c23f826900a6 0x1a5c1dc8f5b0c7a)))) (q (q (q (w 0x247433a89bf082e 0xd12547c5df004a 0x5ee02a8a5d02f6 0x133c25685071451) (w 0xe9a54dc53f0996 0x103c54d802f05d6 0x26fc54783cb00aa 0x2a6449788b30bbe)) (q (w 0x247433a893f02ee 0x195c2e942eb804a 0xd14044823f083e 0x10cc093811b07d2) (w 0x14743e48d090992 0x36342ef86971166 0x103e62384b7123a 0x103a175c02505d6))) (q (q (w 0x18b4335440f804a 0x2a3e58c82490c5b 0x3f0c4df805304d2 0x103c2b486750c7a) (w 0x1a5c6c686f30852 0x24fc2b585df06ae 0x1344012891d0d6a 0x322a012c2eb02ee)) (q (w 0x2a34496417780f2 0xc844894025804a 0x150a175c025127e 0x280451587131206) (w 0x1d443ac81050fda 0xb945058d470ea6 0x14fc0118a4103fa 0x31d4706440f80fa))))))) (q (q (q (q (q (q (w 0x18f41f585d28a87 0x1a1c7168c748ceb 0x2aa2389c7c91c4e 0x241a3a9c0250bbe) (w 0x942ef8697066a 0x26fe76b80249227 0x150c66881130f9d 0x12d41758cdf0cea)) (q (w 0x841b388a50d2e 0xd5c01285df0056 0x1be44ba87531106 0x23ea175c93f18ce) (w 0x177c48982eb1d5a 0xbae63386f9004a 0x242c5c282e30ef5 0xb2429f807d0046))) (q (q (w 0x103c162864b058a 0xb9429f8a410b1a 0x2b0c48642e383fa 0x242c082870f0e0e) (w 0xb941718dd50c5e 0x32d419a802103fa 0x26fc47d807d1482 0x253c4d08965121e)) (q (w 0x177c1ab85b5131e 0x14fc63386f9004a 0xb8e1b4893f05d6 0xb8c0108cb70049) (w 0xb8c20a802485c7 0x21bc30b8a7085d7 0x24fc26883e519be 0x1a5c19c8aa918ce)))) (q (q (q (w 0x29f21abc0250bbe 0xbac0108c670df2 0x2d2a1abc2e306ae 0x195c4fa841f01f6) (w 0x278c2e987350fba 0x319c012824707d2 0xd5c29f82e30bbe 0x26848044247927e)) (q (w 0x241c80b8071129e 0x103e29f89eb0042 0x103c445887f0f75 0x5bc021802106ce) (w 0x18c21083bf02d2 0x15d407d848102de 0x1e3c39a87dd13ea 0xbac63386f913c6))) (q (q (w 0xb8c2ef86970672 0x24fc1ab853f004a 0x21fc2d14357848e 0x12e42b580f90a02) (w 0xce453883bf074a 0xc9418f8aa9048e 0x1be40f980250d2e 0x24fc1ab832118ce)) (q (w 0x21c207cc2e30bbe 0xefc1d280f90226 0xd5c0f9832114e2 0x8463386f9048e) (w 0x1a5c19c8aa905d6 0x24fc01282e30bbe 0xbac0108aa9159a 0x319c37c80250bbe))))) (q (q (q (q (w 0x944898b46804b 0x195c20f402598ce 0x2f14545805301f3 0x7ce2c880250622) (w 0x2a8a123c6530e71 0x350c2f28e4b077e 0x6c427a8a9c85c7 0x174c46684790992)) (q (w 0x22404a82690faa 0x1efc25a83e505c6 0x17a2171c5e50d2e 0x1cb2175c3b90896) (w 0xb8c4bb831f814a 0x17945778abd0042 0x84681834485c7 0x25fa192c4b90622))) (q (q (w 0xb8c192835785e2 0x942f2869700da 0xb840fe8b36864b 0x133c0948344881f) (w 0xdbc4d644159dee 0x229c54e903508f3 0x30fc20a8c750896 0x108420e83e907c2)) (q (w 0x169454e450191c2 0x28c22d2c9ad0926 0x229c6ea8689061a 0x169428d85311e3a) (w 0x1b42be84c5130a 0x30fc1f4841f0772 0x1a5c1718501077e 0xc94012831106e6)))) (q (q (q (w 0xd122bec5e511c2 0x229c264811b024e 0x124c54e836f096e 0x107c1dc8cab135a) (w 0x14041df8c3f07d2 0x94188869705c6 0x15f42f288e1064a 0x1a1c60c83a88a03)) (q (w 0x9418884c7082a 0x16922bec5e50d2e 0x104c2be844b1956 0xb8c192850111c2) (w 0x1a2c18683448827 0x5ec3ea84cb0126 0x94188841707d2 0x179434b806d11c2))) (q (q (w 0x104c192850105c6 0x1b4262830c8127 0x1a5c1718311068a 0x21c2f28c190d12) (w 0xc9404983bf0faa 0x2d1a0bdc0250a02 0x49c453857d86de 0x21c1a2817b173a)) (q (w 0x104c04983bf0faa 0x1a5c17183250a02 0x9418885e506e6 0x229c2be8c668127) (w 0x301c4c8417b824e 0x58c03e8345170a 0x94404989670622 0xb8e012802105c2)))))) (q (q (q (q (q (w 0x841718d031109 0x2d1a0bdc0fb02f6 0x23f42f3869107fa 0x820bdc4c302f6) (w 0x1fc1d442e3863e 0x8218fc1810396 0x1322192ca8d0e5a 0x34e2209c06d0ca2)) (q (w 0x104c19245018a72 0x158c0d1417b82f6 0x2bbc171432587d6 0x2ca41bd8c9285c7) (w 0x3bd41b18d8b14ae 0xac42d801d0a72 0xc44001899119a2 0x104e4b3807d134a))) (q (q (w 0x91e2c882470b59 0x15dc24184870826 0x275438287ad0fd2 0x5bc39a873b0e7e) (w 0xd04442807d0dae 0xff447e83690042 0x319c34b8985168e 0x1b401285df1da2)) (q (w 0x141c1d6809312ce 0x104e0bd84c50982 0x91a2bec6530b59 0x892123c5df00da) (w 0x27543ca905f1eb2 0x121c39a873d0ee2 0x232c5788a951c02 0x1f4015836d026e)))) (q (q (q (w 0xc0108341110a 0x8961b489a50622 0x7411283fd11f9 0x26145a3824719a2) (w 0x177c7688c670d2e 0xeb40498967004a 0x5ec26284c10a0e 0x88478d417b8826)) (q (w 0x1dc452b8f591ae6 0xdb4700836311ee 0x1cfc4d687ad0fd2 0x1f454a801b0e76) (w 0x2694188800304a2 0x8964b38137185e 0x229c54e852d17d9 0x39c08980210a56))) (q (q (w 0x13d406487d50016 0x20c404988e10406 0x28446fb84b500da 0x4945c8420382f6) (w 0x284410181290042 0x1bec23c420382f6 0xda45ec424798ce 0x26b412388a70a4a)) (q (w 0x91e633817b0df6 0x80c4bb816305c5 0xb8c11288fc85c7 0x1b40bd8831004a) (w 0x80c4bb8247130a 0xd0448342258126 0x6c4d68247996a 0x24c11288852026))))) (q (q (q (q (w 0x25dc036817b1062 0x2fcc37540938406 0x80e2a18cd082f7 0x8960078c75162d) (w 0x5ee323856702f5 0x2cc0d781b30359 0x159c54c41ad8a5e 0x18dc7b881ad1ebe)) (q (w 0x179c2da87b90c02 0x24c1b488a501f6 0x58c17c80470206 0x10e43008f5e835b) (w 0x14e41b38771114a 0x362402689cb0a7a 0x3d6438c817b0e92 0xc4400185b51342))) (q (q (w 0xbe402385e704a2 0xdd4170831b02c6 0x275477e837706f6 0x9409b81690e6a) (w 0x24c0d6836506d2 0x1345778020809b 0x6b678e841e82f7 0x299a171c41d0ba6)) (q (w 0xc6e1288949151a 0x2cf21fec36914cd 0x3b4443b431b8636 0x11e63238e348827) (w 0x2262209c2470825 0x2a3448b45a59d1e 0x1c241d244138826 0x29846fb8e0d021e)))) (q (q (q (w 0x223401045e7896a 0x23141d08ea68bd3 0x941888dd50c7a 0xe862ef84130636) (w 0xf847e1902d151d 0x337230bc63d0926 0x1bee1f5864b829a 0x141c2888ec10991)) (q (w 0xe92383c875096a 0x242413787a301d6 0x12d46fb8a612022 0x164418d80250622) (w 0x12dc677426f8bb2 0xd5c62d8a028e13 0xd1438989bb1026 0xc6c012831117c6))) (q (q (w 0x218c25385950bbe 0x24c1db836f107e 0x21a42098873051e 0x353a389c31b004a) (w 0xdb441d83631456 0xc14a853f08b2 0x70c6ae44598622 0x2ad418d8595024e)) (q (w 0x2a6431b83450d12 0x116404988df17fa 0x21a443e84130e26 0x177c18d80250622) (w 0xedc0e9883e8387 0x2a640de863688b3 0x2ad20dec5df0826 0x6f4049845988b2)))))))) (q (q (q (q (q (q (w 0x9443484130386 0x38a20dec8750636 0x116435d81c39c32 0x218c31e8869024e) (w 0x16445fe809306de 0x104c6f4831b004a 0x6f443c83690042 0x75c36941bd90ea)) (q (w 0x1b4e71f802088b3 0x16442d686530d21 0x1c4e2098de90bb2 0xdd41be86370125) (w 0x18de2ef8413004a 0x6f239cc9c90041 0xdbc52541bd848e 0x48609080208e93))) (q (q (w 0x13942e9812d1771 0xc445178c828ea7 0x10c12f47b9804a 0xc7439782e9027e) (w 0xb141108d41062e 0x1ae41b6877b0c26 0x1a744e186d11aa6 0x9418880030b6a)) (q (w 0xc6c434887d0c6e 0x2ba43c78a0113aa 0x1e4441283630f26 0x13442ef89c90e0e) (w 0x3c7a021c413037a 0x14ac7358b190c5a 0x38a431e86750932 0x20fc09381b10e12)))) (q (q (q (w 0x10c1b78a1d10c6 0xa3c34b84b50126 0xc6c18889c910d2 0x177c0de86b5004a) (w 0x10e48385950c6e 0xa1c1778acb0385 0x15cc0108dd30c7e 0x21e41b485911bd2)) (q (w 0x6f42098233048e 0x1b1a021c0430bbe 0x220a09fc6a90a36 0x6f602188791c2e) (w 0x263c00d86fb12d5 0x10c18d863d1bd2 0x179a0e1c1bd0826 0x321400d896b0a5a))) (q (q (w 0x10c119831b131e 0x3d1a110c1c3037a 0x172c25a86bf08aa 0x104c2b5826f0f46) (w 0x39742ec85910466 0x91e11081c3037a 0x2400a89c90c91 0x9418882470a32)) (q (w 0x16440e181bd0636 0x3d7a0e1c2210bb2 0x7cc23a84fd1eaa 0xc6c2c88de91cba) (w 0x8862f280430826 0x8411985a10289 0x27241108043131e 0x70e0e181bd0bca))))) (q (q (q (q (w 0x69a110c1bd1c42 0x25ac00d8d1d0b42 0xc6c119898f0442 0x1ffa0d3c1bd0086) (w 0x6f418d89c9096e 0x69c2ec85910386 0x23a422c885e8443 0x195c01a883d0f2e)) (q (w 0x25d447d87131dc2 0x10c72e89c9151a 0x6f4147809306fa 0x14642098de90c5e) (w 0x69c2c885d90442 0xc4418d81c3085e 0xf44884035804a 0x242432985ad1bbe))) (q (q (w 0x37a401a84bb1cba 0x70c0d385910bb2 0x104c18d80250622 0x38847af40358466) (w 0x64a0d3c0430c7a 0x14ac3e78f5f021a 0x1d4a0c9c9b11992 0xeb41f58afd0efa)) (q (w 0x64c08b8a110406 0x375434486870b1a 0x22942ef8595034e 0x84012863706ce) (w 0xc6c47d803501a2 0x80a08bc0430826 0xd9c4528595096a 0x45c2128043006a)))) (q (q (q (w 0x841b388a50236 0x334208bc04301a2 0x4b41d081cb0d0e 0x1a43c0885f1082) (w 0x46c08b89750a7e 0xa3c0498367114a 0x944b285950826 0xd4068802103fa)) (q (w 0x45e021831b11f6 0x45a0c9c531112d 0x2a344414117951a 0x32ac08bc1170086) (w 0x2aac30b8f5e834f 0xd9c452811b0e12 0x179434b85950622 0x3440108025022e))) (q (q (w 0xc6c0d380351106 0x7cc35140358086 0xdbc44b40438bca 0x1244738907c822f) (w 0x306420e41a78936 0x195c78c41bd87d2 0x10da0e1c5e5093a 0x278458041f3801e)) (q (w 0x58c188808f03ca 0x1f6a110c035004a 0x18fc11087cf152e 0xc440b085e51baa) (w 0x24c01a8163004a 0x8861b7889882c3 0x14bc0b08247922e 0x15a40e1842103e6)))))) (q (q (q (q (w 0x2a2c1f08a8d0de6 0x12d425c84c1037a 0x941888687096e 0x5862f2837315de) (w 0x205c3ed85932061 0x132c64e8a5d037b 0x6f41d341c38796 0xa3c04941bd8796)) (q (w 0x4b40128f2504df 0x91c01a8aef109a 0x146c28e84fb1c7e 0xee41de81bd0032) (w 0xf841f283e90386 0x179401a80250796 0x91a0e1c1611412 0x33da174c51b0a3a))) (q (q (w 0x124c31e83571dbe 0x6464e8aef0bca 0xc6e64e83b905d2 0xac47681550f71) (w 0x32741de8aef006a 0x104e1be88488743 0x9ba21bcba311f5 0xd409b85070826)) (q (w 0x8c45194413804a 0xc6c20983a088ab 0x9422a826e8637 0xe862f28507006a) (w 0x13d42e981ad1c95 0x1ee43df8e6b00a2 0x10c01588ed0f76 0x28241b98aef006a)))) (q (q (q (w 0x70c0b083a10bca 0x10e0108ed10636 0x112c0d6c4930029 0x104e0f28cf08743) (w 0xee40298fc30029 0x17941d08417083e 0xc6c021881705d2 0x840b08a090386)) (q (w 0x32ac48b40439da2 0x1324093889906de 0x16c1714161896e 0x26ec20941c380a2) (w 0xee478e8127002a 0x174c34384c70992 0x58c01283110ba2 0x17940b081c3006a))) (w 0x387 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1491011),(2,1176501089039917271056484411686916),(3,20771155060631400615686471342157381638),(5,125357748822163),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,1139536063473451095),(15,138549739823144),(16,1474612),(17,3579091736498683846664),(18,16711999542),(21,8412530502476195242009),(22,7674764365205163180177),(26,16711999512),(29,436899747497435206),(31,7416329789343385321605),(33,1121523315640967220),(34,2535563673064448460006931931799569),(35,76473081297118850762317849),(36,77078245336349749439611014),(38,616563961265769125533633126425),(52,3579091728799552012305),(54,17047003262),(73,139654688727166),(77,1117003217700716560),(81,900812294652559497),(82,1139537711398584407),(92,1216014784571498502),(94,71938096854073946101915783),(100,15503908999),(104,138550613057660),(106,1035951624051941576),(109,7674566190327542120583),(111,905324690909896837),(114,7674624745370176069774),(116,828761847507263621),(117,8338914727846705537171),(119,1121522215256924358),(121,127008962437301),(122,125908511482057),(123,139102650605716),(124,9482702941754490405000),(132,85772107948056),(139,117658214178902),(140,548888),(144,10268876852),(158,1992356458997280194564),(159,16980476123),(160,12101501001654058819601),(162,125354795368501),(167,140204712927415),(169,1842040974185283630),(176,75263897403268016039698528),(179,138555177050236),(181,16979828883),(185,194067963387921),(186,828746454008995975),(187,29319919473868718924267537),(189,75264155427950332706742297),(190,1585320401457242185),(201,1139532216121606172),(203,9298167918982014861459),(208,140754199945369),(209,14899929286),(210,6383294111765882896517),(211,68010121084113462272213138),(214,981899631423725703),(216,14094540948),(218,7674638251220450508936),(221,8228184702363708260488),(222,38552297669042826323739822936967012377),(224,1148548762098712766),(225,41376907160087586016411024200091885664),(228,932349587209011350),(229,5903665252851260727429),(241,69823583474385069829947537),(243,140754468700333),(244,1139538264174731440),(245,139103322169492),(246,1139532215585407016),(247,1121500773102297223),(248,1335421),(249,8043730788922128744582),(250,140204444491933),(251,15369576611),(253,69823915677937120580886660),(257,8412661166796424061076),(258,732948758531360015135107252228),(268,810742502202318980),(269,1026915284316102788),(270,1026919682362613892),(272,123155772317792),(274,981897979001733253),(278,3800358072196891090951),(279,465552803077886752121695516220810607116306),(280,1022608598670229528097451335705),(281,1335320),(290,16912310325),(291,1135044010328686688),(292,819750800968704134),(293,628943060570866151695617171481),(294,1035923583082487942),(295,1035927981128999046),(297,3579091728801498013704),(298,16980582584),(299,6493974569610130817159),(304,14765301893),(307,1139547610225057992),(311,16711999614),(315,38085074311363111413989420),(318,126457260597391),(320,38388006882169101574660118),(321,136901480063124),(322,38388006895679900456771609),(323,102266259734690),(325,6789217058628868120709),(327,17114800359),(328,810733705035423879),(330,14093884498192760496183),(331,1153052362061512877),(333,1144051203006496840),(334,138554371768461),(338,886454532439467932373360123908),(342,4787215711312213236697871265726632),(343,1720444885033271343),(345,8412661163496614076548),(348,72241213829253783685759111),(349,9445872514449094074537),(350,59244043621148172366184581),(351,9187519006129992007815),(366,139103322169540),(370,391842307055493139),(371,21103644603738430964414112925221240876),(373,8523391170284894077097),(379,4685936918815998140441),(383,240182433026567651508648845329),(393,1121513967308472406),(394,130868544510761266101559304),(399,4279989567306056674019465418129553),(400,1121523314164293729),(401,123708548292741),(402,15503909071),(409,12282175540),(414,16980385952),(422,31133566412661803815411720),(423,886396201694690895436865437737),(424,1396149973305188390),(425,12654930343813439741990),(426,1013423726082072711),(427,12148048019),(428,122060220809351),(429,9150634525732254580777),(430,1126004372998119581),(441,140754200355017),(448,968374533722300513),(449,38387896273771052065546287),(450,125906363785385),(452,1148522920622260386),(453,14352044305545041469484),(455,3948067158065498464297),(457,140204511453359),(458,4686035996358532849689),(461,80273342496835),(463,188022797295683),(466,887298196832829572),(467,896305396087570564),(468,950348591616016516),(469,124804368744580),(472,828762948898177174),(474,574473397017020715468198314121),(475,38388006895679899986894865),(484,1026932878649892996),(486,1153061707440578720),(489,1139528916379541661),(492,16980582632),(493,1400689311288639550),(494,31133049917346786107006998),(505,1035945575865450695),(506,963883583378350214),(507,1035941177416278150),(508,1035945575865442438),(510,9298280511165211934744),(511,11363649242107861958661),(512,5071152112789361013403091452731526),(515,9445881507354093674656),(516,9187550532427432140998),(517,279253416688271382),(518,1153045214564819104),(519,30528992813382848521510932),(522,66498336552729479853965445),(525,8449545648294411444359),(529,15053020595190753755202),(531,923326993851793540),(532,1144037465621446861),(533,1771072099553237975057),(534,932334193106534532),(536,1333105624627838993),(537,986377388634980484),(538,1720480069539602523),(539,138549740666920),(541,13208332681420103868489),(542,307041169708493862060008423452),(543,1126023616599310493),(544,1117010918779699332),(546,986376289861664908),(550,1044961022799651021),(554,574473998380409086857487769625),(557,9335043405928150999180),(560,20937876489859058136833828505528745992),(562,13209454080476299665487),(564,13134644785966536564809),(568,7785431311701242953865),(571,13134568224772871233541),(572,9445881510652964102334),(573,1135037413527888044),(574,9408807865323961450646),(583,262470492148165809933201719312),(597,140204712845519),(601,10920936384940078211079),(606,71939646596776408078729384),(618,140752589643936),(619,70126147051756743531069572),(621,125909182669001),(631,15237452008780970213426),(632,210564999929897),(633,76775349870719781553152165),(635,8523427207879213932722),(636,8032705751221024314995693410861085),(639,139102650998985),(640,1540284404982276118),(641,1035949974515990728),(642,1265581320789745743),(651,140754468741339),(659,7342659925882862485639),(660,990910129280024709),(661,118211594543254),(665,1139547059999326365),(673,115462546628741),(675,20937876497285489741964483696322510914),(678,14899929235),(695,12987079838376689000521),(697,127008962699471),(700,31133566376633007601950745),(701,31133566345106709893292054),(702,9482702941756369682596),(705,1013431975908999325),(707,77380403053827703516528797),(709,1512804164575395192840),(713,4685909891719534927897),(715,1148554259388358860),(718,1017935026518900883),(720,1139521217516249241),(721,9298167939327006572692),(722,9335061425821332537372),(723,8449626711987857039533),(728,567044850418962585529831628948),(734,1612356293946564646),(736,13208364209364596613161),(737,75566460935595447331471538),(738,279245719435616264),(739,1153058409375260853),(740,828748653367836820),(741,8707908163813708087502),(746,1013428127752880263),(756,968375084887621684),(762,1062975419631083684),(767,8486484173537817460935),(768,17114554525),(771,9408884439714182652111),(772,14093884496543895789647),(773,127008962420909),(774,12101960372664676982809),(775,120958628569236),(778,1031445275376517253),(780,1639378441399271468),(789,986396082614501511),(790,623993719446414914264226988207),(796,1648386740299874350),(801,17114800357),(805,118211393142937),(806,1139534415682732237),(807,628945781760990156851004973196),(808,116010624778388),(810,463918594066161671),(812,314474552821487180410968883246),(831,77077507502626044510847176),(839,5172633494215048101902095211765894),(849,1121527164602982598),(850,1445725305884565583),(856,138555175993397),(857,1144052860663316666),(861,120407261946004),(870,4685896367176019271718),(871,120959433679001),(873,84672462872628),(875,29319919527911915526496276),(876,1157563659545469103),(877,1157563659545428159),(882,2695441),(888,140202833838225),(897,1751936540138848260),(898,3481897),(900,14698127508),(901,139104865722574),(902,1751958533056086060),(903,1823994134176776196),(904,140754602909886),(906,138001058529332),(907,123709488234653),(908,1769972931565568044),(909,3800421130838347137049),(910,1585320401322975249),(911,140754199715892),(912,1032519373351505834276999733268),(913,3318031),(914,905324690909896839),(915,905309847033135249),(917,120960708944025),(918,139654889193525),(920,25994340335139282386731012),(921,136904567095465),(924,136904768167988),(926,3514649),(927,3547417),(928,3318043),(930,122060556394658),(932,963858841212002390),(933,1031438677367398553),(934,17114833101),(935,6789122479188066500624),(938,140203236565127),(939,1771072099553237975048),(941,3547433),(942,14352044320389790793794),(943,59485508650031222213458178638443257922),(944,1783483730447679532),(945,14794766178158820032578),(946,1819512527466643500),(947,1842030525603495980),(949,12130544221903226470881691335905116169),(950,38387896273771049448300582),(951,11252991316006586122306),(952,14942340130748496445506),(954,2531609),(955,140212620182001502745039476981979731525657),(956,139103053660188),(957,4095636594410358423596),(960,4685909891718528278550),(963,3547447),(964,1067478469435760772),(965,1860056471401062422),(966,12618144960200965808201),(971,3547457),(972,9445872512799222644937),(973,67103315912816914985099409),(974,139104932528297),(976,125908847091913),(977,125908712800453),(978,3318109),(981,3449161),(982,3481929),(983,1616836251590639624),(985,124826092304153396034289690),(986,13758783636),(987,140203706269883),(988,9187518998432269533334),(989,756685010740740136),(990,1026900988382969956),(991,127008492937417),(992,1040457422433755271),(994,3449175),(995,4685936917164583174191),(996,115462211084421),(998,900800198816596040),(999,1134987379439861884),(1000,68916889186245737712976029),(1001,1044961019980849285),(1002,1143994578694602878),(1004,113260906021007),(1005,963850593599782998),(1010,1932097572630503441),(1011,819735405523927094),(1014,3416421),(1015,1148554809278128309),(1016,126454307012661),(1019,255046176679795866753950859272),(1021,3449191),(1022,3481959),(1025,99515802632216),(1027,1837536825003573292),(1029,1010196854899879905402200621122),(1030,1035908187637710950),(1031,144296838723706290205792430200727596605444),(1032,8117504253867792375965),(1033,684627416702812184),(1034,21103644608692608973194863281422131204),(1035,1008886589873487968),(1036,1153058404005642264),(1037,1040453574143000708),(1038,13023761630398553096200),(1039,139103322128532),(1040,999917328870793351),(1041,140754468692168),(1043,9335174025161019752520),(1044,968389382095954055),(1045,1589840494832894014),(1046,572017632124321840),(1047,1585335794821341201),(1048,1121523316177797284),(1049,1396172513025081391),(1056,88520953921552),(1057,5192928277476289123064483268444294),(1058,1121522216464916676),(1062,68916667739741308687400985),(1063,9335065921724982919302),(1065,3456759802610970293228846808983953707041439748),(1067,127558852591779),(1069,1333121018059104264),(1074,589330793883527979947219402920),(1075,123708817088660),(1077,8560226112736668975239),(1080,16912711733),(1087,12282208403),(1091,140202833838287),(1092,1044962121505898659),(1097,125909182521480),(1104,4685936895723636596744),(1108,968389382498730167),(1110,9150490364358582894632),(1111,123709488226505),(1112,138550612819992),(1114,824256599484973119),(1115,136354073264332),(1116,129757943210147),(1117,140203236565158),(1118,9408974512256620175567),(1119,9187491968584946090036),(1120,8117382633035467374724),(1124,76170591772475986719899784),(1125,29319661214948087363190792),(1127,17114833125),(1128,100066027552821),(1129,139103590449315),(1130,75264081897717705106325636),(1131,13134545706772720951337),(1133,14942159953224739758086),(1135,140204444541112),(1137,58488547095799759462933123253595029532),(1140,1441221703438245905),(1147,12987985061900783788040),(1151,2576175538225075449395465035399212),(1152,3579091739247999762454),(1153,107607384908447333017559113),(1154,633897239760711477158175252662),(1155,1474685),(1158,14906410433264178602025),(1162,1148541614937571529),(1163,138555176222816),(1164,139103590490260),(1165,1148541615004549255),(1172,1035942826683719814),(1177,68916889267324277317238932),(1179,140754468380829),(1181,140204444295352),(1185,140754468577477),(1186,1153045213423935648),(1187,7261734054629727131314445433454662),(1190,136349240836228),(1192,5050887035553782858534216700076057),(1194,1153045213625295005),(1200,1585335794821480477),(1208,12101424440460393652249),(1221,15089828501747556081668),(1226,15101255863),(1231,1135030266232430748),(1233,255046176679795871702692831273),(1235,8052963448264860111174443603304473),(1239,932334193576419462),(1240,9298127371192272715900),(1241,1153045214095057056),(1242,860288146155643045),(1243,1950092727203282982),(1244,2892057),(1245,8560329696077853892743),(1246,828761848849604741),(1248,1878056574447427625),(1249,1720444885033271358),(1250,70126147096801536703266948),(1251,123709488013469),(1252,136904768397465),(1253,3468379737509561810964),(1254,3468379737509561810952),(1255,1148536116574019782),(1256,3383639),(1257,2810185),(1258,3383607),(1259,1765480330611507246),(1260,2287643992258225815572),(1261,101167016386612),(1262,4612235513113774637133),(1263,3449113),(1266,1153061708313116883),(1267,1153045214564942031),(1268,10367462027677024051225),(1269,423386195406520339),(1270,2951807851951399550984),(1271,12655038443398636167190),(1272,138555177050165),(1273,262474118076930293647676858374),(1275,16846127252),(1276,1153060608667254932),(1277,1396149973036736534),(1278,140754603188429),(1279,17114521753),(1280,3383679),(1282,1013428127551529110),(1283,138553766740021),(1284,115462211281029),(1286,1612349146651205702),(1287,120960373399705),(1288,14430011540),(1289,140754603188444),(1290,3579091739247999860758),(1291,4686022494356415168604),(1292,210562987049040),(1293,101715093651496),(1294,175926021529617),(1295,1261055727171215367),(1296,17114521750),(1297,1040449725517127830),(1298,7674638256168252850309),(1299,9408902454662783434928),(1300,3579091739247999860806),(1301,3514721),(1302,436899746759032880),(1306,123709152665801),(1307,32038674262801896899411984),(1308,122060220735623),(1309,140202162593927),(1310,1720444884831944759),(1311,138551887462453),(1312,423386198627786759),(1313,140754200109240),(1314,64987510873690425371467801),(1315,8412152194057900466201),(1316,1337624621243465764),(1318,136902687924377),(1319,136349710721076),(1320,9445872512799558303901),(1321,8043748802220925706402),(1322,1585335794821341257),(1323,262470492037476332793191841836),(1324,9408839381174900383916),(1325,12349513875),(1327,7933005284632488460420),(1328,14765711508),(1329,17114800360),(1330,13134536684179162431493),(1331,9298280511169976664088),(1332,139102315061396),(1333,1819524075560099884),(1334,101167352160404),(1335,1044947826982305928),(1337,3416373),(1338,140754468700365),(1339,140754468577437),(1340,118211594494087),(1341,1153058409375244457),(1342,138552827101237),(1343,140754468700269),(1344,125908511432852),(1345,123709756448921),(1346,3383655),(1347,631425288949317887835567218888),(1348,1720444883154198590),(1349,616563963369035775440288284806),(1350,16980582631),(1352,17114833121),(1353,101167217918109),(1354,1261048030589820950),(1355,4686035998007800291353),(1359,138551888150600),(1360,1148555359906676919),(1361,1144032512986611838),(1362,1261037034399662085),(1363,1031423832416952468),(1364,136904768413849),(1365,112713432014996),(1366,10920927384338228887560),(1367,999908529421893767),(1368,14899929238),(1369,71939646587759314225987749),(1370,85772108537880),(1371,139104932864169),(1372,1121498015665127448),(1373,63475837468670134038831197),(1375,1396185707164614694),(1376,14130701413051953504329),(1378,42207532655818064223487422742362464392),(1379,14698602646),(1380,1044961022799585444),(1381,1017933926738911410),(1382,138548666081304),(1383,3579091732649990455304),(1384,2951807853050911162376),(1385,89464237222577360865640473),(1386,9187523483888545759384),(1387,3137879),(1388,936859236700397701),(1389,3579082725450735730696),(1390,3579091732649990471688),(1391,1153061709319880926),(1392,38387896201690914952200230),(1393,900803498021822473),(1394,9445872497403442266260),(1395,1121496924677243028),(1396,3449129),(1397,9371909852130196578344),(1398,120957017759891),(1399,136904701288617),(1400,3579082725450735714312),(1401,12618144956902162448454),(1402,139102919516317),(1403,9335097462319832735945),(1404,175930383720496),(1405,1396149973036736550),(1406,13134536697924198768681),(1407,4686022487209388245054),(1409,31133049917338539434254358),(1410,10920927384338698674214),(1411,12618036865012607426579),(1412,1396185707164639270),(1413,15237402456538739040278),(1414,70126220951332925597876358),(1415,1387199398496583700),(1416,77380034150470326601253037),(1418,16980476129),(1420,833265998501306502),(1421,1148555905367113890),(1422,4685909891718528278553),(1423,62870636653085369849487502),(1424,139104932520105),(1425,3514697),(1426,24181209932205710035435528),(1428,1787965337157812228),(1431,67102135271651103778979985),(1432,1261030437330010129),(1434,115457101795687044351639596),(1435,30528992813381748808515604),(1436,936844940499099788),(1437,101167352160420),(1439,16644276349),(1440,1049454175321366676),(1441,9335115471767049961634),(1442,14610298737421724516418),(1443,141303955308668),(1444,10367398970685036765209),(1447,7674638254518985392264),(1448,8560271145434071761029),(1449,136901480063109),(1450,196264503443464),(1451,2695449),(1452,70125372288514444963946661),(1453,1130504673687797908),(1454,1860056471401062438),(1455,29319919473868719998050326),(1456,8117274541696474030134),(1457,136901480063140),(1458,279245718563242001),(1459,756683907134595081),(1460,154487894016080),(1461,3579082725447514095624),(1462,29319144656548039114235912),(1463,140752589652175),(1464,1720444882952634419),(1466,2287643984011888607240),(1467,125907571515539),(1468,222108462727197),(1469,1261038134985170951),(1470,2629913),(1471,279249566853939220),(1473,140203236532443),(1475,1002816059322052934992117514246),(1476,14429167637),(1477,153940822007830),(1478,990878239617589388),(1479,990887036314615953),(1481,125908846616709),(1482,136904768413877),(1483,138550679355445),(1484,1071983720075149383),(1485,138548935098421),(1486,9187519001181518635156),(1487,1116979029250982020),(1488,1044961022799282309),(1490,137454121574547),(1491,141303955308597),(1492,102266460979345),(1493,3579091736498750930966),(1494,2951807853050911178760),(1496,125908846542981),(1497,1040442027123286151),(1498,136904767946876),(1499,801727055402270867),(1502,163279154610184),(1503,7674638264415596716168),(1504,115462211051653),(1505,532374972757682964120619630737),(1509,63473212927221098099327446318045315116),(1510,14430027926),(1511,1117010917370028164),(1512,900799093062967305),(1513,136904567234744),(1514,314470321470415540720478142508),(1515,60150848751903525773131908),(1517,968375087236694163),(1519,628928550730809070446285496345),(1520,118210654445701),(1524,7748321630426986422324),(1525,8597128604233911148692),(1527,139104865788000),(1528,633901773896041289189075361833),(1530,1153045214564835488),(1532,1153045214095073440),(1535,8377090783557520657217196267331657),(1536,828750302635278469),(1538,120956547833989),(1539,136904701681848),(1540,84628017435285879810891796),(1541,101167217918105),(1542,828761848245624985),(1543,8781474434586324025489),(1544,9445872513896452309154),(1545,140754468831457),(1547,140754468946149),(1548,1044962122310688903),(1549,115461875736729),(1551,16711491737),(1552,118210654806169),(1553,1013430327111630998),(1554,125909182554260),(1556,31133566403653505653219348),(1557,544758600627463339923745218568),(1558,140754468700356),(1559,436896997912944662),(1561,14429757573),(1562,8301827554674377588872),(1563,8117310574342186369157),(1564,13208332683068834390054),(1565,16980582569),(1566,12101519016052702519301),(1567,69822882403525879189782660),(1568,89464311009554755215458329),(1569,1121496923267866772),(1570,1720444885033402430),(1571,100066028134454),(1572,138550680191030),(1573,9445881505702342918306),(1574,126454307201126),(1575,138553901416550),(1576,109961632784456),(1577,999917328870719671),(1578,140200014946457),(1579,9445881510652762488994),(1582,136904298799288),(1583,127557107785864),(1584,139104932864184),(1585,140754468831389),(1586,140754603188381),(1587,17181909223),(1588,101167217918085),(1589,1261048030455603207),(1591,15385147566807594008612),(1593,108202661339699891323461673),(1594,121509860581509),(1595,14647012062339038109700),(1596,139104060407987),(1597,140204444524769),(1598,983009019209995691254937231378),(1599,13208364209366676987945),(1600,9408654724793481052317),(1603,118209647976595),(1604,31133566403654604560826376),(1605,3579091732646768836616),(1606,4686035998008270356542),(1607,1585336894333083677),(1608,125908243038405),(1609,1396149973036507155),(1610,140752589529248),(1611,589329584920166268654061821960),(1612,84627611602420354080899078),(1613,1540282755445891091),(1614,13154820243),(1615,108313439338637),(1617,120960373399709),(1618,139102315258013),(1619,17114833053),(1620,13208332681418425950249),(1621,16980582601),(1623,116010826244244),(1624,77380661366798129219485894),(1625,136354073288905),(1626,16711999672),(1629,1148536116574019785),(1630,139103322087625),(1631,120960373399685),(1632,136354408882380),(1633,1117010919182401686),(1634,2150190453584401416457259327856658),(1635,14094708658021262041135),(1637,127008023134343),(1638,8117513257767505510534),(1639,123709756727446),(1640,1026936177184374916),(1641,13023973324872827199510),(1642,1121520017173348559),(1643,68916889231292180219560093),(1644,1396163716931960851),(1645,120960708944029),(1648,136353871487108),(1649,1720444884831576111),(1650,1720444882952527919),(1651,1261037034668236808),(1652,140754468774075),(1653,1333088032240345093),(1654,1031446924644434117),(1656,8818584112558756855958),(1657,2941239),(1658,1076488417469587590),(1660,210015244607582),(1661,3854113441943198152676959230550089),(1662,2804229396311583113222),(1664,13209454080476500992079),(1666,8412697197792869286036),(1667,6789226075723727536263),(1668,14765236371),(1669,1396146124343336982),(1671,140204377366732),(1672,1585320401457192977),(1673,59243416400319521383055493),(1674,4665484109443757495728421985124487),(1675,99515802632220),(1676,1459210814321369092),(1677,1603340847884836932),(1679,8032705751221024315005589015511069),(1680,1153061707238965410),(1681,122408425186410819356295234),(1682,968378385771675814),(1683,140203236532407),(1684,1612345298225651719),(1685,120960709066900),(1686,120960708673605),(1687,16980582629),(1690,19949194611138482535448580),(1691,108312969494662),(1694,1148555359436914863),(1695,1148555359436914878),(1697,127008023060630),(1698,14093884498193632993367),(1699,1771072098453726330888),(1700,1148544912062988454),(1701,14094897809208564785231),(1703,58488567378209363114513462012817031212),(1704,1540300897656692758),(1705,14093884496543492988990),(1706,14765432979),(1707,120960708747417),(1708,9408654726442077364369),(1709,14428971029),(1711,17114800329),(1712,479138343962291101425352960164701283926060),(1713,118210990350469),(1714,932341890627543180),(1715,127008023109777),(1716,17114833116),(1717,855784546460033047),(1718,118211594543305),(1719,184667377609375761),(1720,1044945627757289607),(1721,1819512527466668073),(1722,1044962122311065775),(1723,17114833069),(1724,828750302635278483),(1725,8117351107838344331409),(1727,74961075566961964667256977),(1728,15436906723),(1729,1044949476249747589),(1730,4685909891718528237593),(1731,1589797059492626440),(1734,17181909193),(1735,1144052860663341242),(1736,136354543149262),(1739,72241878047169870420320452),(1740,8117490718327281189009),(1741,140754603163823),(1742,1035950524204638342),(1743,756688860172288040),(1744,175926021578769),(1745,139103322013844),(1746,1153060609606852828),(1747,101167217770649),(1749,15101255833),(1750,31133418946813199999639560),(1751,139104932896993),(1752,9297915671219567656989),(1754,1148518522240155798),(1755,1603411766250586180),(1756,7010555477762455486575),(1757,140204444549304),(1758,139103053660256),(1760,8486470663288422318214),(1761,1148557009912447198),(1763,101165338599559),(1764,8153897781426362400790),(1765,140754200109225),(1766,828750302635262087),(1767,62870636653085369849487496),(1768,120960977502356),(1769,1044961022799421613),(1770,9187550532977523703905),(1771,129757876101284),(1772,140754200338616),(1773,140204444524728),(1774,55616491367525793297211525),(1776,824251100920053800),(1777,140204713124069),(1778,140204713124060),(1780,1121527164602982497),(1781,127008962322565),(1782,33249260510085932839911446),(1783,1153061706232332450),(1784,2924897),(1787,14765711556),(1788,125908847050953),(1790,118210789040263),(1791,3579082721599223398417),(1792,563003285842878486),(1793,1153045214564786336),(1794,9445746397714998100125),(1795,12617964804669589348377),(1796,1616862088905768998),(1797,1126026915805282482),(1798,14765670533),(1800,887310293809660038),(1801,1396185707164639254),(1802,86321931657268),(1804,1040457422635385037),(1805,1720444884026613847),(1806,140204712960220),(1807,3579082725447514112020),(1808,14698602649),(1809,140754602934447),(1810,1153045214564942025),(1811,120959769223301),(1813,2576128491667288936085707345477676),(1814,127008761307337),(1815,9408884439714182586569),(1816,8301967182757513920662),(1817,1153061709118496990),(1819,1153061707440578750),(1820,1148519072331612326),(1821,1720444885033271351),(1822,14647043593583743614985),(1825,139104932921528),(1826,1720444884832075831),(1827,125908175888532),(1828,1153061708313141438),(1830,140754602811582),(1831,139105000063133),(1832,9408879935014238273736),(1833,16711950520),(1835,215426352508498191853126230041),(1837,4685968444013859700798),(1840,887310291930628229),(1841,631425288912419899384035377314),(1842,140204444549345),(1843,17181909221),(1844,7563957791726800871560),(1845,118211594215559),(1846,122060220784775),(1847,14899929223),(1849,1040453574143393927),(1850,16712007905),(1851,8781663611061588770958),(1852,1139538264443338916),(1853,16711983329),(1856,12618036865012607639574),(1857,1139541011276013700),(1858,140204713115831),(1859,16711950537),(1860,1261048029516054545),(1862,139102315061401),(1863,139102650605721),(1864,1044948926493917320),(1865,8560329692229227577479),(1867,123709488177287),(1868,125908846977172),(1869,1031445274437263513),(1870,9445881507354093740240),(1872,1013430876330598560),(1876,124809335308436),(1879,193520556818509),(1880,31133566520765789206003734),(1882,16711753912),(1883,140754199961781),(1885,10331005444226245926920),(1886,139104932921569),(1889,1261030437329993745),(1890,1044945627757215877),(1892,950360688592978068),(1894,1010265461440143036158426333250),(1895,17614238568165740544017971682778382365),(1896,16711999713),(1897,139104932520089),(1898,307041169708493860410606764060),(1900,8412679160296561352741),(1901,9298059812248247607377),(1903,1071984268623061157),(1905,1008926177124515936),(1907,13134536697924534214661),(1908,124833028351988749761298454),(1909,11363649242107862130708),(1911,1153060608667254963),(1915,120959769190533),(1916,990907379897245829),(1917,1071983720074371111),(1919,1022421581300023446),(1921,9445872502353862181033),(1922,1071984270166999175),(1924,11437445230550093045801),(1926,968375085693083795),(1927,38387195256937462955900969),(1928,1035941177416278183),(1930,136349710721077),(1931,115461676867485035196833886),(1933,2693503884329522348057),(1934,1076480171736342663),(1936,100617461989529),(1937,7342691439533838475398),(1940,139103322169477),(1941,2150158270771006118244577152786476),(1942,10773132750418941878293),(1943,224857241853998),(1944,124826276812127629019258942),(1945,38388006954235494054682697),(1946,2150190453584401461496005454520324),(1948,8560226109437932413073),(1949,309517049676330112222436474926),(1950,37782842978067640652152878),(1951,119688342114800850189107244),(1952,140754199961753),(1956,4685968444013389733913),(1957,140203236565190),(1958,1139536613296603300),(1960,129757876101316),(1963,70126184003803232857030790),(1964,1819512527802261548),(1969,1035947774888738918),(1972,828750302635261975),(1973,981897982156013608),(1975,140204712902818),(1976,140200551743650),(1977,222108462784558),(1978,1603338098971279396),(1979,756693258352263196),(1980,309517049676330112222436376620),(1981,3800421130838347161625),(1982,16980385945),(1983,105015642783906),(1984,9445881521098123239623),(1987,1008906931979452512),(1989,136351724003460),(1990,136349710737540),(1991,1044962122311000230),(1992,1261055728110739476),(1994,136354543165644),(1996,84122774044726),(1997,1400679964164792358),(1999,9408979025202364457129),(2000,31133418946813199999688726),(2002,139103724937380),(2003,125907840344228),(2004,1044962114592628775),(2008,824256600089084054),(2012,7674777876553801015432),(2013,30528070408622419048865812),(2014,21103644531930653950168080560643186694),(2015,4685968442362444505105),(2016,3800421132487614603289),(2017,127007486189734),(2018,140204712976546),(2020,12101501001654192971784),(2021,6641530511650326749316),(2022,3984960646211910934569),(2023,139100570427549),(2024,136904834859108),(2027,139104932667576),(2029,139104060399773),(2030,1117003218775326857),(2031,8560320698774204096645),(2034,8781695141206782714022),(2035,981897982156275784),(2037,1153060607593136290),(2039,1148544363783618662),(2040,15638257736),(2041,936844940499099784),(2042,1153051262549614759),(2044,9335183030162929844424),(2046,38387195238940657974698025),(2048,67102135271651103980306574),(2049,1585320401457242129),(2052,32038969428721473016610820),(2053,433311053604868139712348897324),(2054,512560070679870683213390626860),(2055,1585320400316342301),(2056,1044961022799741061),(2058,29319919473868719998050324),(2059,175930383654953),(2061,1040432131183337622),(2062,9150274191577006022788),(2063,16644276277),(2065,8781695141208057848015),(2066,1261048029516038161),(2068,1130507972356915350),(2069,1148557008100360354),(2070,8560226109437932413063),(2072,127558852305022),(2073,124809201172684),(2074,16980336836),(2075,10330568524684251570193),(2080,12618144956902430924870),(2081,139103053307932),(2083,1117002668414541833),(2086,1540300898059345987),(2087,175925551816745),(2088,990879889489010821),(2089,127008962584740),(2090,15200572009439448866836),(2092,140204713124047),(2094,139104932405401),(2095,14906410421715883859997),(2097,12349366324),(2098,990907379897245849),(2101,1261037035473543173),(2102,68916298890444174362026125),(2103,5152286701149666038394332898271368),(2106,32039854985043497655377966),(2107,15089733919008555704326),(2111,99135717629532080812924953),(2113,32038969397186929776181252),(2114,32038969397186930246066182),(2115,1044949476249731207),(2116,1143996227424518168),(2117,855784546461073543),(2118,119860794826885),(2119,12618036868861837647879),(2120,71939646596776410226475208),(2121,1040435979809603719),(2122,8744788123567038808212),(2123,633902378469631560945920024617),(2130,139104865722421)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2733144 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14c20f8a6f0359 0x5860b085e50386 0x2a2c40b86871411 0x2bbc012831102c2) (w 0xefc20a41619aaa 0x205c1f48160835b 0x179434b81ad1aaa 0x586012831115de)) (q (w 0x5a439a823104dd 0xd4012813701f6 0x12dc78e85cc8387 0xb8e26484cf0d0e) (w 0x70e01a81c30055 0x24c2bb86ed1b61 0x1cd439f82310fd2 0xba601a80251f22))) (q (q (w 0xba447684b514f1 0x49c82981c31116 0x120417180fb060a 0x179434b837315de) (w 0x23b47a4826e8387 0x732174c035004a 0x3d2404986dd0dbe 0xd401282e90056)) (q (w 0x174c0f2862f15de 0x13c02981270f72 0x26ec20f8b9d00a2 0xd40b181c301de) (w 0x5842f2837315de 0x13c1d58a8a809f 0x179434b81ad1aaa 0x13e012831115de)))) (q (q (q (w 0x13c1f283e90379 0x3b440218d55035a 0x9418885e50d2e 0x10e0108aef006a) (w 0x134432988b90055 0x177c63388890b9e 0x1eec1d583a70642 0x13e5778035102e)) (q (w 0x23bc4ac8e5712d1 0x24c2c9884c81df 0x11d40778dd50d1e 0xfd41d683c708e6) (w 0x1a1c25a84cf1d92 0x4a41308683095a 0x941e5804f197e 0x13e6aa8aef006a))) (q (q (w 0x32fc09482610ca1 0xeac2ef8b0c82c3 0x94188804f02c2 0x36a027cd5515de) (w 0x1a1c1e484531832 0x74c66884cf05c6 0x21541108009024e 0x1bcc049837d16ca)) (q (w 0x25a400d8137122e 0x2bbc01a802511de 0x36e2ef8691009e 0x1cd454a8a9712c9) (w 0x58613781370462 0x2bbc012884d0036 0x213400d8437006a 0x1120d6caef006a))))) (q (q (q (q (w 0xd8c6178e011e56 0x23d447588fb108e 0x70e09b83110006 0xa4c14480dd02c2) (w 0x10e402b830d0436 0xf2422985d11832 0x133c171868b0d0e 0x6c0d6812719a2)) (q (w 0xd401280db109a 0x177c027800915de 0x15f2064c04f0192 0x1a5c34884c9060a) (w 0x1e8c15f40db8b22 0x130c84a41618c7a 0xc1441842218d16 0x12dc0b04231899e))) (q (q (w 0x177c06486a301b6 0x1e8c11840c9809e 0x2f440e14161980e 0xa4c14480dd02da) (w 0x16409b830d0436 0x114c224843900aa 0x2434584c3002a 0x381c3e5873f0036)) (q (w 0x5841d680ef109a 0x13c1f883ef096e 0x2bbc25680c90796 0x302202cc035004a) (w 0x23bc4ac896913d2 0x3ec09385df035a 0x12dc0b08059099e 0x2bbc01a8025095a)))) (q (q (q (w 0x3241f883ef0796 0x2d246044059809e 0x3be477895912d2 0x9407785df0359) (w 0xfc41e58aef006a 0x131c1d6804f0192 0x164264812701f6 0x176406d85ce81df)) (q (w 0x17c02c80ef0b22 0x84768804f0192 0x21344b4404f8086 0x17e3c5873480b3) (w 0x172c143830309ed 0x18fc32988b91bae 0x32630585910bbe 0x267c0648de9048d))) (q (q (w 0x1154015843681b7 0x1bcc04980db048e 0x32d42ef8a8d18ce 0xd40278ed10a0e) (w 0x36e012802115de 0xfac57f85370345 0xac47d8f6b0d3a 0xd41be845500b2)) (q (w 0x24c2ef8aef004a 0x2192015cc670de6 0x12f4235827908f6 0x132a02cc63d0b9a) (w 0x1a1c1868cd1007a 0xac77180590d12 0xc445778ed10a0e 0x382a015c5df004a)))))) (q (q (q (q (q (w 0x9fc17884b91b1e 0x18f478284bd102e 0xc4447789511dc6 0x16442ef8035004a) (w 0x37a431e80c880b3 0x1bcc34b802b00b2 0x3b4457785df18ce 0x14c4093851d0a5e)) (q (w 0x10c010804f01b6 0x10e09380208057 0x25d2027c01503e5 0x20ac2b84059822e) (w 0x2a943ba83fe8193 0x18d472d40db80e6 0x36e08280da81df 0x2ca4093c3af1689))) (q (q (w 0x6b61b3802a82c3 0x141c123845500b1 0xd401287090992 0x7ce1478093151a) (w 0x16409b853f1395 0x3ec089824700b3 0x941e583e503e6 0x12fc2f28a8d006a)) (q (w 0x3e20f9c28f0126 0x7cc20485d104d2 0x58c0128311068a 0xdcc01582f9006a) (w 0x3e600c85e50d2e 0x1f2432b8dd5048d 0x3c1df8421096e 0xf941f481bd012a)))) (q (q (q (w 0xd1407c8373151a 0xac17c80250622 0xd40b185e50d2e 0x9a47628c3e83e7) (w 0x7cc42b85d1047e 0x9418880f9068a 0xac17c803502c6 0x3e671685e50d2e)) (q (w 0x13846b6855d2065 0xaa0f9c68707ca 0x1e04026423186d2 0x245c4ba8137068a) (w 0x3e434b81f30462 0xd40b180250622 0x1794546802b05f2 0x164026897481f3))) (q (q (w 0xbac29783cb07ca 0xac0d884c701f6 0x2a3448b8035004a 0x13202cc0f90772) (w 0x37544ba862f1e92 0x9402c8687096a 0x245c2f2802b006a 0x941888ad5151a)) (q (w 0xac17c803502c6 0x2a344f882310bca 0x7ec2e5404d8056 0x15cc3e087cf0ca6) (w 0x23742c88deb1bd2 0xc441a28c67151a 0x1a5c01582f9004a 0x16601a81630bbe))))) (q (q (q (q (w 0x3e625a83250a85 0x33440898ccb0f9d 0x3e425a8a8d009a 0xda454688a500b2) (w 0x245a026c02b035a 0x29f40268a8d0462 0xd12026c02b151a 0xc4436588df02f6)) (q (w 0x9401582f902c6 0x2a3401a8917009a 0x1643c0809280b3 0x4dc546802b122e) (w 0xda40128035009a 0x2a1c37440258056 0xae2a886f50dce 0x25aa01ac33f0041))) (q (q (w 0x31844f8404d8aa6 0x24e2928d0880b3 0x12741dd8b591f4d 0x5ee7cd8b0881f3) (w 0x135a0d6c3770715 0x11c44e48f570012 0xef42f880250996 0x14c471341f396ee)) (q (w 0x146c20084c883f7 0x1be447d42318d52 0x9860a68868848f 0xb0442381b71449) (w 0x1b0c283865b0e3a 0x170c1778c110d8a 0x17dc47585eb1156 0x2ea451242698d22)))) (q (q (q (w 0x211c5b38fc884df 0x1af41608fea851f 0x2ea4137866d036e 0x33d413486ab051e) (w 0x17dc475892904fa 0x137401283cb1156 0x1ad4123869104c2 0x1eec3f487b109be)) (q (w 0x2db2134c05d02aa 0x1eea147c84716ce 0x16c12742bf9c1a 0xb8e55783f8849f) (w 0x82174c78715f5 0x80459b42eb9b4e 0xc0e3d18df68403 0x15844e7847515bd))) (q (q (w 0xc8608d8aaa8637 0x82192c1250a51 0x31a4010433f9576 0xe2e34184ca86e7) (w 0x139a1d0c3df0c95 0x15449443df82aa 0x9f40568b1f01b2 0xf14222893281b3)) (q (w 0x31d40558d2b0c2a 0x271c01043c583a6 0x10dc1b4804287e3 0x128432643f58d6a) (w 0x10062b28d2087ff 0x6c2184c3090041 0x102647d84b507ea 0x27340318d59169d))))))) (q (q (q (q (q (q (w 0x22ac09b82f711fa 0x222c010802511e6 0x105614188e48827 0x344442380af0826) (w 0x120455588eb07a2 0x23cc4b085751116 0x23b41fa8021004a 0x112609b84148827)) (q (w 0x1cfc4e88c9b045d 0x23d420987e90fba 0x10e41fa84491c02 0x23b401288f30042) (w 0x11840e98b66845f 0x23ac6ed88f10fa2 0x14fc21b852f1556 0x94479844911ce))) (q (q (w 0x23ec1fa822f15d6 0x104e20488ed0042 0xa240598b8d0385 0x22ac3798e231902) (w 0x2aac20488ed0872 0x8bc57585370a5e 0xfd4209833511ca 0x10dc204802111f6)) (q (w 0x286c3da8c0a8167 0xfd401080b310d2 0x142401d40b391f6 0x70e29e817c8077) (w 0x2ce47d83690165 0x732117c3f511f5 0x2be20cfc1cf033e 0x156c33f43f58586)))) (q (q (q (w 0x1bcc0d04409885e 0x2fac4e441a18042 0xda401084139436 0x158c7b54453896a) (w 0x23ea22cc4f508ab 0xa3a229c22f08a6 0x1eec01980371192 0x39bc281812d02aa)) (q (w 0x114c43484591562 0x2cc2b5802511d6 0x8bc5308a11075a 0x294c078859c88a7) (w 0x2ac473781a30f76 0xefc6c084591156 0x284453084531502 0x3c611780b3004a))) (q (q (w 0x3784434839511c9 0x14dc47688fd1b3e 0x12b450a44538ace 0x23b409684530f92) (w 0x360a229c5070a6e 0x112448344598bee 0x15c43f4873f02da 0x14dc031808710d2)) (q (w 0x12462b388fc88f7 0x11cc23d85f7083d 0xbc4010447b88da 0x1eec0cb890685e3) (w 0x23ec229845908f6 0x141c07888ed045e 0x11b4239856b0a6a 0x65e05984f51ed6))))) (q (q (q (q (w 0x12b4224841310d1 0x23ac1e88a291202 0xda4010802511e6 0x8bc47d8507032e) (w 0x65e29b80f111da 0x8450d8caf141d 0x239417b84908827 0x12dc7b5860f066a)) (q (w 0x21a401288f30992 0x341a229c0210826 0xda422944598676 0x8bc05988fb032e) (w 0x1a0cbc0f111da 0x3daa003c90107ae 0xe5420a44538e12 0x21a447688fd15d6))) (q (q (w 0x74c6ac8fb8882b 0x2eac0318b670902 0x11ce1e888ab139a 0x23ac1e88b671759) (w 0x3c4476802511e6 0xbdc6af88fc88f7 0x23cc307833511ca 0x104c4348021004a)) (q (w 0x11ea248c50706d2 0x11cc640856d171e 0x180452b8f6b0542 0x12444758415185e) (w 0x8420988690892 0x239c1b4836d06c6 0x9447988ab11ea 0x8bc07888ed0166)))) (q (q (q (w 0x222c28685090a0e 0x367a209c8fb0a22 0x286c0c4818301d2 0x10567bb83690042) (w 0x1052239c6f31c99 0x74c6b244158336 0xc3442382930532 0x3dc44728685008a)) (q (w 0x11cc14186e306ea 0x23d447386410de6 0x2bac00342839156 0x7c01084490506) (w 0x239c229841510d2 0x65c01288f30166 0x23ec11780f111da 0x82003c4370826))) (q (q (w 0xe4438840b396a6 0x84e1098020832f 0x82103c2070041 0xc1c010422f8682) (w 0xa4e18580208507 0x82183c9bd0041 0xc34010430b866a 0xc3e1878020861b)) (q (w 0x82095c2f90255 0x44401041238246 0x45608a80208223 0x8208ec11d0041) (w 0xc1401041298252 0x8361068020860b 0x82198c3310041 0xbbc01042ed85da)))))) (q (q (q (q (q (w 0x83e107802085df 0x8210ac2150041 0xbe41a54217842e 0xd0617c8344866b) (w 0x8621a2c2f9068d 0xbe410e421985f2 0xd1e5078020843b 0x821a5ca7b0041)) (q (w 0x2d8c01044139676 0x11265368020882b 0x82229cae70041 0x3154010447b8b8e) (w 0x126e60d80208923 0x8225ecc210041 0x321c01044bf994a 0x130e46080208983))) (q (q (w 0x8226eccd70041 0x2824010400b8016 0x139e572802089bf 0x8227bca930041) (w 0x7bc01044fd9a2e 0x144666d802083df 0x8228cce9b0041 0xbe44e245299c22)) (q (w 0x15f66b180208a87 0x822c6c72b0041 0x333401045939ab2 0xa2e14580208b87) (w 0x822e3c9370041 0x296401045d99df2 0x179664080208bbf 0x821c2c3850041)))) (q (q (q (w 0x3e7c01045e7981a 0x185e7e780208c1f 0x11a31bcfdf0041 0x3aec010404785f2) (w 0x192e3e980208c93 0x2352326ceb70041 0xbe4052465185f2 0x195e17c8fca814b)) (q (w 0x82159c2b30041 0x2fac010465b9aaa 0x19d683280208cdb 0x8233fcc9d0041) (w 0x3cc01046a394b6 0x1ae63f7802081e7 0x8215ec2bd0041 0x374c01045a78b4e))) (q (q (w 0xab617c82ac8d7b 0x18aa35fcaa70041 0x200c010462b85f2 0xa4617c82908da3) (w 0x8236eca830041 0x34401043b18762 0x1b7e5ad802081a3 0xed21e9c3d30041)) (q (w 0x3b2401043b585f2 0x3a607480208dd3 0x8237acf210041 0x22c401046fb972a) (w 0xd5e1ab80208e0f 0x8217cc2f909ad 0x88401044d78c16 0x182e65180208443))))) (q (q (q (q (w 0x339a010c2690041 0xbbc346426980f2 0xda432646af8d5e 0x1cae177830c8e27) (w 0x2e7a0a9c36302a5 0x12d465d472f9c4e 0x1dd608f8bb08ea7 0x1e4c4e889df134d)) (q (w 0x3abc5e5477d8f1e 0x141450087e9191e 0x405c1b587350e7e 0x3f607e89ea8f73) (w 0x15c43e0c5071ad1 0x1fa44d589611352 0x1df463e873f0f72 0x1df607e894b133a))) (q (q (w 0x25323dcc4b51469 0x308c00a47c99d0e 0x623e8c3e7140a 0x1ee40738a05199e) (w 0x3a5c2be87c881cf 0x1f24706812a8f93 0x1f42073c4b501ce 0x8cc26383a502a2)) (q (w 0x12d40b18ef7021e 0x129438b47b98f72 0x12d426487b901ce 0x3a1c4578d9081cf) (w 0xb2c45040e781ce 0x1ee60ea8e048e2f 0x1b8e356855b0dc5 0x2c547948e8305b9)))) (q (q (q (w 0x3abc5a247c981ce 0x16aa3e8c1051652 0xeee1dd861d0bda 0xda41b3819312e9) (w 0x1f4e6918d4e8327 0x16f23f7c5ed16a1 0xdf43b686771c12 0x89c1be876c8fff)) (q (w 0x200e60f89728edb 0x1c7a412c4b919a1 0xd9c117482b8df2 0x20c60e8889712e6) (w 0x25cc41887490625 0x1d2676989728627 0x1bb46f18bf112d5 0x944b689770d4e))) (q (q (w 0x247c40188ed12e6 0x9c15248318e92 0xa961708eeb11ae 0x1be41528e6712d5) (w 0x29cc3f687050ffa 0x20c4584877f0f06 0x25b43a4891f044e 0x200c4768973004a)) (q (w 0xc4c175474994fa 0xbae3a48973045e 0x391a189c2f1176d 0xda44d447498236) (w 0x26bc74c90a51007 0x106421085f107c6 0x7dc5bb8471077a 0x20c410b830c9063)))))))) (q (q (q (q (q (q (q (w 0x1a2c1f189af074e 0x2ddc0fb84710832 0x2cfc0684419877a 0x17c428c852f0a5a) (w 0x108420c84b7009e 0x2ddc0fb8471077a 0x14bc29688709063 0x12dc20c804f1062)) (q (w 0x189c438484996ee 0x20c442482ad0d9e 0xef43a58419009e 0xab65bb84b70d0e) (w 0xdc64d483711145 0xef408f85430be2 0x17c622585348833 0x69c2f884191d31))) (q (q (w 0x7dc5bb84b7055a 0x12dc5268cb2834f 0x7cc4014419855a 0x12d40fb81a70236) (w 0x11ac00741a78832 0x11ae2858ece83e7 0x10742a18af703e5 0xef40d385ed0d0e)) (q (w 0x12dc0fb82ad08e2 0x13a0d3c41916ee 0x69c28c844b0926 0x69e5bb84b7055a) (w 0xe9a0f9c5db1d25 0xab62108417010e 0xeac20e809d0ca1 0x2ddc0fb83a7129a)))) (q (q (q (w 0x69c5e083bd0936 0x5e417144198bda 0x13d40f98e470d2e 0x124c225801509f6) (w 0x7dc5bb8bc1055a 0x10741f381a71bf2 0x407c1de85ed010e 0x69c3a4849b0832)) (q (w 0x186c2e54087877a 0xdc20bcc5352066 0xdc20d3c65d1b1a 0x69c2fa826d17a6) (w 0x146c723802f013e 0x129c2498179096e 0x107420b844b094a 0x69e2f68087077a))) (q (q (w 0xef427f903502f1 0x19ba07ac0f50bda 0x391a06bc58901ae 0xef404a802f076a) (w 0x9ae135821883e7 0x16cc32e869106e1 0xef401780390842 0x138a156ca810bda)) (q (w 0x2a0404382ad0cae 0x3e410c42ad896a 0x17b46af869709e6 0x108401883711f4e) (w 0x13d429a85f11f4e 0x39c1f280f5055a 0xc60d385ed077a 0x3d5c76f826b0cd5))))) (q (q (q (q (w 0x11c659803908ea 0x40d448c861b0e16 0x69c2f683bd06e2 0xc44b980871102) (w 0xe47a688028073 0x1be43334039877a 0x11d4743899f0c36 0x947ab83f90822)) (q (w 0xef40d380310072 0x224c29a40318bda 0xbe434380890776 0xa443158e471232) (w 0x21c1de80310012 0x404409540318bda 0x131c26786870972 0x17b404383bd0062))) (q (q (w 0x22474880148063 0x12dc2a183a90776 0x131c5c98d090d0e 0xc42f683bd03ee) (w 0xea4249841a8073 0x7dc25c804f0a86 0x21aa023c5ed077a 0x253207ac0150926)) (q (w 0x197404f826d1486 0x105c56485ab094e 0x44c1d383ab083a 0x21c0fb80471c8e) (w 0xe4297851d01ea 0x11e1de85ed0062 0x147402381f30fdd 0x17b41de80310072)))) (q (q (q (w 0x3d431b842c8063 0x391c3848687009e 0x17b40fb80431556 0xe61de80310cfe) (w 0x105c26384a502f1 0xe9c213842d0752 0xc433f85ed03ee 0x421a023c039077a)) (q (w 0x137a07ac0f5093a 0x11a07cc6370d0e 0xc407c83bd01ea 0x79417140478bda) (w 0x136c2178039010e 0x164484384a709f6 0x17b407c843306b2 0x131c27a867f03ee))) (q (q (w 0x11c25b83bd0062 0x197418285b28073 0x3b0a07ac6910d2e 0x260442e817996d2) (w 0xe420e88ad1102 0x3ec26d808701ea 0x12dc26385071c8e 0x10cc84384a70902)) (q (w 0x19fc0fb80f9008e 0xe61de85ed0062 0x217447c81791101 0xc1432e8a431302) (w 0xe456485ab041e 0x141c8438481094e 0x10cc72384c701f6 0x3e402384db096e)))))) (q (q (q (q (q (w 0xef40fb80310cfe 0x13a018c5ed010e 0x149a01cc4b9096e 0x8542d9404780ba) (w 0x159c0e0404f8c3e 0x3d61b789a880bb 0x38da07ccb3f1351 0x84c18641798dee)) (q (w 0x7ce42989f2834f 0x7de2c980ab1ac9 0x3662109c55d08a9 0x32ac47c42158a5e) (w 0x5540f682be84d7 0x68c272856302b6 0x1be436442ad896a 0x84c0f684c708a2))) (q (q (w 0x7b647c84b50ac6 0xa3c3cb83f501b9 0xeb401b80330042 0x23bc47e81291422) (w 0xc6c3dd88e50682 0x57412785230d2a 0x534123826102aa 0x140c3a28929025a)) (q (w 0x9f40f6835909c6 0x22ac13588eb055a 0x1ad447c84b5004a 0x1d1429284368043) (w 0x23e407888ef1156 0x3c447785530042 0x182a010c8f90042 0x2d5c81240f18a4a)))) (q (q (q (w 0x13241d680fb0806 0x2d9c01c83d1098e 0x12844758869108e 0x38940ec81db0902) (w 0x23cc66a85850b02 0x1bfc01088ed004a 0x10dc29281ed91f2 0x148c0f642138d6a)) (q (w 0x7b647c821302ce 0x32ac34885eb0035 0x8447682138df2 0x7b44778007048f) (w 0x91c47c41ed91f2 0x23e438f801f048f 0x14dc1ca88fc803f 0x8447688e503da))) (q (q (w 0x91c47d801f10d2 0x1c47781ed0ab2 0x23ec38988f9048e 0x23bc37f88f9048e) (w 0x1e47c8247000e 0x7e67182a30b79 0x182010c02501a9 0x36dc36340c5818a)) (q (w 0x3d8a06ac69b0ce6 0x408a0f6c8b7004a 0xd4630424788de 0x1a0c1a38880849f) (w 0x98612785230d8a 0x2dfc0208d0b2105 0xd5c2ec80fb129a 0x7e401483ad09ce))))) (q (q (q (q (w 0xc6433d859b0b32 0x1a0c18880031926 0x171c451899d0d8a 0x338c035908484d7) (w 0x20f47c8816d15f2 0x27543c3873d0f1e 0x4dc18880030f0a 0x31ac663908480d7)) (q (w 0x1cfc5008af91f22 0xc3fa87eb0f2e 0x4dc1be831d0622 0x228c1be806b04d6) (w 0x4dc4ce898d1356 0x25cc362869b0b8e 0x148c6098a910c22 0x1ae37e8261049e))) (q (q (w 0x22dc2508955203d 0xfec37e882316de 0x1ae0358ab70a46 0x30b436289431ff1) (w 0x99c4b9424f8a46 0x1ae03583fb0036 0x6a130cf15149d 0x243204bc0970132)) (q (w 0x2532133d06b0e1e 0x9ae003808d0102 0x3ec2147c1250789 0x1a156c15f0482) (w 0x1ec2e242bf870a 0x4bc099870285c7 0x16b434086c285f3 0xc1630d85eb0df2)))) (q (q (q (w 0x3af42f585f7049d 0x12c39843198df2 0x41ac4078aac8097 0x1fd439f875b02de) (w 0xd9436486110b36 0xd9c44b853106be 0x255c2c78ed900fa 0x17ac2fb896b148e)) (q (w 0x944b6893512de 0x94418c89690df2 0x99a18cc2eb10ea 0x1e5c39f875b0966) (w 0xc6618c83d88637 0xd6603e8bbd1881 0x403c0398c7709f1 0x1cf4515816f02d2))) (q (q (w 0x17e437c834a86e3 0x369415d8f028697 0x1e740c980348577 0x27620c9c319000e) (w 0x1d843878c7701fe 0x3fac1be82a11ee6 0xd7c1b28de512ee 0x8b415d896b01b6)) (q (w 0xd2c1708dcb12ae 0x230c49a896f0326 0x247c012896d0df2 0x21d418c80071642) (w 0xaee4b9819385d6 0xa0a13ac275000d 0x83c003428383f2 0xc663458308841f))))))) (q (q (q (q (q (q (w 0x25321a5ccf31951 0x13920a3c14702a2 0x5440c280550632 0x164c6e785e48633) (w 0x1ccc00343859fe6 0xeee0438978876b 0x2c92042c085000d 0x146c00a43bd844e)) (q (w 0x157477143c58a5a 0x8c452943e58ac6 0x8c61f384b509fe 0x1e621f3d0171e5d) (w 0xf6c4fd43f58e16 0xfe616c829e87b7 0x4460c681110351 0xc7a0c6c0bb0389))) (q (q (w 0x46c7468d0916c2 0x3a7218fc1dd1166 0x32ac46c44118dee 0x7c60f883a48833) (w 0x1be420dc9430791 0x23640f888dd1956 0x7c43e743a5874a 0x34dc1d285eb1cf2)) (q (w 0x37da0f8c94d0756 0x205c52383672086 0x234c11984d105ba 0x6a1d2c00703e2) (w 0x7c446987db0832 0x236200dc7cf074a 0x6e00d87cf1876 0x11942bb853b1da9)))) (q (q (q (w 0x9a42468d111206 0x291c00342698b1e 0x1a540b884e4874b 0x7c4508894d0df2) (w 0x1f3c00d83a9074e 0x22dc82e821282e3 0x10cc21681710fb6 0x5c63e7801b084e)) (q (w 0x1f9c20cc2f70fa9 0x84c2fc8b210c1e 0xea40f884c71b7a 0x7b445b81711026) (w 0x10b421984270f9e 0x14c409541ed8036 0x7b4109c4cb098e 0x1f3c00d83a903e2))) (q (q (w 0x84c1d241ed82e2 0x1be434885eb0bf2 0xea40b88813129a 0x7c416e88170036) (w 0x6e0f687db0f9e 0x3dca0b8c5fb000d 0x158c73641ed8f8e 0xf962a983e4874b)) (q (w 0x72a20ec0250a05 0x7746ee41cb83ba 0x101e37b8406884f 0x3862112c1250449) (w 0x341374437884a 0xe0e319838284df 0x8a075c0ed01d5 0xa9c00f40238a7a))))) (q (q (q (q (w 0x3b600681f6803f 0xbfa06bc4a901ad 0xd0c00341f78596 0x1a1a1c69905ff) (w 0xb54003444b8bf2 0xb5e16b800685ab 0x1a104c209000d 0x17cc0034207840e)) (q (w 0x11be2fe800688ab 0x1a238c5ef000d 0x178c00344b38bba 0xce619c800689b7) (w 0x1a16dc2db000d 0xb3c00342d185a2 0x27604e8006859f 0x1a048c091000d))) (q (q (w 0x204003408d811a 0x22604480068103 0x1a106c20d000d 0xcc40034337866e) (w 0x8d611a80068663 0x1a11bc237000d 0x8fc00342398472 0x8f611e8006847f)) (q (w 0x1a105c20b000d 0x25400342118422 0x98e1318006812b 0x1a132c265000d) (w 0x8ec003426d84da 0xd601a80068477 0x1a139c273000d 0x944124400784e2)))) (q (q (q (w 0x936128824c8493 0x86210dc2510435 0x94410e421984a2 0x28e12880a2843b) (w 0x27a138c2510691 0x944050409f84a2 0xcd612883348143 0xd121a0c2510681)) (q (w 0x83c2d7425184a2 0xd261b4801a868b 0x253422582630d2d 0x139e225869689cb) (w 0xd12279c2b50491 0x7c424d44f588e2 0xd240b182330752 0x40c41d385cc8467))) (q (q (w 0x136c3ea83ab0c76 0x1cdc50f8266874f 0x367406b44fb8f22 0x10846cb8417013e) (w 0x17dc62e84a5006a 0x941a4823303e2 0x36ec20c409f8dfe 0x20341a4844b006a)) (q (w 0x35e1198813004a 0x1f346af8a970fa9 0x204c00d80d71f82 0x35e012880d0466) (w 0x3f0422580350d31 0x205c37f809f0f9a 0xd24119881301ae 0x27e2688025101a)))))) (q (q (q (q (q (w 0x2a145ff853f0ebd 0x192456d8735090e 0xec01183a9067e 0x6c0f8839b20c6) (w 0x1ef4729881705da 0x9440683d11bb2 0xc2c52187cd00fa 0x27c3f3847b0896)) (q (w 0x35e11988130692 0x9fc20a824d09c9 0x1a3436d86b3064e 0x1bcc83183a90866) (w 0x1f9c176830b01ae 0x6c35a83ab013e 0x27e1a4894d004a 0x13f206bc0350d2d))) (q (q (w 0x7c400d8a1106de 0x6e1a4809f0fb6 0x27e16d81e11869 0x69a19fc23b0035) (w 0x6920d3c6850246 0x48c0db8f71037e 0x1b7c1c985e4834b 0x19aa0dfc123060e)) (q (w 0x944c9439b88e2 0x18c450643a9933a 0xb5c16882868757 0x29a4414872e882f) (w 0x29da20cc4b50a62 0x14cc19244338dde 0x112c73a4325884a 0x54007801a89cb)))) (q (q (q (w 0x380c010800f8032 0x6637f840d17f2 0x103630e83c30b65 0x15e227ec0850035) (w 0x31d4713450386fa 0x5240a1801a8a33 0x16dc2dc89468a4f 0x1bac342830c8a67)) (q (w 0x165466881a51866 0x15840218a21118e 0x14bc77189cf08ea 0x102425a83690c16) (w 0x55400d41a5804a 0x28840d28979078e 0x273c1f680431422 0xda4305852f1dc6))) (q (q (w 0x12d44c080250812 0x696237869682ab 0xf0c267446f85fe 0x116400d44758a5e) (w 0x174a2a1c68b0972 0x2e821f4c3e9047e 0x84625985910422 0x10940d8829107ed)) (q (w 0x109609b857a87ef 0x12f2259c3c71421 0x16944c14561878e 0x1bd42a18b408af3) (w 0x6a2a1c6fb0242 0x114a2bdcbd71bfa 0x692229c1291866 0xd0422541a58672))))) (q (q (q (q (w 0xab22c0c3d904aa 0x113c2288feb1dde 0x4400482130792 0x1be41ec85eb096a) (w 0x5ac092801a8427 0x12d46e040f781ee 0x113e02a8bcc855b 0x114601284b51b82)) (q (w 0x113a2c2c03317c1 0xad4126444f80a2 0xbd40ab8bdb0652 0x139e17f84e6856b) (w 0x334404284b90035 0x169604881888b33 0xcb419589b504e5 0x16de11a82868b5f))) (q (q (w 0xeea16bc2d704e9 0x1fb438287fd054a 0x2afc3bf878314e6 0x2484113822f05c2) (w 0x25ec2738eb50676 0x1bb45f843bb804a 0x25e41b489830d4e 0x24841dd8985010e)) (q (w 0x25ec75a833b045e 0x2c121ddc4e7004a 0x31cc1cb88010eb6 0x3d022dec2271346) (w 0x25642de89210de6 0x944bd84e70776 0x190c4bc45d98342 0x1c5c42a45d98bb2)))) (q (q (q (w 0x60c0c281d700c6 0x4b47408b028bb7 0xdf41a981210bb6 0x8bc1998921044e) (w 0xeec4ac83d109ce 0x17644c2802512f6 0x260c0fc830486a7 0xc0617083690602)) (q (w 0x18cc1808ceb2011 0x29cc38287fd0b82 0x1dfc3c1813b0272 0xb8458489791606) (w 0x25f449c82270b7a 0xc06012897b07a2 0xd4a182c3e70845 0x3b4c4c145c186d2))) (q (q (w 0xd4c18089210b82 0xeec4ac85d9130a 0x1264482430189ce 0x26021a9c5910bae) (w 0x7045cc43018602 0x3d641a843bb86ea 0x390a164c2c91ae6 0x20412b43518896)) (q (w 0xdfc3198c4484af 0xd4619c835089cf 0x423a28cc5190035 0x4fc2e545c18a7e) (w 0x186c2c885d70ae6 0x5c431d83e8827f 0xa1c103827487d3 0x34aa2e5c23700a6))))))))) (q (q (q (q (q (q (q (q (w 0x3e3a2ecc7a30a5e 0x279a2edc4db0472 0x79c62545dd8a9e 0x17b601e82188bc7) (w 0x16ce238820f0b65 0x17be4cc8fc11259 0xbd617a812b0f69 0x26cc26a8bf9001d)) (q (w 0x13542ab800e8be3 0x3a2f9cc950aaf 0x251470185550a96 0x18a410585ac8a97) (w 0x21404883488417 0x16bc104833e8aab 0xcfe10384128413 0xcc411d815f0761))) (q (q (w 0xcfe198833e8763 0x3dc22d6c30112d1 0x39a400745af81b2 0x3dc432986ea8beb) (w 0x16cc02786810802 0x13e2388565068a 0x3a1a2c4ed09dd 0x13b637b81790e22)) (q (w 0x6a277c0c1001d 0x3600b800d0026 0x3c2ad851f0bc5 0x4e37784ab0866) (w 0x3a00bc20705ad 0x16b443b42d78abe 0x6240a185548867 0x27f4371800e8287)))) (q (q (q (w 0xe9a255c4ab0dde 0x38a1d3c089012a 0xb560e980ad05aa 0x147e2ed86811a79) (w 0x136c168823904e5 0x32c420b8b108ab7 0x18ec2ac87b718ae 0x157e37b8b8309b6)) (q (w 0xa1a15bc2b70499 0x30dc18645e38d5e 0xbbc56541238246 0x5943a182048bf3) (w 0xada0b2cceb05f2 0xe44496405780ae 0x22ec3aa84f2840b 0x1b9c356800e856f))) (q (q (w 0xbe62a886f702f2 0x4e4c780131135 0x13ce076808b0be9 0x17a22fac53d2005) (w 0x1daa18cc1210632 0x67c14845e980f2 0x17ee28d800e833f 0x3c00d80af04ad)) (q (w 0xf1c0274257851e 0x3c4402d84e8809f 0x83c23880068bfb 0x13a402d80510c1f) (w 0x74c12b405187da 0x73c008819880b7 0x135c11c85e28333 0x73e00688bb0b22))))) (q (q (q (q (w 0x178a06cc0d918a5 0x1e8c00785910b4e 0x73423e827d017e 0x8e600684b509d2) (w 0x3b60e980ed051d 0x56c27485af0471 0x74c076801b1ce6 0x180426084b50b26)) (q (w 0x47c11940ed801a 0x8ce3d18d2a823f 0x6c211cc1dd1cd1 0x289a12bc4b50242) (w 0xd9c2bc43ed89b6 0x27462f447d86d2 0x13bc070457982e2 0xb6c070c1d31cd2))) (q (q (w 0x169e24c800e89df 0x16be16d8e6901c2 0xc7e496831f1095 0x178e16f88b516e1) (w 0x30407285632001 0x340e9815d0932 0x14ec24383048c3b 0x189e0c781c8860b)) (q (w 0xcb414482f30b6d 0x74c2d742898652 0xba22dbc0630b5f 0x1b54416883d0546) (w 0xba61be85410c6a 0x40940b785b710b9 0x120c3188e5a8b6f 0x352c23246298a82)))) (q (q (q (w 0x18ae3f48801107a 0x1b1c5a186810415 0x82e006898d0c36 0x32cc04d84ef10b9) (w 0x1914226800e89df 0x113633886690d02 0xd7c002c1050009 0xe6468885b706ca)) (q (w 0x4bc3cb873f1456 0x1f1c1ed883d1076 0x13ac29d86a11512 0x258c170822d06fa) (w 0xd942f488f68c6b 0x28ac1cc88331926 0x1fcc3cb87871646 0x18de1708d1b0fea))) (q (q (w 0x411c4f6812d09d1 0xe6c24c85ff0ca3 0x2bd466088b70c8a 0x11c430d820b05a2) (w 0x110c2238637131a 0x18d476a843d0872 0x66c35a89970c52 0x258c25a894b133a)) (q (w 0x26ac1be8e8f1102 0x1f5a1cdc5071ad2 0x3b5428982e91e5e 0xd7c151800485d3) (w 0xe642db8d1106ca 0x4cc3cb873f1456 0x2b8441e883b025e 0x14ec3508a8907b6)))))) (q (q (q (q (q (w 0xdf4170896309d6 0x359c1f58650800b 0x258c57a8cc1116e 0x10e4221848707b7) (w 0x1ad41cd800505d2 0x12d44a5899d0336 0x258c2838d691356 0x3ba002ce8f1102)) (q (w 0x1e941b28f2f14d6 0x144c2a084830fae 0x3be4a5899d1daa 0x34441b2835f146d) (w 0x20ec3cb8a2b0732 0xe6e29d8a89107a 0x21fc16d861d00b5 0x411c2468c2a80b7))) (q (q (w 0x16c1f5c96310ba 0x35a44d584eb0a76 0x2632223ce8f1102 0x2a143f1861504d2) (w 0x1eb4092873f0fda 0x6c3d887a90f4e 0x22dc42e88210282 0x2bd443f805b1982)) (q (w 0x12d44a5899d0d6a 0x26ac747888112c6 0xa9c3bd42699ad2 0x9a41ed89968a27) (w 0x3bc21c8443090e 0x258c002892b088e 0x220425a819b0d6a 0x141c6b489ab1d1e)))) (q (q (q (w 0x3f6c32e83f4800b 0x297c20f8cb30926 0x7ec0b88d09115a 0x162838005001a) (w 0x1be4077c44b0d21 0x1102002c00504d3 0x13fc7068cc10462 0x16002901e87eb)) (q (w 0x1e840078d8101d5 0x4ac156852b09fe 0x3ae25a86570522 0x200c002c2690009) (w 0xdd41448a6a8523 0x112c5da4289801a 0x157421c800e888f 0x18a41cd8ed50ac6))) (q (q (w 0xb841b3837d0f8e 0x1a5c29b8339125a 0x26844a785070e8a 0xe6e00680251332) (w 0x3dfc14382f30651 0x112c1cd42f3801a 0x1a194c44712ca 0x1e2c3328773161e)) (q (w 0x113c735812d083e 0x44c52f8349179a 0x24b41708367114a 0x69429b80fb168e) (w 0x1d145308e0d0d22 0x1e006844b096a 0xa441b483290a0e 0x10dc45b4005800a))))) (q (q (q (q (w 0x18544c642918ae6 0x104635801b15a6 0x5bc07d80ff0e62 0x2ba44ef906b152a) (w 0x10603e894b09a2 0x210c34185fd2051 0xe440ae84730dce 0x3a194c6f3004a)) (q (w 0x46c43d439b8aba 0x158c6764437913a 0x15d402087e0888f 0x3b54495848310fe) (w 0x228c4a5899d05d2 0xda44d48d691356 0x2f32174c507000a 0x6ac2638ccb1e46))) (q (q (w 0xfac0e980af042a 0x12d4660832519c2 0x26a429b89971146 0x6ae006850706d2) (w 0x4b4170878b20a9 0x350c4c680fb1256 0x6ac0188a610832 0x141c29b8d691356)) (q (w 0x228c1b489a9000a 0xa3c40d41ab932e 0x343df83eb1ace 0x10e422183da864b) (w 0x14ec2b685411daa 0x1efc6b489ab064a 0x267428389970356 0xda44d484b51296)))) (q (q (q (w 0x1cfc13341ab9146 0x8741fc43258f2e 0x116c59c84471686 0xa3c05786210946) (w 0xfac2b18cc103a6 0xda44d485070a6e 0x2be00680051146 0x8761b487c11351)) (q (w 0x38423f80550141 0xb4c06384990c8a 0x2bd46bd82330c2a 0x280421a4055801a) (w 0x6c39a80bb033e 0x494089816f19c2 0x24aa089c16301f6 0x26343cd81fd1912))) (q (q (w 0x35ec02a83ad04f2 0xba202ac00d1a56 0x3ec0899015090e 0x58c28383eb00aa) (w 0x26ac03e88a31352 0x6ac4b180af043a 0x2172089c00506d2 0x5bc07d81f700aa)) (q (w 0x110c4b887b10e7e 0x14ec2b685411daa 0x2bc10e89ab0226 0x14283896300fa) (w 0xda44d4894b133a 0x1560d588a302c6 0x131c2c783ad081d 0x10644c680fb1256))))))) (q (q (q (q (q (q (w 0x6ac02a803114c2 0x12d400285071146 0x1561b383691352 0xda44d48e8f203d) (w 0x15602a8881015f 0x57419d82130559 0x20d434d8a3d124a 0x3f443c487210d82)) (q (w 0x1a5429b80fb0bd6 0x37dc5308e0d0d22 0x32ac37c84b50e8a 0x340128de51336) (w 0xda400285071332 0x26b2089c055004a 0x29dc346832f0dc2 0x26420cfcc2905be))) (q (q (w 0x36041e4819f0026 0x17ac1a0815f1cd6 0xeb407d811b0692 0x34246c686910d2a) (w 0x1d146fb8a611c1a 0x66c0128b47096a 0x17b42d54013801a 0x67e6d286811cf2)) (q (w 0x39ac3f58a010bc5 0x24b461488d702be 0x140c29b83ad0692 0x1d146fb8e0d1a12) (w 0x6ae0068883096a 0x7de07b82130b01 0x7da07bc21301ed 0x6ac0fbc00d1956)))) (q (q (q (w 0x1545c485070026 0x355c089800506d2 0x111c6fb40138a0e 0x141c0d5c98f0e8a) (w 0x32ac07b421d801a 0x7dc10e40f7801a 0x355c009836900aa 0x383407540138a0e)) (q (w 0x3ae01284b514c2 0x6ac1ec85eb0289 0x141c0754145801a 0x103c46840eb90e2) (w 0x37dc53083ad01f6 0x21c437c8f410b1e 0x141c009814501d6 0x44c02a8369000a))) (q (q (w 0x17ac30d819e800b 0x159419440138df2 0x383453b83c880ab 0x4c65584b51bee) (w 0x3437c8feb04f2 0x1ac428386f901de 0x4415a4113800a 0x3643cd4011804a)) (q (w 0x340e984bb0aba 0x3ae08980ea81b3 0x140758dab08f9 0x44e4ca892a81d7) (w 0x3ac00287c91301 0x5161e185d4800b 0x1607580051005 0x3a075c0810035))))) (q (q (q (q (w 0x75420386f70f72 0x145c2ee800e833f 0x10220d5c6fd07fe 0x1294250800f1706) (w 0x5da0fbc411110e 0x186c2264177891a 0x29fc7e6421d9b4a 0x235c03e8b548467)) (q (w 0x876354821c851f 0xad600684b507e9 0x182216fca390035 0x5b2174c4831432) (w 0x94a194ce3d18ee 0x94e4b1885d208e 0xc0e2a4854f0605 0x14aa1a4c00d0e89))) (q (q (w 0x360c22043d9828e 0x330428d82311966 0x8c600684ff056a 0xf6e297851d001d) (w 0x2174823848d16d5 0x121c83a43f592c6 0x2be42bb856f0546 0x1e543f48b091512)) (q (w 0x1cf439f89d51402 0x35ea151c37d0e6a 0x217429d84872016 0x1c742b885770ade) (w 0xfe6006894b133a 0x2c24663813303e5 0x1e1c5008af91c26 0xfe43f487dd0f2e)))) (q (q (q (w 0x41407f836506be 0x14c457a85b701f6 0x1415183691352 0x7ce170894b133a) (w 0x26ac1ffcca71005 0x7ce4b1898103e6 0x200c02dcaf500b5 0x100a1fac00507ea)) (q (w 0x1cfc3d58e890096 0x1c7424687e90fc2 0x134402d885d208e 0x34b449589631296) (w 0x41407f88030a62 0x260400283f501f6 0x220480f81f31256 0xda411889a88097))) (q (q (w 0x1462025c04b02e2 0x12d443f88291ada 0x120c18289aa80b7 0x1fa44d48577194e) (w 0x1cf439f83690f2a 0x258c03e86d702de 0x7ce4a5899d000a 0xda44d485310569)) (q (w 0x260444081f30463 0xfe20f9d01f0096 0xd941af87951456 0x26741518b7b04ce) (w 0xc12133c9631296 0x1f842b885770ade 0x24ac43f80410f26 0x329c29889ab04ce)))))) (q (q (q (q (q (w 0x258c4a5899d000a 0x99e2ec800e8083 0x3fc11880411005 0x220480f81f301f6) (w 0x3a020c04b1302 0x15c197404b958e 0x15e13e8c530d16 0x2c6a0f9c00d050d)) (q (w 0x341c44231801a 0xa1e006884e84fb 0x294a15ac00d0859 0x342c94389801a) (w 0xfe60068b4287eb 0x3dba201c00d0b85 0x347bf4407801a 0x104600685e4881f))) (q (q (w 0x2cba20cc00d1fd5 0x346bd442d801a 0x110600685a0886b 0x3dc20f1c00d03c5) (w 0x346254443801a 0x113e0068e62889b 0x2f0a22dc00d1751 0x34200447d801a)) (q (w 0x11fe00684c28803 0x40aa250c00d1f89 0x341c244a3801a 0x12ee0068dee870b) (w 0x84a261c00d0af5 0x3420b4213801a 0x6fe00681be882f 0x157a263c00d0b95)))) (q (q (q (w 0x340274517801a 0x13e21f800e801b 0x10640187c90081 0x330a0e6c0570399) (w 0x155221fc4b5029a 0x4360c38183021a 0x14660ba84271299 0x732020c0af0081)) (q (w 0x7c12f40af82ba 0x2df4182401f8446 0x88e0ae82ac839b 0x153415ac3a50569) (w 0x14bc1fb4305888e 0x3a1fbc00f1bee 0x153c181851d8a42 0x14be1b489988607))) (q (q (w 0x25ea2a4c54d1025 0x164490454f80b2 0x8061d9820080b3 0x1f46448d5b1f75) (w 0x2b4a2afc1fd05c2 0xa3439d8f350e0a 0x351c0b78fbb0766 0xa3e03e81fd051e)) (q (w 0x2ac4387853703d9 0x5bc096812f00e6 0x26841be82a313b2 0xda4170822d135a) (w 0x1c2418287a280e7 0x28441b484b3114a 0x2e5c03980fb0206 0x1ac4012852f0006))))) (q (q (q (q (w 0x1a5c1348339147e 0x9a41fe41038bd6 0x40c2f5812f8d2e 0x1b5c0e6816e8207) (w 0xfda0e6c48300fa 0x2f34563852b088e 0x1a5c1a0815d1562 0x7b62f58025096a)) (q (w 0x157406c82d90859 0x40e0f6810281b3 0x3dcc319822b02f5 0x1cc06d80ff0e1e) (w 0x24b44d082e1045a 0x942978003131e 0x28fc396807386d2 0x112c34b82690672))) (q (q (w 0x9a435840db8206 0x112c09740db81b6 0x84c11140db81b6 0x4be02080250b02) (w 0x3ec452861d0405 0x253c76d81cd06ce 0x1cc1c08369148a 0x28fc02084b5000a)) (q (w 0x10406d8103025e 0x3dc3964073800a 0x157c1b3892f114e 0x1cc4cd89671322) (w 0x10406d8103004a 0x3dc44c4005800a 0x16041b387c90082 0x1402086b10082)))) (q (q (q (w 0x140978acc800b 0x112c02a8340800b 0x143798a630d2a 0xf6c43840058082) (w 0x35b41b48cab000e 0x9341974007896a 0xbd45d286db0db2 0x168c62f802f0256)) (q (w 0x16c5588ac7001e 0x3634655815d1ada 0x20a401280311b02 0x12d42fb86970682) (w 0x104002800701ce 0x1be41e28a74800b 0x540d8811b10e2 0x9425a82ad0a56))) (q (q (w 0x226a003ce21029a 0xd7c1b387fd069e 0xdf4784878306ca 0xbe2378006802b) (w 0x26c202ac5f71551 0x3ce4210847d0782 0x217c4528099094e 0xa944748367131e)) (q (w 0x1fb438287fd0f1e 0x1dfc3c189d514e6 0x26644d682271612 0x17dc655802506d2) (w 0x1545cb802f000e 0x17dc53180071956 0x160208005000e 0x160a003c18f03e5)))))))) (q (q (q (q (q (q (w 0x14fc4c081d5094a 0x294401402f8a6e 0x3dd2020c00512e6 0x2f4003405b85fa) (w 0x28947c5894d0392 0x1e24c80c101ca 0x1ce74489b91a21 0xae41368eff1cf1)) (q (w 0x8d406182c1065a 0x82c7c5801b071a 0x5ac2ca84711726 0x41b481a40998a62) (w 0x9ac07080e31cd2 0x94c3bb81d30902 0x252c04c898d0b1e 0x5ac4b9896307a2))) (q (q (w 0xe1c1ae40999256 0x26420b86ab01b7 0x25cc17b853f1256 0x1d3468784a28133) (w 0x26407bc9ab01c7 0x411a04cc9a90a62 0x262081c0630b5e 0xd9c451800506d2)) (q (w 0x1044cb88811302 0x108c83b86d68083 0x1f2a04cc487087a 0x4c404c878d064a) (w 0x14fc52089cd15ba 0x4ae03e802307a2 0xd9c451853101ee 0x252c4d480a5132e)))) (q (q (q (w 0x144b18973133a 0xda402089811102 0x4be1e3838a8083 0x407c37e852314a1) (w 0x1061b480411352 0x5ae2928601033d 0x13b20bdc38d1c61 0x67e37b83910f72)) (q (w 0x6c629186fd1c49 0x14c401784a31355 0xda429b89731352 0xbe0028041203e) (w 0x6c60d88cbd1f29 0x18cc79788070b35 0x3b541a28e1b05f6 0x1fb450087e90ae2))) (q (q (w 0x122c39b87350e7e 0x163c645816f090a 0xb6c6bf41c986ca 0x724240885d039b) (w 0xc44c6802f1916 0x26740cd887f0082 0xbdc495901f1296 0x25cc4d480a5132e)) (q (w 0x13ba0e4c881000a 0x3b542758a891f7a 0x1fa42e08eaf0ae2 0x1cfc28289d11402) (w 0x66c4ce894b0e6a 0x29ac3198fbe83db 0x1bc594870f0ec2 0x217425381cc80df))))) (q (q (q (q (w 0x7b40b4813500de 0xbc4f580410392 0x267443f835f06ca 0xbdc495901f1296) (w 0x25cc4d480a5132e 0x36a0e4c881000a 0x35fc7c5845b1e2e 0x20f425381d320a2)) (q (w 0x7f46b7831b10ba 0x24ac43f81c9066a 0x14c44ce894b05ee 0xc44c68997203e) (w 0x29444089eb0082 0xbc00289731352 0x407c4d4853101ee 0x1bf465e858681b7))) (q (q (w 0x14c406d8981094a 0xda480f80411352 0x41dc2808ecc81b7 0x14141eb89d10fd2) (w 0x5b44e687350e7e 0x3161f180c481ef 0x8ec0628709116d 0xee41df81f11f16)) (q (w 0x16c1a240c590fe 0x15d42b887d11a32 0x1e5435287ed1456 0x163c07f878f0f22) (w 0x4144c5879f026a 0x13bc032806e80b7 0x18c06284cd096e 0x1be298899d1296)))) (q (q (q (w 0xe6421a82c710b9 0x1c3c3b08a6b0542 0x3dc09a805b1652 0x252c1b2835f00de) (w 0x3ec01783fb133a 0xc44c680ff020a 0x407c06d85310082 0x2944cb82f71256)) (q (w 0x22044d5800512e6 0x3abc67e88d680b7 0x1f2c3f487f50b82 0x1be07f81fd0636) (w 0x252c052899700b6 0x263401783fb133a 0x26ac02080db0062 0x200c440800512e6))) (q (q (w 0x16e7ca8582805f 0x2604252886703aa 0x3ec80f8041005e 0x14c4071402f81b6) (w 0xbe401802f203e 0x285a020c55502fd 0xb1c4f940a58ef6 0x1e1c79883991612)) (q (w 0x34443f487dd0f2e 0x1aec2aa85af10ba 0x14fc1b2835f15da 0x14c43c0813b06fa) (w 0x228c0e889a90236 0x25cc4ce896306ce 0x31601789ab000a 0x25c13c82191f49)))))) (q (q (q (q (q (w 0x5fc2988435084e 0x344204bc1d10236 0x265c04b885d02e6 0x228c0628ffd04a2) (w 0x258c3c0812d06ce 0xc444b9853f005e 0x144d489ab06fa 0xd9c22088a2812f)) (q (w 0xda401789a9012e 0x316087811e812f 0x52c0e8887f0081 0x25c495811b066e) (w 0x1061b388a3005e 0x36e03d848d1b59 0x403c64781c30845 0x38e3c787dd07ce))) (q (q (w 0x41ba045c08b2039 0x14c421a410f871a 0x3444165881c823f 0x2174053807b091a) (w 0x14fc0e881e3035e 0x258c04b892b1356 0x46c29889730082 0x228c00283691352)) (q (w 0x2b12053c02f06ce 0x47c045845b071a 0x74457681a9031e 0x217408d85310296) (w 0x26a4053899701b6 0x1041b388a306d2 0x14fc2b5802f12c6 0x24ac00289731356)))) (q (q (q (w 0x3f740c04041812e 0x52c43f811b0117 0xbc1b388a303a2 0x10602080971256) (w 0x1041b383ff1145 0x25e3238fe48083 0x200a053c3d10779 0x260480f81df067a)) (q (w 0x67a017c02f0082 0x21c4c740418ab2 0xbac43a411f9106 0x5ce0c989748297) (w 0x4320bfc495001d 0x46c086c1d10286 0x50e4e885008237 0x4320c9c8e30ae1))) (q (q (w 0x22400d410d85fe 0x121c56d4095812a 0x10dc086419f8a1a 0x4360cd802510f6) (w 0x16ba0e1c54105d1 0x72604680ab088a 0xbc002836902e5 0x78e73a8968839b)) (q (w 0x3c3d18ea91089 0x1bcc0cb839108e6 0x76c2f9858883db 0xce434941f18952) (w 0x43c10482f28417 0x3aa104c2db04ea 0x82610480eb811a 0x25620e4c1c90035))))) (q (q (q (q (w 0x329c44e42139b1a 0x944cc899b06ce 0x1a0473c4223805e 0x16bc42f422d9b4a) (w 0x369211ac06300f2 0x19042fd421d843a 0x9463a68dc31426 0x245a136c0ef005d)) (q (w 0x1be41b4892d163a 0xbc0e6826d04eb 0xa8e017826d174e 0x217c0e9887f0411) (w 0x14fc4e58177025a 0x13ac21e4177914a 0x3dc4808bab046a 0x14fc4a789a1185e))) (q (q (w 0x1e3207bc8a507a2 0xe643e88ce515ae 0x18a43c787dd1ee6 0x1c3c09682891e62) (w 0x14fc52080ff020a 0xf441b3817701ee 0x26844a781a512ca 0x9400289171332)) (q (w 0x1bfc37c86f30896 0xa8c19c81cd04da 0x9b45d38369005e 0x2fd400740f7805e) (w 0x3fe64a84d50aae 0x249449383690255 0x5de0018367163a 0x5dc0b183410a9d)))) (q (q (q (w 0xbc01281cd01ee 0x6947e08058834b 0x3dc1a0802502ee 0x16601781cd02c6) (w 0x942978fd712b9 0x9d45214177805e 0xbc0e682f7123a 0x58c1a0805902ee)) (q (w 0x290c4ac41a581ee 0x82648b86f918c2 0x2564281803112f1 0x6940bb8e531242) (w 0x58c07b834100b2 0x3fbc1284059805e 0x1e8c42241778e9a 0xda411141a5801e))) (q (w 0xda42f7422380b2 0x1bcc1b3888f18ca 0x941118fc1125e 0x3dc0e68059005e) (w 0x259c0188990846b 0x4db 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,1491011),(2,1761333),(3,41210895595382668150459099492113334417),(5,125357748543540),(6,9408870920112965058600),(7,14631420108),(8,9187446923794593243177),(9,76473745600619275146928169),(10,68914527674198641554661417),(11,8560118007649551155240),(12,1121520017173307552),(13,9798992004),(15,945894399795930544750801002504),(16,1121520016971981000),(17,436896997912944648),(18,2040039),(21,77078208528443739909718206),(22,7674764365205163180177),(23,2031669),(24,1876169),(26,136901613223976),(28,14161658060),(29,563003285842878534),(31,7416329789343385321605),(32,140202833535133),(33,10537312308),(34,2535563673064448460006931931799569),(35,896320791733747847),(36,77078245336349749439611014),(37,118211326083222),(38,1026944425064693846),(39,9224385462233481183389),(40,4645221509601186605065140856848424),(42,136902688039065),(43,4665503919204469264050269549879337),(44,100064081387545),(45,9150598484838996770973),(46,1148548762098589886),(47,1265581320588156950),(52,3579091728799552012305),(53,9335079445721493610551),(54,17047003262),(55,11601851326022682678768171840950583303781675638805),(57,3579091728798478155793),(64,79723788034088),(66,84121834545192),(67,15369576601),(68,110510113611816),(69,74960817127884703157878930),(70,79723788017704),(72,84121834528808),(73,15100780691),(74,110510717607976),(75,9408884439712907468966),(76,92797499480925784956904158197163502211151017717997574),(77,1117003217700716560),(78,110511187370024),(79,8301741978034784763944),(80,7379382251952721133609),(81,900803498022608937),(82,21103969139626272919885149391475294252),(83,255041945181172799619887079432),(87,569519521387264314459261501481),(89,136901479669812),(92,1216014784571498502),(94,71938096854073946101915783),(98,10268876934),(100,4685968444013859799102),(104,138548733771828),(106,13135221312141459759172),(107,136904767340584),(108,569518614692899599637344862353),(109,31133418946813199529615377),(111,905324690909896837),(112,8043717261627418091656),(113,68457817911415439206378445827152879645),(114,7674624745370176069774),(115,15101255881),(116,828746453270700084),(117,80274080735272),(118,631418639230039630327430914100),(119,17181909032),(120,123709152272436),(121,127008962437172),(122,16913465373),(123,3557097497),(124,16913465500),(126,423386195674996755),(127,17181712544),(129,74961444497329386017726473),(132,85772107948056),(134,9187185669927503986712),(135,5152286701149407783977300964548744),(136,990879889489027124),(137,136354543099958),(138,10000425012),(139,117658214178902),(140,548888),(141,828748653367042088),(142,84122639835188),(143,1135017615338274840),(144,10268876852),(145,8117369121137342062644),(147,980480551374888635134881865794),(148,10000310324),(149,1416266117775047627491371833609860220050440217),(151,138004078428293),(158,1992356458997280194564),(159,139103724937431),(160,12101501001654058819601),(161,1860039978525581334),(162,8449622213886727463047),(163,1117010915356762244),(165,14362001432),(167,140204712927415),(169,224858517356590),(170,77077286110161513351192672),(176,17614319690372887953074616392818409476),(178,49183464248426962298819205536252354581),(179,138555177050236),(181,140202833854621),(184,15638011944),(185,136903559970902),(186,828746454008995975),(187,9445881522749202808934),(188,140202833731774),(189,8301967178909223223446),(190,1585320401457242185),(191,981899631423725713),(198,7010483408622471749767),(201,7139715221655244075063428449320988),(203,140754602909879),(204,549711270910478342657527627911),(207,4612122909927340032008),(208,140204443902004),(209,14899929286),(210,1121522216465023182),(211,1130498624762978356),(213,1139534415682830551),(214,1751958533391704108),(216,139104865755337),(218,7674638251220450508936),(221,8228184702363708260488),(222,38552297669042826323739822936967012377),(223,77076658781231627568717876),(224,1148548762098712766),(225,4686022490508124348489),(228,48362825728837330718998568),(229,707149264204210309),(230,704565),(231,9408879935013968576552),(241,1121523864926158934),(243,140754468700333),(244,1139538264174731440),(245,139103322169492),(246,9408960999807933407380),(247,1121500773101920308),(248,17181712529),(249,12483674284),(250,140204444491933),(251,140202833838295),(253,139101711081605),(256,30528992835899746945236997),(257,8412661166796424061076),(258,1148556456263385142),(259,95118829191208),(260,1121497470607294536),(261,1153058409375260712),(262,90718635196456),(263,125905154768936),(264,127008962027560),(265,1153058408837677128),(266,923325895078477969),(267,125905155432500),(268,774709854475821097),(269,1026915284114505769),(270,77380587552798586611040431),(272,1067479019929772084),(273,100062403665945),(274,119860593139845),(278,9445872504003733717156),(279,136901614051380),(280,140204578291884),(281,633901772789236644766502264873),(282,100060457508889),(283,96218475716648),(284,7563957790077264994440),(285,100616522227752),(286,127005875298344),(287,127004801294376),(290,16912310325),(291,1044962122311278799),(292,819750800901324841),(293,628943060570866151695617171481),(294,1035923583015108649),(295,1153060608130425032),(296,1153061709319971038),(297,74960780162308171616534553),(298,16980582584),(299,118211258556468),(304,16644251797),(305,101716034101288),(306,91820295004200),(307,8449590688689067106452),(308,16980582440),(309,1116972981668618280),(310,139646433263688),(311,7674683292164526555269),(312,1116994424628510761),(313,8560118009300832550952),(315,38085074311363111413989420),(318,140200551833772),(320,38388006882169101574660118),(321,101167015559205),(322,38388006895679900456771609),(323,1139534414272954502),(325,6789122479187865673780),(327,2150190464163240320445901328031764),(328,1117019716550607063),(329,828760198978109492),(330,14093884498192760496183),(331,1153052362061512877),(333,1144051203006496840),(334,138554371768461),(343,1720444885033271343),(345,8412661163494734856244),(346,118211392716932),(347,9408879935012694573097),(349,16980295766),(350,59243416400315122732539956),(351,125906362728488),(356,122112945239815046927032358),(359,97318524297256),(360,11879702568),(362,7674624743720103247912),(363,140202699505868),(365,11879456808),(366,139103322169540),(367,999917328266313860),(369,328796860410282001),(370,391842307055493139),(371,21103644603738430964414112925221240876),(373,14362550358),(374,12282388532),(375,12550823988),(376,12013690932),(379,4685936918815998140441),(380,1148541614467678398),(384,123155570753623),(385,1031448024693031127),(387,828757449729155124),(388,101167016345652),(389,136901614297140),(390,97867541938228),(391,101166076821556),(393,707147614802567220),(394,130868544510761266101559304),(396,118209849270324),(397,71947041400352655986627024470765936658),(399,66497635400796697344262160),(400,112713432015001),(401,123708548292741),(404,983009018693486864887382687748),(408,101717106917416),(409,12282175540),(415,100616924201000),(416,833265996822650921),(417,1153058409375014952),(419,120960373170228),(420,14899970263),(421,11474338738489728098345),(422,31133566412661803815411720),(424,139104932519976),(425,633897239723808971364597416081),(426,1013423726082072711),(427,11007057972),(428,31132533327431984753090580),(429,9150634525732254580777),(440,71282427402458384919758670520064876564),(441,101167016222772),(449,4686022490508392587311),(450,77076695566629534834950196),(452,981902929958609095),(455,3948067158065498464297),(457,140204511453359),(458,4686035996358532849689),(461,122609976590540),(463,188022797295683),(464,118211393167513),(466,14430101639),(467,8523301065852458090536),(468,876646),(469,13208440770560342483014),(472,968374534258720808),(474,136904567095336),(475,38388006895679899986894865),(477,77077802691065266488008767),(484,1026932878649892996),(486,1153061707440578720),(489,1139528916379344948),(492,9150553449942435963012),(493,14832746653),(494,31133049917346786107006998),(495,122060220711059),(498,122609976574048),(500,1148544912062472232),(501,614084758338628171746503278617),(502,9408902454111483854888),(504,123709487816756),(505,1035945575865450695),(506,1148515222295814196),(508,1139540462862188716),(512,140754602877100),(513,990907380098187316),(515,17114833118),(516,1148544363515273416),(517,279253416688271382),(518,127558718431396),(519,12819292332),(520,1148513574035103796),(521,101167352021044),(522,136901479923764),(523,12483698728),(524,140754468700334),(525,9445872501802764116100),(526,1121518367436030152),(530,31133566489222998286213145),(532,1144037465621446861),(533,1771072099553237975057),(534,8191178622027387027601),(536,1333105624627838993),(537,123159664394264),(539,1035909834756816920),(541,13208332681420103868489),(543,136353871921305),(544,139101711081625),(545,17114325164),(546,986376289861664908),(547,125909048418501),(548,101167351889972),(549,16712015912),(550,1153061707239055532),(551,77078282337941882249027756),(552,1121514518138241161),(553,1121514516997251124),(554,136904835899432),(556,9187302805305969246343),(557,12483698833),(560,20937876489859058136833828505528745992),(562,13209454080476299665487),(564,13134644785966536564809),(565,2150175606465101724096830399414301),(568,15638241320),(569,140204444344510),(570,125907839983764),(571,13134568224772871233541),(572,9445881510652964102334),(573,1153058409375260724),(575,990876039654703156),(583,262470492148165809933201719312),(584,140200014716980),(589,115461875507252),(592,17114833127),(597,140204713033943),(601,125908510998661),(605,140754602811564),(606,118210654576692),(607,139102315061300),(608,118208037281844),(609,7932928714643803881604),(611,574460400068223072287630721064),(618,140752589643936),(619,127008962355252),(621,15638257704),(622,68916889231292178810249268),(623,115462210887732),(626,16711950376),(627,1720444885033345071),(632,210564999929897),(633,5172554243986944112202939708252212),(634,1031448572635545640),(635,101167016419380),(636,8032705751221024314995693410861085),(637,8437796863928817633475094720487442),(638,689131016531509288),(639,139102650998985),(642,1265581320789745743),(648,120960708747316),(649,4095636594410358448172),(651,140203236532264),(652,614073875866217661653094383761),(654,123709890969806),(655,1148544913472086056),(659,10268893316),(660,887310291594952756),(661,118211594543254),(663,138553900974133),(665,7261734054629727131314445970366503),(673,9187379369248413483060),(675,20937876497285489741964483696322510914),(676,8191322726218802954264),(677,1153061707440529568),(678,14899929235),(685,1040432680737505320),(688,1031442522436575284),(697,127008962699471),(700,112713431982120),(702,118210989957172),(706,14429528197),(709,1512804164575395192840),(710,120960708714548),(715,1148554259388358860),(716,68916151104795462822035496),(718,1017935026518900883),(721,9298167939327006572692),(722,6789122479188067000360),(723,119860794851473),(726,123159664861280),(727,981871040161447976),(728,567044850418962585529831628948),(729,1062975419294580776),(734,31133566489232894025179177),(738,279245719435616264),(739,140754468184116),(740,828748653367836820),(749,127008761045032),(751,9408839381174766108724),(755,828752501926993972),(756,1480779323962796200058800211902473),(759,623991299749632836744430034969),(760,140752589611168),(762,1585320400987480081),(764,1017933926738911284),(765,139103053660364),(768,17114554525),(771,9408884439714182652111),(773,120960373202996),(774,12101960372664676982809),(775,8449401510561984184360),(779,139100570230836),(780,1639378441399271468),(782,968387731620339857),(787,7637807833260030664854),(788,4685936918815461417022),(789,1945624864925425743),(790,623993719446414914264226988207),(796,1648386740299874350),(801,17114800357),(804,10331005444217588883464),(805,1044961019980455988),(806,140754199961652),(807,628945781760990156851004973196),(810,463918594066161671),(812,314474552821487180410968883246),(813,14765154356),(822,8597128604233910878260),(826,990907379897016372),(831,13154541620),(839,5172633494215048101902095211765894),(849,12349235252),(850,1445725305884565583),(856,138555175993397),(860,1148554809278128180),(861,120407261946004),(862,1044961022799355956),(863,1031422182813761588),(870,4685896367176019271718),(872,81922609283096),(873,84672462872628),(878,123709756219444),(882,2695441),(884,950360687451996212),(888,140202833838225),(890,100616321048628),(893,136904768413748),(898,3481897),(899,138546787024920),(900,14698127508),(902,1751958533056086060),(903,1823994134176776196),(906,138001058529332),(907,4685936895723166638088),(908,1769972931565568044),(909,3800421130838347137049),(910,1585320401322975249),(911,140754199715892),(912,1032519373351505834276999733268),(913,3318031),(914,905324690909896839),(915,905309847033135249),(917,102815344263220),(918,139654889193525),(924,136904768167988),(926,3514649),(927,3547417),(928,3318043),(934,17114833101),(935,6789122479188066500624),(937,140202162643145),(938,140203236565127),(939,1771072099553237975048),(941,3547433),(942,14352044320389790793794),(943,59485508650031222213458178638443257922),(944,1783483730447679532),(945,14794766178158820032578),(946,1819512527466643500),(947,1842030525603495980),(950,4686022494356817502249),(951,11252991316006586122306),(952,14942340130748496445506),(954,125908846583941),(956,139103053660188),(957,4095636594410358423596),(958,982999348172499781774869766169),(960,4685909891718528278550),(963,3547447),(964,1067478469435760772),(965,1860056471401062422),(966,12618144960200965808201),(971,3547457),(977,125908712800453),(982,3481929),(983,1616836251590639624),(985,124826092304153396034289690),(987,140203706269883),(994,3449175),(995,4685936917164583174191),(996,16980386007),(1001,4516380041379105864276142906669658923491246124),(1004,113260906021007),(1010,1932097572630503441),(1014,3416421),(1016,126454307012661),(1019,255046176679795866753950859272),(1021,3449191),(1022,3481959),(1023,572017632728244262),(1029,1010196854899879905402200621122),(1032,8117504253867792375965),(1034,21103644608692608973194863281422131204),(1036,1153058404005642264),(1039,139103322128532),(1040,999917328870793351),(1041,140754468692168),(1042,1026930676136566916),(1043,9335174025161019752520),(1045,139104932274228),(1046,572017632124321840),(1047,1585335794821341201),(1056,88520953921552),(1069,1333121018059104264),(1075,123708817088660),(1087,12282208403),(1104,4685936895723636596744),(1108,968389382498730167),(1115,136354073264332),(1118,9408974512256620175567),(1119,9187491968584946090036),(1124,76170591772475986719899784),(1125,29319661214948087363190792),(1127,17114833125),(1128,100066027552821),(1133,14942159953224739758086),(1147,12987985061900783788040),(1151,2576175538225075449395465035399212),(1162,1148541614937571529),(1163,138555176222816),(1165,1148541615004549255),(1172,1035942826683719814),(1181,140204444295352),(1190,136349240836228),(1200,1585335794821480477),(1208,12101424440460393652249),(1226,15101255863),(1231,1135030266232430748),(1243,1950092727203282982),(1248,1878056574447427625),(1249,1720444885033271358),(1254,3468379737509561810952),(1256,3383639),(1257,2810185),(1258,3383607),(1259,1765480330611507246),(1261,101167016386612),(1262,4612235513113774637133),(1263,3449113),(1266,1153061708313116883),(1270,2951807851951399550984),(1271,12655038443398636167190),(1275,16846127252),(1276,1153060608667254932),(1279,17114521753),(1280,3383679),(1283,138553766740021),(1288,14430011540),(1291,4686022494356415168604),(1293,101715093651496),(1294,175926021529617),(1295,1261055727171215367),(1296,17114521750),(1297,1040449725517127830),(1298,7674638256168252850309),(1301,3514721),(1302,436899746759032880),(1309,140202162593927),(1310,1720444884831944759),(1311,138551887462453),(1312,423386198627786759),(1313,140754200109240),(1314,64987510873690425371467801),(1315,8412152194057900466201),(1316,1337624621243465764),(1322,1585335794821341257),(1323,262470492037476332793191841836),(1328,14765711508),(1329,17114800360),(1330,13134536684179162431493),(1331,9298280511169976664088),(1333,1819524075560099884),(1338,140754468700365),(1346,3383655),(1348,1720444883154198590),(1354,1261048030589820950),(1355,4686035998007800291353),(1359,138551888150600),(1360,1148555359906676919),(1361,1144032512986611838),(1365,112713432014996),(1368,14899929238),(1369,71939646587759314225987749),(1370,85772108537880),(1372,1121498015665127448),(1375,1396185707164614694),(1376,14130701413051953504329),(1379,14698602646),(1382,138548666081304),(1383,3579091732649990455304),(1384,2951807853050911162376),(1388,936859236700397701),(1389,3579082725450735730696),(1392,38387896201690914952200230),(1393,900803498021822473),(1398,120957017759891),(1400,3579082725450735714312),(1401,12618144956902162448454),(1402,139102919516317),(1404,175930383720496),(1406,13134536697924198768681),(1407,4686022487209388245054),(1411,12618036865012607426579),(1413,15237402456538739040278),(1420,833265998501306502),(1428,1787965337157812228),(1432,1261030437330010129),(1434,115457101795687044351639596),(1439,16644276349),(1440,1049454175321366676),(1442,14610298737421724516418),(1443,141303955308668),(1454,1860056471401062438),(1455,29319919473868719998050326),(1458,279245718563242001),(1466,2287643984011888607240),(1468,222108462727197),(1475,1002816059322052934992117514246),(1477,153940822007830),(1485,138548935098421),(1488,1044961022799282309),(1490,137454121574547),(1493,3579091736498750930966),(1497,1040442027123286151),(1503,7674638264415596716168),(1504,115462211051653),(1510,14430027926),(1511,1117010917370028164),(1514,314470321470415540720478142508),(1519,628928550730809070446285496345),(1524,7748321630426986422324),(1527,139104865788000),(1536,828750302635278469),(1538,120956547833989),(1543,8781474434586324025489),(1547,140754468946149),(1554,125909182554260),(1559,436896997912944662),(1564,13208332683068834390054),(1566,12101519016052702519301),(1569,1121496923267866772),(1570,1720444885033402430),(1571,100066028134454),(1572,138550680191030),(1574,126454307201126),(1575,138553901416550),(1576,109961632784456),(1577,999917328870719671),(1584,139104932864184),(1585,140754468831389),(1591,15385147566807594008612),(1593,108202661339699891323461673),(1595,14647012062339038109700),(1596,139104060407987),(1597,140204444524769),(1598,983009019209995691254937231378),(1599,13208364209366676987945),(1606,4686035998008270356542),(1607,1585336894333083677),(1608,125908243038405),(1609,1396149973036507155),(1610,140752589529248),(1611,589329584920166268654061821960),(1612,84627611602420354080899078),(1613,1540282755445891091),(1615,108313439338637),(1619,17114833053),(1620,13208332681418425950249),(1621,16980582601),(1625,136354073288905),(1632,136354408882380),(1634,2150190453584401416457259327856658),(1635,14094708658021262041135),(1639,123709756727446),(1640,1026936177184374916),(1641,13023973324872827199510),(1644,1396163716931960851),(1649,1720444884831576111),(1652,140754468774075),(1656,8818584112558756855958),(1660,210015244607582),(1661,3854113441943198152676959230550089),(1664,13209454080476500992079),(1666,8412697197792869286036),(1669,1396146124343336982),(1671,140204377366732),(1672,1585320401457192977),(1673,59243416400319521383055493),(1674,4665484109443757495728421985124487),(1679,8032705751221024315005589015511069),(1681,122408425186410819356295234),(1682,968378385771675814),(1683,140203236532407),(1684,1612345298225651719),(1685,120960709066900),(1687,16980582629),(1690,19949194611138482535448580),(1691,108312969494662),(1695,1148555359436914878),(1698,14093884498193632993367),(1700,1148544912062988454),(1704,1540300897656692758),(1705,14093884496543492988990),(1711,17114800329),(1712,479138343962291101425352960164701283926060),(1716,17114833116),(1717,855784546460033047),(1719,184667377609375761),(1720,1044945627757289607),(1722,1044962122311065775),(1723,17114833069),(1724,828750302635278483),(1727,74961075566961964667256977),(1728,15436906723),(1729,1044949476249747589),(1730,4685909891718528237593),(1731,1589797059492626440),(1734,17181909193),(1736,136354543149262),(1741,140754603163823),(1744,175926021578769),(1745,139103322013844),(1750,31133418946813199999639560),(1751,139104932896993),(1754,1148518522240155798),(1756,7010555477762455486575),(1763,101165338599559),(1764,8153897781426362400790),(1766,828750302635262087),(1768,120960977502356),(1773,140204444524728),(1777,140204713124069),(1782,33249260510085932839911446),(1784,2924897),(1787,14765711556),(1791,3579082721599223398417),(1792,563003285842878486),(1798,14765670533),(1802,86321931657268),(1806,140204712960220),(1807,3579082725447514112020),(1813,2576128491667288936085707345477676),(1814,127008761307337),(1815,9408884439714182586569),(1817,1153061709118496990),(1820,1148519072331612326),(1821,1720444885033271351),(1822,14647043593583743614985),(1825,139104932921528),(1826,1720444884832075831),(1828,1153061708313141438),(1830,140754602811582),(1831,139105000063133),(1832,9408879935014238273736),(1840,887310291930628229),(1842,140204444549345),(1843,17181909221),(1844,7563957791726800871560),(1847,14899929223),(1849,1040453574143393927),(1850,16712007905),(1851,8781663611061588770958),(1852,1139538264443338916),(1853,16711983329),(1858,140204713115831),(1859,16711950537),(1860,1261048029516054545),(1872,1013430876330598560),(1876,124809335308436),(1879,193520556818509),(1880,31133566520765789206003734),(1882,16711753912),(1889,1261030437329993745),(1898,307041169708493860410606764060),(1901,9298059812248247607377),(1907,13134536697924534214661),(1908,124833028351988749761298454),(1917,1071983720074371111),(1922,1071984270166999175),(1926,968375085693083795),(1927,38387195256937462955900969),(1933,2693503884329522348057),(1940,139103322169477),(1942,10773132750418941878293),(1944,124826276812127629019258942),(1945,38388006954235494054682697),(1949,309517049676330112222436474926),(1950,37782842978067640652152878),(1951,119688342114800850189107244),(1952,140754199961753),(1956,4685968444013389733913),(1957,140203236565190),(1960,129757876101316),(1964,1819512527802261548),(1972,828750302635261975),(1977,222108462784558),(1980,309517049676330112222436376620),(1981,3800421130838347161625),(1982,16980385945),(1984,9445881521098123239623),(1987,1008906931979452512),(1989,136351724003460),(1990,136349710737540),(1991,1044962122311000230),(1992,1261055728110739476),(1996,84122774044726),(2000,31133418946813199999688726),(2002,139103724937380),(2004,1044962114592628775),(2016,3800421132487614603289),(2017,127007486189734),(2035,981897982156275784),(2040,15638257736),(2041,936844940499099784),(2042,1153051262549614759),(2046,38387195238940657974698025),(2054,512560070679870683213390626860),(2055,1585320400316342301),(2059,175930383654953),(2061,1040432131183337622),(2066,1261048029516038161),(2070,8560226109437932413063),(2075,10330568524684251570193),(2080,12618144956902430924870),(2083,1117002668414541833),(2086,1540300898059345987),(2087,175925551816745),(2092,140204713124047),(2095,14906410421715883859997),(2111,99135717629532080812924953),(2114,32038969397186930246066182),(2116,1143996227424518168),(2117,855784546461073543),(2118,119860794826885),(2120,71939646596776410226475208),(2121,1040435979809603719),(2123,633902378469631560945920024617)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2733144 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bcc6ed8a4312b5 0x24ec48e427584da 0x73413a8425125e 0xbc11a834100b2) (w 0x166111816301ee 0x2d7c39a81430131 0x29041b38c2f152a 0x9bc05e801a8133)) (q (w 0x644007846d0c8a 0x2fc21681c50852 0x1a442c81d305a6 0x103c43f898703fa) (w 0x4b413c827f0026 0x1be429880990832 0x1b2c02c80050d6a 0xd9c44e853f0ad6))) (q (q (w 0x73407b89411326 0x94297802f004a 0x75407f4013805e 0x1bfc1b3889d00d3) (w 0xbc012801312f6 0x2574655852e8027 0x4e01780250026 0x186c01786f918c5)) (q (w 0x2f61b3812a8133 0xe7482689d320fd 0x18145608cf88257 0xda405e41438c06) (w 0x2f629f812b0286 0x226a095cd2f005d 0xd9c095897900d2 0x73407b8013017a)))) (q (q (q (w 0x49a095c02f0df2 0x2ca483f878d0756 0x4143d887cb1002 0xa3c172831b0452) (w 0x1f409581fd0fee 0x4c0e683d101ee 0x2b43278668820b 0x49e13c82d90c3e)) (q (w 0x2f401781050d61 0x4160e680f70026 0x17ac3f68afd1279 0x41fc37f86910f52) (w 0x7341ce83a31272 0x2622095c02f01ee 0x4144be838f1cf6 0x3dc1e880bd0256))) (q (q (w 0x2f600981cd005e 0x129c56c8d710035 0x256c04c8894820b 0x13ea095c02f1956) (w 0x1bc29882e50e42 0x32ac095889503fa 0x2f4009802f0df2 0x73407b83670a7e)) (q (w 0xf2c820848e8257 0x18ac08285751d5e 0xc6c42f87cb0fd2 0x7f403782e51ade) (w 0x17dc018898f10fe 0xda40958a3f114a 0x16407b802f06ce 0x73429f80bd0026))))) (q (q (q (q (w 0x1f0c4e0893c8027 0x1be498904d0062 0x4c4af8cab0489 0x2f40e680f700de) (w 0x17ac1274013805e 0x1be4655882712b2 0x1be00980bd005e 0xc42f58e7512b1)) (q (w 0x256c7438978817b 0x1bc358412b817a 0x14ba009c02f0026 0x11cc0cb800f0e9a) (w 0x266c37980590722 0x1be01780250026 0xd9c45380990e59 0x1de20a1c0131322))) (q (q (w 0x88e4528e1d20b2 0x2b4410c84811021 0x7b420680fb024a 0x11cc3d183db001e) (w 0x88c04c8205032e 0x1f402c83110bd6 0x49601786f301ee 0x4944c78ca71135)) (q (w 0x1bc1e8836906ce 0x3312092c143039a 0x1fdc1c7828f05ca 0x3dc03e812503fa) (w 0x4960e6806f07a2 0x16fc09685370a65 0x2a1454a839f0b76 0x1ec43d3873f13a2)))) (q (q (q (w 0xe8c4a9907f0722 0x1bc1e88125073a 0x4c02c80f7039a 0x1a637f806880df) (w 0x5e4320829704f9 0x266c6af895c81ef 0xf2c0824125804a 0x259c655872c820b)) (q (w 0x4e017801300de 0x11cc007874d147d 0x1bcc6c68391032e 0x1bc01780590026) (w 0x261474389668027 0x9408687f080b3 0x11da037c02f0026 0x3dcc631870f0c22))) (q (q (w 0xb4410e88790b1e 0x21f408c85310832 0xbc225834310c6 0x4ec3f58acd0026) (w 0x1f1c1b38f310272 0x14fc170837d0f02 0xd0c442820b10da 0x52c037802f0896)) (q (w 0x2e6a037c0050026 0x4364418a670236 0xda401786f90026 0x264084406f80de) (w 0x41c10041098026 0x34a433e84b1027a 0x27445428af309b2 0x21f429f811901c6)))))) (q (q (q (q (q (w 0x140a58ffd07a2 0xbc012887b0b1e 0x87c6dc40e38026 0x163c1e88eb11bda) (w 0x191410f8c0e820f 0x18c0c8800f0fee 0x10b408781c50852 0xb4c05f8107025a)) (q (w 0x74c20c8279071a 0x21e407188630a62 0x21b42b586f90212 0x21ec06d883f1ffa) (w 0x52c29f802f004a 0x1bc5668013000a 0x30143c440e38026 0x7440c089f9099e))) (q (q (w 0x227421b80990a62 0x24943c08367025a 0x52c1fd86f91e82 0x9407180050026) (w 0xbc012852f005e 0x24b4298831e8133 0x14fc06d8ffd11a2 0x41e00280130296)) (q (w 0x75c6e380c51885 0x3d0419d86f910be 0x14fc06d802f020e 0xda400280130296) (w 0x266071806f0132 0x24bc2de8e671321 0x140a58b471e82 0x4c44280251336)))) (q (q (q (w 0x1bc04c8369005e 0x94482c82d680df 0x2b3401786f30e9a 0x1bc379844b0686) (w 0x266204cc02f0026 0x1bc379802502ee 0x209400d40c5805e 0x3161b480c481c7)) (q (w 0x16f41a08ddb10f1 0x4c0a5802f0622 0x41640074107800a 0x1d3437981970213) (w 0xbc083886d021f 0x41e0098acd0026 0x1bcc3a688230211 0x190c1fd8a070213))) (q (q (w 0x24b208dc06f005e 0x46c2de83690212 0x4c0a581071e82 0x1bc37983fb000a) (w 0x1be0628099005e 0x4c0868269005d 0xa6a04cc369005e 0x14009814b0a7e)) (q (w 0x32ac44140c5805e 0x41e017801310e6 0x26641b384411139 0x426017802512ba) (w 0x305c36285311135 0xdf4570869b06ce 0x89c170806f04da 0x43601786f90132))))) (q (q (q (q (w 0x165411985310029 0x546558966802b 0xbc08486f9021a 0x1bc04c80c5020e) (w 0x2294393885e802b 0x1e041b382cb025a 0x25944d6811f1e1e 0x140a58109002a)) (q (w 0x1bc0098099020e 0x3d04655891c802b 0x1bc00a81070df2 0x15449640c5805e) (w 0x41c00a80c512ca 0x561b4806f005e 0xcec51f90971239 0x1a54092887312b6))) (q (q (w 0x1b2c37986431abe 0x4c037802f002a 0x36bc12740158132 0xbc1fd80558dfe) (w 0x4c219802f122e 0x76407f406f800a 0x1ba062c6ff0133 0x2062037c01506d2)) (q (w 0x10cc37f806f018a 0xbc0028013002a 0x4e6d7806a800b 0x56188800306e1) (w 0x6aa017c2bb12e9 0x5f43b8406f8a46 0x41e8078c8f1a46 0xada084c52d0bf5)))) (q (q (q (w 0x175c24b847901ee 0x17207bc6f71ca2 0x349202ece2f0c8e 0x127c0bf410d881e) (w 0x47e1678bbe8237 0x3a09ec5630735 0x202a0a1c05d0c02 0x326c0c541778a1a)) (q (w 0x14e4257869f0f66 0xe4027417d93a2 0x14944338ea113ee 0x4c4594403983aa) (w 0x5ae2ac816a809f 0x245445e85150a39 0x6a0bfc1710062 0xe242b183a507be))) (q (q (w 0x132c28d8109077e 0x62e27f84b514c2 0x6ae0a683a10095 0x135464a83cd1fcd) (w 0x32541e6800e838b 0x73637b81d909aa 0x207a0f6c5b91c89 0x7ca0fecda31922)) (q (w 0x1264072840f0c4e 0x85400740c18182 0x63400d40e58d76 0x111405680ab081e) (w 0x16c2055c87f0322 0x15a43d1842d1d52 0x6a055c3db0156 0x41c5bc418d80fe))))))) (q (q (q (q (q (q (w 0x1411783188403 0x158408483d9040b 0x1406884b50b1a 0x141108e4e8417) (w 0x286c187421586aa 0x8660028121041e 0x876002882b12c5 0x44431f8f051a6d)) (q (w 0x1429883f903a2 0x1dec3cb90168223 0x11741b583610fd2 0x141c08480c90ae2) (w 0xdac1b0900c8443 0x22dc0f9850f0a16 0x1a6c35486ab15fe 0x44445182210d8e))) (q (q (w 0x135c7d28f510786 0x4644cb85d70b22 0xdf430d853f02c6 0x21c10e8ffd0752) (w 0x20aa088c0050432 0xccc495421d800a 0x1410e81110447 0x8ce46789aa8223)) (q (w 0x4461758111043a 0x27dc3ba821508fd 0x148c0fe8da3103e 0x1409081110b5a) (w 0x34600280d10416 0x7cc088c0050bf1 0x15cc2ed84f50f46 0x7f6002859109ae)))) (q (q (q (w 0x3cc30e80d904cd 0x6f206cc00502ba 0x11c410881cf0972 0x73e00287551e96) (w 0x1a2c1c986bf0821 0x1b1c262830c8417 0x2043074215800a 0x8d600282d1046e)) (q (w 0x10c25f868b0619 0x3740f24245800a 0x93426082b1193e 0x11c494801b0142) (w 0x111c62980af00ae 0x103c0ae84b5078e 0x11e00282ed021a 0x4a400d83a50211))) (q (q (w 0x393a0aec005022a 0xed2127c53113ee 0x37da128c005006a 0x111c0dd800f08ae) (w 0x2b1c55884510a56 0x120476d82c3025a 0x1f45228f1b16ea 0x94411384b512ca)) (q (w 0x34444180251332 0xc41be89a9122e 0x6ec32189ac8377 0x4426141bb9352) (w 0x24b4176830b08a6 0x144d482510376 0x1a0434482148377 0x186c23885b31cf2))))) (q (q (q (q (w 0x12ca10ac005041e 0x8540dd42678252 0x4540a2894c842b 0x26040f58f2905ba) (w 0x3446978880828b 0xd62134c1bb03d7 0xb1418781f9210a 0x89c5ba81331142)) (q (w 0x9b6002807d06fa 0x5741ac8c790505 0x228c002826d01f6 0x34418882710c2e) (w 0x186c134894b133a 0x4fc4cb88cf1356 0x85401889630376 0x1afc023415d800a))) (q (q (w 0x15ac068804307a6 0x85401881bb027e 0x140ae892b05da 0x79416980dc84db) (w 0x15c49480a1049a 0x2dc4548821015e 0x133429681091982 0x2f3c023810d081e)) (q (w 0x34418686bf042e 0x15ac0188215096a 0x24ac17681bb027e 0x15e002826d02ba) (w 0x1c143f4801f0401 0x1cec39f8a851402 0x3ec02b401f8e6a 0x9b4451801f02de)))) (q (q (q (w 0x233c09f89ab132e 0x1f44a5899d0376 0xc44b18269042a 0x140dd84b5028a) (w 0x24aa02bc1bb1a5e 0x1417b80af857e 0x2dc7d28996816f 0x8b205bc005041e)) (q (w 0x1410786fd08e2 0x220405b89810a46 0x26a402b897301a2 0x26ac46789a8816f) (w 0x10c12740b7816e 0x42140b740dd800a 0x1fa43cb873f202e 0x14fc520877d1a3e))) (q (q (w 0x43603e894b133a 0x186c06e88a30466 0x344440803112c6 0x2dc4d4805712e6) (w 0x94405bc9a917de 0x5162f586fa827f 0x15c0b982f7125a 0x220c48b80251332)) (q (w 0x57600280b701a2 0x1bcc4b2847b0bdd 0x5cc01280310bd6 0x3444418057016e) (w 0x26b2068c005027e 0x390a068c0d102ba 0x5760028455006a 0x24720ddc1eb01a1)))))) (q (q (q (q (q (w 0x7964ae895905ee 0x212c240845b0ce1 0x1f47e080db1b5a 0x17e02f8a9483d7) (w 0x14fc0f58925026e 0x25ec7e0892083d7 0x11ec0f28ce903d6 0x186c01886f90bd6)) (q (w 0x4fc0028daf004a 0x2dc02b81730376 0x2f7c4cd413f81a2 0x5746f1896708f6) (w 0x9401886f90bd6 0x3440dd813f000a 0x15e02b80b702e6 0xf6a05bc2191101))) (q (q (w 0x1425a858d0a56 0x15840a3836f1146 0x346175800500ae 0xd4a09fc0050625) (w 0x14640eb80e519e2 0xc440028121027e 0x1ad4365856b0e02 0x25844cb88a300ae)) (q (w 0x21740968a2b1ffa 0xedc140883b12c6 0x21c29f837d052a 0x77c02d415d80ae) (w 0x1b740078497167e 0x4846128057000a 0x16e002815d0602 0x228c0aec36f00ad)))) (q (q (q (w 0x2dc02d80d082e7 0x142f3405b9102 0xe1411c85a6816f 0x149c09f801b00fe) (w 0x74409083f509e6 0x5da03fc0050c02 0x3bec18e40d182a6 0x51c27141bb9616)) (q (w 0x12d412b85610b2e 0x29a0efc0050296 0x29e246807b0596 0x29c42e807f167d) (w 0x85c5d041eb9356 0x4fc2d14201800a 0x1a0c1008f8d129a 0x39442eb8049085e))) (q (q (w 0x16447a58755056e 0x15c35a81eb132e 0x26ac4b181210622 0x1404384d10b5a) (w 0xd1c4fb820a810f 0x2cfc00281210a4a 0x21c36e8c25116e 0x48410c89ab03be)) (q (w 0x2204002805b00ae 0xf1c0468d1280b7 0x49c0f982350036 0x10c260872b03a6) (w 0x21e0028471041e 0x23617881150525 0x99a093c6890d79 0x139c3b241df800a))))) (q (q (q (q (w 0x28043b8836306da 0x2bc429d87a70a1a 0x34d40138acf0282 0x2174823848d204a) (w 0xc440018133010e 0x1a740e186cb133a 0x15c4b181fd132e 0x14451803100b6)) (q (w 0x5b4043904683d7 0x1b2c0fe803103d6 0x3582043c8a300b6 0x2a241b181eb86da) (w 0x1cfc50087e909ce 0xc043820b8e6a 0x70c1be899d0622 0x258c0fe89970d3a))) (q (q (w 0x82a043c03100ae 0x21a0fec69d0386 0x1b2c35a870106de 0x22da043c98100ae) (w 0x34300894d00a2 0x10c39584170982 0x10342cb84b51146 0x36002820f08e2)) (q (w 0x18c82382db0c1d 0xdbc0064051800a 0x3604389ab00ae 0x25cc00683f102e5) (w 0xdec0f5400d800a 0x1cd439f8b0b0fd2 0x10c384810302da 0x267418880031146)))) (q (q (q (w 0x4dc6178e0106c6 0x21e002898112c6 0x8ac028819f1e75 0xc44001871b043e) (w 0x30bc7008363133a 0x265c4b183d1026e 0x2a5c4d584d1039e 0xc402d800d00ae)) (q (w 0x1404640519302 0x5b435d8102811b 0xdf458581d50e6a 0x5ce0028043026e) (w 0x2cfc0b9816b1355 0x15c4b183d102e7 0x14402d8031001a 0x253411f85d0839f))) (q (q (w 0x140b983cb06ae 0x73c4cb85910422 0x34107805708e2 0x14028805b0062) (w 0x2ac46678302801b 0xb2452a8d2280a3 0x1d644ea8b5d1456 0x2dd40b781650ea2)) (q (w 0xc11388a103fa 0x141be807d0622 0x25342d4808c82cb 0x18fc7c78f051fea) (w 0x192c0888dd103e6 0x135c2eb829107b6 0x5944cb85910ae6 0x1ad42ca86cb0e02)))))))) (q (q (q (q (q (q (q (w 0x10c4b1899d00ae 0x9c401883f11302 0x16c0b1800d0622 0x18342744111800a) (w 0x3c6c18a812d0f62 0x217424682cb0eae 0x1f4113856501da 0xc425a800d12c6)) (q (w 0x26ac02d83f11302 0xa42076c0050222 0x10c07689970e12 0x25cc0ae88a3000a) (w 0x14c1f785d281db 0x113c55940538142 0x6f4024808d0cfe 0x3d2c15b8271048e))) (q (q (w 0x80454b89ab0eaa 0x15c26b85d70c7a 0x3f044cb85910622 0x1c240078963001a) (w 0x3b4268856b08ea 0x10c018805b02c6 0x3fcc1244049800a 0x424478280530b9e)) (q (w 0x14c31e80e480a7 0x2d940ea885d0952 0x4dc0b1831106fa 0x16442eb82010086) (w 0x260426880f71356 0x3b47e089970092 0xc44b1800d00b6 0x3602b8b3f000a)))) (q (q (q (w 0x6a024c0050665 0x1440ef815702be 0xbb4120908a80a3 0x28c0304053800a) (w 0x90406183f301ca 0x6a40c781f302f6 0x5640ea85250086 0x34111405b800a)) (q (w 0x2ba030c881000a 0xc32051c005001a 0x10c006892b05da 0x1f943ac40af800a) (w 0x217469584310a0e 0x2bc0fc80d9008e 0xbb445180430d7e 0x258c07980a302c6))) (q (q (w 0x3449580511302 0xdbc002803100c2 0x1a023c05712e6 0x2ac20780c105a6) (w 0x74c02186bf027e 0x94c31788a3025a 0x14fc799810d139a 0x15ac26882ed0d96)) (q (w 0x3cc4cb83d100ae 0x1f4023800d1256 0x18401889630146 0x4bc4a64007800a) (w 0x104445b80530726 0x1afc23a870910fe 0x24ac1c882ed0086 0x26ac59f8005001a))))) (q (q (q (q (w 0x2532003c057000e 0x1494176805b0246 0x1afc00281d510fe 0x58c07982ed0086) (w 0xc402384d10146 0x2604006892b00c2 0x15c59f8005000e 0x1402186be800f)) (q (w 0x14dc7378548801b 0xf2c65440479386 0xc5c096867b179a 0x20dc3c387fb063a) (w 0xdf41138047107a 0x1a5c39c8ab910f6 0x15c2f58005004a 0x11e003825103be))) (q (q (w 0x17ac32187391109 0x1c023800500a3 0x39bc2a6801a808f 0x52a010c0210606) (w 0xad41ed4047808e 0x1425a860b0982 0x16e35a8a9f00a7 0x1a740b286030ed9)) (q (w 0x1840298c4c80c3 0xdbc02988988147 0x168a02dc05b0146 0x5bc09680fb158e) (w 0x14c447801f152a 0x249448e892100fa 0x1ad42ca805b124e 0xc425a8003004a)))) (q (q (q (w 0x15c00381df04a2 0x1c0ef80310042 0x2a8c295804a8043 0x17ac321806d081a) (w 0x8400381df096a 0x12e12880068043 0x255c4bb806103c5 0x165401885eb0c86)) (q (w 0x1c012896d00ae 0xdbc0fa889680b7 0x247c02d804a80c3 0x32010c0470042) (w 0x1400385eb024e 0x366c34081a4801b 0x180400684110976 0x3600280070de6))) (q (q (w 0x1d3a023c00501ad 0x3ff4439822f1082 0x3da4140405b800a 0x21ec42c822f03ba) (w 0x940cd804300b6 0x1429f83b706fa 0x313c7fe8c5080b7 0x16e01286b500b6)) (q (w 0x1c5a051c00501e1 0x3fc0ed883f15c6 0x10cc37f871f10f6 0x14268802500b6) (w 0x2be05e80068157 0x2bc7e0806912f5 0xc40558285004a 0x8402b80070096)))))) (q (q (q (q (q (w 0x3f0454f40af86fa 0x2ac0578c4f017b 0x12c01280210d6a 0x2ae003803100ae) (w 0x1460028051000d 0x142057c3d107b9 0x3405e40518156 0xc412580570d6a)) (q (w 0x8402580ab00a2 0x2272060c007004a 0x2954006877120be 0x1cf439f87950fd2) (w 0x1f4465816d1c02 0x3041d4812512f6 0x15c018824b18f6 0x12c00380250006))) (q (q (w 0x8402881370156 0x2ae4ea8ee880a3 0x17247cc8217016d 0x2ae402b836f111e) (w 0x144003886d0242 0x18cc79e40b7800a 0x3ccc0e1803b033e 0x30634e83d100fa)) (q (w 0x248406bc069188d 0x249449380030182 0x3462340d9804a 0xc448e80d9125e) (w 0x144025802100ae 0x1012006c0b7000e 0x1d4403a825d0052 0x51400340218f4e)))) (q (q (q (w 0x417a003c005001a 0x1e5c515800d820e 0xb2c6c3871c8053 0x74c1c2403180f6) (w 0xa2c00d404b800a 0x1470a81dd1b9a 0x20c047801a80a3 0x1d6002829280af)) (q (w 0xc22041c005060d 0x14186408f800a 0x366002830e816f 0x452021c0050085) (w 0x1408e40ed800a 0x3ce002812881e3 0x42a07bc00505e1 0x14176410b800a))) (q (q (w 0x44600282ee821b 0x104a08ac005068d 0x1420a411d800a 0x4a60028448824f) (w 0x2ca097c0051571 0x1439c40b3800a 0x55e0028490828b 0x12f20acc0050935)) (q (w 0x1425f415d800a 0x59600284c082bf 0x13720b9c0050e29 0x14005417b800a) (w 0x63e00284de8017 0x291a0cfc0051a69 0x1427b41a5800a 0x70e00281ee837b))))) (q (q (q (q (w 0x14420e7c00506e5 0x1429441df800a 0x7ae002871e83c7 0x15f20f7c0050da5) (w 0x142c641f5800a 0x80600283f483fb 0x171a105c0050805 0x142ef420f800a)) (q (w 0x85600284108423 0x192210bc0052111 0x141f84219800a 0x8b6002864c8447) (w 0xaca119c00513b5 0x1432d4235800a 0x8fe002866c8473 0x2fa2120c0050ce9))) (q (q (w 0x143514247800a 0x94600286b8849f 0x1b42129c0050579 0x1445f425d800a) (w 0x9a600283d284cf 0x3a2136c0050dd1 0x1437a40e9800a 0x9d600286fa84df)) (q (w 0xd5a13fc0050e0d 0x143054283800a 0x4860028120850b 0x8ba144c0050615) (w 0x1470a422f800a 0xa3e002872a8517 0x286a01ac0050069 0x141064291800a)))) (q (q (q (w 0xa4e0028330841b 0x150a103c005040d 0x140d04295800a 0xa5e002833e8343) (w 0x3cb200bc005002d 0x140df429b800a 0xa8e00283b0837f 0x69a152c00508a5)) (q (w 0x1426341a7800a 0x48e0028122855b 0x632002c00504ad 0x60614581810396) (w 0x37c2938d790035 0x7e405b40df8e4a 0x72e08881f2831b 0x95e439826712c5))) (q (q (w 0x3a133c9171351 0x7d416f428b9c5a 0x71c0c885ae8563 0x74c0ad80bb0102) (w 0x39840d58cd08103 0x4840ae8005029a 0x14a05dc007096a 0x1421f414d83ea)) (q (w 0x83401f415b9102 0x7440eb8527016a 0x15e406f8185002e 0xfe090809d02e2) (w 0xac205ac15b0295 0x62c27f80ed027a 0x4f66a9851281bf 0x37e0a680df01f1))))))) (q (q (q (q (q (q (w 0x123403c83af15e1 0x1da457f82cd1a46 0x1d9c386876502ee 0x1e634e86290706) (w 0x4f634e813d1889 0x56e52a87d30ec9 0x217451181d301c9 0x56c68582c7025a)) (q (w 0x20f441d87871456 0xa3403c8997027a 0x267425a8af906c6 0x228c02180df12c6) (w 0x1c1be898d06de 0xa6c532810a80f3 0x38f4155816f157e 0x2d147bc87290e86))) (q (q (w 0xdb452a87630eba 0x324c5448c451aa6 0x28043f689df1456 0x1e443c9879513aa) (w 0x258c4ce80790f1e 0xdf44c6836f01be 0x67a03cc0070d3a 0x10e40b783c9003a)) (q (w 0x1ec476a81330e7e 0x14ec2a08af113da 0x21741f5848d0282 0x5ec08183ad03a6) (w 0x66c2988af504d2 0x26a44b1899d096a 0x463b40e5800e 0x17a43b08b8702da)))) (q (q (q (w 0x1cfc6498cc716f2 0xd8457c828d0f0e 0xa6c2cd400186fa 0x331c3398785002a) (w 0x20145bc861919c6 0x1fd4083900f0e8e 0x2be414680010fd2 0x15c440a8d0a8003)) (q (w 0x403c080819d16f2 0x1e1c5158015020e 0x228c000883d1076 0x258c4c6899d01ca) (w 0x1c57c807901be 0x40419484f88003 0x565158015201e 0x324c00a80e51145))) (q (q (w 0x1e4c3ca89d513be 0x258c03c80010f1e 0x24ac4ce837d01be 0x1c05a81a50006) (w 0x14c40bd400192e6 0x2040e44015800e 0x260203cc1650086 0x73c00d40018002)) (q (w 0x3cc00d4081849e 0x83403a40b581da 0x3b4094407581e6 0xa4c15180750036) (w 0x4340248881034a 0x202000c0070002 0xa5c207832d0476 0x37e1498081821a))))) (q (q (q (q (w 0x64c0800112e5 0xf6c295815103c5 0x5740fe8121096a 0x3ac2d740e58522) (w 0x33c03280b881d7 0x1f7c006406581a6 0x3340b640b98f22 0x1e3c39a85750732)) (q (w 0x3361be878b19a6 0x6c067c20d01b1 0x33a069c24f04ba 0x33e127801b01e6) (w 0x295201ec03d0435 0x11a076c4691be2 0x3ce00080478896 0x4061a4899f0839))) (q (q (w 0x1c25a804319a1 0x514117823e820f 0x10c0a681a510e6 0x1c00084b501e6) (w 0x4ce55a827e8217 0x1c117813d834a 0x40798eb50283 0x42e000810b1956)) (q (w 0x42c0d2820510e5 0x42e00380f30002 0xdf411382e3107d 0x69443d886d1192) (w 0x3cc0008025045e 0x8fc34b414d800e 0xa942c28037029a 0xa140838a110406)))) (q (q (q (w 0x425a804302be 0x41e003810b07f6 0x4f20a6c2a50985 0x407981410176) (w 0x383420d40bb800e 0x4f600384b51bee 0x2754515878f0019 0x14ac096831d0f0a)) (q (w 0xdf4113813d0212 0x21f443d88630df2 0xa240d28003025e 0x8141fd84b5004a) (w 0x41c05d8255000e 0x36085800101e6 0x4b41e5834b0639 0x2ee11384e309c2))) (q (q (w 0x1e1c29b883d1479 0xdf4113831d0176 0xa24008814c820f 0x41c008c921021a) (w 0x245c295869d025a 0x12d4142815f07b6 0x344bd89790b1e 0x1c0798001004a)) (q (w 0x215403b85c4820f 0x814000410b90ee 0xf940848a74827b 0x1be425a8ab10a56) (w 0x256403e8b75025a 0x89c1b789831956 0x4012897b06fa 0x4f443b81071132)))))) (q (q (q (q (q (w 0x3cc00880f3001a 0x1ffa000c001001a 0x69443a400d844e 0x44b480f305d6) (w 0x1c4c64001800e 0x3ce14888808023 0x34a083c3e30035 0x1f74688885d02ea)) (q (w 0xdf401f89631e62 0x4079853f0242 0xfe00082f71102 0x5c0f981110465) (w 0x34a09ec4db0ab6 0xfc4cb813d010a 0x6f201fc88101e6 0x136c2ad80170396))) (q (q (w 0x3544231876e802f 0x27bc2ba82cd1d5e 0x33414682a719a6 0x26746c28f4906fa) (w 0x4dc18880030a7e 0x9ca01fc001007e 0x33c36380890cbe 0x7cc35581710832)) (q (w 0x9cc11c80948113 0x2260b8808905a2 0x43403a8f8b01bd 0xfc4958293019b) (w 0x34e17b8998807f 0x86a01fc047007d 0x40b412480b704f2 0x4f6311821a81bf)))) (q (q (q (w 0x1c0fd80dd048a 0x12dc1dc828a8283 0x45608a84cf0d0e 0x124c3448d8301bd) (w 0x4247e183e11c5a 0x265c7f88007022a 0x19dc4db87e881bf 0xdac2358aff0ae2)) (q (w 0x3436686330c62 0x228c06f837d044e 0xc444ce83fb0282 0x133c311803c801b) (w 0x1c29880dd048a 0x2dc091813c807b 0x54341868b1c9e 0x63200ac0070a62))) (q (q (w 0x1844120859b0d16 0x19cc06a86c7075a 0x74400a40d58d36 0x2e43f680d4802b) (w 0x20f4014883a8173 0x228c11080b9147a 0x344b18ffd002a 0x26344ce853f06fa)) (q (w 0x36003800104c2 0x614256812d1b91 0x24aa00ac4cf02b2 0x220400680298092) (w 0x3601f811904fe 0x3abc0c98c7d1689 0x3241b08f3e8173 0xdfc1bc87608193))))) (q (q (q (q (w 0x1d84162882c81ab 0x143c285836117aa 0xdac29f80c90a7e 0x28ac54480b88193) (w 0x1e543528a0113be 0x1d8480b878f0f26 0xdac29f80fd06c2 0x14fc3be836b01aa)) (q (w 0xf205cc99d1296 0x26a405c88a30086 0x3601f800d0002 0x774096813f0301) (w 0xedc1be885d0502 0xdbc451888104c2 0x444080290a7e 0x167a014c00d007e))) (q (q (w 0x134c03886791932 0x15d422f81f91652 0x2dc3b08a1f1936 0x1fb43e28a2b14ae) (w 0x14241b186b70e7e 0x20f441a88371076 0x14fc4ee89c3191a 0x1f7201ec69d06da)) (q (w 0x2f5447f857102fa 0x7402740718a7e 0x118c00d8a1f1756 0x2cd4849850508ce) (w 0x252c6a28071132e 0x24ac086836d13ba 0x14fc4c6836f152e 0x265a027c0070d3a)))) (q (q (q (w 0x340442e801b1766 0x1c3c0bb8485003a 0x287c64d85710aea 0x1cfc3e287fb1456) (w 0x13c41e88371076 0x1d843b3874110fe 0xf41ba837914d6 0x4341b6899d1296)) (q (w 0x228c0218a971256 0xfec29f898d06de 0x13c4157401d800e 0x54c0bb80a4807b) (w 0x1f4060802306c6 0xdb401e801d12c6 0x1a7429f894b133a 0x3401f80290002))) (q (q (w 0x1be41178a42801b 0xa610e8872803b 0xfec00e86f91031 0x141c0f3840e803b) (w 0xdd479887dd0ae2 0x4bc436810d19f6 0x21e443d86f91ffa 0x9fc00e8029043a)) (q (w 0x9401f80010a7e 0x34a00ec007001a 0x24b2014c0251956 0x17dc13a80291956) (w 0x13e14481288053 0xc4409b805f03c9 0x1cd202fc0010a7e 0x33ec10c83751e62))))))))) (q (q (q (q (q (q (q (q (w 0x2594086828900fa 0x14fc4c78999125a 0x322052c007004a 0x7c5c38c7d14d6) (w 0x1f452080fd06d6 0x24744938925111e 0x83c116853f0006 0x17c05280250df2)) (q (w 0xfc000801d0052 0x21b200ec00d004a 0x7e2fb8275028a 0x10c09f81051951) (w 0x21ec099883f0b1e 0x942fb814510f2 0xa043fd8007025a 0xedc71d837d106e))) (q (q (w 0xfc000853f003e 0x7e00e86b5001a 0x212a014c05b0001 0x2474492805101b6) (w 0x3a400a4051988e 0x9bc22c82951a6e 0x4840058051021a 0x218a00ac007004a)) (q (w 0x21b4086836f037a 0x7c014812f002a 0x3401f80010a7e 0x3446464015803a) (w 0x5dc0388a16803f 0xde453587670e82 0xdb4007845d003e 0x10c555870913ba)))) (q (q (q (w 0x248c49389250336 0x2a5c34e8003188e 0x7e003853f007a 0x7c014c5f704e9) (w 0x249200fc001004a 0xc48e89270182 0x227c060403d952e 0xdbc44a8891113a)) (q (w 0xf40868289037a 0xfc0008015003e 0x3600e800d004a 0x334200ac5f70289) (w 0x124440401d8d16 0xf60de88a2803f 0xfe02781c30169 0x1cd411590851f21))) (q (q (w 0xf44585871b0caa 0x10cc1be8213026e 0x25ec268897d1272 0x1be41078899004a) (w 0x344c180011302 0x30f411481608093 0x1e3461c83ab20fe 0x274454287ad160e)) (q (w 0xf4410c87350e76 0xa241a8820900fa 0x10cc4bc80491242 0x25ec4be893909a2) (w 0x260c0008981004a 0xc72024c007001a 0x27545008b0b03da 0x13440068433026e))))) (q (q (q (q (w 0xab2027c37d0002 0x33c04782730222 0x5b416180fb00c6 0x10cc09b8af902d2) (w 0x112c006800109a2 0x13c39a878f006a 0x1a74006802512f6 0x2e2c20f40518092)) (q (w 0x3dec2fb84a70796 0x3f0411389590216 0xdf4027873500a2 0xc042688433026e) (w 0x25ec00080490d3a 0xcaa024c00d004a 0x2a1461c821f1f0e 0x43400689790002))) (q (q (w 0x3e1c040404f800e 0xa24086800d00ea 0xa24059804e80a3 0x13e006802512f6) (w 0x1f402787350431 0xa240288eb512b2 0x10cc4c080491242 0x6006800109a2)) (q (w 0x25ac000804d00dd 0x36003898f000e 0x21e4024cfc10255 0xa2411780351246) (w 0x440128c61130e 0x42b5898f001a 0x88c44d400d800e 0x25ac006800106de)))) (q (q (q (w 0x244293400d800e 0xa440ec81830312 0xe2026c1210002 0x26443c40398086) (w 0x13e00380010dfe 0x1bfc2b5804901dd 0x13c01289870002 0x1c006898d000e)) (q (w 0x341168922801b 0x1c4c680010dfe 0x61c60084fc801b 0x13e0a381848093) (w 0x83a028c0b5050d 0x1f24133405b8dfa 0x99c15d80010ad6 0x6a202fc0010ad6))) (q (q (w 0x18f40f9800f032a 0xa74056866b0c7e 0x12a426d809f1cd2 0x1be00381e105b6) (w 0x17c59f82230001 0x313c2c780ba80e3 0x9425a86b506fa 0x75400086ff01de)) (q (w 0x403885530032 0x2038c05f001a 0x75462440818226 0x20437f8019045a) (w 0x1ad400080710aa6 0x1bfc116401980be 0x64034897280e3 0x6402f81170002)))))) (q (q (q (q (q (w 0x13602688808033 0x17e03581b112c5 0x20600382931256 0x2c2c3f584690cb1) (w 0xe44b1839507a2 0x42c78383167e 0x6409b894b133a 0x266006869d06fa)) (q (w 0x2174576826b00dd 0x14940ea87351d12 0x401c89630086 0xc747d48c4480df) (w 0x27e4ea8a011616 0x136c04f806f167d 0xdf409b8099132e 0x134404089a900df))) (q (q (w 0xa4c49580010032 0x8dc0444081809a 0x1bf40f3841900a2 0x1ac066892a80a3) (w 0x99c291805112c6 0x1c26880010ad6 0x14435a806e80a3 0x13600c804d0102)) (q (w 0x24ac086836f0079 0x640408051009a 0x136345817a807b 0x48c05b82990435) (w 0x1460038043035e 0x142037cf7d0001 0x149405180818d16 0x9fc59f800103b2)))) (q (q (q (w 0x1be440803d00de 0x6f202fc00700bd 0xe42928007009a 0x17c4d48b3f03aa) (w 0xf4268800104e2 0x64037892b02c6 0x17e040817a809b 0x401c81b101f1)) (q (w 0xb8c6b58b648073 0xd6a040c38d021a 0x28940f480a12126 0xb4c05f802d1fe6) (w 0x16c08684a903b6 0x35ba016c007071a 0x29ac59488db03fe 0x3f452083790ec2))) (q (q (w 0x192044c00d0032 0xebc05489710dca 0x2242a28e2b0912 0xde41b58a6b0e46) (w 0xb442e82cb0102 0x106402d82a11146 0x267400c86fd0a46 0x13400081631296)) (q (w 0x1bc01c8963001a 0x1494028402d807a 0xdbc08688a303aa 0x401e802d1352) (w 0x4272802d809a 0x4743802c8073 0x38ec27382e6807b 0x20e4234836d157e))))) (q (q (q (q (w 0x1ff40b387870fda 0x89c00988010ff2 0x21f4436858f18e6 0xf412b81eb10f6) (w 0x9400c84d1001a 0xe4000802d0dfe 0x1a405e400d8006 0x402a802512ba)) (q (w 0x2d940f888588027 0x4dc1be80131f82 0x35c00086ff004a 0x6401e805502ce) (w 0x3401c8001005a 0x6000802d00e2 0x1240a380f10b49 0x88c59f400d9e1a))) (q (q (w 0x6601a80f28027 0xb6106826d1781 0x26ac203874d1a1d 0xb47c640358002) (w 0x984148809d030a 0x8dc1c98d14805b 0x44410381f30186 0x8cc06c8149010a)) (q (w 0x35a201cc291019e 0x1bbc6bb84bb0212 0xd601a89a8807b 0x1c7468884650a8d) (w 0x7d402740498002 0x220400c809d0242 0x102429a404d92e6 0x13400280e503fa)))) (q (q (q (w 0xd435a85b50ad6 0x44b988811356 0x3c2bf8f80809b 0x140fe81a302e6) (w 0x39c20485510242 0x25cc0268981001a 0x16d400c89ab1102 0xf6c0ef40058002)) (q (w 0x168c07b859c801b 0x28ec05a801b0992 0x7d425a8753001a 0x26ac4b986b501ce) (w 0xdec6d0404d8002 0x16d46c0804c809f 0x10ea026c007006a 0x5dc1f583cf0f5e))) (q (q (w 0x1464b1899d0a0e 0x9c39f8c771d11 0x1c746ff8af10fd2 0x13c3b3876100a2) (w 0x2674065848d06da 0x1e2028c36312c6 0x14402dc85d03a6 0xc30085650206)) (q (w 0x24ac4d580350b1e 0x14026801112e6 0x159402d40058002 0x1e545428a2b0092) (w 0x267400180050f1e 0x163c07689731356 0xd402689630022 0x1601a8b3f0002))))))) (q (q (q (q (q (q (w 0x144c080130069 0x5cc01c400592e6 0xb601688808027 0x26ac2da84d10025) (w 0x484002802d0032 0x5fa009c0011102 0x10c00d88671236 0x31ba01cc3230126)) (q (w 0x122c3ef8e1f0536 0x5dc3a18613105e 0xdb40a981ad14ae 0x12147d0404986f6) (w 0x4dc02280490a7a 0xb5408f8214808b 0x217404d81d30236 0x38041b18601008a))) (q (q (w 0x4400180391302 0x26ac4ce80350d6a 0x144958013026e 0xe601a8b3f0002) (w 0x38040768c2f1e75 0xf4438d822b0b1e 0xc01a899d06c6 0x4dc008803912c6)) (q (w 0x16002892b0026 0x26ac002816b1301 0x1601a8b3f0002 0x2d400d81731749) (w 0x9f4103811c8027 0x1d4009823b064e 0x144d58293021a 0x1c00085b51b02)))) (q (q (q (w 0x3f0c1ed820a800b 0x98c05b40139a92 0x10c07b84b90026 0xa741f6403587d2) (w 0x42341478253082e 0x25400d820d077e 0x1c02183e9006a 0x2341328012806b)) (q (w 0x5c1f483a70972 0x2442cc40138002 0xd40094017802e 0x32009c6010942) (w 0x181c007400d8ea6 0x2dc14f86890c4a 0x85420b820d0162 0x39cc28f87b70036))) (q (q (w 0x10c2b2860102ca 0x144cb863b09b6 0x44b984b51356 0x18ec25589a9167e) (w 0x144cb89ab12e6 0x6400b401b8002 0x265c01688810242 0x3d200bc007000a)) (q (w 0x5c45189ab007a 0x4c59f40178002 0x144cb803d1352 0x34fa009c0011356) (w 0x1a041ba80730a6e 0x3ac2e68c9710ba 0x21c30083cb0206 0xf44d481371146))))) (q (q (q (q (w 0x144cb84db0c76 0x2c4b189ab1256 0x4c00b856b0036 0x26a41b78001000e) (w 0x2e00089ab007a 0x26ac0028517132d 0x2e000800b1302 0x26ac4cb823d1c71)) (q (w 0x14005810d0526 0x6fc68240058002 0x10245a08cd10b46 0x940a584b50d2e) (w 0x11c002400b800e 0x4e2b28100800b 0x22144b380151355 0xf413f40158002))) (q (q (w 0x344b14017802a 0x19c387400d92e6 0x96c12f8cd903fe 0x2ac40087510f0e) (w 0x1c64404863918fe 0xd8c1bd836d1eb2 0xb2c4ce82270816 0x22a00cc001000a)) (q (w 0x10c09681d1027e 0x6403f885c8037 0xc84007845d0036 0x10c08c89630e12) (w 0x18b2006c011001a 0x40b404782491632 0x38b404b83e10d12 0x18ec2f08cb3001e)))) (q (q (q (w 0x258c4cb87090642 0x1c02186b5001a 0x3dc047400d800a 0x2cfc00688808023) (w 0x364958015002e 0x357c00bc1a110e5 0x55c006c015001a 0x15c0254019802a)) (q (w 0x64440401b894e 0x1a5c2fb80168033 0x5400680190512 0x3841418056801b) (w 0xa3c22d84a70e12 0x162c43040158086 0x124c20f801500c6 0x89c7bd800f0796))) (q (q (w 0x17dc4cd87091556 0x259c02189ab004a 0x340d2813700da 0x3e0038001000a) (w 0x5600282cb0855 0xddc38c89d70155 0x2dd41b5873506f6 0x129c20f806302da)) (q (w 0xf2c1ea801510c2 0x17dc4cd82271ef6 0x3c45389ab004a 0x269400681a5026e) (w 0x1c002800112ce 0x24bc01489aa801f 0x3e0008967001e 0x400780591355)))))) (q (q (q (q (q (w 0x1400381a4801f 0x2174031804a802f 0x1409b903702da 0xdb42fa8a568033) (w 0x38041b1882f009e 0x1fa439e8795026e 0x446bf40298e7e 0x64014885d0402)) (q (w 0x267402186011966 0x2cfc6af803d1352 0x58c138803d1352 0x3c00b8d5f0006) (w 0x357c4958005001a 0x357c4c04011801e 0x460078011002f 0xf6c1dc849d1021))) (q (q (w 0x406c02e8143042a 0x661c8810d0bc2 0xa66af8e851351 0x265c12c858f1491) (w 0x640ff8027043e 0x3b0c096819f1b6a 0x26340868a1f1662 0x217403b819b1296)) (q (w 0x146af887f0036 0xaa412c4019800e 0xd8c05b827703f2 0x1c143ca8a1d06da) (w 0xb2c00c873b0e7a 0x21fc00d885d00ee 0x69408683110086 0xa46af899d001a)))) (q (q (q (w 0x1c0008005001e 0x3c0148d5f167e 0x6e1c8803e8033 0x3c00b80190021) (w 0x12c73485a68023 0x2dd200bc1d30402 0x69409b8757072e 0x5a00cc007000a)) (q (w 0x18c54f80178c02 0x54428803d0032 0x69448e8137044e 0x258c0928959001a) (w 0x40028011001e 0x444b1801b000e 0x63c0834011801e 0x6cc4f28e7703de))) (q (q (w 0x5e432081b70372 0x357c2ac89151b22 0x4400786f70a96 0x17c40db802a8033) (w 0x9e73286f71442 0x2142014c6f70389 0x4dc01481db002a 0x494113802712ae)) (q (w 0x44007800d12c6 0x40028019123a 0x341288962801b 0x3600780110032) (w 0x2182007d04f0009 0xcc01b8e61036a 0x91c33086630062 0x7ac1138159046a))))) (q (q (q (q (w 0x8744cd826d04fe 0x26ac012822f028a 0x1b41fd8885042e 0x14000892f130a) (w 0x944d54011800e 0xfec00881a50496 0x14000892f130a 0x49c4d54011800e)) (q (w 0x3403680110002 0x1c02f40118002 0xfec1ed8015800a 0x28b410f83ba8033) (w 0x123403d803115b6 0x52013c0050596 0x642b380270a0e 0x52c05389970c76))) (q (q (w 0x27fc42e89811256 0xfec03f81d10342 0x1a3c0d14015800a 0x298c2b281a70012) (w 0x52c005840100a6 0x22043798043007a 0x18c164825e8013 0x1e1c3ad80210e1e)) (q (w 0x2a1409d8139002e 0xf44057883f1002 0x89c00480a718e6 0x21b4440802510f6) (w 0x5443c887d10ee 0x1c002811907f6 0x9fc0d08b3e8013 0x9fc0048ab5007a)))) (q (q (q (w 0x26008800d007a 0x240ab801b1101 0x7404740098022 0x844047400b800e) (w 0x89404185670886 0x9c402187090016 0x3c52b400b800a 0x1e543f4885b11ee)) (q (w 0x1cf439f87050f5a 0x38041d489870e76 0x3f0454a88cb06c6 0x140d2807d026e) (w 0x1fb4773400f800e 0x2d143af8b290ff2 0x3b401d8131026a 0x163c1e884610046))) (q (q (w 0x3c4938923124a 0x69400580250bde 0xc03e816307f6 0x1c0008005194e) (w 0x3f040aa89688017 0x260448b802512f6 0xfec653800b1242 0x1400680110012)) (q (w 0x17bc0078c468017 0xc0d280f9004a 0x25a2001c005000e 0x94009897b1f82) (w 0xf400189211302 0x4400683fb0016 0x3a12001c0050012 0x87c010400b821e)))))))) (q (q (q (q (w 0x2d146da8a851652 0x4b409881350ebe 0xf4423080ed0076 0x267408689970b1e) (w 0x1f44c680231296 0x3e0038001000a 0x31c12186630581 0x7040d382311aea)) (q (w 0x8942b38e4d1542 0x18ec021860101c6 0x1c1c8810d2126 0xfec4d4800f167e) (w 0x1c00281a50016 0x2602005c391007e 0xc1c8800b007e 0xe008800d0012))) (q (q (w 0xc44280c51355 0x6dc17c40098002 0x28840fb85f10a42 0x3e37b814b0017) (w 0x76c41f8ae30699 0x9443d83d101fe 0x73443c886d1102 0xfec00486f7001e)) (q (w 0x1c0028003001a 0x1b413788848013 0x94400f400f8002 0x260018009001e) (w 0x68c43083cb0699 0x25dc2f8855303b6 0x9437f899b0496 0x1f41fd892f1356)))) (q (q (q (w 0x1c00080051322 0x3c03889aa801f 0x40048003001a 0x2e37b800a801f) (w 0x2c4b98061005d 0xdd44ea81ba8023 0x5b472486810e6a 0x1bdc4cb863b1c66)) (q (w 0x313a009c559026e 0x1ac0b58013004a 0x1c002807d1f82 0x1540b58c488027) (w 0x2c00880131256 0x3c004800d07f6 0x664126400b8006 0xe440cb8db50fb2))) (q (q (w 0x1bc413c827b0082 0x15640968d91089a 0x265c1ad8461117a 0x43437b807d07f6) (w 0x252c2b5814f04ce 0x1c0028251131a 0x26544b98d270002 0x3c006800904a2)) (w 0xb0006 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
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
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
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
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h16 h28 h30 h32 h44 h52 h58 h59 h64 h79 h96 h106 h108 h120 h122 h123 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2733144 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3792,(R u1 Z3 1),(R u1 Z3 1)⟩,Z903,(R (R Z1839 u44 44) u52 52),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z173,(R Z3937 u60 60),Z173,Z173⟩,(R u85 Z1068 85),Z2011,(R u121 Z2939 121)⟩,⟨⟨Z470,Z4036,Z470,Z470⟩,(R (R Z1312 u28 28) u58 58),(R u101 Z2320 101),(R Z3313 u96 96)⟩,⟨⟨(R Z613 u108 108),(R Z4138 u60 60),(R Z613 u108 108),(R Z613 u108 108)⟩,Z1566,(R Z2482 u108 108),Z3575⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3866,(R u1 Z38 1),(R u1 Z38 1)⟩,Z941,(R Z1870 u108 108),(R u120 Z2793 120)⟩,⟨⟨Z191,Z3956,Z191,Z191⟩,Z1129,(R u120 Z2051 120),(R u57 Z3117 57)⟩,⟨⟨(R u106 Z501 106),Z4056,(R u106 Z501 106),(R u106 Z501 106)⟩,Z1372,(R u106 Z2366 106),Z3341⟩,⟨⟨Z701,Z4158,Z701,Z701⟩,(R u37 (R u1 Z1677 1) 37),(R (R Z2567 u52 52) u58 58),Z3644⟩⟩,⟨⟨⟨Z88,Z3896,Z88,Z88⟩,Z979,(R u37 Z1909 37),(R u120 Z2840 120)⟩,⟨⟨(R u79 Z335 79),Z3997,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1180,(R u106 Z2148 106),(R Z3205 u122 122)⟩,⟨⟨(R Z538 u15 15),Z4089,(R Z538 u15 15),(R Z538 u15 15)⟩,Z1436,Z2390,Z3447⟩,⟨(R u79 Z765 79),Z1754,(R (R Z2619 u52 52) u59 59),Z3716⟩⟩,⟨⟨⟨Z139,Z3917,Z139,Z139⟩,(R (R Z1015 u28 28) u52 52),(R u37 Z1960 37),(R u120 Z2902 120)⟩,⟨⟨Z404,Z4016,Z404,Z404⟩,(R u57 Z1239 57),(R (R Z2217 u108 108) u123 123),Z3253⟩,⟨⟨Z562,Z4109,Z562,Z562⟩,(R u32 (R u30 Z1503 30) 32),Z2425,Z3521⟩,⟨Z818,Z1797,(R u120 Z2679 120),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3820,(R u65 Z19 65),(R u65 Z19 65)⟩,Z921,(R (R Z1844 u44 44) u52 52),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z177,Z3942,Z177,Z177⟩,Z1076,Z2024,(R u121 Z2943 121)⟩,⟨⟨(R Z481 u42 42),Z4041,(R Z481 u42 42),(R Z481 u42 42)⟩,(R (R Z1337 u94 94) u122 122),Z2332,Z3321⟩,⟨⟨(R Z617 u108 108),Z4142,(R Z617 u108 108),(R Z617 u108 108)⟩,Z1592,(R Z2486 u108 108),Z3602⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3876,(R u1 Z45 1),(R u1 Z45 1)⟩,Z946,(R u101 Z1891 101),Z2797⟩,⟨⟨Z262,Z3981,Z262,Z262⟩,(R u21 Z1140 21),(R u120 Z2057 120),(R u121 Z3137 121)⟩,⟨⟨(R u106 Z505 106),Z4060,(R u106 Z505 106),(R u106 Z505 106)⟩,(R Z1390 u123 123),Z2370,Z3417⟩,⟨⟨(R Z720 u94 94),(R Z4165 u60 60),(R Z720 u94 94),(R Z720 u94 94)⟩,(R u101 (R u65 Z1703 65) 101),Z2586,Z3653⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3901,(R u1 Z102 1),(R u1 Z102 1)⟩,Z983,(R u101 Z1932 101),Z2850⟩,⟨⟨(R Z349 u69 69),Z4001,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u32 Z1193 32),(R (R (R u106 Z2166 106) u108 108) u122 122),(R (R Z3210 u94 94) u122 122)⟩,⟨⟨(R u79 Z543 79),Z4094,(R u79 Z543 79),(R u79 Z543 79)⟩,(R Z1445 u96 96),Z2409,Z3500⟩,⟨(R u79 Z773 79),Z1761,Z2636,Z3722⟩⟩,⟨⟨⟨Z149,Z3922,Z149,Z149⟩,Z1023,(R u37 Z1972 37),(R u120 Z2907 120)⟩,⟨⟨(R u65 Z437 65),Z4021,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u57 Z1251 57),(R Z2222 u123 123),(R Z3262 u123 123)⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z4124,(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,(R u32 (R u30 Z1513 30) 32),Z2429,Z3545⟩,⟨(R u21 (R u1 Z836 1) 21),Z1801,Z2683,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3825,(R u65 Z25 65),(R u65 Z25 65)⟩,Z925,Z1851,Z2753⟩,⟨⟨Z181,Z3947,Z181,Z181⟩,(R u30 (R u21 Z1085 21) 30),Z2042,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z491,Z4045,Z491,Z491⟩,Z1341,Z2345,Z3326⟩,⟨⟨(R u79 Z648 79),Z4147,(R u79 Z648 79),(R u79 Z648 79)⟩,(R u79 Z1598 79),(R u121 Z2516 121),Z3615⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3880,(R u65 Z64 65),(R u65 Z64 65)⟩,Z959,(R u101 Z1896 101),Z2823⟩,⟨⟨Z290,Z3985,Z290,Z290⟩,(R u85 Z1156 85),(R u57 Z2080 57),(R u121 Z3150 121)⟩,⟨⟨Z516,Z4079,Z516,Z516⟩,Z1422,(R u106 Z2374 106),Z3427⟩,⟨(R u79 Z751 79),Z1725,(R Z2592 u122 122),Z3660⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3906,(R u65 Z116 65),(R u65 Z116 65)⟩,Z989,(R u101 Z1937 101),(R u120 Z2886 120)⟩,⟨⟨(R Z378 u16 16),Z4006,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u120 Z1215 120),Z2170,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z547,Z4100,Z547,Z547⟩,(R u30 (R u21 Z1452 21) 30),Z2414,Z3508⟩,⟨(R u79 Z804 79),Z1773,(R Z2644 u123 123),Z3742⟩⟩,⟨⟨⟨Z155,Z3927,Z155,Z155⟩,Z1038,(R u101 Z1988 101),(R u120 Z2911 120)⟩,⟨⟨(R u65 Z446 65),Z4026,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u121 Z1271 121),(R u37 Z2287 37),Z3293⟩,⟨⟨Z594,Z4128,Z594,Z594⟩,(R u30 Z1519 30),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3557⟩,⟨(R u85 (R u65 Z862 65) 85),Z1811,Z2687,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3840,(R u65 Z32 65),(R u65 Z32 65)⟩,Z930,(R Z1866 u108 108),(R Z2777 u56 56)⟩,⟨⟨Z185,Z3952,Z185,Z185⟩,(R u85 Z1108 85),(R u120 Z2047 120),(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z497,Z4051,Z497,Z497⟩,(R (R Z1364 u28 28) u59 59),Z2359,Z3334⟩,⟨⟨(R Z669 u69 69),Z4152,(R Z669 u69 69),(R Z669 u69 69)⟩,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R (R Z2562 u52 52) u58 58),Z3620⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3884,(R u65 Z69 65),(R u65 Z69 65)⟩,Z969,Z1905,(R Z2830 u56 56)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z3991,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u85 Z1168 85),(R u121 (R u106 Z2100 106) 121),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z528,Z4085,Z528,Z528⟩,Z1429,Z2383,Z3434⟩,⟨(R u79 Z758 79),(R u106 Z1749 106),Z2613,Z3666⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3911,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1010 u28 28),(R u101 Z1941 101),(R u120 Z2897 120)⟩,⟨⟨Z400,(R Z4012 u60 60),Z400,Z400⟩,(R u120 Z1224 120),(R (R Z2195 u44 44) u59 59),Z3240⟩,⟨⟨(R u79 Z555 79),Z4105,(R u79 Z555 79),(R u79 Z555 79)⟩,(R u85 Z1490 85),(R u79 Z2418 79),Z3514⟩,⟨(R u79 Z810 79),Z1787,Z2675,Z3752⟩⟩,⟨⟨⟨Z159,Z3932,Z159,Z159⟩,(R u85 Z1060 85),(R u101 Z1998 101),(R u57 Z2926 57)⟩,⟨⟨Z455,(R Z4031 u60 60),Z455,Z455⟩,Z1288,(R u101 Z2310 101),(R u120 Z3301 120)⟩,⟨⟨Z603,Z4133,Z603,Z603⟩,(R u32 Z1557 32),Z2465,Z3569⟩,⟨Z883,Z1817,(R u120 Z2691 120),Z3786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3810,(R u1 Z7 1),(R u1 Z7 1)⟩,Z904,(R Z1840 u44 44),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z174,Z3938,Z174,Z174⟩,(R u85 Z1069 85),Z2016,(R u121 Z2940 121)⟩,⟨⟨Z471,Z4037,Z471,Z471⟩,Z1316,(R u101 Z2322 101),Z3317⟩,⟨⟨(R Z614 u108 108),Z4139,(R Z614 u108 108),(R Z614 u108 108)⟩,Z1571,(R Z2483 u108 108),Z3577⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3868,(R u1 Z39 1),(R u1 Z39 1)⟩,Z943,(R u37 (R Z1888 u5 5) 37),(R u120 Z2794 120)⟩,⟨⟨Z192,(R Z3958 u60 60),Z192,Z192⟩,(R u21 Z1130 21),(R u120 Z2053 120),(R u57 Z3118 57)⟩,⟨⟨Z502,Z4057,Z502,Z502⟩,Z1373,(R u106 Z2367 106),Z3388⟩,⟨⟨Z706,Z4159,Z706,Z706⟩,(R u37 (R u1 Z1678 1) 37),Z2568,Z3645⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3898,(R u1 Z90 1),(R u1 Z90 1)⟩,Z980,(R u37 Z1910 37),(R u120 Z2841 120)⟩,⟨⟨(R u79 Z343 79),Z3998,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1182,(R u106 Z2152 106),(R (R Z3206 u94 94) u122 122)⟩,⟨⟨(R u79 Z539 79),Z4090,(R u79 Z539 79),(R u79 Z539 79)⟩,Z1440,Z2394,Z3488⟩,⟨(R u79 Z766 79),(R u106 Z1755 106),Z2623,Z3718⟩⟩,⟨⟨⟨Z141,Z3918,Z141,Z141⟩,Z1017,(R u37 Z1961 37),(R u120 Z2903 120)⟩,⟨⟨Z405,Z4017,Z405,Z405⟩,(R u57 Z1242 57),(R (R Z2219 u108 108) u123 123),(R Z3258 u123 123)⟩,⟨⟨Z565,(R Z4111 u60 60),Z565,Z565⟩,(R u32 (R u30 Z1504 30) 32),(R u79 Z2426 79),Z3522⟩,⟨Z821,Z1798,(R u120 Z2680 120),Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3821,(R u65 Z21 65),(R u65 Z21 65)⟩,Z922,Z1845,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z178,Z3943,Z178,Z178⟩,(R u21 Z1077 21),Z2026,(R u121 Z2944 121)⟩,⟨⟨(R Z484 u42 42),Z4042,(R Z484 u42 42),(R Z484 u42 42)⟩,(R Z1338 u122 122),Z2333,Z3322⟩,⟨⟨(R (R Z639 u5 5) u15 15),Z4143,(R (R Z639 u5 5) u15 15),(R (R Z639 u5 5) u15 15)⟩,(R u79 Z1595 79),(R Z2487 u108 108),Z3610⟩⟩,⟨⟨⟨Z61,Z3877,Z61,Z61⟩,Z954,(R u101 Z1892 101),Z2798⟩,⟨⟨Z284,Z3982,Z284,Z284⟩,(R u21 Z1142 21),Z2059,(R u121 Z3138 121)⟩,⟨⟨Z506,(R Z4062 u60 60),Z506,Z506⟩,(R Z1391 u123 123),Z2371,Z3418⟩,⟨⟨(R Z721 u94 94),(R Z4166 u60 60),(R Z721 u94 94),(R Z721 u94 94)⟩,(R u101 (R u65 Z1704 65) 101),(R Z2588 u122 122),Z3654⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3902,(R u1 Z103 1),(R u1 Z103 1)⟩,Z984,(R u101 Z1933 101),Z2851⟩,⟨⟨Z353,Z4002,Z353,Z353⟩,(R u32 Z1199 32),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3211⟩,⟨⟨(R u79 Z544 79),(R Z4097 u60 60),(R u79 Z544 79),(R u79 Z544 79)⟩,(R Z1446 u96 96),Z2411,Z3501⟩,⟨(R u79 Z774 79),Z1765,Z2639,Z3724⟩⟩,⟨⟨⟨Z150,Z3923,Z150,Z150⟩,Z1027,(R u101 Z1985 101),(R u120 Z2908 120)⟩,⟨⟨(R u65 Z440 65),Z4022,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1256,Z2276,(R Z3263 u123 123)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4125,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R u32 (R u30 Z1514 30) 32),Z2435,Z3546⟩,⟨(R u21 (R u1 Z842 1) 21),Z1808,(R u120 Z2684 120),Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3830,(R u65 Z26 65),(R u65 Z26 65)⟩,Z926,Z1857,Z2770⟩,⟨⟨Z182,Z3948,Z182,Z182⟩,(R u85 Z1103 85),(R u120 Z2043 120),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u106 Z492 106),(R Z4047 u60 60),(R u106 Z492 106),(R u106 Z492 106)⟩,Z1355,(R Z2354 u42 42),Z3327⟩,⟨⟨Z651,Z4148,Z651,Z651⟩,(R u79 Z1599 79),Z2537,Z3616⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3881,(R u65 Z65 65),(R u65 Z65 65)⟩,Z962,(R u101 Z1898 101),Z2824⟩,⟨⟨Z293,Z3986,Z293,Z293⟩,(R u85 Z1157 85),(R u57 Z2083 57),Z3155⟩,⟨⟨Z520,Z4080,Z520,Z520⟩,Z1423,Z2375,Z3428⟩,⟨(R u79 Z753 79),Z1728,(R Z2593 u122 122),Z3661⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3908,(R u65 Z117 65),(R u65 Z117 65)⟩,Z990,(R u101 Z1938 101),(R u120 Z2887 120)⟩,⟨⟨(R Z379 u16 16),Z4007,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u120 Z1218 120),(R (R Z2191 u44 44) u59 59),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u79 Z550 79),Z4101,(R u79 Z550 79),(R u79 Z550 79)⟩,(R u21 Z1458 21),(R u79 Z2415 79),Z3509⟩,⟨(R u79 Z805 79),Z1774,(R Z2645 u123 123),Z3746⟩⟩,⟨⟨⟨Z156,Z3928,Z156,Z156⟩,Z1040,(R u101 Z1995 101),(R u57 Z2923 57)⟩,⟨⟨(R u65 Z447 65),Z4027,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u121 Z1274 121),Z2299,(R u120 Z3295 120)⟩,⟨⟨Z596,(R Z4130 u60 60),Z596,Z596⟩,(R u30 Z1525 30),(R (R Z2459 u16 16) u64 64),Z3563⟩,⟨(R u85 (R u65 Z868 65) 85),Z1812,Z2688,Z3782⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3841,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z932,Z1867,(R u120 Z2790 120)⟩,⟨⟨Z186,Z3953,Z186,Z186⟩,(R u85 Z1109 85),Z2048,Z3105⟩,⟨⟨(R u106 Z498 106),Z4052,(R u106 Z498 106),(R u106 Z498 106)⟩,(R (R Z1365 u28 28) u59 59),(R u106 Z2361 106),Z3335⟩,⟨⟨Z671,Z4153,Z671,Z671⟩,Z1659,(R (R Z2563 u52 52) u58 58),Z3635⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3885,(R u65 Z70 65),(R u65 Z70 65)⟩,Z970,(R u37 Z1906 37),(R u120 Z2837 120)⟩,⟨⟨(R u79 Z331 79),Z3992,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u85 Z1169 85),(R u121 Z2102 121),Z3187⟩,⟨⟨Z532,Z4086,Z532,Z532⟩,Z1430,Z2385,Z3436⟩,⟨(R u79 Z759 79),Z1750,(R (R Z2615 u52 52) u59 59),Z3668⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3913,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1011 u28 28) u52 52),Z1957,(R u120 Z2898 120)⟩,⟨⟨Z401,Z4013,Z401,Z401⟩,(R u120 Z1227 120),(R Z2196 u59 59),Z3241⟩,⟨⟨(R u79 Z556 79),Z4106,(R u79 Z556 79),(R u79 Z556 79)⟩,(R u85 Z1493 85),Z2420,Z3515⟩,⟨(R u79 Z812 79),Z1788,Z2676,Z3756⟩⟩,⟨⟨⟨Z160,Z3933,Z160,Z160⟩,(R u85 Z1062 85),(R u101 Z1999 101),(R u57 Z2927 57)⟩,⟨⟨Z459,Z4032,Z459,Z459⟩,(R u30 Z1293 30),(R u101 Z2311 101),Z3302⟩,⟨⟨Z605,Z4134,Z605,Z605⟩,(R u32 Z1558 32),Z2471,Z3570⟩,⟨Z896,Z1818,(R u120 Z2692 120),Z3787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3816,(R u1 Z16 1),(R u1 Z16 1)⟩,Z908,(R (R Z1842 u44 44) u52 52),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z175,Z3939,Z175,Z175⟩,(R u85 Z1073 85),Z2020,(R u121 Z2941 121)⟩,⟨⟨Z473,Z4038,Z473,Z473⟩,Z1328,Z2325,Z3318⟩,⟨⟨(R Z615 u108 108),Z4140,(R Z615 u108 108),(R Z615 u108 108)⟩,(R Z1579 u15 15),(R Z2484 u108 108),Z3578⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3874,(R u1 Z43 1),(R u1 Z43 1)⟩,Z944,(R u101 Z1889 101),(R u120 Z2795 120)⟩,⟨⟨Z193,Z3959,Z193,Z193⟩,(R u21 Z1131 21),(R u120 Z2054 120),(R u57 Z3124 57)⟩,⟨⟨(R u106 Z503 106),Z4058,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1375,(R u106 Z2368 106),Z3399⟩,⟨⟨(R Z718 u94 94),Z4160,(R Z718 u94 94),(R Z718 u94 94)⟩,(R u101 (R u65 Z1692 65) 101),Z2577,Z3647⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3899,(R u1 Z91 1),(R u1 Z91 1)⟩,Z981,(R u37 Z1911 37),(R u120 Z2842 120)⟩,⟨⟨(R u79 Z344 79),Z3999,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u32 Z1187 32),(R u106 Z2161 106),(R (R Z3207 u94 94) u122 122)⟩,⟨⟨Z541,Z4091,Z541,Z541⟩,(R Z1441 u96 96),Z2399,Z3491⟩,⟨(R u79 Z771 79),(R u106 Z1756 106),Z2626,Z3719⟩⟩,⟨⟨⟨Z146,Z3920,Z146,Z146⟩,Z1018,(R u37 Z1969 37),(R u120 Z2905 120)⟩,⟨⟨(R u1 Z408 1),Z4018,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u57 Z1245 57),(R (R Z2220 u108 108) u123 123),(R Z3259 u123 123)⟩,⟨⟨Z567,Z4112,Z567,Z567⟩,(R u32 (R u30 Z1511 30) 32),(R u79 Z2427 79),Z3524⟩,⟨(R Z829 u96 96),Z1799,Z2681,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3823,(R u65 Z22 65),(R u65 Z22 65)⟩,Z923,Z1847,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z179,Z3944,Z179,Z179⟩,(R u30 (R u21 Z1078 21) 30),Z2029,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z486,Z4043,Z486,Z486⟩,(R (R Z1339 u94 94) u122 122),Z2343,Z3323⟩,⟨⟨(R u79 Z645 79),(R Z4145 u60 60),(R u79 Z645 79),(R u79 Z645 79)⟩,(R u79 Z1596 79),Z2488,Z3613⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3878,(R u65 Z62 65),(R u65 Z62 65)⟩,Z956,(R u101 Z1894 101),Z2804⟩,⟨⟨Z287,Z3983,Z287,Z287⟩,(R u21 Z1143 21),Z2064,(R u121 Z3143 121)⟩,⟨⟨Z512,Z4063,Z512,Z512⟩,(R Z1392 u123 123),(R u106 Z2372 106),Z3424⟩,⟨⟨(R Z722 u94 94),Z4167,(R Z722 u94 94),(R Z722 u94 94)⟩,Z1712,(R Z2589 u122 122),Z3656⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3904,(R u1 Z104 1),(R u1 Z104 1)⟩,Z985,(R u101 Z1934 101),Z2852⟩,⟨⟨Z372,Z4003,Z372,Z372⟩,(R Z1205 u56 56),(R (R u106 Z2168 106) u122 122),Z3231⟩,⟨⟨(R u79 Z545 79),(R Z4098 u60 60),(R u79 Z545 79),(R u79 Z545 79)⟩,Z1447,(R u79 Z2412 79),Z3505⟩,⟨(R u79 Z775 79),Z1770,(R Z2641 u123 123),Z3733⟩⟩,⟨⟨⟨Z151,Z3924,Z151,Z151⟩,Z1029,(R u101 Z1986 101),(R u120 Z2909 120)⟩,⟨⟨(R u65 Z441 65),Z4024,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u121 Z1265 121),(R u37 Z2281 37),Z3291⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z4126,(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,(R u32 (R u30 Z1515 30) 32),Z2437,Z3547⟩,⟨(R u21 (R u1 Z847 1) 21),Z1809,(R u120 Z2685 120),Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3833,(R u65 Z27 65),(R u65 Z27 65)⟩,Z927,Z1860,Z2771⟩,⟨⟨Z183,Z3949,Z183,Z183⟩,(R u85 Z1105 85),Z2044,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨(R u106 Z495 106),Z4048,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1358,(R u106 Z2356 106),Z3328⟩,⟨⟨Z654,Z4149,Z654,Z654⟩,(R Z1601 u96 96),Z2541,Z3618⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3882,(R u65 Z67 65),(R u65 Z67 65)⟩,Z967,(R u101 Z1901 101),Z2826⟩,⟨⟨(R Z297 u69 69),Z3989,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1166 85),(R u121 (R u106 Z2093 106) 121),Z3158⟩,⟨⟨Z521,Z4083,Z521,Z521⟩,Z1424,Z2379,Z3432⟩,⟨(R u79 Z755 79),(R Z1734 u42 42),Z2594,Z3663⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3909,(R u65 Z118 65),(R u65 Z118 65)⟩,Z995,(R u101 Z1939 101),(R u120 Z2888 120)⟩,⟨⟨Z388,Z4008,Z388,Z388⟩,Z1220,(R (R Z2193 u44 44) u59 59),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u79 Z551 79),Z4102,(R u79 Z551 79),(R u79 Z551 79)⟩,(R u85 Z1487 85),Z2416,Z3510⟩,⟨(R u79 Z807 79),Z1782,(R Z2646 u123 123),Z3747⟩⟩,⟨⟨⟨Z157,Z3930,Z157,Z157⟩,Z1041,(R u101 Z1996 101),(R u57 Z2924 57)⟩,⟨⟨(R u65 Z449 65),Z4028,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u121 Z1277 121),(R u101 Z2304 101),Z3296⟩,⟨⟨Z597,Z4131,Z597,Z597⟩,Z1553,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3564⟩,⟨(R u85 (R u65 Z873 65) 85),Z1813,Z2689,Z3783⟩⟩⟩,⟨⟨⟨⟨Z35,Z3854,Z35,Z35⟩,Z933,(R Z1868 u108 108),(R u120 Z2791 120)⟩,⟨⟨Z187,Z3954,Z187,Z187⟩,(R u85 Z1112 85),(R u120 Z2049 120),(R u57 Z3106 57)⟩,⟨⟨Z499,Z4053,Z499,Z499⟩,(R (R Z1366 u28 28) u59 59),(R u106 Z2362 106),Z3337⟩,⟨⟨(R u30 Z690 30),(R Z4156 u60 60),(R u30 Z690 30),(R u30 Z690 30)⟩,(R u37 (R u1 Z1666 1) 37),(R (R Z2565 u52 52) u58 58),Z3639⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3886,(R u65 Z71 65),(R u65 Z71 65)⟩,Z971,(R u37 Z1907 37),(R u120 Z2838 120)⟩,⟨⟨Z332,Z3993,Z332,Z332⟩,(R u85 Z1170 85),(R u121 Z2106 121),Z3192⟩,⟨⟨(R Z533 u15 15),Z4087,(R Z533 u15 15),(R Z533 u15 15)⟩,Z1434,Z2387,Z3437⟩,⟨(R u79 Z760 79),(R u106 Z1752 106),(R (R Z2616 u52 52) u59 59),Z3670⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3915 u60 60),(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1013 u28 28) u52 52),Z1958,(R u120 Z2899 120)⟩,⟨⟨Z402,Z4014,Z402,Z402⟩,(R Z1229 u96 96),Z2211,Z3245⟩,⟨⟨(R u79 Z557 79),Z4107,(R u79 Z557 79),(R u79 Z557 79)⟩,(R Z1496 u94 94),(R u79 Z2421 79),Z3517⟩,⟨Z814,Z1791,Z2677,Z3758⟩⟩,⟨⟨⟨Z161,Z3934,Z161,Z161⟩,(R u85 Z1064 85),(R u101 Z2000 101),(R u57 Z2928 57)⟩,⟨⟨Z460,Z4033,Z460,Z460⟩,Z1296,(R u101 Z2316 101),(R u120 Z3304 120)⟩,⟨⟨Z608,Z4135,Z608,Z608⟩,(R u32 Z1560 32),Z2475,Z3572⟩,⟨Z898,Z1819,Z2693,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3817,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z920,(R (R Z1843 u44 44) u52 52),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z176,Z3941,Z176,Z176⟩,(R u85 (R Z1075 u69 69) 85),Z2022,(R u121 Z2942 121)⟩,⟨⟨Z476,Z4040,Z476,Z476⟩,(R (R Z1336 u94 94) u122 122),Z2329,Z3319⟩,⟨⟨(R Z616 u108 108),Z4141,(R Z616 u108 108),(R Z616 u108 108)⟩,(R u79 Z1591 79),Z2485,Z3579⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3875,(R u1 Z44 1),(R u1 Z44 1)⟩,Z945,(R u101 Z1890 101),Z2796⟩,⟨⟨Z247,Z3960,Z247,Z247⟩,(R u21 Z1133 21),(R u120 Z2056 120),(R u121 Z3132 121)⟩,⟨⟨(R u106 Z504 106),Z4059,(R u106 Z504 106),(R u106 Z504 106)⟩,(R Z1389 u123 123),Z2369,Z3412⟩,⟨⟨Z719,Z4161,Z719,Z719⟩,(R u101 (R u65 Z1698 65) 101),Z2583,Z3652⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3900,(R u1 Z92 1),(R u1 Z92 1)⟩,Z982,(R u37 Z1913 37),Z2849⟩,⟨⟨(R u79 Z346 79),Z4000,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u32 Z1190 32),(R (R (R u106 Z2164 106) u108 108) u122 122),(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z542,Z4092,Z542,Z542⟩,(R Z1442 u96 96),(R Z2408 u15 15),Z3495⟩,⟨(R u79 Z772 79),(R u106 Z1758 106),Z2630,Z3721⟩⟩,⟨⟨⟨Z147,Z3921,Z147,Z147⟩,Z1020,(R u37 Z1970 37),(R u120 Z2906 120)⟩,⟨⟨(R u65 Z434 65),Z4020,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u57 Z1248 57),(R (R Z2221 u108 108) u123 123),(R Z3260 u123 123)⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4113,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,(R u32 (R u30 Z1512 30) 32),(R u79 Z2428 79),Z3525⟩,⟨Z830,Z1800,Z2682,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3824,(R u65 Z23 65),(R u65 Z23 65)⟩,Z924,Z1848,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z180,Z3945,Z180,Z180⟩,(R u21 Z1080 21),(R Z2034 u56 56),Z3096⟩,⟨⟨(R u106 Z489 106),Z4044,(R u106 Z489 106),(R u106 Z489 106)⟩,(R (R Z1340 u94 94) u122 122),Z2344,Z3325⟩,⟨⟨(R u79 Z647 79),Z4146,(R u79 Z647 79),(R u79 Z647 79)⟩,Z1597,(R u57 Z2490 57),Z3614⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3879,(R u65 Z63 65),(R u65 Z63 65)⟩,Z957,(R u101 Z1895 101),Z2806⟩,⟨⟨Z288,Z3984,Z288,Z288⟩,(R u21 Z1144 21),(R u57 Z2076 57),(R u121 Z3144 121)⟩,⟨⟨Z515,Z4064,Z515,Z515⟩,(R Z1393 u123 123),(R u106 Z2373 106),Z3425⟩,⟨(R Z723 u94 94),Z1724,(R Z2591 u122 122),Z3658⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3905,(R u65 Z115 65),(R u65 Z115 65)⟩,Z986,(R u101 Z1936 101),Z2858⟩,⟨⟨(R Z377 u16 16),Z4004,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1214,(R (R (R u106 Z2169 106) u108 108) u122 122),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z546,Z4099,Z546,Z546⟩,(R u30 (R u21 Z1449 21) 30),Z2413,Z3506⟩,⟨(R u79 Z776 79),Z1771,(R Z2642 u123 123),Z3735⟩⟩,⟨⟨⟨Z152,Z3926,Z152,Z152⟩,Z1030,(R u101 Z1987 101),(R u120 Z2910 120)⟩,⟨⟨(R u65 Z443 65),Z4025,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u121 Z1268 121),(R u37 Z2284 37),(R u120 Z3292 120)⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z4127,(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,(R u32 (R u30 Z1516 30) 32),(R (R Z2456 u44 44) u64 64),Z3551⟩,⟨(R u21 (R u1 Z849 1) 21),Z1810,(R u120 Z2686 120),Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3835,(R u65 Z31 65),(R u65 Z31 65)⟩,Z929,(R Z1865 u108 108),(R Z2776 u56 56)⟩,⟨⟨Z184,Z3951,Z184,Z184⟩,(R u85 Z1106 85),(R u120 Z2045 120),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨Z496,Z4049,Z496,Z496⟩,(R (R Z1363 u28 28) u59 59),Z2358,Z3333⟩,⟨⟨(R u79 Z657 79),(R Z4151 u60 60),(R u79 Z657 79),(R u79 Z657 79)⟩,(R u32 (R u30 Z1608 30) 32),Z2551,Z3619⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3883,(R u65 Z68 65),(R u65 Z68 65)⟩,Z968,(R u101 (R Z1904 u69 69) 101),(R Z2829 u56 56)⟩,⟨⟨(R Z298 u69 69),Z3990,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1167 85),(R u121 (R u106 Z2096 106) 121),(R u30 Z3178 30)⟩,⟨⟨Z522,Z4084,Z522,Z522⟩,Z1428,Z2382,Z3433⟩,⟨(R u79 Z756 79),(R Z1736 u42 42),Z2607,Z3665⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3910,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1001,(R u101 Z1940 101),(R u120 Z2893 120)⟩,⟨⟨Z396,(R Z4011 u60 60),Z396,Z396⟩,(R u120 Z1221 120),(R (R Z2194 u44 44) u59 59),(R Z3237 u59 59)⟩,⟨⟨Z554,Z4104,Z554,Z554⟩,(R u85 Z1488 85),(R u79 Z2417 79),Z3512⟩,⟨(R u79 Z808 79),Z1785,(R u120 Z2674 120),Z3749⟩⟩,⟨⟨⟨Z158,Z3931,Z158,Z158⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1997 101),(R u57 Z2925 57)⟩,⟨⟨(R u65 Z450 65),Z4029,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1282,(R u101 Z2307 101),(R u120 Z3298 120)⟩,⟨⟨Z599,Z4132,Z599,Z599⟩,(R u32 Z1554 32),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3568⟩,⟨(R u85 (R u65 Z875 65) 85),Z1814,(R u120 Z2690 120),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3861,(R u1 Z37 1),(R u1 Z37 1)⟩,Z936,(R Z1869 u108 108),(R u120 Z2792 120)⟩,⟨⟨Z188,Z3955,Z188,Z188⟩,(R Z1128 u94 94),Z2050,(R u57 Z3111 57)⟩,⟨⟨(R u106 Z500 106),Z4055,(R u106 Z500 106),(R u106 Z500 106)⟩,Z1369,Z2365,Z3339⟩,⟨⟨Z698,(R Z4157 u60 60),Z698,Z698⟩,(R u37 (R u1 Z1672 1) 37),(R Z2566 u58 58),Z3641⟩⟩,⟨⟨⟨Z87,Z3895,Z87,Z87⟩,Z972,(R u37 Z1908 37),(R u120 Z2839 120)⟩,⟨⟨(R u79 Z334 79),Z3994,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u85 Z1171 85),(R u121 Z2109 121),Z3198⟩,⟨⟨(R Z534 u15 15),Z4088,(R Z534 u15 15),(R Z534 u15 15)⟩,Z1435,Z2388,Z3439⟩,⟨(R u79 Z762 79),(R u106 Z1753 106),(R (R Z2618 u52 52) u59 59),Z3689⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3916,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1014 u28 28) u52 52),(R u37 Z1959 37),(R u120 Z2900 120)⟩,⟨⟨Z403,Z4015,Z403,Z403⟩,Z1235,Z2214,Z3246⟩,⟨⟨Z558,Z4108,Z558,Z558⟩,(R u32 (R u30 Z1501 30) 32),(R u79 Z2424 79),Z3519⟩,⟨Z816,Z1796,(R u120 Z2678 120),Z3759⟩⟩,⟨⟨⟨Z172,Z3935,Z172,Z172⟩,(R u85 Z1066 85),Z2009,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z462,Z4034,Z462,Z462⟩,(R u30 Z1305 30),(R u101 Z2317 101),(R u120 Z3307 120)⟩,⟨⟨Z612,Z4136,Z612,Z612⟩,(R u32 Z1562 32),Z2477,Z3574⟩,⟨Z899,Z1822,Z2697,Z3791⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
