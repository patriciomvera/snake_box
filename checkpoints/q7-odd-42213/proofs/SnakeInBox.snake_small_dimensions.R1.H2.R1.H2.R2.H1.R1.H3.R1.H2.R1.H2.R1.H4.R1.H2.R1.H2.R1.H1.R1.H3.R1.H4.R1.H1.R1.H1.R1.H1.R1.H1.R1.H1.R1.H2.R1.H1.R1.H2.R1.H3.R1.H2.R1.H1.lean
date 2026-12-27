import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2755536 : Store4 := (node (node (node (node (node (lf 57349) (lf 7449468967) (lf 14027448465) (lf 3187075)) (node (lf 918828891648401540) (lf 11437260579116744491030) (lf 123709890978005) (lf 3473717)) (node (lf 1286173) (lf 69823350956087) (lf 6913040483) (lf 3342687)) (node (lf 99517413499013) (lf 127008023044231) (lf 1007699) (lf 123159530176596))) (node (node (lf 11074117765) (lf 35737416605713) (lf 14430134419) (lf 3293455)) (node (lf 82209907429036952849055752) (lf 4228358203) (lf 9298167940976811344076) (lf 3375425)) (node (lf 14966595739) (lf 140200551866551) (lf 61029808365607) (lf 3408231)) (node (lf 10847144912193109417990) (lf 1794255) (lf 1126035161941164210) (lf 10847144912193109417990))) (node (node (lf 13356032135) (lf 12953460905) (lf 9076798002144061472918) (lf 3293467)) (node (lf 434181) (lf 35738221977645) (lf 123710025162959) (lf 3457353)) (node (lf 4362346525) (lf 106115557171377) (lf 68726792233005) (lf 3424627)) (node (lf 12416524453) (lf 13758931085) (lf 17114816731) (lf 12416524453))) (node (node (lf 92368171745412) (lf 3557187621) (lf 53332555817045) (lf 3162411)) (node (lf 12282159239) (lf 106115557138605) (lf 53332690051105) (lf 3490133)) (node (lf 123708011454621) (lf 117111747289221) (lf 1648378493358686254) (lf 3473791)) (node (lf 90673421238059478307602444) (lf 14966972615) (lf 1139548160517701820) (lf 90673421238059478307602444)))) (node (node (node (lf 1204357) (lf 12819243183) (lf 15101206673) (lf 3260675)) (node (lf 96216999387271) (lf 9076653869361651925158) (lf 121510733455517) (lf 3424567)) (node (lf 6241624093) (lf 11732417495893935570990) (lf 1876069) (lf 3473761)) (node (lf 1026919682631073957) (lf 4765294601) (lf 679987) (lf 1867876))) (node (node (lf 1105927) (lf 106114751783081) (lf 120960776315090) (lf 3277077)) (node (lf 7674638256168252850316) (lf 4228341787) (lf 69825498701915) (lf 3506497)) (node (lf 14966546583) (lf 17114325175) (lf 1612345298024710182) (lf 3539303)) (node (lf 127004935774343) (lf 6241787981) (lf 16577781975) (lf 127004935774343))) (node (node (lf 2751537159) (lf 3691421747) (lf 15034163414) (lf 3227941)) (node (lf 1237015) (lf 68723839311901) (lf 15101321423) (lf 3195211)) (node (lf 4362346513) (lf 869299194305052832) (lf 15906676941) (lf 3187075)) (node (lf 163831125229612) (lf 8707854109071898083468) (lf 68727732019293) (lf 163831125229612))) (node (node (lf 24740957921293) (lf 103366442524850) (lf 68725718605853) (lf 3309867)) (node (lf 963870385950048390) (lf 139101174472877) (lf 12986944728738600452128) (lf 3424599)) (node (lf 29140078370853) (lf 1630279) (lf 16040911023) (lf 98966515908636)) (node (lf 12684992677) (lf 14966972559) (lf 1720444884832075870) (lf 12684992677)))) (node (node (node (lf 2483101701) (lf 16040583343) (lf 5704933395) (lf 3350935)) (node (lf 11745222791) (lf 9076653868811560468630) (lf 123709890928797) (lf 3359035)) (node (lf 121506572230797) (lf 140200686117051) (lf 1603336999258325028) (lf 3342691)) (node (lf 56628003282983) (lf 180324605132808) (lf 2023635) (lf 56628003282983))) (node (node (lf 4764917767) (lf 11879702673) (lf 1761367) (lf 3293463)) (node (lf 1812127763) (lf 12819325083) (lf 69825364451415) (lf 3260741)) (node (lf 855771900466610318) (lf 35738356260897) (lf 9076870067985174806694) (lf 3211631)) (node (lf 1035923583082487942) (lf 7315497029) (lf 8523849851) (lf 1035923583082487942))) (node (node (lf 73733) (lf 3691405331) (lf 6376087635) (lf 3227943)) (node (lf 5838659591) (lf 95507501207548606221221916) (lf 17114587355) (lf 3342667)) (node (lf 10805813393) (lf 5704884293) (lf 15906480301) (lf 3416479)) (node (lf 12483674284) (lf 7449747535) (lf 1711436586065559612) (lf 12483674284))) (node (node (lf 112709673787525) (lf 1499191) (lf 68725987057741) (lf 3211569)) (node (lf 1270046982634954770) (lf 139100905971869) (lf 1585320401323032608) (lf 3359067)) (node (lf 55528894308389) (lf 5839052807) (lf 140203773452463) (lf 139648446742556)) (node (lf 15906349229) (lf 6510223439) (lf 14093884496544365527102) (lf 15906349229)))) (node (node (node (lf 4630814725) (lf 35737416622121) (lf 14430150867) (lf 3514795)) (node (lf 1187857) (lf 106115288703145) (lf 139103053717709) (lf 3309885)) (node (lf 990895282853224602) (lf 12953575599) (lf 130307497435301) (lf 3457381)) (node (lf 56628540203047) (lf 745551) (lf 2056371) (lf 56628540203047))) (node (node (lf 11208351879) (lf 106114751766673) (lf 1540282755446259734) (lf 3473689)) (node (lf 696339) (lf 35738222026781) (lf 12913288357382577635406) (lf 3342663)) (node (lf 999903581619536014) (lf 11806208975238779502624) (lf 15436906664) (lf 3342703)) (node (lf 1333091880732508196) (lf 14832771277) (lf 8523833403) (lf 1333091880732508196))) (node (node (lf 2751602697) (lf 12148170899) (lf 14832853147) (lf 3424553)) (node (lf 10256777044238822162438) (lf 139101174472891) (lf 17114587343) (lf 3375445)) (node (lf 15100813457) (lf 6778560517) (lf 1957999) (lf 3359103)) (node (lf 7315267629) (lf 7449862223) (lf 139104127525053) (lf 7315267629))) (node (node (lf 95118293049477) (lf 1396149973036711974) (lf 68725718556701) (lf 3227955)) (node (lf 14698127515) (lf 1564735) (lf 1013431976714764448) (lf 3342685)) (node (lf 10773132750418941878276) (lf 12027736550504854511622) (lf 1941713) (lf 139650057355316)) (node (lf 3288719399) (lf 6510223377) (lf 1148555359906676926) (lf 3288719399))))) (node (node (node (node (lf 155653) (lf 4228243471) (lf 15101206733) (lf 3195139)) (node (lf 918828892453707908) (lf 101717107859607) (lf 139103322218715) (lf 3522869)) (node (lf 4093878299) (lf 69823350956079) (lf 194620404039779) (lf 3375457)) (node (lf 125906229502117) (lf 126458200178887) (lf 1007667) (lf 1736788))) (node (node (lf 13221601413) (lf 35737416572945) (lf 1744981) (lf 3440913)) (node (lf 6493974569610265067656) (lf 4094124083) (lf 9298167940976811278492) (lf 3408193)) (node (lf 12819112087) (lf 17114325179) (lf 61029808136231) (lf 3424615)) (node (lf 100617059377319) (lf 14631420108) (lf 17114783975) (lf 100617059377319))) (node (node (lf 7305658333200028598407) (lf 11879653521) (lf 9076798001593970114710) (lf 3326235)) (node (lf 696325) (lf 68723839311925) (lf 140202833862871) (lf 3490121)) (node (lf 6509830173) (lf 7121298999747529801888) (lf 1639370194458083372) (lf 3506547)) (node (lf 6789194545579406164104) (lf 15906611405) (lf 17114816699) (lf 6789194545579406164104))) (node (node (lf 92368641532038) (lf 4094074917) (lf 68725987057755) (lf 3195179)) (node (lf 14429642887) (lf 106115557138589) (lf 53332689952801) (lf 3539285)) (node (lf 123708011454609) (lf 125908377182341) (lf 1648386740299874350) (lf 3506559)) (node (lf 11879686309) (lf 16040714439) (lf 139104060407996) (lf 11879686309)))) (node (node (node (lf 9798992004) (lf 12819226791) (lf 1728595) (lf 3293443)) (node (lf 11745239183) (lf 9076653869361651925142) (lf 139103053766813) (lf 3473719)) (node (lf 85837127663781805736280076) (lf 11732696719070832541742) (lf 55531981545509) (lf 3490145)) (node (lf 1026915284316102788) (lf 5436399625) (lf 1666398938913718322) (lf 1884262))) (node (node (lf 2617319431) (lf 11879702697) (lf 118761551708356) (lf 3293461)) (node (lf 7674638256168252850312) (lf 94905178124558541550665754) (lf 53332690001999) (lf 3522881)) (node (lf 12819062927) (lf 17114325167) (lf 1612349146650951718) (lf 3178861)) (node (lf 100617059360903) (lf 7315529805) (lf 16577781943) (lf 100617059360903))) (node (node (lf 73735) (lf 3959857203) (lf 15034163412) (lf 3309861)) (node (lf 3691175955) (lf 68723570810925) (lf 17114603743) (lf 3244363)) (node (lf 6509830161) (lf 869299194036617376) (lf 15906676909) (lf 3219847)) (node (lf 1433773) (lf 1695823) (lf 68726792364093) (lf 1433773))) (node (node (lf 42333143965709) (lf 101167217918116) (lf 53332555767885) (lf 3326251)) (node (lf 270359) (lf 139101174472861) (lf 1585320401457348640) (lf 3473751)) (node (lf 24741763391493) (lf 5839118407) (lf 17114718415) (lf 116558702215196)) (node (lf 11611185293) (lf 16040714383) (lf 1720444884832075838) (lf 11611185293)))) (node (node (node (lf 4630585349) (lf 16040452239) (lf 6107619411) (lf 3416479)) (node (lf 13892706439) (lf 106115288719541) (lf 139103322218701) (lf 3391803)) (node (lf 121508719730843) (lf 106115691372719) (lf 1603340847750348836) (lf 3375461)) (node (lf 30239321546759) (lf 180325276237832) (lf 2023603) (lf 30239321546759))) (node (node (lf 10134560903) (lf 106114751766697) (lf 1540282755446358086) (lf 3375385)) (node (lf 945853788618670227) (lf 9224227824150620029082) (lf 69825364418639) (lf 3293509)) (node (lf 999887088542466190) (lf 11806208975238779502624) (lf 1892581) (lf 3244399)) (node (lf 1384489) (lf 7315628109) (lf 8389615707) (lf 1384489))) (node (node (lf 2751537157) (lf 11289668611578937106450) (lf 8255168603) (lf 3309863)) (node (lf 5838921751) (lf 95509714816837451367415836) (lf 140202699579599) (lf 3391821)) (node (lf 12953329821) (lf 6778626117) (lf 139104127590573) (lf 3441021)) (node (lf 1417261) (lf 5436465167) (lf 14020088513050138345532) (lf 1417261))) (node (node (lf 95118293082253) (lf 34638307680295) (lf 53332555702301) (lf 3244337)) (node (lf 1270064574820999186) (lf 139100905906333) (lf 123709890961569) (lf 3391835)) (node (lf 55528088969221) (lf 6912794631) (lf 140203773255855) (lf 1376296)) (node (lf 15906218125) (lf 5436465169) (lf 1148555360443678942) (lf 15906218125)))) (node (node (node (lf 9463472261) (lf 35737416622097) (lf 14698586323) (lf 3547567)) (node (lf 44533509529617) (lf 101717040857256) (lf 121510330736797) (lf 3211583)) (node (lf 8117414157133615939724) (lf 140200686117039) (lf 1062975421309026468) (lf 3506533)) (node (lf 56628540137479) (lf 181425459019852) (lf 1859795) (lf 56628540137479))) (node (node (lf 13355835527) (lf 12953460909) (lf 9076798002144061571270) (lf 3490073)) (node (lf 237573) (lf 68723839311931) (lf 123710025195735) (lf 3375433)) (node (lf 999903581216882830) (lf 1441187619047604256) (lf 1941613) (lf 3482023)) (node (lf 1333088032240467976) (lf 15906513101) (lf 17114833147) (lf 1333088032240467976))) (node (node (lf 335881) (lf 12550856883) (lf 14967070875) (lf 3457321)) (node (lf 12282159251) (lf 103916399665309) (lf 9371954918371161194702) (lf 3391829)) (node (lf 15101075617) (lf 55531042086981) (lf 69826438291535) (lf 3383707)) (node (lf 4094009381) (lf 14027448519) (lf 139105000063196) (lf 4094009381))) (node (node (lf 112710479093893) (lf 1396149973036711958) (lf 68725718491165) (lf 3375413)) (node (lf 12550627475) (lf 35738356244535) (lf 1013431976714698912) (lf 3211615)) (node (lf 10773348927599370608644) (lf 127008023109831) (lf 1941681) (lf 116560447045686)) (node (lf 4228259887) (lf 12396644407632502292496) (lf 1148553160883421374) (lf 4228259887))))) (node (node (node (node (lf 141838207991812) (lf 7449600047) (lf 123709085556881) (lf 3227907)) (node (lf 1216014783430647814) (lf 105015642742935) (lf 123709890977949) (lf 3359031)) (node (lf 4093911069) (lf 69823216705591) (lf 15504023779) (lf 3408225)) (node (lf 125906229436549) (lf 117661570228358) (lf 811091) (lf 1753174))) (node (node (lf 13221798021) (lf 11215841098488869093392) (lf 1531274456545771588) (lf 3457297)) (node (lf 7674566190327676371080) (lf 8254890043) (lf 1826911) (lf 3440961)) (node (lf 14966595735) (lf 12819292335) (lf 1612349146651181126) (lf 3457383)) (node (lf 100616656707719) (lf 1679437) (lf 17114783959) (lf 100616656707719))) (node (node (lf 1122313) (lf 12953460881) (lf 123709622509781) (lf 3522845)) (node (lf 696373) (lf 35738221912093) (lf 15101321431) (lf 3539273)) (node (lf 35736342732817) (lf 869299194305118384) (lf 1639378441399271468) (lf 3252619)) (node (lf 385069) (lf 14832738445) (lf 16846119099) (lf 385069))) (node (node (lf 92368641532036) (lf 1387141674136125476) (lf 53332555816989) (lf 3244331)) (node (lf 14429905047) (lf 139101174472885) (lf 53332555735073) (lf 3359063)) (node (lf 1008911880453062800) (lf 116561924366468) (lf 17114718439) (lf 3539327)) (node (lf 12685025453) (lf 13893165199) (lf 2089087) (lf 12685025453)))) (node (node (node (lf 1089541) (lf 11745419407) (lf 5839167571) (lf 3318163)) (node (lf 13892722831) (lf 9076626847213796245654) (lf 123709890928845) (lf 3506487)) (node (lf 103914654638235) (lf 106115691405495) (lf 1603340847750594628) (lf 3514795)) (node (lf 1368103) (lf 180325276237892) (lf 2056439) (lf 2064508))) (node (node (lf 4764803079) (lf 106114751783057) (lf 120960574963908) (lf 3227927)) (node (lf 7674638256168252833928) (lf 12819341499) (lf 69825498701911) (lf 3547567)) (node (lf 14966546575) (lf 1581121) (lf 16040911047) (lf 3309933)) (node (lf 127005875364007) (lf 5436448781) (lf 16577650871) (lf 127005875364007))) (node (node (lf 2751537159) (lf 3557187603) (lf 1794139) (lf 3326245)) (node (lf 5838659603) (lf 68723570810909) (lf 140202699612375) (lf 3260747)) (node (lf 6510092321) (lf 869298094524989600) (lf 16980484301) (lf 3375485)) (node (lf 1532077) (lf 5436465223) (lf 1711436586065690716) (lf 1532077))) (node (node (lf 86321394720901) (lf 103366241173668) (lf 68725987057749) (lf 3391789)) (node (lf 188425) (lf 103915996946589) (lf 12986944728738600452128) (lf 3490135)) (node (lf 55528357437477) (lf 6912860231) (lf 17114718383) (lf 123155772080156)) (node (lf 15906218149) (lf 8781650092566125265038) (lf 1720444884831944766) (lf 15906218149)))) (node (node (node (lf 303109) (lf 8781505959783715618958) (lf 5839151123) (lf 3449251)) (node (lf 13892968591) (lf 101717107974313) (lf 123709890863261) (lf 3178813)) (node (lf 846764701413228684) (lf 12953575607) (lf 15906676901) (lf 3391845)) (node (lf 56628540153895) (lf 180325276221448) (lf 2056419) (lf 56628540153895))) (node (node (lf 11208302727) (lf 97318390276241) (lf 1540282755446358038) (lf 3408153)) (node (lf 237587) (lf 1548349) (lf 12913153249393756520526) (lf 3342661)) (node (lf 999903581619568790) (lf 1441187619047702576) (lf 1892521) (lf 3285391)) (node (lf 26940786663461) (lf 100344827939109294114897932) (lf 8389615675) (lf 26940786663461))) (node (node (lf 2751602697) (lf 12282405043) (lf 104576584825608357357961242) (lf 3375401)) (node (lf 47832446984211) (lf 106115557187765) (lf 14967038159) (lf 3178833)) (node (lf 15100813469) (lf 6778691653) (lf 130307497500845) (lf 3506557)) (node (lf 3288703013) (lf 6375989319) (lf 1711436585126035516) (lf 3288703013))) (node (node (lf 112710479126669) (lf 34638307680279) (lf 68725987057693) (lf 3309873)) (node (lf 10537361555) (lf 9298023808194401697964) (lf 1013431976714764496) (lf 3178845)) (node (lf 55528894341157) (lf 56630687948871) (lf 1144045712428351662) (lf 116560312827956)) (node (lf 8707709976289488437388) (lf 6510223437) (lf 1148555360443678910) (lf 8707709976289488437388)))) (node (node (node (lf 11074084997) (lf 35737416605737) (lf 14295916691) (lf 3383707)) (node (lf 82208726765350394861289480) (lf 105565532897448) (lf 139103053717661) (lf 3277119)) (node (lf 990895282651873420) (lf 17114341567) (lf 1892455) (lf 3539301)) (node (lf 10846928735012546469894) (lf 1695949) (lf 1859763) (lf 10846928735012546469894))) (node (node (lf 11208417415) (lf 11879686289) (lf 8191327264458147414166) (lf 3522841)) (node (lf 434205) (lf 68723570860085) (lf 140202833862875) (lf 3408201)) (node (lf 1318945) (lf 1441187618913386528) (lf 68726792429645) (lf 3359091)) (node (lf 1333091880732508168) (lf 14832738501) (lf 16980599003) (lf 1333091880732508168))) (node (node (lf 92918464454791) (lf 12282388627) (lf 9224371956933029675162) (lf 3506473)) (node (lf 14429642899) (lf 139100906021045) (lf 1843297) (lf 3424597)) (node (lf 106113677893777) (lf 11953940565911115702276) (lf 69826438291503) (lf 3408255)) (node (lf 7315234853) (lf 14966989007) (lf 139105000063164) (lf 7315234853))) (node (node (lf 112711552966797) (lf 1396146124410372118) (lf 105180088500219139439820828) (lf 3391797)) (node (lf 14698373275) (lf 69823350956091) (lf 1013431976446263456) (lf 3293535)) (node (lf 99517413531813) (lf 118211393151111) (lf 130857723101360) (lf 1490998)) (node (lf 7449485359) (lf 15101206735) (lf 9408965512754617893054) (lf 7449485359))))) (node (node (node (node (lf 1106053) (lf 11879702695) (lf 14027432081) (lf 3252619)) (node (lf 9731956871) (lf 7010591510958326464662) (lf 139103053766869) (lf 3408183)) (node (lf 6241394717) (lf 69823216672815) (lf 15436906723) (lf 3440993)) (node (lf 810742502202318980) (lf 126457663250566) (lf 811059) (lf 1835104))) (node (node (lf 882795696314450053) (lf 11215908654132681342992) (lf 990910679573217476) (lf 3522833)) (node (lf 7674638247921714299016) (lf 4228341811) (lf 53332690034775) (lf 3473729)) (node (lf 10403111055) (lf 140200551833775) (lf 1612349146651181094) (lf 3506535)) (node (lf 127005875314855) (lf 5436448837) (lf 17114783927) (lf 127005875314855))) (node (node (lf 1140924423) (lf 1466419) (lf 14564376788) (lf 3178789)) (node (lf 10182981059645553131524) (lf 68723839311917) (lf 140202833862863) (lf 3162443)) (node (lf 53330676293661) (lf 869299194305118368) (lf 16980484325) (lf 3449251)) (node (lf 483375) (lf 15906480269) (lf 2072701) (lf 483375))) (node (node (lf 1155085) (lf 846777897163571364) (lf 68725718605909) (lf 3260715)) (node (lf 118209782145159) (lf 106115557073053) (lf 1585320401457348688) (lf 3408215)) (node (lf 1351717) (lf 125358017388676) (lf 16040911055) (lf 1179664)) (node (lf 15906250925) (lf 16040845519) (lf 69826438225983) (lf 15906250925)))) (node (node (node (lf 73733) (lf 16040452263) (lf 6107603027) (lf 3326211)) (node (lf 113811198713999) (lf 9076653869361651826838) (lf 139103322218709) (lf 3522871)) (node (lf 103914386186381) (lf 12953575611) (lf 1603340847750594596) (lf 3539297)) (node (lf 30239724216359) (lf 1477224662940811272) (lf 2023651) (lf 2080894))) (node (node (lf 2617434119) (lf 12953460911) (lf 120960776315076) (lf 3277079)) (node (lf 188435) (lf 12685107355) (lf 69825498701903) (lf 3178821)) (node (lf 14966841499) (lf 35738356260913) (lf 131407143297191) (lf 3342701)) (node (lf 127005875298439) (lf 6241755205) (lf 2056315) (lf 127005875298439))) (node (node (lf 2751537157) (lf 3959873587) (lf 6376104027) (lf 3211559)) (node (lf 3691175943) (lf 68723570745373) (lf 14967070935) (lf 3293515)) (node (lf 53330676293649) (lf 1613893) (lf 16980484269) (lf 3391869)) (node (lf 1532079) (lf 6376005711) (lf 1711436586065690684) (lf 1532079))) (node (node (lf 95117487743109) (lf 103366442524836) (lf 53332555767837) (lf 3178801)) (node (lf 153933775552520) (lf 139100905971885) (lf 1585320401457250336) (lf 3539287)) (node (lf 29139809902597) (lf 6912925767) (lf 16040714415) (lf 1277980)) (node (lf 12684992653) (lf 1712209) (lf 1720444884026638398) (lf 12684992653)))) (node (node (node (lf 565253) (lf 1450033) (lf 12470404365078758055954) (lf 3482023)) (node (lf 927837190414786694) (lf 106115288719529) (lf 139103322218653) (lf 3277117)) (node (lf 990879889489084556) (lf 140200686117047) (lf 15369543845) (lf 3424613)) (node (lf 56627600613383) (lf 745549) (lf 2056403) (lf 56627600613383))) (node (node (lf 13355786375) (lf 11879686313) (lf 1540278906820018198) (lf 3424537)) (node (lf 434195) (lf 35738222026805) (lf 12913288357932669026382) (lf 3227975)) (node (lf 999903581619568782) (lf 1441187619047702560) (lf 1876137) (lf 3309935)) (node (lf 22542605918217) (lf 14027432133) (lf 8523833435) (lf 22542605918217))) (node (node (lf 139273) (lf 12550840499) (lf 14967087323) (lf 3408169)) (node (lf 47832446984199) (lf 106115557187741) (lf 17114587351) (lf 3342675)) (node (lf 12953329809) (lf 5704818693) (lf 1135037413527748780) (lf 3539325)) (node (lf 4094042157) (lf 7449731143) (lf 139105067180221) (lf 4094042157))) (node (node (lf 112711552868493) (lf 34638307581975) (lf 68725718556749) (lf 3326257)) (node (lf 12550643867) (lf 9298023808194401632412) (lf 8302034753247350751392) (lf 3277149)) (node (lf 55528357404677) (lf 56630687883271) (lf 1958125) (lf 1474612)) (node (lf 1433647) (lf 5436448785) (lf 1148555360443547838) (lf 1433647)))) (node (node (node (lf 13221568645) (lf 26941055115281) (lf 14698602707) (lf 3211535)) (node (lf 82209907429036952849072140) (lf 105565532881064) (lf 139103053652125) (lf 3350935)) (node (lf 990895282853224588) (lf 12819325111) (lf 61029808365639) (lf 3359079)) (node (lf 10847144907794660253702) (lf 1794253) (lf 1728691) (lf 10847144907794660253702))) (node (node (lf 13355901063) (lf 106114751733905) (lf 9076798002144061571222) (lf 3195163)) (node (lf 696349) (lf 68723570860061) (lf 15101321435) (lf 3424585)) (node (lf 2214830097) (lf 106115691389105) (lf 68726792429613) (lf 3391859)) (node (lf 1333091880732491784) (lf 15906480325) (lf 16980598971) (lf 1333091880732491784))) (node (node (lf 92918464454789) (lf 1482805) (lf 1810525) (lf 3522857)) (node (lf 118209782145171) (lf 139100906021021) (lf 53332690051153) (lf 3473749)) (node (lf 123705863938193) (lf 125908377247941) (lf 69826438094895) (lf 3441023)) (node (lf 7315365933) (lf 14027448463) (lf 139104999932092) (lf 7315365933))) (node (node (lf 774704907479523460) (lf 1396149973036613654) (lf 105181121517887267174711324) (lf 3424565)) (node (lf 981886983818403986) (lf 35738356211759) (lf 1013430876934635680) (lf 3318163)) (node (lf 99517145063557) (lf 127007486173319) (lf 1007715) (lf 1572928)) (node (lf 4228243495) (lf 123709085573265) (lf 3162371) (lf 4228243495))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa3a3c8c36f0865 0x1c1a143c2870b26 0x9ba147c6370e8e 0xa2a3c9c18105da) (w 0x5fc137479584aa 0x1e662d885ec8f2f 0x10923cdc40d0869 0x7423cec5cd0b02)) (q (w 0x17b2188c3110636 0x1d4438a479f8b02 0x187437284388f43 0x2023d1c0ef0c66) (w 0x1d6c37247a58782 0x9f23d4c6bb0f4f 0x1c9434685290b0e 0x1bac37686170c32))) (q (q (w 0x185e1b781950872 0x18cc3d5c75b0d09 0x1ebe3a8874e8f5b 0x1ece2e687b18e0a) (w 0x14f423887b589d6 0x12402780048f6f 0x16442cb85f28f73 0x1ef63d386328f77)) (q (w 0x1efe02b80ef086a 0x1f062f6858304f5 0x185430c875f0d1a 0x10d230cc6e90dda) (w 0x165c21447c38b12 0x92413d47c58bb6 0x1f262dd85da8f8f 0x1d623e5c5a5087d)))) (q (q (q (w 0x164422047cd8eb6 0x16342ed443d887a 0xc3c18c81d08883 0x1f3e2808524861f) (w 0x1b623e8c5bb0bbd 0x1dfa3e9c6e50eb6 0x1a8a3eac78702b6 0x1d2c36447d78ea2)) (q (w 0x1f6e3ad87028fb3 0x1f7e27787dd8eb2 0x1cf630e873d0b15 0x17da33fc7470cfd) (w 0x1baa3f0c4d7063a 0xa1a3f1c7250e76 0x161428847e58652 0x169c194828a8fcf))) (q (q (w 0x1fae3a886da8fd3 0x10cc3edc7db0dc9 0x1c2e386870a8fdb 0x1f5c33e47ef8d52) (w 0x13b638584ec8fe3 0x17a236ec7470db9 0x16ec2ee47f38b02 0x1fde18085ec8feb)) (q (w 0x18fa3fcc75b0d41 0x1eac350463f8e96 0x1ff62c982688ff7 0xd323ffc23303a1) (w 0x1a1413c48018482 0x20162a385e29007 0x1772306c60d0c61 0x1bfc36746318b32))))) (q (q (q (q (w 0x201e0e4839b0cd2 0x9a2404c56d03a1 0x9041a2480b84b2 0x203e0be826e901b) (w 0x177a408c2e50bbd 0x18443354813856a 0x1064214466b8392 0x205e2c38510902b)) (q (w 0x74240cc2f10bbd 0x1d14316481b8b7e 0x207624e84288c5b 0x19f20f1c1e303a1) (w 0x15342f1481f8ea2 0x1b7a411c49f1043 0x9a2412c7190e76 0x68c143482785e2))) (q (q (w 0xc8619081d09053 0xcec3fcc7f90eb1 0x1b8638686e09057 0x17b2416c75b0e3d) (w 0x16f422e482f8b6e 0x20ce24984f49063 0x1f42334c6690391 0x125c40c4835891e)) (q (w 0x20e63cf8434906f 0x209a41dc5ad0519 0x1fec19b482784aa 0x1874342827c907b) (w 0x19fe33f8752907f 0x9e2420c7470ea5 0x1a8419b48438602 0xc0441e8278908b)))) (q (q (q (w 0x1f5e3eb874e908f 0x1d4432b4849866e 0x1d1c352467d8cfa 0x116c26d484b8cb2) (w 0xe6c3ec873088b7 0x213e181884d8ac2 0x1d7c428c7470dd1 0x1afa42ac43310a7)) (q (w 0x215e38386bf8e8e 0x216e27788598726 0x1a2242ec5bb0be5 0x9e4344c75f0e8e) (w 0x1d14302485f8bda 0x218e002866510c3 0x1962432c2ef03a1 0x117c21646598e8e))) (q (q (w 0xb7616e886490cf 0xe6c00288610d95 0x21963d885d090c3 0x924132486989e2) (w 0x21b62bf850e90d7 0x1af2437c4ad0865 0x1172438c6db0ea2 0xcea439c0f90916)) (q (w 0x92413c48758602 0xb7c17981d090ef 0x21e63ee85ec85bf 0x2ca307c6110c1d) (w 0x1614286461184b2 0x184c36d8715084a 0xc7c0f481d08e2b 0x9543ca826b04d2)))))) (q (q (q (q (q (w 0x21f63d3874c90f7 0x1a34376c70d0dd9 0x22062d785ec90ff 0x1e62441c25b03a1) (w 0x1d7c27585d10662 0x187430a87030e9a 0x103421986e50dd2 0x21da198c46d0b62)) (q (w 0x16c42e846158602 0x1ec63d884f08dd3 0xcda442c30d068d 0x222627588878fde) (w 0x10ca3f6c7ed09d5 0x21242e8488b881a 0x223e3f88336911b 0x13aa432c86509d5))) (q (q (w 0x170c0e848918fb6 0x22563eb85ce9127 0x9f244bc2c3067a 0x1c34361489990fe) (w 0x18f244ec65d1137 0x133c21f463d8c36 0x2286173830e913f 0x228e0a9834d0696)) (q (w 0x1da2452c3550849 0x1b743a94769817e 0x181c30280048dbb 0x200e30e8802914f) (w 0x22a610582070691 0xe42455c3150515 0x3dc09a48ad90e2 0x22c602a80ee915f)))) (q (q (q (w 0x1732459c05b0721 0x220c14548b58762 0x95413348b7835a 0x197e30d865e9173) (w 0x46a347c61b0d1d 0x186c34148bb81ee 0x1a0e43181c88c37 0x722431c85709e1)) (q (w 0x161c13c46658cca 0x22fe2bf850c917b 0x742365c6cb0735 0xb6c0e848c185aa) (w 0x16042e848c385da 0x184c36d874f084a 0x1b6e07c845c8c27 0x1af23a7c5c109a2))) (q (q (w 0x1e8432b48c58f42 0x232600e8060918f 0x1b02465c1e904d1 0x233631c86c18e76) (w 0x7d23b4c0c50ed1 0x160c3fb48cf80e6 0x1a143ac884311a3 0x1b408f461d8c3a)) (q (w 0x234e352833a8eb3 0x235630386050f71 0x3ba46bc5830bd9 0x17fc00247ad8f5a) (w 0x1cec32d45ff8c02 0x13aa32dc6390c03 0x226421b48d98286 0xcc625683309133))))) (q (q (q (q (w 0x17f246dc3290bf9 0x3ba46ec5c109a2 0x1ee400288df819e 0x18da302c6070c0a) (w 0x16ec2fa46078e8e 0xbac0a988a88c6f 0x2386124827c8f73 0x10da471c45f0851)) (q (w 0x16c07748e58b12 0x16c4180888c91cf 0x23ae0b881ba91d3 0x46241ec83d10ed) (w 0x1cc05448ed81ea 0x23c62c185d091df 0x23ce21c87db09dd 0x2a2466c8cd01dd))) (q (q (w 0x16c47548f5847a 0x107412e85a091ef 0x23ee07a80b291f3 0x195247ec7ef09e1) (w 0x1a1634288ff8eb6 0xa02480c0f90231 0x223c13242818d1e 0x240e20c843e911f)) (q (w 0x1f661cd87d90df5 0xabc17a49058972 0x25e1068096855f 0x2302483c2230679) (w 0x7a417b48c185c2 0xcec3fd827e9213 0x242e1a7842e8ff7 0xd542ea86dd0849)))) (q (q (q (w 0x243e20c842a921b 0x244616481410679 0x1492489c05b0379 0xd2a48ac4370b0a) (w 0x22c0554917845e 0x246e3a3875e9233 0x1c5a438c8710729 0x24762e788419082)) (q (w 0x9a248fc4c10875 0x37c005492184aa 0x1b9647f86e481bf 0xb5e16b82e703a1) (w 0x742491c4cb0bed 0x8ec1a649258476 0x24a60f5811e924f 0x24ae2ad855d100d))) (q (q (w 0xe42496c5850a51 0xc4c16b47a98f52 0x2212497c34b069a 0x8ec11781d105ae) (w 0x8bc4604885925e 0x249e1708926925f 0x143238bc7470e2d 0x246c3914825904a)) (q (w 0xd3411d830e9237 0x1cec3924931868e 0x24ce26284fc8e4b 0x24d61fe84c109f9) (w 0x14c238fc8ff0e3d 0x24de2ac88ff86d2 0x242238cc73b0e31 0x24261358269055a))))))) (q (q (q (q (q (q (w 0x85249cc2070695 0x1664134493b8116 0xc4c492493d8bbe 0x24961a3834d061a) (w 0xaca49fc1ad0511 0xc5c14442b381ee 0x111448149418b4e 0x250e07b81189207)) (q (w 0x78a4a2c5470bb9 0x9a413782570412 0x1b0c1c941e3869a 0xc4448b46c38e1a) (w 0x251e2ce8266922f 0x13fa4a4c5650be5 0x183c00243bb8776 0x252e02c83948c1f))) (q (q (w 0x24e618989390511 0xd341a583131181 0x253e0458138929b 0xc824a8c0870155) (w 0x73c17b4321864e 0x25560c2826a92a7 0xa324abc20f0511 0x82e12a87950416)) (q (w 0x9aa4acc5010a4d 0x130c3e548cb9196 0x1aae35686aa8f97 0xc94143820d0271) (w 0x257620480ac92b7 0x14a24afc021023d 0x21ea4b0c36f0a02 0x88c3b3487b8416)))) (q (q (q (w 0xc5c2d3879492c7 0x259e04683ec92cb 0x28a4b4c8930be9 0xd2a4b5c0350072) (w 0x1c8a4b6c15b061e 0x123c21447238e8e 0xba416c81d092df 0x25ce2d885ea92e3)) (q (w 0x17ec2fb856d1125 0x2534497892492eb 0x25de2ca851a929b 0x224c0e883230bed) (w 0xb940f1834692f3 0x17e42c685fa83c7 0x840f5818a8bf3 0x1e9601187a48bf7))) (q (q (w 0x259204bc039012d 0x16ac45b49658526 0x182e3058004916f 0x12301c6030009) (w 0x19840e440058c12 0x198633181c88c13 0x7820e4c6670391 0x19e412941e18cda)) (q (w 0x198e34882aa84a7 0xe6a155c6930555 0x1b241cd46678d8e 0x19e6366839a8cdb) (w 0xe6a348c6cf0735 0x1b4c1da439b8da2 0x105e36b8416876b 0x1152349c6f108a9))))) (q (q (q (q (w 0x1c4428144558de6 0x1b1e39f858a8a07 0x162a364c7410b15 0x1d6c331458b8e86) (w 0x1a4e3ad86928cc7 0xaaa0f0c75103c1 0x1d441da42ab8ea2 0x11563a88454876b)) (q (w 0x1892363c7510d8d 0x1d1c36446258e76 0x18ee386863a8d93 0x189a322c6ad0c89) (w 0x1d2430446278d5a 0x199e3a486668c13 0x1982301c74b0c05 0x1d2c33646618e96))) (q (q (w 0x19263a286488cdb 0x1ada328c7450ca1 0x1d1412946ad8e8a 0x1ac639a86b084a7) (w 0x722002c7350009 0x1cd433c41c98e6a 0x188637f86208cf3 0x1902315c6ff0c55)) (q (w 0x1bfc35946418dfe 0x1ade37f86fc8d67 0x1a42305c6ff0c15 0x1a7c32646918dfe) (w 0x190e34f86428c9b 0xa1a33bc69f0ced 0x205c132469f916e 0x1b3640f87a102e2)))) (q (q (q (w 0x1b3e3b2868f04f5 0x170c46582f704d1 0xec440346d18b32 0xec6287851103b2) (w 0x1054369c371114d 0xed236bc4350872 0x11ec1a9806b07ee 0x5fc13543b58a7a)) (q (w 0xff427a46f184aa 0x1e6a37ec4c70de7 0xc4c1a546ff8c32 0x1c462ac85ea8e1b) (w 0x47a39ac2b50679 0x103c430473b8bf6 0x218c1ca44118822 0x9bc0b385108e7f))) (q (q (w 0x1e843a0c4250b0a 0x79c40d47438fd6 0x17da3a2c5e30bbe 0x95c13447478b76) (w 0x8e411681d08e93 0x1d4606588a68e97 0x3ca3adc4a9105d 0x6544ac40b18162)) (q (w 0x20be12b82b29037 0x218e07782770379 0x16f4267841f10e5 0x108406e80b290e7) (w 0x1d9a059c0f504b2 0x18f443144218e96 0x1431748638cbe 0x22de017862f81b2)))))) (q (q (q (q (q (w 0x2e44bdc0cf0c1d 0x183a4bec0ef0186 0x25f44bfc04f0092 0x1f7427549818172) (w 0x1184254875b1307 0x93c065827a930b 0x64c0c7866b0c1e 0x6fc0de817302da)) (q (w 0x2626128827a930f 0x25fc4c3498b8196 0x394455497f9316 0x1df42d682550526) (w 0x261e25484ea9157 0x16943a3498d88c2 0x264614988b8931f 0xf9c4c9c4cd0745))) (q (q (w 0x26562d28637131e 0x9b24cbc58904f5 0x16fc2ef499982ce 0xb4c0e486969337) (w 0x19644cc81be8d2f 0x160028628933b 0x262c00a80c7019e 0x1a3c43180ef037e)) (q (w 0x261a4cfc65f0c7a 0xf04041498788ca 0x2d405d88b69343 0x197c31e80ef037a) (w 0x218c46a86649347 0xb1419d82fb05fe 0x235605a86ab067a 0xe6a4d2c1950a51)))) (q (q (q (w 0x197c4bf49a792fe 0x16c43149a98d1e 0x26541e185de9357 0xe8a1e1c5bb0fea) (w 0x182a4cac4d5099e 0x1d842f449ad816a 0x26be2c182788ec3 0x26c602d83550729)) (q (w 0x28a4d9c31d0691 0x33c3a849b580e6 0x3bc05d897a8ea3 0x12644ca497b816a) (w 0xd3c064842d0886 0x106402d839501de 0x26e63e68632936f 0x1c0c34787cd0f81))) (q (q (w 0x11b427847c18e1e 0xb4634a82d09377 0xd9a4dec18103e9 0x47c21683c10046) (w 0x17442d98904937f 0x270e2da85d09383 0x16942fe49c5857e 0x272624483a2938f)) (q (w 0x272e06e80e30015 0x17aa06fc0e701bd 0x1c424e6c1fb03fa 0x95414e47118b5e) (w 0x6ea4e7c26f04da 0x18f402480ef005e 0x54c4d949d18cbe 0x199c395854493a7))))) (q (q (q (q (w 0x22924eac1d90756 0x26bc4e649d7881e 0x19ba4d7c1fb03f2 0x276e11389d98c12) (w 0x15f24eec0170a25 0x1b52388c5dd0e22 0x7642a246d58cce 0x954149826893bf)) (q (w 0x1d1e194874693c3 0x94e15382530cc9 0xc5c1a282e112e9 0x7e413f42a78526) (w 0x5cc0dd49e383f6 0x279e0eb85d493cb 0xd6c38a49e98a7e 0xaec4e147158a7a))) (q (q (w 0x27b60ab89b293d7 0x14f41d388bf0b99 0x1600280c693df 0x14a24f8c167139d) (w 0x7e44ac49f38062 0xf6429249f583fa 0xb944f049f787aa 0x27ce01789f293f3)) (q (w 0x9e2339c8a70ce5 0x140428649fb85f2 0x27760b989dc93fb 0x11fa4ffc3f10d95) (w 0x229c37b80b9016a 0xa42500c6cb0cf2 0x177a501c5ad01ca 0xb94502c26d0b32)))) (q (q (q (w 0xbf42dc85ec940f 0x282e1d9850c9413 0xe4a506c4190859 0x183406c4a0f80b6) (w 0x144428081a10ca6 0x13bc1e885e89423 0x75c2e74a13895e 0xbf419b4a158a7e)) (q (w 0x22fe45f85ce942f 0x2a50cc0af0009 0x172c2894a1b804a 0x5c50881ba943b) (w 0xcda001c003009e 0xe52508c2770b96 0x21b450a4a1f87f2 0x5444df486d8a7e))) (q (q (w 0x274250ac41905e2 0x12446f49999332 0x288600a81ba91bf 0x279a511c49d1429) (w 0x15942fe49e783b2 0x289e1a78a0c944b 0x13e0b9804f037d 0x6f4077802f1431)) (q (w 0x25460ab89509453 0x6fa515c57f1425 0x1cec4e749f193e2 0x28b60278a288e77) (w 0x27c60d9865f13e1 0x1582517c1670a25 0x12bc2f647338e66 0x199431680d89463)))))))) (q (q (q (q (q (q (q (w 0xcec4f5886303fe 0x197c0de802f0d56 0x18b631e80ef015e 0x128a519c5b90bd5) (w 0x1fd251ac42b077a 0x74251bc2ef0a9e 0x8f41188a398e92 0x4cc08880a89477)) (q (w 0x21c1d184d50802 0x10040544a3d81c6 0xdec1f64a3f811a 0x135404684010ace) (w 0xe9c1d5879c9483 0x25d411d83488f3b 0x150a521c31d02a6 0x1582522c6910e5a))) (q (q (w 0x153c0fa47398e72 0xb1c3414a4780e6 0x292e2df82b29493 0xe6a526c28f01dd) (w 0x2bc50c860f130e 0x29462b682dc949f 0x19a250bc2bb142d 0x201a529c219043a)) (q (w 0x295619d82c70606 0x25d252bc2e313a5 0x169c18b82a70476 0xa4c18a8344854f) (w 0x140b3800294b3 0x27c44cc89cf0432 0x1e8432f81b304be 0x18f407780af0d7a)))) (q (q (q (w 0x5443b340038d8a 0xc1ca83f914b7 0x1dfc3c481b30e76 0x28341a7877d04aa) (w 0x117c23a876f00b6 0xe23687830f0a 0x215e27788570729 0x135c0728151129d)) (q (w 0x297619382230ece 0x1a9430386591459 0x29743c74a2d867a 0x11d43b7877d0efe) (w 0x1aac50b4a5d8f0a 0xe5440386c514bf 0x118c23884df095e 0x1a843e685ec94c3))) (q (q (w 0x201c17e8a1714c7 0x16c4530885707e2 0x7dc516821d14ba 0x16c00182b51186) (w 0x1e0c3b78a0d069e 0x11b423a847108c6 0x1e143c4825f08be 0x2bc06340038efe)) (q (w 0x26c439f80ef002e 0x18f412f810100b6 0x18ac38386bf0e1e 0x1c143d789eb14a6) (w 0xc2c19b4a5d89e2 0x29743b782c914c3 0x1ebc4f581c90d3a 0x13c438787050d56))))) (q (q (q (q (w 0x2322532c21d0432 0x25ae2fd80ad12d6 0xe8c039855103e9 0x22c046896b03a2) (w 0x4d4148813901ee 0x1134072832902a2 0x16b40d983f5120a 0x12943c782550f0a)) (q (w 0xfbc1118767042e 0x1adc529496b879e 0xcdc08582a90972 0x17543ab86ab0c8a) (w 0xf3c1cb853d075a 0x2664317410b8592 0x18f407780af0176 0x16cc2e8805b0eae))) (q (q (w 0x1dbc164810b120a 0x1e2453283cf12d6 0x28a2085c77d04aa 0x13c164805b1362) (w 0x18f432f86bf067a 0x13c438787070d56 0x1a7418542a984be 0x154411e89bc8617)) (q (w 0x2c1d181d100da 0x21c045808d01ee 0x5442268139026a 0x241405980e50652) (w 0xf3c252878f0f0a 0x1a921d6c77d0552 0x1dbc164833d133a 0xfd41fc8767075a)))) (q (q (q (w 0x1e2408582a900b6 0xaa2085c77d04aa 0x142c36442a994ca 0x5cc31780310722) (w 0x63405781bb04a6 0x1afc148833701de 0xca4355863d0cbe 0x17443ab875301ca)) (q (w 0xfd448284510b66 0x97c10c821d00b6 0x1df412a87850b5a 0xaa41e782b50f1e) (w 0x1a8c3d789c0875b 0xf3c1d6833d07ea 0x1e2408582b50552 0x1c3c3558a608217))) (q (q (w 0x27ac10c81c90d3a 0x87427587050f5e 0x420780c68553 0x2bc07880d908aa) (w 0xfc407786910b66 0x1dbc52e89ef00b6 0x183432082a90592 0x18f412f8a530c56)) (q (w 0x1ebc4f587a10e1e 0x1e2408584eb0e0a 0xaa602d862c81b3 0x1ebc06c833d058e) (w 0x13ac38787050d56 0x285c40340d98216 0x1cfc38783530d56 0x42e25484af09e2)))))) (q (q (q (q (q (w 0xeb64f587d7142d 0x201c02d83f50215 0x12bc1d68219043a 0x212c0de410b8952) (w 0x268c51444b98676 0xd641aa863d0cbe 0x16c278873f0e1e 0x267415a86e88aa3)) (q (w 0x183635186a50f5e 0xfd43068a550679 0x12a4085805b0aa2 0x1df412a825f095e) (w 0xcbc3cc410b875a 0xb1c3d787cd0552 0x219438787050e06 0x3642d8810b09d6))) (q (q (w 0xe3bf87890006 0x5cc4ee8a110375 0x1e8446f80ef1432 0x1af4355863d0cbe) (w 0xd3c02d83950d8a 0x11d426f8783141a 0x36612f845f08da 0x42e52980bb0c15)) (q (w 0x1ebc46f80b513d6 0xaa638787050c7a 0x18362788a5d0ede 0x9dc33289e5114d) (w 0x3bc17d80cb04ef 0x18f432f833711be 0x18ae2e887570d56 0x28f42fd88c90159)))) (q (q (q (w 0x54439d89cf0936 0x2e431a86048c5b 0x1e0c1aa87430186 0x19943b7862d0c8b) (w 0x18ac15a82bb0592 0xfd4482844d0b66 0x16c30683ef079e 0x88c10c821d0ece)) (q (w 0x6cc138829d042e 0x1e143bf800301b2 0x27bc4e0462b8f12 0xcf435187a10f5e) (w 0x2354514469d879e 0xd641aa863d0cbe 0x16c278873f0e1e 0x63c17f84b88d93))) (q (q (w 0x191451d862c9193 0x23243328905089a 0xaec16482c70ede 0xfe434e8767056a) (w 0x1b241f783cf07ea 0x97c06c862b00b6 0xa743bf87890f0a 0x3660d9800304e2)) (q (w 0x181c07780cb01e5 0xcdc35086a50cc6 0xaec2da82fb049e 0x28b416386688c57) (w 0x190c3158a531192 0x215c1f886910736 0x1e0c506834f00b6 0x11b423a847108c6))))) (q (q (q (q (w 0x1152316c25f08be 0x3c40b980170fce 0x1a4406585b3114e 0x190402d83f101de) (w 0x294c154866513de 0x1e8410c821d0c1a 0x27ac387863d11be 0x18b427587050f5e)) (q (w 0x3c44d5833a81e3 0x18b4275870f0d56 0x1dfc3c2878901b2 0x294c4d440d98006) (w 0xe5432186c50c56 0x12bc26f86910736 0x118c23884750602 0x285c52940f180b6))) (q (q (w 0xfc4355899f0d22 0x3c43fb88570eca 0x1e0c506834f00b6 0x11b423a847108c6) (w 0x3c62d8825f08be 0x262c46f89dd114d 0x1d4c347863d0e2e 0x201c29e85cd0eae)) (q (w 0xaa610c821d0cca 0x17344bf853d0735 0x1a943d587af0cb2 0xaa419d86a10d46) (w 0xc042d884af0952 0x260c3fb42a9875a 0x3642d880f10552 0x1dfc3c287890006)))) (q (q (q (w 0x28dc19085f68007 0x1aac19b40d98b76 0x1b1417e82b901e3 0xda42398393100e) (w 0x106450a84430ede 0x54439d42a988be 0x11bc1d6c76f05e2 0x8743b382a90f06)) (q (w 0x1dfc0d982230432 0x27c2154c45f00b6 0x110a22ac6ab0e6a 0xda43c1860d8832) (w 0x115436283931362 0x16c3c484df0552 0x12a4257877f094a 0x18ae42c84f08553))) (q (q (w 0x183c28081970a51 0xe8c1bd878b0176 0xd3c5068499090e 0x1afc0778391015e) (w 0x1a84352882d0c0e 0x288c3b782b9066e 0xfd41cd880705fa 0x106422183690c56)) (q (w 0x87410c805b0f12 0x1092316c2230ece 0x10f42058369115a 0x1e0c2258355087e) (w 0x191616286688c83 0xcec19e82fd0606 0x6f40178a4e8cc7 0x1a94303865901de))))))) (q (q (q (q (q (q (w 0x288c1ac876f0cc6 0x1c3c3b386910722 0xda41fc83f50d8a 0x18b4221855108aa) (w 0xaa432084230832 0x1e3c25784a901ca 0x97c26e84a501b2 0x1e24001878d0efe)) (q (w 0x1e143be85ad00b6 0x18dc52883c281b3 0x16b43c68a370642 0x154653183368553) (w 0x16e423f862d8572 0x199c40386f505fa 0x1b260c681ba8d3b 0x119438bca230edd))) (q (q (w 0xea41f8869d0e6b 0x216651388568e77 0x117c3c684230e76 0x86410e82230ece) (w 0x1dfc02d82a90f1e 0x26640618a008e77 0x23263b285ec915b 0x201c17e85b9115a)) (q (w 0x1dbc42b82f107e2 0x11ac237846106aa 0x86410e873b0f06 0x95402d87890f1a) (w 0x1cee3bf82a90f1e 0x13c0de802f1401 0x1a94303865901de 0x1a4437a847f0cc6)))) (q (q (q (w 0x1cd4331c05b0cce 0x1cd63c4878d0846 0xb4c0b681df0a25 0x1a9419d833d05fa) (w 0x199c1788695133a 0x11bc23083550ede 0xfc43b387350f06 0x1c7427783a907f2)) (q (w 0x97c39d84550e1e 0x95402d87890f1a 0x1a563bf82a90f1e 0xd6439ac0310c5d) (w 0x3bc057873f0c56 0x16c275870f0c7a 0x22b650488068e77 0x6b428585290f15))) (q (q (w 0x266401882dd0722 0xa44317818d13a2 0x9543c285ad05f2 0x3bc05780c90efa) (w 0x1a4a018c05b0c7a 0xc43cf83370206 0x1f3441686ab0176 0x103c21240318b6e)) (q (w 0x288c4eb87828207 0xfd445680310ede 0x8743b3873b07e2 0x1f3435f82230432) (w 0x1c0c38384550fd6 0x1a54275870f0e0a 0x1df406c82a90f1e 0xc3c6877f0f0a))))) (q (q (q (q (w 0x28e2018c05b0f12 0xee42ed40d985ba 0x8241d1854d0afa 0x21742fa84cd09a6) (w 0x16ec51b80d90ada 0xcda06cc78d0b4a 0x25ec15c86070d4a 0x11cc1cd88070553)) (q (w 0x86410e8767075a 0x16c3bf81b30446 0xebc33143ad88be 0x115436289b1072a) (w 0x1e243c684df075a 0x12bc3bf830100b6 0x262c30243ad8952 0xd4c347863d0d96))) (q (q (w 0x13c439f870f06b2 0x18d44c0440f80b6 0x288c3c183550e86 0x201c154876f05e2) (w 0x88c10c821d0ece 0xaa61cd805b0f12 0x1a943d5865912fd 0xe6c154833b0d42)) (q (w 0x12a41d6840f07ea 0xa743c4878d095e 0x1dfc18081b304e2 0x21641aa87828553) (w 0x18f44c043ad90ae 0x22b41cd869d0eca 0x1e0a285c21d0432 0x142c23084650e2e)))) (q (q (q (w 0x1e3c3c682230ece 0x19644d3450b81b2 0x1a84352875b0f56 0x142c22a833b0eca) (w 0x117c1d683a907e2 0x1dfc180805b0f12 0xa7406c878f0552 0x1a5a1d6c1b304e2)) (q (w 0x8743fb85b90216 0xcdc4c588df0432 0x1a3c31e84550f9a 0x13ac38787030d56) (w 0x1e3c18082a9075a 0xc4138829d01b2 0x1e140d9825f00b6 0x17ba001c0030efe))) (q (q (w 0xe8a018c33b0ff2 0x178206cc49f0916 0x234413d410b8b7e 0x14e2154c7ab0f9a) (w 0x250449088c1035a 0x1dba1d6c2550526 0x14e222ac47514ae 0x6cc18e85f90aca)) (q (w 0x25d2285c78f094a 0x1c7c0de46058622 0x15943c581951036 0xc742fc46638ab2) (w 0x142e28580028d27 0x1a5631c86c10729 0xb8c0ae849b137d 0x143c2bf85d28d3b)))))) (q (q (q (q (q (w 0x1e840ec81d503ae 0x13b439347178f5e 0x55c3b3881b07f2 0x15642b283490f16) (w 0xc7430285f905c2 0x1e2410b845509ae 0x6cc1d6877d0b4a 0x8bc188896888ab)) (q (w 0x135c34944ed8476 0x16c3c484550cc6 0xeb60d983ad0efa 0xb9451b83110785) (w 0x1e3c28583ad0f1a 0x26fa1d6c0030f0a 0x1dbc20c82e302a6 0x117c23684750f06))) (q (q (w 0xe6c38b866a8787 0xd4c3828305060e 0x16c39f84f1081e 0x1f344d7822688ab) (w 0x1af435d868f0e2e 0xd641c8450b8d8a 0x33c22188a706d2 0x89a302c0c90196)) (q (w 0x18cc38b87ab13c6 0x6ea331c0ef0c6a 0x14040ca8511118e 0xd641c883790d27) (w 0x32c06788a702e6 0x1ab433b850b0cc6 0xfe41fa86cb0736 0x1c3a22ac05b08aa)))) (q (q (q (w 0x16c278840f10c6 0xc14183866a8a17 0x18042e6897f0a7e 0x18cc31c87af0f56) (w 0x28f2331c5b10c6a 0x26fc006800b0912 0x106417180b30d3a 0x25ec3c1876f1432)) (q (w 0x198c46f80ef1302 0x1d9c1cd824502ae 0x115428583f907ea 0x12bc25488ab0786) (w 0xc196878504be 0x11561d6805b0f12 0x1dbc331c2e313c1 0x59c364467788ea))) (q (q (w 0x3bc064826f051a 0x1c3c15a863d0cbe 0xa4c33b84eb10ca 0x1d9a33bc5ad04aa) (w 0xb8c4df83f902ba 0x1e0c3b7841910b2 0x1b2622f846d08ea 0x14fc102830504ed)) (q (w 0x17342f487990196 0x1ebc3e688df01de 0x1c14381863d0cbe 0x1df436484eb0e1e) (w 0x1e142d884550cee 0xeb402d87890006 0x9f4127880684ef 0x1b040de8605043e))))) (q (q (q (q (w 0x18cc31c87ab0c02 0x11cc365839b12f6 0x55c0c6876f0ece 0x15bc1a4821502a6) (w 0xe8c0fb822f012a 0x16fc2de830f03a2 0x15342a7858d0b2e 0x16c22f85e30bbe)) (q (w 0x1ab446f837888ab 0x1b2c31e882d1036 0xd4c38787030bce 0x18ac39f84f1081e) (w 0x115425484af00b6 0xeb425784a91156 0x9dc3c682e5094a 0x103e3c487850006))) (q (q (w 0xe8c21d84990895 0x16f429c85670a5a 0x178c2be858d0b2e 0xd24187854f0bba) (w 0xfbc1fc876702ae 0x6cc26e8217081e 0x9dc3c682e50f0a 0x1e22207c4a50006)) (q (w 0x142e25484af0a16 0x26a42a787650e21 0x55c1a482f9061e 0xfd43b3839b048a) (w 0x103c28583ef07f2 0x12bc25488ab08aa 0xeb43c48785094a 0xc13b878d05ca)))) (q (q (q (w 0x11940a9876e875b 0x265418784550692 0x16f42a683a30796 0x178c2a781d1045e) (w 0x1e1422f85df0b7e 0x11560ca81ba881f 0x16a4136878b02ce 0xda43c189b70b26)) (q (w 0x197c35f83931362 0x13a438787070c7a 0x2fc3b744e980b6 0x127c296c7830a17) (w 0x14e42b383a30932 0x17742f1857d0b7a 0x55c1a4830f0a9e 0xfbc1fc8767048a))) (q (q (w 0x27e43be840f09d2 0x9dc3c682e5075a 0xc3c287890366 0x9de3d6827e8007) (w 0xeb612281570691 0x10644df869d1391 0x1b4054440f85c6 0x28f404684010016)) (q (w 0x26fc207869d0912 0x91405982e30832 0x12841dc80a8881f 0x45408f8459024e) (w 0xf0c32089cb00da 0xb8c3c484dd0b8e 0xf0e41183a2824f 0x2904093878d10e6))))))))) (q (q (q (q (q (q (q (q (w 0x103c12282e30b52 0x49c2c9826c88b3 0x291c187412785c6 0x59c093878d0692) (w 0xb8c22c878b0d26 0x103c3c18355048a 0x4b408a41278f12 0x265403a84070152)) (q (w 0x914171805b024e 0x1dbc3bf88ab0ece 0x4f40a1814d0296 0xd9a001c7850006) (w 0x49e214842b077a 0x212437440098012 0x11662df85dc881f 0x25e2274c9830f31))) (q (q (w 0x28dc4c7885d0422 0xb742a785dc8bcf 0x1f9c212460583a2 0x19de2d888648c83) (w 0x10ac1d183bd0851 0x9e434787288d3b 0x1b2619589748d5b 0x2232388c2ed1186)) (q (w 0xcda38bc4750592 0x12a4348471f912a 0x12a4365473b895e 0x200c32a47ad895e) (w 0x21263b285ee8fcf 0x1fa23f7c7ef09d5 0x196c077488d81ca 0x13aa44ac1bd0cb7)))) (q (q (q (w 0x11d427548c788da 0x8ec11781d091a3 0x248651b831091ab 0x25a606483690885) (w 0x1d0e3a182b50c25 0x9ea4b5c2310151 0xcf24bdc6a10f56 0xc0415447d78fae)) (q (w 0x234e30388d28553 0x17a24bfc1950971 0x17a23eec4eb0fba 0x95444649818b62) (w 0x263e03a811e9307 0x1f224ccc4631209 0x2a23e4c54d0932 0x17d24cec2310116))) (q (q (w 0x24fa4cfc56d0656 0x230c134493f864a 0x269e04380a29347 0xde2342c6850375) (w 0x15c50f43798d72 0x26a61c580ee8d73 0x26ae1a9853d0a19 0x13ba1dfc3bf06cd)) (q (w 0x66413c49b793ee 0x66c13e49bd85fe 0x19a4332860b0ea2 0xf441e685249383) (w 0x1cc42b149b7936e 0x2ac00d80a88ac7 0x275e110833c93a3 0x173a4eec4cd0875))))) (q (q (q (q (w 0x1cac2a149e58586 0x13ba4f7c6090e57 0x20a4f8c14b07f2 0x6e05480ab0036) (w 0x176a500c5a70c6d 0x15e42ed4a098a8e 0x168c2b284ec9423 0x28562c0843489db)) (q (w 0x1f6e27587db0869 0x4c250fc54f0bc5 0xc441a34a238116 0x16043ed4a29924e) (w 0x1ec42ea4a2d90ca 0x28e603980ac8f63 0x255a496c92d0f21 0xdbc21c49578422))) (q (q (w 0x21e643c84ea9477 0x291e21c87e30a49 0x224a527c7e30a51 0xc842fc85f712ae) (w 0x295e117834494ab 0x245240ac4451029 0x6c248ac7a7105a 0x123c2f14a5d840e)) (q (w 0xe5435f875e94c3 0x246e48d85ea94c7 0x4a60928129022d 0x129c532c4130fb5) (w 0x279c19e4a6788c6 0x10da534c2c713cf 0xa644004a6b81a6 0x1a2c39285289003)))) (q (q (q (w 0x29be0a184f094db 0x9bc13482591435 0xc0430c4a1b885a 0x15b42fc4a71895a) (w 0x29d620484fa94e7 0x4e2512c5a31449 0x168c4a44a77812a 0x15ac26385f89293)) (q (w 0x29ee1fc873e94f3 0x10b253ec2eb0bc5 0xd8c2164a7f8a32 0x29de2648a769503) (w 0x17e2541c4cb0bf1 0x267a542c56b09b2 0xef42154a878b76 0x28d42144a898852))) (q (q (w 0x2a2e4bd8336946b 0x1fda546c2230675 0x58427d4a8f8b62 0x2a4e0ac84fc9523) (w 0x10fa3e5c0e30f95 0x110a54ac43b007e 0x100c27f4a9781c6 0x2a6e02b80ee9533)) (q (w 0x2a521bec37d0885 0x178a54ec58d0b2e 0x50419b43bb8776 0x5841718118953f) (w 0x2a8e26584fa9543 0x13d2552c2e51001 0x151c22c4aa78986 0x2aa6104857c88b3)))))) (q (q (q (q (q (w 0x9ea418c4bb1061 0x132c5494aab8602 0x2a5620f8a949527 0x17ba424c68f1091) (w 0x16ec4a24aad8fbe 0x2ac603a80ac955f 0xbc44024ab3880e 0x2ade0d98538956b)) (q (w 0x10ea55cc147066d 0x107c44f4abb870e 0x10fe20f843e913f 0x282255ec5ad0521) (w 0x169c46d4abf8b76 0x98613086c691b7 0xcd2560c1a70519 0x1d1a561c2f9042e))) (q (q (w 0xca414847478b4e 0xa541344ac58b4e 0x2b261618336958f 0x230c417c323105d) (w 0x8c4565c1d11126 0x8a43ff4acd847a 0x2b3e2d582888fff 0x25841b781b70721)) (q (w 0xecc227839a836f 0xc14183880695a3 0x14a4100819c95a7 0x16c43ee419d8a4a) (w 0xb7c0854ad588da 0x1074308410b83a2 0x120c20f88308c23 0x3fe15880fe9063)))) (q (q (q (w 0x9ea158c3211401 0x1e9c3d580d30f86 0x7c415681d09403 0x277256bc5df0bb6) (w 0x1ce24eec5a5083e 0xb2c2e847398cd6 0x15562aa851a95b3 0xb2c13281dd0ba9)) (q (w 0x20e256dc7af103e 0x10e241cc301095a 0x1f8e1b789610fc6 0x2b7623a82c910c9) (w 0x24fa56fc325050d 0x1fcc21a493f8b56 0x2b862a687f48fe7 0x18da571c59f04d5))) (q (q (w 0x2b9e2b28ae58b46 0xc04574c6890bd5 0x17f42cb844295d7 0x16c425685e895db) (w 0x2bc61fc84f095df 0x28a449389171181 0x28a612d8288922f 0x13fa579c5970859)) (q (w 0x16044374af587ba 0xaca57bca13079a 0x124c1dd4af984b6 0x1064222896e8777) (w 0x2bee175882292df 0x1b424f6c24513d9 0x11dc38a46d18b76 0x2536149894c8e2b))))) (q (q (q (q (w 0x21b238bc1470e2d 0x169c52a486d83aa 0x28f60a88a3c94ab 0x18e031800700c9) (w 0x1e72004c41d0011 0x16942f3406588ee 0x1184235839a8bcf 0x1e7605d89ac88c3)) (q (w 0x29fa4d6c4971569 0x177c2f18a050b2e 0x62a53fc2f1093a 0x10b413480250382) (w 0x178c2cb859903da 0x12741788819140a 0x2bc4f986828383 0x6e413281fb0542))) (q (q (w 0x197c30d887704fa 0x7b60ca82490d1e 0x7b40dc81d704c9 0x654124865f0c36) (w 0x8143f381b883db 0x1f9e40d819513ea 0x5c4f980af0c15 0x1e843d5851104fa)) (q (w 0x140412486570caa 0x7b240dc19502e2 0xe2428841ed801e 0x7b60dd81ed0e3a) (w 0x65429486691036 0x5c412487e70a02 0x6540f685288713 0xc1c4f741ed8a02)))) (q (q (q (w 0x17343cc81df0542 0x1b9c37687af0ec6 0xd441aa80d30f36 0x183c281873c8fcf) (w 0xdc41b780d504ea 0x1f3421984350f32 0x1f9c2e842758f4e 0xd541ab82750e9a)) (q (w 0x77c39c4275881a 0xdac1b782a1060e 0x1e642f485cd0ba2 0x1e9c3e687550866) (w 0x9d421286d90dc2 0x21c42124275881a 0x1cf620683550a07 0x1f9e0cb80490375))) (q (q (w 0x206e2fd8155023d 0x1b0438c81b70a21 0x229436c86df105a 0x10da38cc501081a) (w 0x21c61b78415019a 0x1e6a4f9c44709f1 0x19cc11247bd8f7a 0xa841518278956b)) (q (w 0x22f645e85268547 0x145e012851706cd 0x1404292c36f0a49 0x153c17785e295fb) (w 0x2c06066843495ff 0x12de33686fb096d 0x109237dc36f086d 0x1ebc3f58477116a))))))) (q (q (q (q (q (q (w 0x174400b8a489607 0x29263d787eb084a 0x1f8a582c1d502f5 0x2bd427c47e38192) (w 0x100c24a84fa95eb 0x2b1e12a8ac6960f 0x275a584c2c70ba1 0x25ec19a49d78292)) (q (w 0x10f24bdc3010492 0x4ca585c033006e 0x12cc4034b0d82b2 0x166c2164b0f8962) (w 0x13bc1d484ea9623 0x2c4e1f888068753 0x1d9258ac6790ded 0xbec52940f181e2))) (q (q (w 0xe3258bc337067a 0x234258cc3f106d6 0x2ba443b48d1828e 0x2ba60cc855d060e) (w 0x47608e8121023d 0x47a090c5990bb5 0x11f258dc1f303e2 0xd2237ac6670dea)) (q (w 0xc2a0f3c1f103ce 0x129c36541c98392 0x7f42b0430b8956 0x2c7e19085fc963b) (w 0x2b02590c35110c1 0x63447f4ac18b56 0x924069827a91ff 0x2c960b881be9647)))) (q (q (q (w 0x9d254bc381152d 0x21da13ac5b1095a 0x77c1c44b27832a 0x9245938265060a) (w 0x195441687ab103e 0x5c432b87a10a1e 0xd5438c43898a02 0x2ca602d81be8e33)) (q (w 0x992595c3890371 0x5c412481bf0cfa 0x2cb62d185f48cfb 0x2cbe13e858914d5) (w 0x10e2598c4150d8d 0x13ea599c4ad14e2 0x540bc4b358922 0x76c0ef850e802b))) (q (q (w 0x4be097811883b7 0x19aa59bc205100d 0xcd259cc2b70582 0x5c459547f18fe2) (w 0x16c25c4b2b832a 0xdbc4964b3b829a 0x2cf60a6833a925b 0x248e2d383291245)) (q (w 0x24b259fc19504f1 0xcf2496c7a7105a 0x1b3c2f7426384c6 0x34c1808a710f86) (w 0x1e9c37d4b41895a 0x67430586529687 0x1f0c291885e833b 0x2d042568a711666))))) (q (q (q (q (w 0x1c9a329c0d30602 0x161429246c38d86 0x1d7c42887230f22 0x1092292c4ad15de) (w 0x23141c64aef881a 0x1fbc19e450d8a1a 0x18643e186ce8fdf 0xc040698a8f0c33)) (q (w 0x1b7636e88a48d9f 0x65434247c38b9a 0x2c9c342c17100b6 0x2c9e0b88264918b) (w 0x6fa4bfc30112fd 0xe1a599c33d1096 0x1d443324b418076 0x218605b8860968b))) (q (q (w 0x9e25a3c24b04c9 0x156c2f44b49849e 0xda45074b4b895e 0x21b64368682969b) (w 0xd54081c4670205 0x104c2588432969f 0x8740df4b5186de 0x1b541fd4b5382da)) (q (w 0x97406d88fa87f7 0xebc27846d5883a 0x13c25aac3f5072a 0x2d5e1fa83531416) (w 0x894028804b0ce5 0x2d6602d83948ce7 0x2d6e3328193114d 0x2d7606680d10c1d)))) (q (q (q (w 0x2362564c14d1591 0x11ac27848d988ea 0xb40158b2e96bf 0x1984327402b81a6) (w 0xbf4334402d833e 0x25c09c419f8606 0x2cbe2068b028c9f 0x47a5b0c49714f9)) (q (w 0x10242be4b638046 0x2d9e2bf852696cb 0x21da5b4c3ab0ba9 0x149a5b5c335036a) (w 0x10da0ffc1ff040a 0x149e5ae860f06ee 0x282e1ad8a0b0849 0x12cc21983d71301))) (q (q (w 0x2dbe2658a7496db 0x159426583290bf1 0x2dce29f85ce96e3 0x6ec0df81f90341) (w 0x2dd618085ea8343 0x2c160dd8b050379 0x25d25bbc4cb13e5 0x2dca521ca4305ce)) (q (w 0xcac31b4b73858e 0x2dda31bc5a30ae2 0x93c3344b7782aa 0xc3418981d096f3) (w 0x28ba5bec28b16f7 0x28be2f18a050a76 0x146a510c00f1441 0x21c0214b7f8aa6)))))) (q (q (q (q (q (w 0x16e415085ec9703 0x2e162d382909707 0x2e1e23b84670d95 0xd225a3c2bd168d) (w 0x176428d4b8985d6 0x2e2e10180848bb3 0xe425c6c5651659 0x14aa026c371009a)) (q (w 0x7740df452b832a 0x262606a8988971f 0x4260848107066d 0x6e25c8c1df0a85) (w 0xa1a5c9c167042e 0xbfc3344b9581c2 0xb4630482d0972f 0x29d25cccad3096d))) (q (q (w 0x15b44604a7582b2 0xd1c16a87fe9737 0x22925cec31d0696 0xf3c1c64b9f8fd6) (w 0x249c4b64ba187aa 0x2e6c1a24ba38482 0x2e963e986fa9737 0x15fc22989f7096d)) (q (w 0xc3c3ff8342896f 0xb94490880c974f 0xd1c18687fe901b 0x1ffc386430d869a) (w 0xc3618682d912e2 0xb741a6c32b14e5 0x1ffe19581d08e1b 0x166412b88090bf9)))) (q (q (q (w 0x29ce2c182649013 0x2ea615b82c10cd1 0x10da539ca730ba1 0x14042884bab86e2) (w 0x2eb619585f88a23 0x1f4206bc0d71755 0x230c407470d8e1a 0x28a5d5c3270642)) (q (w 0x3dc0e84baf8116 0x47c08c80731763 0xc7c0e84bb385be 0x4f448b4bb5864a) (w 0xce64fa8338976f 0x9924fac4cb0e19 0x2b025dcc2c102ea 0xf341cd4ac184aa))) (q (q (w 0x13bc4c683a916ba 0x2eee25680eb0186 0x4645d3c0f7174d 0xf1411f8080977b) (w 0xc3c5de81150686 0x2ed441443c5974e 0xd5e1ab8b209053 0x36c590c0e10015)) (q (w 0x2e4061860e974f 0x2efe1028560977b 0x13ea0eec1dd04c9 0x22bc0e84bc187fa) (w 0x273419a4bc3976a 0x22160aa8884978b 0x2e8a5e3c8d50691 0x230c5634ba382b6))))) (q (q (q (q (w 0x2f2606d800a958f 0x5f43fe8bb50f29 0x2e9c4ad88c304de 0x5543bb895b8de2) (w 0x12b43c3850b094a 0xa240d18ac69797 0x9543c785a71756 0x1dc25d5c777158f)) (q (w 0x9544658a55017e 0x2f2c5d58769094a 0x1dc60aa895a8ed3 0x82c3ca88c3025d) (w 0x232c41488c2825f 0xe8c24a812f0ffa 0x1dc45d384c9097e 0x4be12a81550de2))) (q (q (w 0x1c1405782bb1491 0x231c3ed88650aba 0x11b42d8840d15aa 0x1e2c0a6833106ee) (w 0x1e1c3788ba71582 0x1da4413878d025e 0x10ca057c7770a16 0x1bb4385879b1776)) (q (w 0x2b1c285412f881a 0x2df2057c0af0eee 0x1ff43cb817d174e 0x142c12a82e304de) (w 0x77c168420b8efe 0x173415082050de3 0x11b43cc89810ba2 0x82c3bb47698b62)))) (q (q (q (w 0xa543bb40af815e 0x1d9a057c0af0417 0x1b74374429580ae 0x1da23b8c2c908f2) (w 0x1d8c2e88a8f020a 0x1f6c37386ed0f5e 0x1034256846d0f36 0x203c1e247698b62)) (q (w 0xe8a1e2c2e30f2e 0x13e458383fd090a 0x1b3c252879789fa 0x5542188423088e) (w 0x34c3b4480f8efa 0x2bc3be880f0f0e 0x1da43b8876e8ed3 0x54c1e24769881a))) (q (q (w 0x1e1a1e2c7690efe 0x1dbc23c8ba304ea 0x1df43b4877f078a 0x111c3cb4275815e) (w 0x10c421181550996 0x20ba3b4c78f078b 0x1da23b8c1d11126 0x12541d1476984ea)) (q (w 0x13fc26384bd101f 0x26a427848278f2e 0x20a6069814d14d6 0x1d9a417c14f15e1) (w 0x54c1a186b9047e 0x1dfc1718787063a 0x1af437387051052 0x10341aa87430c6a)))))))) (q (q (q (q (q (q (q (w 0x20a63c3846d0efa 0x20a2449ca4f14d5 0x9d43c780af0ed2 0xdbc25b888a8ed3) (w 0x17442d789490f16 0x14f437387210eaa 0x229448687430dc2 0x132c26e840d06aa)) (q (w 0x1dbc16484790f1e 0x1dfc3ea8b9c896f 0x9d43c784dd096e 0xce43c544b78ed2) (w 0x129c403853505fe 0x1d5458c88d1138a 0x1a8c35e87050e42 0x1d0c370853f0a7a))) (q (q (w 0x10341aa88a5121a 0x1e1c164814708f2 0x1df43b4876f096e 0x2e6c2fc4339815e) (w 0x2edc3ed84a50482 0x1e1c3b78479081a 0xce43bf80d3063a 0x9d43c78769096e)) (q (w 0xf0a13ac0af0efa 0xe8a19cc5bd0992 0xce44f943c38992 0x5543c682f1106e) (w 0x12de2648bc08673 0xce23a1c56f0af9 0x108c3c3850b092e 0xe8a19cc78d0862)))) (q (q (q (w 0x29c43cd476989a2 0x20643b74829895a 0xd3240cc45f08de 0x1f6c1788771094a) (w 0x103451b88190a16 0x1e3c41bc5bb029a 0x1df419c80d31052 0x2e9445243398f1a)) (q (w 0x1f54552488b881a 0x1d8c440495b8efe 0x1e6c3ed86ed1032 0x200425682f9027a) (w 0x2034120878f068a 0x1d9a400c2e5081a 0x20043bf480d8296 0xce4069878d12b6))) (q (q (w 0x9d6057877d04ea 0x9d613a85370f11 0x9ba19cc6dd0ba1 0x229c18546dd9186) (w 0x20665de839a9003 0x2c3a13ac2750eed 0x121440748818a7e 0x20964128424901f)) (q (w 0x1e5a4adc2010bd5 0x111c05f876f02aa 0x1bfc25284310846 0x1dfc3be80d30602) (w 0x1e1c05782750532 0x1e3c1e287868dff 0x3e41d143c58a16 0xf1637f83c49353))))) (q (q (q (q (w 0x103445287d301ad 0x30c05c830b114e 0x34c206846d0fb6 0x1d542e640d7829a) (w 0x2094370857f0617 0xd6e29e835b084a 0x1df414c80d70efd 0xf14236835b015e)) (q (w 0x35e20682750f12 0x1e3c06b88370f19 0xa643bf83c51052 0x2bc13a877d01a6) (w 0x35e46980ee815f 0x2ba13ac5730bf9 0x1ea453540af8a6e 0xf1634a80ee86b7))) (q (q (w 0x15ce42e821115ad 0x1dda34ac6c912f1 0x131c1d140af815e 0x13643b446c9897a) (w 0x1da61818bc48dff 0x1ea62598375148d 0x2a3e9c1490ecd 0x21f43cd482581ea)) (q (w 0x2562414c4ad0dd2 0xc8c45748379236 0x234e1fe83a290fb 0x2bd425f84030745) (w 0xa4227fc4ff09f2 0x203c54c491b864a 0x1e5c25f84c90746 0x256607c81168f2f)))) (q (q (q (w 0xe8a4bcc9a90269 0x1a0a4d4c4830926 0x2aaa4e2c2fb05fe 0xe142984a478492) (w 0x29262a781d0870b 0x2ba527c2fb172d 0x20b40f64a55818a 0x2b0601081149533)) (q (w 0x2a624a5c3f91295 0x143c38e87130cbe 0x22c254cc50102e2 0x83c14348b18296) (w 0x2bc6258839a958f 0x177a57ac54f0621 0x2bd43fa4b978b2a 0x2440e84af595ce))) (q (q (w 0x2e7622b83a29737 0xd225d1c5330f15 0xba41874ba592e2 0x15c62b88ae49757) (w 0x15c2572ca550ee5 0xc464b882e90622 0x1dc22b8c9ed0ecd 0x54c1a481e7045e)) (q (w 0x79e3fa850b063a 0x1dda3b8c30f178d 0x117c51749ed818a 0xd543f587a1114a) (w 0x129427e8786945f 0x1e6c09e83ef09c6 0x1af437380ef1362 0x111c2068a2f0c6a)))))) (q (q (q (q (q (w 0x34c02d84310846 0x34c30b8ba28f37 0x13f424188d28c2f 0x1e1c3ea83bb09f2) (w 0x1e2430b84a5095a 0x10c421184470f36 0x23521ddc9ed05ca 0x27843be461788b2)) (q (w 0x2b944f682e50776 0x27b417281e68777 0x79e3bf83bb0f1e 0x7421ddc48b0bbd) (w 0x8c448c479b8646 0x3e403e83a29233 0x23124f0c119023e 0x15b415848c58602))) (q (q (w 0x235a179c2df05e6 0xc0442383370ff2 0x15ac5ce85f691af 0x153c2a682b10642) (w 0x169c2dd87f50bbe 0x1d1e37f87468feb 0x24aa3b6c1410ed9 0x28be2f685e905fa)) (q (w 0x4e23ffc3230ffd 0x2ed434f4ae5976a 0x2e760fb88068d3f 0xb7a5dbc04901dd) (w 0x204a5ddc5df0c6e 0x6b448d48138b5e 0x2f160b482649237 0xe1248dc5ab1235)))) (q (q (q (w 0x84e04a80910426 0x2dba4d0c0231341 0x135c2f34b6f82b2 0x2c7e2d38b1e8bcf) (w 0x2022186c2970619 0x83410948098b26 0x290e18e8a428427 0xefa0f6c17103d9)) (q (w 0x10b428c8a1b000e 0x9a42cc85e10b3e 0x1466178826f093a 0x18120e0ca7f0381) (w 0x16fc52445e18646 0xb7c302c5df0bc6 0x20b430081ec9437 0x29260368ba683db))) (q (q (w 0x29fe2c685990521 0x286a1e1c4bf0785 0x1e445d14bcb869a 0x253c5e14791881a) (w 0x2944158494f976a 0x2b9a158ca370fea 0x17862dd86370bc2 0x226231bc83f0c65)) (q (w 0x1fd606988930b0e 0x35e02a814901ad 0x1a5a41fc45f0e79 0xcdc10c821d1706) (w 0x296a34bc14d167a 0x117c31e811f1162 0x224e21a87db0dde 0x3444538b530cc9))))) (q (q (q (q (w 0x1e242fd889301da 0x11822fdc773029a 0x13bc2758b5d07e2 0x1e9c31e870301de) (w 0x17ec02d87910dde 0x273c34b82fd0606 0x1aa432e876305e2 0x2fc05c812f0eee)) (q (w 0x142c06180c5029a 0x12b43b9840d0b8e 0x1e1c3c781e7065a 0x2b2c37f8bac83cf) (w 0x208c3e880d90ad6 0x17ee4f682f1146e 0x9d626c832b04e9 0x1e2a2fdc5fb03cd))) (q (q (w 0x1dbc23785e10e32 0x79c4f687890bf6 0x2e4c2be45e18ee6 0xef41dc86550bb2) (w 0x17e425286ff125a 0x654543832b0b1e 0xb742b685330f16 0x151c4a28a090efa)) (q (w 0x1dcc2f085bb0562 0x79e3c381e713da 0x125c178881b1409 0x142c4f681e7077b) (w 0x5541e184fa8bb3 0x17ee4d687768bc3 0x79c34bc50b018a 0xac07741e78bb2)))) (q (q (q (w 0x1a943d587a70c0e 0x21244de402b8d42 0x79a2ecc3010aba 0x266c0e841e794aa) (w 0x2ed4148479185ba 0x17a4509884e9037 0x1c3c3b283a90f3e 0x107447d48498b02)) (q (w 0x224e0cf8336909f 0x2072458c5bb1775 0x127453e48fb883a 0xd241168744925b) (w 0x266e1eb8b368e8b 0x4e24d6c93f05bd 0x27b626489cf811a 0x12b421a84131091))) (q (q (w 0x295624c83a294a3 0x8240e84a5b890e 0x123c24b876a8413 0xe8c25f89f2950f) (w 0x191615c864493e7 0xd9a40bc359102d 0x86c59e43b7876e 0x14c42ce8ace966f)) (q (w 0x1e7c1b4855905f2 0x1f3421a84390fe6 0x22c2567c5ab0f4e 0x1a3c46448b1893a) (w 0x2e0e16c88d49193 0x6fa188c31115e9 0x15e40904af58446 0x2e4e1af83a28af3))))))) (q (q (q (q (q (q (w 0x12dc2ce80e10709 0x16ac0aa893f0d3e 0x286c2b481ad0396 0x1dbc24784310efa) (w 0x14d43c380bd053e 0x208c09089ac870b 0xa7c25b89f30a9a 0x1dac54381550a6a)) (q (w 0x10c41c2877b0f02 0x10a21c2c0bd03ce 0x286c49f859f0892 0xa7c3be876f093a) (w 0x137405e84310a6a 0xe160f38783070a 0x1fcc36b83d70e65 0xdc43d143d78872))) (q (q (w 0x2dec3a246d78096 0xbac08f8b1b0f4a 0x1ccc0b084488e67 0x177c2cb842d103a) (w 0x1dbc175849d125a 0x79c218877d0f06 0x2eda1c2c385017a 0x34436b473381a2)) (q (w 0x10d4102879e8daf 0x1dda1ebc3d70fe6 0x106c36d4385870a 0x20e23a2c49d0b7a) (w 0x234c2f0476b81a6 0x1dee2ef88230b7a 0x1e240b88265056a 0x1e1c29a87730a66)))) (q (q (q (w 0x207c37687650ed6 0x291c343868d0d1e 0x1e0c3b7877f093a 0x34c0f38249017a) (w 0x2d8a1c2c3850eee 0x10a422483bf02c2 0x20142ef8597085a 0x1dbc175849d125a)) (q (w 0x79c21880bd0f06 0x6fa1c2c777070a 0x1f341eb426384c6 0x52454d43d78f4e) (w 0xf5c31980ee8ed7 0xcdc17e8a528f03 0xbcc41147a5867a 0x1e3c458876e8fe7))) (q (q (w 0x79c3c180bd070a 0x1aac32f82629047 0x134426c8a5484c7 0x2b9c4a4899f15ae) (w 0x79c3ba85a30b76 0xe1641183850ef2 0xd9c011801f0149 0x12c420984348eeb)) (q (w 0x1de60a88bb2886b 0xea4277898713fd 0xc1c0c788769047 0x17bc49b84329073) (w 0x21c05244338f3e 0x1b3648586cc814b 0x178c2df854f0ee1 0x1fc459347718bbe))))) (q (q (q (q (w 0x121c20d84268f3f 0x1fc605e876e890f 0x54c3b848b185d6 0x24b63f8890b893a) (w 0x24de12082990689 0x296c0e883231509 0x28dc37f870d069a 0x6343f143238f92)) (q (w 0xe4a3f1c2890516 0x161453648cd919a 0x1fd42c4889904fa 0xf9e1f3857c8feb) (w 0x1d0a44cc3fd1782 0xb6616c897111aa 0xd3225ec4bd1291 0x1f543b8474389b2))) (q (q (w 0x6d41d84771865a 0x12c41998587049e 0x2804354827b0966 0x18cc31d87a10f56) (w 0x16c07782770c6a 0x18120dac30101a6 0xbac485433392e2 0x181618e8a848763)) (q (w 0x1fd2485c13f1535 0x6541b787f581a6 0x267e569827a927f 0xb624d6caff0f21) (w 0xec09c42d987fa 0x2a143a1879a93e7 0x72c118801a8e87 0x2c5c0fb86448f37)))) (q (q (q (w 0x11943488aff0f22 0x13ac1d483f108be 0x2c5a3c8c14709de 0x11cc27849ff8c8a) (w 0x86419d4a5587ea 0x27fe4ff82ff14db 0x6fa543c05915e9 0x14c289839513aa)) (q (w 0xd4c026860b02e6 0xc0c53645138d22 0x2a40f7801a93ab 0x2b5e11881d094db) (w 0x13ba573cb1508fd 0x2bd63e687a715ee 0xcf23cdc08b0f35 0xd9a57bc2c5043a))) (q (q (w 0x2efc2f44b1580da 0x1abe2ff86ae96c7 0x258433682010ac5 0x4c1ae456395fa) (w 0x183a009c393071a 0x22ca336c0c1016e 0x34c52348b386de 0x2eb63ce864492c3)) (q (w 0xa423a7c41b0e9d 0x265c37d4bb381c2 0x105620a8b00932f 0x6761b788710339) (w 0x26b20d7c1af1765 0xd8c28d4b01839e 0x1f243a34bb3830a 0x1dfc458892c8e8f)))))) (q (q (q (q (q (w 0x1e9c416819c9163 0x13bc02580510e06 0x8920cec36f10b6 0x12743e2492d93b2) (w 0x1241bb87a28f8b 0x29c450a49d981a2 0x194e25680d30ca6 0x14e250ac2fd100d)) (q (w 0x2ec3c04a71870a 0x1df402d814301a6 0xc443c784ad13f2 0x7043b787730a3a) (w 0xcdc40987f68623 0x1c3c38186ab0f9a 0xe2c5a947f78602 0x1f3432c886f115a))) (q (q (w 0x1aac42483f10f4e 0x13bc1d486a10d4a 0x7dc3fb8791130e 0xe2e2568147135a) (w 0x3544ff875b0a25 0x197c3d087cd0d7e 0x1c0c38387c10d56 0x13ac1e5870f0e0a)) (q (w 0xc041c5845f14b6 0x7043b781470b8e 0x296c4d640d5895a 0x29421c5c5670ad2) (w 0x3bc319863d0f4e 0x19140cf88888a27 0x197c4ea879d16a6 0x117c275870f0d56)))) (q (q (q (w 0x324068891b135a 0x1df412a805b0a26 0x51c3c784ad01aa 0x1474188877f0646) (w 0x7043b787730f12 0x3563c3853914e2 0x294c0cf824b111d 0x29d44b1424b843a)) (q (w 0x1e0435484a5067a 0x2e9c077800d0c76 0x147412a891b0192 0x6d43be431180b6) (w 0x7dc3b987890622 0x1dfc0a0848f135a 0xc8c3c781c10ede 0x15ec10a41b5870a))) (q (q (w 0x163410981ad176a 0x24f42ef8b97053a 0x10c40da82b514c2 0xe144d68aff0716) (w 0x6d606a848f0a72 0xe140da82e50ee1 0x35424784dd0a72 0x16e418285ec81ab)) (q (w 0x1064222843a836b 0xc8e4ab857c8623 0x21921c5c0e51205 0x144e0a18475059a) (w 0x13ba2bdc18f16b5 0x1d4413e4771829e 0x92405b80c10af6 0xc1c0cc88368f03))))) (q (q (q (q (w 0x16342c982b28f23 0x24c4497896c8567 0x120c50847c1924e 0x1fde24184f50b7a) (w 0x287a409c0410521 0x1d2c5d242e985d2 0x15e455e48378116 0x39409c8837012e)) (q (w 0x20c41d080fd062a 0x56c25d848309f6 0x282429c45798f0a 0x16f42418811070a) (w 0x1dca241c1b30af2 0x120e0ad8483061a 0x78e538829303c5 0x151c16c4579861a))) (q (q (w 0x28242bc89a9128a 0x22645c942d98af2 0x175c49c842d0682 0x16642c6848312e2) (w 0x123c4028597091e 0xc340f182d90f06 0x25bc3c241e382b6 0x23ac0fc81be85b3)) (q (w 0x1e0a186c17100b6 0x27f20f1c1e305b2 0xf8c2be42d986aa 0x3144fc87768683) (w 0xf6c1d141e383c6 0x15e625d87f68907 0x1d3a2ebc05b1499 0x3c077474f8912)))) (q (q (q (w 0x66c1bb87f4801f 0x5de0bb850e86ef 0x53410e82c71665 0xb1c15d8b0e8fef) (w 0x20de1658bc49063 0xe6a07dc0fb05ed 0xfe442d42f788c6 0x1bec22885629093)) (q (w 0x1e843d3882d1356 0x233431a8633079e 0xdbc28087a301de 0x21be0a4890688a3) (w 0x12d237ac3b30de9 0x22662ad87d98fb2 0x2bb21eac3d5100d 0x4e42d283e507d6))) (q (q (w 0x249e122834287d7 0x28ca497c3db070d 0x7b43404939860a 0x2dc34141ed8cf6) (w 0x255e2618902927b 0x13e24b1c3b909f1 0x39456244f98902 0x2056248881492db)) (q (w 0x293a4fcc0e5129d 0xb0c5454a11858e 0x30c3054a338492 0x11142134a4d8172) (w 0x29c6039811494a3 0x2c6c28d81e91251 0x24a6248842c83d3 0xb3c10f8b8f0b9d)))))))))) (q (q (q (q (q (w 0x259401e894095db 0x180a57fc2550526 0x2c8c0024603816e 0x145c21540059312) (w 0x1ebc53945179512 0x1ebc4788b2694e7 0x53c48348f1903e 0x29ce40f8a72920f)) (q (w 0x19063f587a10c81 0x2a261fa847109e1 0x10ba470c19511c1 0xf7c0514b23804a) (w 0x223a1efc15d015a 0x23f4483488f8586 0xfc447948fd87f2 0x18dc07748f38956))) (q (q (w 0x2df20cdc04b0336 0x16c22a48839106 0x12c01780ee88ab 0x16c32d88ea920f) (w 0x272624d89c88cb7 0x247e2d4837b123d 0x722599c2bd0af5 0xabc08f41c983f6)) (q (w 0x1d2446a42af822e 0xe9e1d3835c8e93 0x2d6e16481450679 0x2e4a21fc4bb087d) (w 0x12242144b8f899e 0x9240f68b26974b 0xe741d084a283db 0x19de25686768947)))) (q (q (q (w 0x1c6a2ebc5d709dd 0x101c4ce4b278e16 0x2eee06483c4976f 0x1c8e34787231179) (w 0xd221c5c5ad0715 0x93c2bd48bd85ae 0x2f1626b8a42977f 0x237c06781930c6d)) (q (w 0xc1c16846378b12 0x1c8c3af42d1860a 0x1e62391c5eb0eca 0x3e409b46198c32) (w 0x24c411782d6979b 0x18625e7c8a302a6 0x185a5e8c4ad01a6 0x45230bc22f12e2))) (q (q (w 0x2a541c3497181ee 0x16b422149dd93ba 0x12c4534a9581ca 0x54c09a405180a2) (w 0xc041684bd381ca 0x2f5603d83c885a3 0x15ac26985a510b9 0x17b65b185ec90bb)) (q (w 0x139a4fcc15113f1 0x10925b1c4af07e2 0x2d92208c0c30822 0x56427b4425848a) (w 0x1b6e24486da96cb 0x25625ebc7510d95 0x52c54d49598912 0x2f663d688229537))))) (w 0x22ea5edc0870151 0x8b6116874b05ae 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1026920227353051177),(2,767549121592844646420557381636),(4,125358822826131),(7,153933775552517),(9,99143871148965503710101574),(10,1315079681447624741),(13,515044718053547161499015979150),(21,11843201538727830798343),(22,30829748429675369062522886),(24,38387453479834795660148768),(38,1477228511097069575),(39,1333121018260430853),(40,26642366473),(49,11275468937),(50,14021056788617746849869),(75,113260906021007),(82,7674566190327542120583),(87,92914571714612),(88,1270064574820999191),(89,118209647976595),(106,1139536064345866327),(107,2398355979150169391121),(108,139103053660317),(111,118209782145156),(120,1724914395572043808),(125,76169411036720840517574803),(127,981889732597473426),(129,1531292598890307652),(132,1441203012411834397),(133,9335115471767049961629),(142,1004423675800428684),(144,139104060407987),(147,1026939476592181380),(148,1004423673720004748),(151,15827878425728094232661),(187,13134568224772871004165),(205,3800277004653611368455),(206,2089330854743741493598213663686688),(207,1819524072808636460),(208,732949363068065805943653335046),(215,9076838520244908998791),(218,1720444882952609847),(219,886464203846024866999950450725),(224,139102516584605),(228,4648863265240792834092),(237,1603336999258267693),(238,11363685274753373192237),(240,126034501461787381667758092),(241,139103321989303),(243,16979255381),(244,69219342092158518741434525),(246,3800484175735572308009),(255,1612345298024652847),(260,105015844151468),(261,101717107875892),(265,9076838540038198648975),(278,66498041319242162007842956),(293,8194407936292511754608804169547808),(297,19042574141505591390339090),(304,15385134050509878370341),(305,130868618288730361685082120),(314,1148555360443424943),(315,2287643984012358369288),(320,15975159621249294188566),(323,855785096552431766),(327,2892057),(330,1179657),(337,1396149423549374502),(339,1148539963723669685),(340,15237582613718174720022),(341,126035017979635242799349786),(343,623988277804270929959900651660),(344,140204712583349),(345,1112493574183149725),(360,38385719337267581029810204),(363,106115557081245),(364,1603340847884836949),(366,139100905971886),(367,139100905914525),(372,139102986444973),(377,1148557005885464733),(379,15053106167432971141196),(389,1927609368179474524),(390,1333121018596024361),(391,12953575596),(392,9076811516241478590662),(400,140200551833772),(401,609137833626438655983547187375),(408,38388006895679902000398401),(409,139102986444974),(412,37783433323425292444385340),(416,1062963875161890992),(422,17114579119),(427,3320796782121629925382),(429,3210102802482377187336),(443,56630687752199),(444,15053002578593220976646),(446,74357129229057803783684231),(450,139103724535895),(452,89767428043307229095829545),(453,1013431976379195575),(461,224306412503116),(467,11953940565911451246596),(468,1585320401457225760),(470,106115624304785),(472,139102516682909),(474,15385147562957692182545),(475,125358352932996),(477,1139548159376588957),(478,9335079445719279796381),(479,130307430326404),(481,15101321420),(482,360325355732647944),(490,28715308972093318854197292),(491,124826276807624029391470596),(495,62569032400989367489888392),(499,1062972121566273712),(501,77077212323189069018562710),(509,3542180230654153293840),(519,38388006873149807692054560),(520,102762089251001896788328454),(522,188022797295635),(523,15052948535398095282194),(528,106115355779088),(530,1071986468787331217),(537,63477573991950504935607605853692813374),(538,1540300897656692758),(542,999917878962077846),(543,9076811514592278274198),(544,139104798736604),(552,311998672632262977013724397576),(554,1333122118241820708),(556,139103590383803),(557,9371954918370892693659),(560,1837521980522930254),(577,119860794851527),(579,1139531116745236676),(593,1135030266232430748),(603,123709823770784),(604,19647332181198188725927944),(606,1148555359436939483),(628,38388006895683750760792096),(630,140203236270257),(636,8302034752697594978464),(639,123709823844512),(641,3394583760616229994504),(645,1278037),(646,3984951637365066612804),(648,1603338098971279396),(649,4612235510914549719069),(651,118761551708325),(652,1139527816062607517),(658,4686036005155699957847),(659,123625283092460846325055492),(661,13208364209364596613161),(662,1736860),(680,38387896201692564689485856),(682,8449626711987856973988),(689,886403153092134329877170602060),(696,140200686092304),(697,77078356178969068593447103),(700,1139534415481471191),(701,17531453724441157293981700),(709,1927607717301207090),(747,3579091732647842676758),(748,38387195225417763256680495),(752,1013430876397731997),(755,140204712845493),(758,115465919361883271307444302),(764,140203706269886),(765,1139536614906896436),(767,213856219611140),(768,3481897),(769,216057591676932),(770,17114456257),(771,3449113),(772,213858904293420),(773,222652312633348),(774,9076798001594171441302),(775,224851335888900),(776,959366236768223379),(777,15385147558010427047996),(778,11437553318590417379366),(779,139103590424753),(780,38388006882169101574660118),(781,3547445),(782,15237582613718174720038),(784,3318031),(786,3481873),(787,3547409),(789,3579082725450534092808),(790,314473645684265489936201023517),(791,3173083187703512612868),(792,139104060145843),(795,373829008393240583),(797,3514649),(798,3547417),(799,3219739),(800,15385039471619370156068),(801,3350811),(802,1819489987679600669),(804,3252517),(806,3350821),(807,67102983902946036691419280),(808,3252519),(809,4685936918815998222391),(812,3449129),(813,3726481016212118831126),(815,3547433),(816,216057927548972),(817,106115154485405),(818,217707194990636),(819,213861052039244),(820,222105241501740),(821,224854020571180),(822,27447959558),(825,14811038588914363713847305),(827,38388006895682650913603616),(828,220458121805900),(830,30527590802285351592599560),(831,3121461),(833,2140029502323630850052),(834,11474338740137988890665),(836,3137847),(839,3547447),(840,222657145061452),(841,31133566403654604560826376),(842,140204243140780),(843,139103590686805),(846,981903480318476494),(847,1040432681274671254),(853,3547457),(854,1616826354777866278),(855,178671847522308),(856,3285317),(857,3318085),(859,3318111),(860,180326417072145),(863,3449161),(864,3481929),(865,197367706468360),(867,1878068121400131634),(868,140202833862860),(869,217709342736460),(870,1032508491654038715962998825001),(871,4686035996358532931639),(872,9408969986663807099036),(873,1787976885586771972),(874,117110270566547),(875,51682885238791),(877,9224371956382871208093),(878,828761848916770973),(880,3514709),(882,2810153),(884,1711437685778513980),(886,3514711),(888,32945590042491546430193692),(889,1013431976714764495),(890,32946770778245046251143196),(893,1540287703248683030),(894,1148541614803321039),(895,17114587340),(901,3514721),(902,1148557008100360373),(904,9408947485158680207517),(906,1878069770868924493),(907,4612235510912603635741),(908,3800484193329906098217),(911,37783433354935644885319712),(913,38387896273771049448300582),(914,3481959),(917,1747456585514975276),(921,1261055727171272711),(922,3173159765939943784452),(924,4095636594410358423596),(925,1824027674583752780),(926,3726656681889508229128),(927,3579082725450399875080),(928,7221379674953011468425913254453316),(929,17114456236),(930,1139532766214004893),(931,140204712829111),(932,869298094525030577),(933,106115355779217),(935,140202431127709),(936,218256749289476),(940,8117414157133615865989),(941,1720444883154198590),(944,1909596069181636702),(948,115464222261428487545389103),(949,153935990145041),(950,1008892084880941089),(952,12986944728737795022865),(954,68916446482411162749247630),(956,1139531663682019473),(957,1139534415548350621),(960,119997324839316664025972777),(968,38387896273771052065546287),(969,828761848849604741),(970,9076653869361651949718),(971,123709554950301),(972,1720444885033271358),(973,7674764365205163180177),(974,27179327494),(975,250083535267882063511752671273),(976,3416421),(977,3468379737510031573000),(978,122113314269277611589181472),(979,3383639),(980,38387453520385335926317078),(981,3383607),(982,1783495277937418316),(983,3416445),(984,37782916796576829731733536),(985,1589839396126687324),(986,37783433354953239219109920),(987,37783433323428041827393568),(988,1139516820342235293),(989,140203706269907),(990,1265563178176782358),(991,3468379744107101339665),(992,1013416031379955872),(993,37783433354955438108090450),(994,1139540462594072733),(995,1396149973036736534),(996,140204712829133),(997,9408852906269715611783),(998,3383679),(999,1612349146651205702),(1000,140204712886460),(1001,9664208929),(1002,10805313600),(1003,1715907196182986784),(1004,3542202753600629358668),(1005,29319919527919614859411478),(1006,38387896273767753061204000),(1007,1724931989905735712),(1008,1148555360443490497),(1009,4989943235330579381096770515484759),(1010,1148519072331514006),(1011,1333122117302255623),(1012,1148519072331612310),(1013,3416405),(1014,29319919527919614859722784),(1015,29319919527907518755242016),(1016,1278005),(1017,1148557006959206557),(1018,463918595073040422),(1019,37782510824066178905047048),(1020,3137857),(1021,19647332212727234408218646),(1022,135802304004277),(1023,17114325164),(1024,29319956398883712532529156),(1025,1860020734655873062),(1026,139103590645948),(1027,3320765255823988736044),(1028,9408839381174900383916),(1029,103366442524819),(1030,9664471073),(1031,123709890871453),(1032,1139548159443738805),(1033,74356280566225577106915463),(1034,123709488275613),(1035,1603336996103946245),(1036,405370700942639110),(1037,9076622340864987152534),(1038,1139529467276443805),(1039,3416373),(1040,139102986543292),(1041,119696643221686665118744605),(1042,86322065752196),(1043,9408852906269245440157),(1044,314474552489432276285918773270),(1045,1724914395571945504),(1046,3383655),(1047,1585320401322909713),(1048,314474552415622775944287592494),(1049,9335065933273479381197),(1050,1148557008301629628),(1051,11363757328498919055401),(1052,11437553313092724973609),(1053,7932928714643804045462),(1054,19647332235249081842450464),(1055,8153915791976446951432),(1056,3121509),(1057,11437553318590417354790),(1058,1855518784765788192),(1059,38385793119740276106379296),(1060,3579091727149680435208),(1061,2629929),(1062,4095636601008770613294),(1063,959364587702108307),(1064,3449175),(1065,3137879),(1066,1724930340168548422),(1067,3579091732649654616072),(1068,544758604907121483520294518792),(1069,3579091732649788833800),(1070,140204712845519),(1071,38387896201690914952200230),(1072,3320765255823652864004),(1073,130868544510761266101616648),(1074,37783433305411993916112928),(1075,117112082825309),(1076,37783433305410893599178784),(1077,1387141674270367780),(1078,63145550647117941295935112918241165316),(1079,1441187618913329169),(1080,188023401275411),(1081,139102919516317),(1082,11806488200064608370720),(1083,1396149973036736550),(1084,38387896215219308503482400),(1085,1107986675685302422),(1086,9408839379524223475862),(1087,2810167),(1088,2576175537620538743601358491303982),(1089,74356059178275094559817878),(1090,1013416031379972253),(1091,1589806406750928928),(1092,29319919527907518889558048),(1093,3800484193329906098198),(1094,1148536114828992690),(1095,37781330218939061262123040),(1096,1544788004811014176),(1097,122113314269277611589206048),(1098,1771072099553707737096),(1099,37783433354935644281241632),(1100,314470321470442572765213671500),(1101,3514697),(1102,2695465),(1103,1108005919353659542),(1104,106115691421853),(1105,106115221553309),(1106,1531279404817883218),(1107,218254266122244),(1108,869298093920936096),(1109,118210453479478),(1110,7748194933777994114737284432904236),(1111,8191210155471317213334),(1112,139102515626037),(1113,1477237308465381417),(1114,14020088513049064480837),(1115,3173083196499941277700),(1116,846777897297813668),(1118,7121298993149788815517),(1119,114861087508179586625601596),(1120,106115557138606),(1121,103915996954781),(1122,38387195256942960648298537),(1123,12987070831177568526368),(1124,1400689311288639550),(1125,101167217918125),(1126,360326455244275720),(1127,71333560125763489279221905),(1128,12987070831177568362525),(1129,123709689569484),(1130,12953534641),(1131,38386863053417298511839264),(1132,1585335794821480477),(1133,1148555359906676919),(1134,1148553160883396798),(1135,1261038134985228295),(1136,11437445226701668032534),(1137,118761551708253),(1138,1540278906014556182),(1139,153934379614230),(1140,38388006873149807557795872),(1141,10920927384338228887560),(1142,990895282853224595),(1143,62870636653085369849487502),(1144,126035128835757662777286697),(1145,3579060206902641426454),(1146,7674624745369370738828),(1147,1333121018595975206),(1148,9224480046622218576019),(1149,1139529467276009619),(1150,29319845619331283923763217),(1151,9076870067985173766183),(1152,990912327162527901),(1153,9076811516241478590614),(1154,4649007398023202455628),(1155,153934245396487),(1156,76169411045734638519992476),(1157,153933574225937),(1158,37782916814591228576940092),(1159,118761685950660),(1160,1441220604597764125),(1161,162730942472230),(1162,15237506057473788264470),(1163,1148524020201070752),(1164,936844940499099784),(1165,1040432131183337622),(1166,1607853794636169276),(1167,8523409190731657134287),(1168,1148557006153965749),(1169,140204511600823),(1170,869298094525046944),(1171,7121298999747529670801),(1172,1013427028241186973),(1173,38387490413869084560539692),(1174,2140043014223769698320),(1175,126457864577158),(1176,106115490054304),(1177,1013428677844271264),(1178,1013428677844263072),(1179,869299194305093801),(1180,1720444884026351671),(1181,8781505959783715618961),(1182,2140061028622278901764),(1183,56630687752233),(1184,9408708773487305965734),(1185,990895284665188509),(1186,139105000005820),(1187,1022420481855627428),(1188,140204511650014),(1189,1477234008655208465),(1190,106115154485408),(1191,67102135271650004267352209),(1192,7674714826158011121799),(1193,9298023808193663434908),(1194,1031425481885761669),(1195,9408947486809692741782),(1196,986405427121201292),(1197,14093884496541143916583),(1198,8301827554674377588872),(1199,8117414159882596360325),(1200,11437553330685716389941),(1201,8302034751047857709216),(1202,1148524020133961878),(1203,8781650092566125265041),(1204,9076798001593969074199),(1205,7674633752568625479820),(1206,1148536114761842854),(1207,139103322169557),(1208,846779545021554828),(1209,1720444885033402430),(1210,1148553159809417388),(1211,1130533264211607716),(1212,67102983966009075858382998),(1213,38385793119740276307787798),(1214,15090697706923012390920),(1215,314467902216666120478404116488),(1216,1720444885033402462),(1217,1148536114828992693),(1218,4685909893919564873760),(1219,12987079838376621506589),(1220,1396163717401862163),(1221,170428463505427),(1222,12987079838376621940768),(1223,8117490733720645378193),(1224,869298094457921700),(1225,1148540514956067020),(1226,14967038156),(1227,103374595022295088895549462),(1228,311998672410875029833604776012),(1229,33551012250551835888664620),(1230,936844940499099788),(1231,6287861441105705293721939002884118),(1232,108313439338637),(1233,828761849185288349),(1234,13208332681418425950249),(1235,6493974569610130817159),(1236,139103322218702),(1237,1603350193599430733),(1238,139102986346670),(1239,14094708658021262041135),(1240,1477236208819634217),(1241,1148524020469465248),(1242,53199119357155448965939336),(1243,108211847827261846859669536),(1244,3137817),(1245,12987070831176964505632),(1246,11437445232199360462895),(1247,68916889244808477129572509),(1248,6287802010311564371225781291073540),(1249,1711436584052031547),(1250,19647369106213181461676036),(1251,9408965508355497582782),(1252,121510330744989),(1253,14429642884),(1254,1720444884831576111),(1255,8191286718314249896081),(1256,7674638256168252850309),(1257,1148524020469465245),(1258,11806488200064071442464),(1259,1441187618913361937),(1260,3800452665380647993351),(1261,2361444477154332344336),(1262,631423777459952433327488295118),(1263,1639378441399271473),(1264,8117495237321145188509),(1265,1396146124343336982),(1266,14020088513050138124341),(1267,940931148534558564588571697184),(1268,14020088501504192159789),(1269,1711436584052072507),(1270,8301967182756507205777),(1271,4021840609816753848364),(1272,193520556818449),(1273,8191250689517230932103),(1274,1148557008301686965),(1275,1612345298024915023),(1276,8191322743263783526545),(1277,1396220891536703526),(1278,1603340847884836932),(1279,122113313990048935858929693),(1280,1860038328989499447),(1281,968378385771675814),(1282,1139531664621740196),(1283,1139531664957284516),(1284,139105000005852),(1285,107606942186589563183054925),(1286,120960709206212),(1287,180325276237865),(1288,14905532197249095278647),(1289,115465402853049207104331808),(1290,314463973687462303789534789676),(1291,11806488233050628382752),(1292,3099287206958534279172),(1293,139102986289309),(1294,107599010086635118155767844),(1295,139102986404013),(1296,162730472685573),(1297,7010550965915685666961),(1298,1148555359436914878),(1299,120960709206085),(1300,9076653871010986516646),(1301,115465402853036562720612384),(1302,309514329740872988338164072470),(1303,7748194942240954539450896461865004),(1304,14093884496543492988990),(1305,37781330218940160975044630),(1306,76170591758970140204089500),(1307,140204712566957),(1308,62870636653085369849487496),(1309,1540287703718486038),(1310,547235391754325861582085693575),(1311,932341890627543180),(1312,127008023109777),(1313,1148553159809441949),(1314,4021840617514677665836),(1315,11437553318590417379350),(1316,824245053606207629),(1317,9334908288592877338781),(1318,27179786246),(1319,1819489987813892140),(1320,8302025743299115630788),(1321,1819489987478298665),(1322,1585320400316006429),(1323,869299194305118383),(1324,869298094457921712),(1325,139103053717710),(1326,1035925232349929606),(1327,15975452393708987047968),(1328,1139540463198052540),(1329,210561845985288),(1330,29319919527921814218211350),(1331,4612122917624860639254),(1332,114859759342597481028755488),(1333,1540278906820018231),(1334,515044718533180521813973803150),(1335,1585320401323032605),(1336,6936754982421794078865),(1337,15385147558008749203492),(1338,123709958094993),(1339,8301967182757513920662),(1340,140202833731774),(1341,3579082718850914066440),(1342,1139540462862344349),(1343,1130507972356915350),(1344,1031445275242807429),(1345,140203706294462),(1346,17114456254),(1347,1333101226581327889),(1348,1585335794821341216),(1349,19647332235249081641074710),(1350,11806208975237504303121),(1351,14093884498192558989367),(1352,8302034753246813757597),(1353,1148541614534819985),(1354,999917328870719671),(1355,9076838537839242788999),(1356,3984960646211910934569),(1357,153938137628689),(1358,1130525566757953671),(1359,1441187619047702557),(1360,8302025731202339807386),(1361,1148541614803255456),(1362,1139516820744904864),(1363,9408852908468806017232),(1364,1071986467646464175),(1365,11437553318590417354774),(1366,38387453493361538668937248),(1367,140204712960188),(1368,62871706577752443885592712),(1369,7563957791726800871560),(1370,121332028120386467543837097988),(1371,15436906537),(1372,11806353092076257116189),(1373,609136020754362200886062203014),(1374,7932955736241568268438),(1375,140204712960220),(1376,6936718953624775114885),(1377,1441256895997812796),(1378,1148518522240155798),(1379,8818399452329718177942),(1380,11806479210458210877493),(1381,1148517422460141725),(1382,1148517422661345425),(1383,8377207150223629689048501349703702),(1384,1837528577726980174),(1385,38386715538020300621275180),(1386,38388006954232195318456352),(1387,102266461061265),(1388,14020088513049064284205),(1389,15385147558008279416877),(1390,37783433305411992103944221),(1391,828762948495523990),(1392,140204712763580),(1393,116010826244260),(1394,8191178622027588354190),(1395,37480131907821365579317276),(1396,4686022490505305563183),(1397,11474446838077608960055),(1398,7708048547674324777418367776727048),(1399,1531274456680013892),(1400,15053115173532311601228),(1401,138003474981060),(1402,1022644862607760090003017424928),(1403,11806208965891655467037),(1404,9224227824150620070045),(1405,139101979811997),(1406,1612349146651205719),(1407,1148524020133961863),(1408,139102986395829),(1409,15385147574503101579341),(1410,732948758531360015135107252228),(1411,1013431975707672733),(1412,14020088513049064382509),(1413,999917878961578119),(1414,8302034716959037333646),(1415,38386900045993434027507756),(1416,124809335447748),(1417,29319771904421380357472300),(1418,8412634140247971733645),(1419,122113313990051685577596960),(1420,1477234009930588228),(1421,1067474069577007261),(1422,1648378493358686257),(1423,9408965508355497320620),(1424,100615448576132),(1425,990910679572848773),(1426,10920927384338698674184),(1427,2924897),(1428,162730942472228),(1429,38387195256937462955900969),(1430,1148555359906750654),(1431,15385147574503235821645),(1432,15385134050510213890067),(1433,2535452245765937192140834678652932),(1434,8302034749398522790045),(1435,11806353092076257009681),(1436,1842007985816510510),(1437,3578961118363514118182),(1438,1441205211435089968),(1439,11437445230550093021225),(1440,126457663250575),(1441,1860043276791988246),(1442,2140070035821533782020),(1443,1387177408666705956),(1444,1396149973305188390),(1445,14093884496543895789647),(1446,180333262274601),(1447,1531292599561445461),(1448,1540300898462031959),(1449,10920927390935567114248),(1450,12987985061900783452168),(1451,107607384908447333017559072),(1452,180325276221481),(1453,11806479192864883712017),(1454,224855966539780),(1455,12986944723789992796192),(1456,1139540463197888669),(1457,1585336894333091919),(1458,8302034753247350751377),(1459,1612356293946564646),(1460,14020088496555651866684),(1461,6491138615640223706682639711019045),(1462,115465033918169381509677135),(1463,140202833838225),(1464,140203236532407),(1465,14020088513049668362285),(1466,14093884496544365289527),(1467,9408852908468671774877),(1468,1819484489450373164),(1469,106115691372716),(1470,74356059178275094828253334),(1471,9335083949869669654692),(1472,7305658333200229924999),(1473,139101174472881),(1474,9408695262138332397718),(1475,1783494178157273166),(1476,9334921800490532733085),(1477,1216014784571498502),(1478,140204511649982),(1479,8449613206687674122437),(1480,1639370194458083389),(1481,1031444175731146949),(1482,855785096552431751),(1483,139103456428220),(1484,237713202851774116047855476780),(1485,102266125279367),(1486,6456765792650860642348),(1487,1878056576125411410),(1488,180326282944580),(1489,1876070),(1490,986407079945846941),(1491,12282159236),(1492,1819489987679658030),(1493,139101174489277),(1494,292767513970974726),(1495,6494042131851214160008),(1496,95669055627419),(1497,8707894651364685815941),(1498,12819292332),(1499,923334141616988300),(1500,11363649248705133297709),(1501,680087528761720840),(1502,27448221702),(1503,16624611785777595736539140),(1504,1013431976714690720),(1505,67102135280663800793243798),(1506,1148553159339679901),(1507,869299194305134752),(1508,100615448477828),(1509,1148557008100360349),(1510,8191340761509778399374),(1511,12953518237),(1512,4686035998007800348727),(1513,67103315957862808272740506),(1514,71334740861516989099909253),(1515,3320765255823787220996),(1516,119696643221686663910785053),(1517,7674638256168252833927)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755536,get4 s2755536 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755536 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x283245dc5a51789 0x15cc2fb4bc586c6 0x57c27b45738b76 0x1e843d788be97bb) (w 0x8c1e08364917f 0x180e060860297bf 0x82257ac4ad15e9 0x4c20f2c2ad03ca)) (q (w 0x96c07b8291012e 0x96e0a38adc8413 0x1c61b080710791 0x9b2156c84b1651) (w 0x6ba56ec18305de 0x60c2aa41af8b56 0x23040c189908aab 0x60c5bf4b2996f6))) (q (q (w 0x1e0c0f3878496ff 0x2d6e1118b5a97c3 0x17540fd83ab100d 0x29a44f5833d066e) (w 0x1bc615086f083f7 0x2f8e05d8733114d 0x2c4a4abc5a512ad 0xea427584ef08c6)) (q (w 0xcd40ec85ce9627 0x8144c04be5858e 0x12341d14be78f32 0x4da240c48117d3) (w 0x13141c54beb81ee 0x27b60ac89ec8717 0x2ca236dc41b0db5 0x13641f543138626)))) (q (q (q (w 0x2ca618a8bd287d7 0x253a3d4c55b0f51 0xdac479494f82a2 0x19061aa864091e7) (w 0x35a116c15d0459 0x33c0cd40d78446 0x23f60a788fc8337 0x25d225ec5c10979)) (q (w 0xc845144bd38642 0x275e16389d69453 0xfb25e9c5a717a5 0x72c4a94bed87fa) (w 0x16cc22785d092a7 0x2d7e1fa8b5e97df 0x25f64be804b1779 0x47a5f8c1d50a1d))) (q (q (w 0xa225f9c49705e2 0x46a5bdc29316f6 0xc6418782d700e6 0xc040788b7497eb) (w 0x51454640f18282 0x2c5c508833a951b 0x1aac3998a4d14a6 0x2f942bd4a118c7a)) (q (w 0x944127858304e6 0x13144b1893284e7 0x258e204896a9267 0x2aea379c4c10de5) (w 0x165c2c6839d153a 0x9ec139827e92d7 0xe9c1c842738602 0x12fc27c43938726))))) (q (q (q (q (w 0xd5e1ab8390874f 0x117227cc6af0725 0x2daa22ec0f9090a 0x2bd2242c68f0d56) (w 0x1abe319863d0e1e 0x17da54ec2230971 0x2cfa58bc5c109a2 0x95441d4b3f8b12)) (q (w 0x2dae0ea81bc9077 0xde25bac49d1419 0xf1c2ab4379977a 0x12b45f34bf783e6) (w 0x2fee2d788da97f3 0x26ea5fec0d11499 0x11dc3e149bb829a 0x12b436747c38a7a))) (q (q (w 0xaec1278a8a97ff 0xae069802a9803 0x1eac3d388e504f5 0x300e1b0842e91cb) (w 0x2b5a602c34f1165 0x11e44744ad7847a 0x201c52f8764980f 0x1f5c5b94a5f915a)) (q (w 0x2752604c2c7043a 0x1fe45fc4c0b8ff2 0x1c2c57a4c0d93aa 0x1fda57ac6a10d52) (w 0x11b4577416b82d6 0x303e1808ab895df 0xe6a608c70516bd 0xdac42d4c1392fa)))) (q (q (q (w 0x297e52f8c1587e2 0x1fb2608c7151821 0x233260bc4a70826 0x183c02886d709be) (w 0x1cc47a4c1996ba 0x116e22d813091eb 0x17f2537c47514dd 0x7d2297c4430a5e)) (q (w 0xfc427745fd97be 0xb240fd84f09837 0xeac2e64c1d88ea 0x2d6260fc47109ce) (w 0x1822610c3f506a2 0x51c60e4c2385fe 0x2d061f28b40983b 0x2f023a4c2e50e91))) (q (q (w 0x23043bb44c7898e 0xf8429885389183 0x2f1c1d182111782 0x15342c685bd1152) (w 0x20145cb89ad1602 0xb942478a611022 0x1a40f04211954a 0x14fc0ed816d043e)) (q (w 0xb943bb40698f42 0x76e1d788b482db 0xaaa0f0c5691275 0x87e2dc824f060a) (w 0x54409b810f1339 0x8b45d742e58116 0x122448043e185ae 0x43c51182d68a63)))))) (q (q (q (q (q (w 0x1214435410f82a2 0x189c36244858c36 0x134e26989928a73 0x2efa313c6d10eed) (w 0x1544ed425184a2 0x6ec0ec88390546 0x2cac1c4868503da 0x1560ca81711532)) (q (w 0x2b620f6c7510f59 0x1172151c8370cfe 0x135454a4389897e 0x4d41f4813088bb) (w 0xa4e149877687d3 0x2f4a126c24d1661 0x25343bb467f8986 0xd401982868d0b))) (q (q (w 0xa9e15387768da3 0x852331c6630eed 0xc22044c1ab0112 0xb5c4a143098d36) (w 0x1a6e0a9822f11aa 0xd1449b84ed14b9 0x21ae1d48ae689db 0x2182184c6610611)) (q (w 0x2ea43d248618182 0x224421c47a593aa 0x2dc3698c189123 0x10545f146d38182) (w 0x252c13186c49153 0x19aa131c059029e 0x117c47848b5858e 0x118c52f46cd8d9a)))) (q (q (q (w 0x16c433b8c0d0f6e 0x1b4c1cd48f1895a 0xea423183f10d96 0x30440084eb09de) (w 0x1af4382873316aa 0x2dc02d86cd0c6a 0xdec26a84428d9b 0xe00187768da7)) (q (w 0x2c1c24a807b0251 0x4a61c481550746 0x20065898b550e75 0x1fe656487f90f31) (w 0x2cf20f8c1f10aad 0x2724601455794a6 0x1aa44f349018746 0xb1c31a863b0f5e))) (q (q (w 0x24ee17d8c00926f 0x250e13d825104fd 0x71410c879f0a85 0xf64348884d0e5a) (w 0x2a3c2f5844f0766 0x1d5c3b286e90b9e 0xb0c12485b1090a 0x9941658b32838b)) (q (w 0x1d063a0877684cb 0x7123cfc41b1749 0x5c444741c58602 0xcac09b484d8492) (w 0x230c53841378116 0xcae07a81371596 0x4dc08a80731595 0x1a3c0618272911f))))) (q (q (q (q (w 0x239437786a10e9a 0x103418080d314d6 0x2536061894284e7 0x2b8a4c9c4d90be5) (w 0x9b24f3c4291646 0x17cc3dd85990a2e 0x29762028bdc9447 0x1a0a52fc3d90fb1)) (q (w 0x27544c588df0186 0x1aac347863d142e 0x119453246838602 0x64c32d4a65894e) (w 0x3ac13e465b819e 0x92447586550f56 0x2bac52348eb80b6 0x99413e4a6b8b62))) (q (q (w 0x996124868f0c36 0x196c05b87f71389 0x30402d8171109a 0x7742e7484d829a) (w 0x1e0433241dd8596 0x225a3c0c249106e 0xc0451948978b62 0x29c617d8c22938b)) (q (w 0x1dda54ccad713a1 0xb8c3bb45e78bce 0x109e5c9842685c7 0x2bae0c182e104cd) (w 0x2ac2580c68f10ed 0x1dda0aec15d048a 0x23544e9426984d2 0x10ae2cb842a9563)))) (q (q (q (w 0x2c8e1a58b83068d 0x14c44ac82e70101 0x24ba1cfc39f02a6 0x1cc47780a3006e) (w 0x25641d140a39682 0x27240368a0d06c2 0x2fbc0fd4b2b82a2 0x20ce201883283f7)) (q (w 0x2aa62b68aa90be9 0x305a34ac4d70d29 0x1c2c4174b3188c6 0xe8426689dc9667) (w 0x96612c877693bb 0x16ce2d9846310c9 0x2fd25c1c329162d 0xc3c11c88ef0256))) (q (q (w 0xbb617687768473 0x1dda0c0c1810eed 0x99c3bb417d82fa 0x9ae135877684cf) (w 0x1dda3c9c7930eed 0xb543bb47958f2a 0xb86170877685ab 0x1dda136c26d0eed)) (q (w 0xa643bb426f84de 0x5fe0bf87768533 0x1dda12ac2550eed 0xb6c3bb425784ae) (w 0x60e0c1877685b7 0xa7a0c2c1850eed 0x97c14d429f84be 0x61e12f81868537))))))) (q (q (q (q (q (q (w 0xbd20c4c25f0311 0xbc43bb42f584be 0xbbe177877685e3 0x1dda45cc8b90eed) (w 0x230c3bb487b90f6 0x25964b287769187 0x1dda465c8cb0eed 0xb743bb49099212)) (q (w 0x25564aa877685bb 0x1dda4a3c9470eed 0x2cc3bb48ab9156 0x28de51b87768167) (w 0x1dda4c8c9910eed 0x1c443bb4a5994b2 0x281e50387768e23 0x1dda502ca050eed))) (q (q (w 0x1ff43bb49a39346 0x245e48b87768ffb 0x1dda490c9210eed 0x2a843bb49839306) (w 0x204640887769543 0x1dda308c6110eed 0x7043bb4acd959a 0x202640487768383)) (q (w 0x1dda386c70d0eed 0x202c3bb4acb9596 0x2a9655287769017 0x1dda36ec6dd0eed) (w 0x14643bb42b18562 0xef61de87768a33 0x1dda4fac9f50eed 0x26b43bb4b979766)))) (q (q (q (w 0x1f063e08776935b 0xaba1c2c25f0709 0x2bfc3bb425f84be 0xc4e1898776855f) (w 0x1dda2aac5550eed 0x2dfc3bb4add95ba 0x2dee5bd877695ff 0x1dda5bfcbf30eed)) (q (w 0x2b8c3bb483b9076 0x1d263a4877695c7 0x1dda276c4ed0eed 0xcac3bb42118422) (w 0x223e44787768657 0x1dda4f3c9e70eed 0x2bac3bb4a239446 0x7ac12c826c8eef))) (q (q (w 0xcfc18780ff0152 0x3fe4f6808d161a 0x16c42f58a5f0f31 0x9f441c8b4494bf) (w 0x5a443b83050492 0x1eac300845502de 0x16820b7c67b0d02 0x9b22d0c5c304ae)) (q (w 0x109a16dc25705b6 0x1832213c4450832 0xaec45a45c38b4a 0x223c09b88c28c1b) (w 0x115c1dc83a2826f 0x1e9c30388a888af 0x67a33dc6a10d4a 0x1b2c33d8ab915ee))))) (q (q (q (q (w 0x119425681470d22 0x1ccc3ce446588e6 0x1abc55c8af7033e 0x11960a3846515ea) (w 0x1c3c4c383a91159 0x18cc31e86af0f9a 0x352239c9d515ee 0x10c45f081b3157e)) (q (w 0x23443c684eb08be 0x18f4239870f0f1e 0x35605a867b17c6 0x1f62239c58104b5) (w 0x226233dc47b089e 0x554583446988d2 0x1abe0ec8bf08d03 0x16942e084cd0be5))) (q (q (w 0x11c42318a448be7 0x16c42e885cf1696 0x79e0f3878c9073 0x7343b384211369) (w 0x1e8450e86408843 0x160c078464186aa 0xe4a447c3011516 0x182c1b987e7113a)) (q (w 0xab2359c05b0d66 0x2dc35987a50496 0x1ebc41c424b8182 0xab635086a30f9a) (w 0x17444f283b30a85 0x1cec58945438586 0x1afc38588008d67 0x1cbc2a187530eaa)))) (q (q (q (w 0x27543d28a170cd6 0x16c1258169055a 0x92e16185b1029a 0x24c2156ca13100d) (w 0x1c8a2a1cb231756 0x49a3f3c1950602 0xb0c41e4801883a 0x275457b8a149073)) (q (w 0x213a41ec1471572 0x56c3e0425984b2 0x106e20d83a28f83 0x2f8a01fc03f1025) (w 0x213e3038813816a 0xb244cc18304d9 0xfe43b8402d9382 0x227603a899c8ee3))) (q (q (w 0x22a6566806d147d 0x281a456c49b131d 0x25ac24148b5830a 0x120e2cb843b09ea) (w 0x13d64e681f916cd 0x7ea498c24704d9 0x178a0fdc3cf0586 0x124c410496b85e2)) (q (w 0x56c24784b68927 0x208651d8784896f 0x12dc4c7c0c50f05 0x14d629a8772896f) (w 0xba41878b890fe1 0xa6a25bc4b71352 0x1f5425b85430482 0x12de19684dd04e2)))))) (q (q (q (q (q (w 0x1e0c25b815b0421 0x130448f84828423 0xe8a241c5970b1a 0x20442f184830a9a) (w 0x120e2bc84b702da 0x120c0ad89351351 0x12dc0ad8aa48907 0xef61de850a8a87)) (q (w 0x2022f1c9cb0885 0x2d841e381f3116a 0xef42858b7f092e 0x20625b82110a86) (w 0xef404084f31009 0x150c241821102da 0x23c0e84081896e 0x2bfa00dc39d0036))) (q (q (w 0x1d2c00d81830bfa 0x5b42ee85950b7e 0x6144e580fe8037 0xd1c3a5825704da) (w 0x6c2a9830f0692 0x13041ff84fb092e 0x844211816d0742 0x6e25b808102c6)) (q (w 0x5b400d89a91009 0x84425b83bd096e 0x8442118be10a86 0x143c0b38a048037) (w 0x2eb2040c27b0b0e 0x2a7c43a89cd0096 0x18ec350876501de 0x34c34687ab0d1e)))) (q (q (q (w 0x2eb2025c1410602 0x2a7c43a8907135e 0x1c4c355863d0f9a 0xc0413f81410e3a) (w 0xc04025808101a6 0x1dfc3c4878f0ede 0x177c2d781c101a6 0x298441a853b0f0a)) (q (w 0x12e5f0801b091e 0x2f8424789f50f1d 0x27d2040ca9f0602 0x12cc2b0408f891e) (w 0xc04154888f132e 0xb740fb808f0f1e 0x1eac0a080d3056a 0x1e7439b8be10f4e))) (q (q (w 0x50404086a10056 0x12c178876f056a 0xae3c2801b0efe 0x12e3e486c90699) (w 0x10e43b384a514e9 0x1a3431986ed0ed6 0x1e3c180896111ca 0xdbc3b78a1b0096)) (q (w 0xe143c580d3017a 0x1dfc0158785091e 0x1a52015cbe10036 0x256c43b404b8b4a) (w 0x20618387ab0f9a 0x23e060860b0f49 0x1dcc02f805d0015 0x6ac1928abc81ff))))) (q (q (q (q (w 0xf741f341c181ce 0x16602c8a9c83e7 0x84606580cf0bfd 0x1fea120c2410ee5) (w 0x2bbc0f342a9831e 0x2b3451c8aca8743 0x152c2be43bd9232 0xbf410e866a878f)) (q (w 0x275459c8337067a 0x4d4043882487ff 0x8ec0fa44838272 0x11d40a1886883eb) (w 0x13ce46487c6896f 0x2922a1c14d0ed9 0x1d40524035806a 0x2ed44a786d10786))) (q (q (w 0x296204808711ea 0x12d22efc1410edd 0x10544534397872e 0x253c1768758882b) (w 0xd400544b58906 0x1d44ce88c30eb2 0x27b440784b50786 0xd620482550522)) (q (w 0x28fc095880f0235 0x230c039823d11ea 0x46e2048325176a 0xacc03a899d03a1) (w 0x21c01a83c311ea 0x1d640058ba70906 0xf0a01ac11b0812 0xb94045896300ea)))) (q (q (q (w 0x120e20488c305cb 0x2345d38beb1531 0x125440783c313da 0x23b401a44b58812) (w 0x1d9c08d8483096a 0x46e0438130806b 0x5242ef813d0069 0x22ca01ac14d0f0e)) (q (w 0x56c55141318d7a 0x12d65f785b28907 0x26dc27884a915cd 0x2f41fc89f116ae) (w 0x115a2d9c5010296 0x169c5c143dd87ba 0xcc619881e688af 0x29722fec5a513b9))) (q (q (w 0x101c0ae4495892a 0xc6e18d8a5682bb 0x79a2ffc8c703cd 0x9545bd468d965e) (w 0x1b462ae87908d2b 0x43a3a5c4ab1829 0x7f427a410f9142 0x4be256812e89eb)) (q (w 0x14ba104c31f0411 0x16c43b4452f8b46 0xf860ab83e08ed3 0x291209bc151026d) (w 0x88c131476d83b2 0xb642e4826084c7 0x1dcc05785011116 0x1bac39286c1036e)))))))) (q (q (q (q (q (q (q (w 0x1bec37387a10a22 0x2be1aa81e7081a 0x1dca0dbc2330ee5 0x8dc3b94233846a) (w 0x5f60be8772846b 0x1dca114c2290ee5 0x14dc3b94237847e 0x98614b8772847f)) (q (w 0x1dca14bc2990ee5 0x8ac3b942438486 0x17e02f87728457 0x1dca02ec05d0ee5) (w 0x82c3b9417f82fe 0x68e0d187728417 0x1dca0d4c1a90ee5 0x6943b941a7834e))) (q (q (w 0x70e0e18772834b 0x62a0d8c1b30361 0x6cc0c3418b8366 0x6260d98188830f) (w 0xa72031c1b300c5 0x6cc03042998366 0xa760d9829e80c3 0x3520d9c1b30535)) (q (w 0x135c2e140d5829a 0xa7e16188e88537 0x2c945a3802f10d9 0x16c0b888f7061a) (w 0xd0c0d182d6805f 0x9840728315050e 0x904130834a861b 0x5244eb88928697)))) (q (q (q (w 0x11c42a087b08a6f 0x182c1cd8a4f07ea 0x1dce5fb857c8df7 0x2bca3c8c41d1251) (w 0x57c4ae40238046 0x1f1e03682430f63 0x2b1419483eb0c9d 0x17c056464f81ca)) (q (w 0x2a037c06f0466 0x14d43c547fb834a 0x16f417583ba9023 0x20d614b83448777) (w 0x742436c55b0f9d 0x10b211ac2350456 0x250243bc41906c2 0x2942445c1a704c2))) (q (q (w 0x21c0d8488f8832 0x8b61168bda9127 0x840c3866300fd 0x1fe588851a8043) (w 0x2f44c840218042 0x1f40f581ef0ede 0x1df420183c90042 0x1e143c5823f127e)) (q (w 0x1524246835f111e 0x1fc0c386848043 0x101403883c900ee 0x1df42a4802102c6) (w 0x223c3c2823f127e 0x863c5848d06be 0x6ec064818d1035 0x1b1431e865f01de))))) (q (q (q (q (w 0x2d430786b50726 0x107400580290176 0x61c12a842d0b22 0xdbc284842302ce) (w 0x1e2c49f877d00b6 0x12341af888f0f0a 0x1dc2ef876f00fe 0xd7c03883c900ea)) (q (w 0x1014010877f091a 0x65c00c84f880ef 0x19644388913037e 0x22cc02d836f10a2) (w 0x152403b407d8d7e 0x2c014808480ef 0x19a403d86210f22 0x1e345ad89d70ede))) (q (q (w 0xad415082030926 0x88c0a4886f0676 0x19c04e80a107a6 0x188c20185490792) (w 0x524111807d0d4a 0x108c02d80770ece 0x223c3c2878b0a12 0x843bf848d06be)) (q (w 0x10b2010c533047e 0x1674219407795c6 0x324143828d05f2 0x1e9c2d581a7159e) (w 0x231402a407f8f9a 0x58e26b864e810b 0x61e24d835f085d 0x15642c389fb138d)))) (q (q (q (w 0x1eac416852b134a 0xd8c48741a7832a 0x80e1648c06837f 0x17aa1c9c17f04dd) (w 0x9743fd43c99056 0x2a12ec7e90fca 0x4e407a80f71736 0x169c51443d3826a)) (q (w 0x294c5278b48880b 0x15fc2e7441d843a 0x124e02e89a68867 0x253c005823300e6) (w 0x14227cc1510daa 0x7fc1ea452b90e2 0x24ac2f587cf1302 0x143a0ffc5b10a02))) (q (q (w 0x14fc48e853f02ea 0xf6c1a041758596 0xf561f384428683 0x1014441803d0361) (w 0xc6c12088d50476 0x1a5201ec317068a 0xc6e17088c10346 0x176c16e83b91551)) (q (w 0xd162dd854d15c2 0xe1c2e1844b0879 0x2e4c24d8a0c8773 0xf561a083d487b7) (w 0x2f4a1f3c16d0bb9 0x1e8416c4405943e 0x15f455b8234887b 0x170e1a0843a8b77)))))) (q (q (q (q (q (w 0x169426187cb1575 0x17ae0b08b068bbb 0xe8a311c1611179 0xe9e49983a7126a) (w 0x224a327c44502b6 0x11141d346858116 0x2c0948290874f 0x2442ca859d0b36)) (q (w 0x6b410a8213012a 0x16ac36a86230ad2 0x5f445c4129862a 0x694073883a8c47) (w 0xbbc31140e78416 0x2ce41cd42ef8416 0x1a5605187fe8c47 0x1e4653c8b170745))) (q (q (w 0xaaa3e5c08d0745 0x198407985b5049e 0x3ce11286710c7e 0xaae2e0841f0711) (w 0x101231fc1a514fd 0xbcc1d184cd0916 0x70a202c85d0fe6 0xe8a0e1c28503ca)) (q (w 0x79642e83450be6 0x54403982330159 0xa1612a888a8467 0x6a402e80e31701) (w 0x2b1c58f41a98702 0x6c21a2c1cb064e 0x167c2974381841a 0x223407285990fca)))) (q (q (q (w 0x13362d081d08917 0x2262297c95f04d9 0x154c46745f385da 0x2c122a9c2f10306) (w 0x288410880ed0c8e 0xe601c838081db 0xe8a108c249106d 0x169453c85f70b82)) (q (w 0xaf44e143818986 0x7942b682dc8b83 0x26da0f2c5a5155e 0x10ce40389ef0866) (w 0xbec30d868f0f01 0xb0c242466185fe 0x1e0618e8a82890b 0x19ca1bec0e306f9))) (q (q (w 0x209408b467380ae 0x126c03a805d00be 0x124a3e7c2431566 0x2cac1d1800b00ea) (w 0x1984242449382a2 0x198605b802e890b 0x6c2051c0a31529 0x166402083450916)) (q (w 0x39454a888d0fca 0x155426640418652 0x22c5c983a30a0a 0x110c09c83eb1682) (w 0x2caa1a2c4190b4a 0xd121f5c1511152 0x2a5c07184430d2a 0x2b340a883eb0016))))) (q (q (q (q (w 0x1d3c05984190b4a 0xfae5c98a0c868b 0x54455987cb0155 0x2ac20083a28157) (w 0x220a245c2431566 0x13360db822901ca 0x23447a84d515c9 0x14160a880e50802)) (q (w 0xfd427183ff0735 0x81418443ff8952 0xc2607b83e8840b 0x1b403987ff07a5) (w 0x1a560a8848a8b33 0xc43b281f91601 0xc04257855f0bde 0x157e11f87888063))) (q (q (w 0x12bc1f8855b1559 0x1d9451589b68bdf 0x134a3e5c70f0e52 0x134e2d285730f92) (w 0xb043f2c0c11569 0x1c2c19b833b0ee2 0x1d943b180cb0d56 0x16dc3ad85d909e6)) (q (w 0x9240cd83010952 0x19cc5aa45d9829a 0xcec4de898b1772 0x1a3c30d889b0e16) (w 0x27f438e871b0d56 0xecc2af8249029a 0x17bc2ec8ae7075e 0x53408085c70f16)))) (q (q (q (w 0x1e0c269878f0602 0x221a1d9c45f018a 0xc437c84ef1672 0x2b9c23f84af07e2) (w 0x7e43f240318602 0xcdc19d87710582 0x32c06786ab0e16 0x13cc42f87650ec6)) (q (w 0x53425485b70eb6 0x110a065c3010492 0x29041bd82951776 0x16a443989950746) (w 0xe941d783f506f7 0x171c1d980cb0062 0x1e3c0a684190202 0x3143c1845f09a6))) (q (q (w 0xdb443680128063 0x1c1c41686bf1022 0x1bdc27786b10e06 0x2b9c23f84af07e2) (w 0x90c28284928027 0xfe442c40cb8daa 0x32c1d9c767052a 0x53422684a908ff)) (q (w 0x124e3c184d30f1e 0x1c245e285b30f11 0x1aec36087a1105a 0xdf435c800b0d7a) (w 0x32c4ca83a30ece 0x10642e388730daa 0x1e0c269878f0b5a 0x16ce0fe87388abf))))))) (q (q (q (q (q (q (w 0xfd42af837b0f15 0x124c00983a5075e 0x4042e380310efa 0x134c3c7814d0832) (w 0x1fc422f80c50f06 0x172436386bc8027 0x1e24280850d071a 0xf2c1f8836d07d6)) (q (w 0x28343658417069e 0x2dc06088a70c1e 0x1df4124819b0e9e 0x1e0c23184710862) (w 0x11d43c5814d0ede 0x117c009878d08da 0xa41e583b88063 0x27c405b862f120a))) (q (q (w 0x18f43848a9b0182 0xd3c1c786c50d82 0x1d9c14a83f9141a 0xda45a0813902a2) (w 0x135c19480e5152a 0x1e3c20c84dd0862 0x118c238803104e2 0x11d43c787830ede)) (q (w 0x117c009878d08da 0x3045eb40318a6a 0x53418089c50bde 0x1294267847e871b) (w 0x241c29443b9829a 0x20b430388a70a02 0x1a8435286cb148a 0x1c7c0e980c1016e)))) (q (q (q (w 0xbe45da8ac90bde 0x105e0a685b10586 0x229c1a08029070d 0x30405b86cb0a76) (w 0x16c416185ef0e3e 0x275c156447f829a 0x1b0435587cd0e12 0xd3c1c786c50d76)) (q (w 0x11fc17e8303141a 0x8d43b3829507f2 0x4ec09c80f702a2 0x110c1b48b41082e) (w 0x1df42d680e50772 0x10643c5814d071a 0x3040f642ad8b62 0x53418089c50ff2))) (q (q (w 0xab629a82ac871b 0x118c238845f0062 0x11b43c184750ede 0x102009c0130f1a) (w 0x5a43fb403189ae 0x1c3c39487570866 0x20e424282ff05f6 0x1e24299878b032a)) (q (w 0xb0c018877d109a 0xa740a6805b0832 0x2f143c44041865a 0xa4483800b11ee) (w 0x30447380b70c5e 0xee621886590c0e 0x1e944ea821d0d65 0x1a943838a17067a))))) (q (q (q (q (w 0xe343be86d50772 0xb0c0a680410f1e 0x11c423187830ede 0x117c009846d08ea) (w 0xe3626a8b8e8083 0x1d4203899d0ef1 0x105e0a683b302a2 0x1e34252876f132a)) (q (w 0x15ca219c45f0082 0x105c1d1447f8b52 0x21cc0a683b31482 0xe941d7837a882f) (w 0x12a426f84af15ce 0x10cc23f878f082e 0x108c0a6845f0f16 0x1dbc020878d0832))) (q (q (w 0x105e355808e86f7 0x1e3422f85a50ae5 0xdc030447f8082 0x10042b780ab07da) (w 0xfac5e28231012a 0x1df201bc8730ef2 0x1e244fc81710d26 0x1de401b834f0396)) (q (w 0x117c1d98037941a 0x16c3b7878d029a 0x4c020837b0866 0x98c01b876687d7) (w 0x12a42578ae7075e 0x10cc23f878f07d6 0x1e34009845f00b6 0xdec3b784230082)))) (q (q (q (w 0x27e2009c98f017a 0x54420f84cf0146 0x111420c88e2806f 0x4e00987870f06) (w 0x5543408bc10745 0x4a051c4c50083 0x1a041d14013818a 0xaac131c155098e)) (q (w 0x15e437983a286f7 0x12f42fe43af9066 0x2a9c37e84030746 0x1e843d7802e87d7) (w 0x30405b865f0c36 0x27c42eb870f0e0a 0x1ee410a402f87f2 0xeec2bb83a3012a))) (q (q (w 0xccc1178a7d15f6 0x5ba117c2e9061e 0xec43bf416f832a 0xeca174c7f10026) (w 0x117c11743338296 0xba43c1846f0ede 0x8be009877f0f0e 0x3d447688a10269)) (q (w 0x267a06ec15301ba 0x207c3d787ab03ba 0x14407786350c66 0x16c40608751016e) (w 0xc343be82e98492 0x138425787ad02a6 0x118c23880130efe 0x2d2a1ddc4750ede)))))) (q (q (q (q (q (w 0x1b2a1f6c3f10fbe 0x1d4407742e985d2 0x2dc332805180a2 0x1f3404081dd036a) (w 0x1c0c31e861b0f5e 0xfc4277870f0e0a 0x9242d880c105d2 0x1b402f83e0883f)) (q (w 0x45a1f0c1530eb2 0x54c07a88ed021e 0xc3c4ca8bcc8867 0x174210815d0916) (w 0x272c219800b010e 0x107c0a5876707c2 0x54c186441f82a6 0x1d9c14a8848861b))) (q (q (w 0x107c186877c8843 0xeec120878d0f0e 0x4c3bf845f0482 0x11d43b7846308e2) (w 0x19b21ddc7870f1a 0xe6c5e2800b0052 0x34330441f81ba 0x2c32f861b0f42)) (q (w 0x233401d86c50d7a 0x1d4c1b48139141e 0xee454a831501ca 0x106402d82e90efa) (w 0x54c06e841f0f12 0x129426f84e1095e 0x11c4009877f08be 0x1dbc236878308c6)))) (q (q (q (w 0x16a454b403b88ea 0x304182893c883f 0x5bc574885f0422 0x5be12485b1032a) (w 0x8b2108c9f31529 0x8b60a9840700ea 0x265411683330ecd 0x5bc3be83150422)) (q (w 0x106401485330f16 0x5be5e289cb02a6 0x2c06e838d1419 0x216a0b7cbc502de) (w 0xba41f885d712d2 0x22840f042e980b6 0x1d9c0c6875905ae 0x16a4174814b11d6))) (q (q (w 0x54c20c80850f16 0x21634d816f0f12 0x3e41f288770745 0x39454a8b290272) (w 0x1064042877d062a 0xc54108408582a6 0x107c3c580550efa 0x106404289cb0016)) (q (w 0xec0b7878902a6 0x11b43c184750ede 0x4c3bf847108c6 0x2edc031405588be) (w 0xb5c1738189004e 0x54c03d8361023a 0x1d9c0a5802e804f 0x2654013800b045a))))) (q (q (q (q (w 0xec0b7878900aa 0x1e0c23a876f0776 0x1dfc117878d08da 0x9e22f87870026) (w 0x45c4ca83c10859 0x54c01380f501ba 0x1dbc009877f08be 0x11b43c1841908ea)) (q (w 0x9e3c3822f0f1a 0xbe022815d0529 0x1e3423a88bb0edd 0x9c3c78787045e) (w 0x1df2013c0130efe 0x109a00dc01b03c6 0x1e0a01dc4bb0982 0x1e343b784790c9e))) (q (q (w 0x4c3bf80270036 0x1ee130888480ab 0x2160b083a7131d 0x4c3bf802700aa) (w 0x1b402f83de8027 0x54c04681391396 0x13341864027846e 0x2a02ac2610b5a)) (q (w 0x3761f089cb0866 0x3d63f883b1131d 0x37208ec9c901b9 0xe8c5e68489010e) (w 0x9e0a98995004e 0x37624d822d01b9 0xb2c3324027804e 0xfd43d6416f857a)))) (q (q (q (w 0x229c0b7886510d2 0x16c41248ae90336 0x2a6c3a8816e8313 0x1c3c381863d0102) (w 0x16c41fc886909e2 0x29040d4811c82df 0x6243c5816f0ece 0x47645d878f0026)) (q (w 0x14c40398a3f0745 0x37401388a1061e 0x1e0c08e814b0ece 0x1e1c06280c1016e) (w 0x54c07a878d0482 0x1543be40278fe2 0x188a013c7f1004e 0x13c45b181f907ea))) (q (q (w 0x18543ad833710ea 0x1eac3e686a90e1e 0x534319863b0c7a 0xfd427840558602) (w 0x1d4435487ad0e16 0x53454583371112 0x2e743bc40dd8602 0x2d8c3b384a907ea)) (q (w 0x3d641784eb09e2 0x18544d780cf0059 0x1a3c3e68875148e 0x3d438787030d56) (w 0x2dc06e82c1056e 0xa7c3c6849d0182 0xb6124814d0026 0x13c208ec49d09a5))))))))) (q (q (q (q (q (q (q (q (w 0x1aa438784eb03f6 0x18d431d863d0f5e 0x272c2cc8a3e8353 0x2ac3e7805f0746) (w 0xfbc121874f02a2 0x13ac2788767094a 0x5340f0c013105e 0x135c512878a83c7)) (q (w 0xbe417f85af1382 0x2b6c56485c10ba2 0x1c14355868f0f5e 0x30405b81e30e1e) (w 0x1e3c08e878d0586 0x1e1c3bf8013005a 0x32a016c98f0492 0x1cd41c741e390e6))) (q (q (w 0x1c1c31e86bf1536 0xa5441783f90e1e 0x1df421881e30ece 0x32a0f1c49d144e) (w 0xfe415687670912 0x219443484a907ea 0x78c3c682c30b62 0x53400980c1016e)) (q (w 0xb43be87870efe 0x170453481c88197 0x1aac3d78ac9067a 0x4c0f0870f0e0a) (w 0x10143c682c3029a 0x1dfc065877d0f1e 0x1fc44c7802d0f0e 0x16943f04027804e)))) (q (q (q (w 0x265424d822c805b 0xc54595800b0422 0x106436a850501ca 0x7263be80cb82a6) (w 0x199447b80810ca9 0x20605b80c10af6 0x71c15e82270cf9 0x180c45386710102)) (q (w 0x1e2c29987890cb6 0x9240b781890546 0x16c05b80c10026 0x1e3c1d8878d0b62) (w 0x110a040c77f1176 0x26541d1813907ca 0xad41dc85310936 0x4c27888690e0e))) (q (q (w 0x39436a85ad0832 0x32c3b3416f8efa 0x1df418a816f07f2 0x1e342d881530102) (w 0x1dfc45d878f0762 0x17044ed81bc8103 0x1a1c34587af0c02 0xa8c0ca88e115d2)) (q (w 0x1702065c5b10492 0x23ac132857b0eae 0x1e2c299878902e2 0x4c12482a30196) (w 0xec43c685b100b6 0x7243bf88bb0f1e 0x2040a580eb0ece 0x1e1c3bf80b70182))))) (q (q (q (q (w 0x1aa438580f48103 0x237c04782c1056e 0x534124805501ba 0x13c45b183fe80ab) (w 0xee4352870709d6 0x1e3c02a877d0daa 0x534009811d093a 0xfc435583fe80ab)) (q (w 0x1ba443488650eae 0xe8a047c2c30b62 0x28fc3c480cb87b6 0x21f43be8ad7109a) (w 0x1d3c26b80310b32 0x1d9c0a8808f0f1e 0xb0c47388fd0192 0x4c02a878d0352))) (q (q (w 0xcb414e814d0832 0x1fc406080b70102 0x9e4c780270f0e 0x7407b81f503a1) (w 0x2f6c4ce8061022a 0x57420380750a92 0x227c1d1401d848a 0x10ea018c5ad0a0a)) (q (w 0x16342cb834103e6 0x185c402894501b2 0x2af202ac2eb0a8e 0x2d0454a859f0072) (w 0x9c04287f08073 0x193c3bf40818efe 0x23e26289f8810b 0x1114247803b075d)))) (q (q (q (w 0x9c4b7898e81b3 0x291c075829e81bb 0x1d5c347838b0efa 0x12441f5878f0dd2) (w 0xb0c0138013088a 0x3743c6898f0102 0xe409c40138fe2 0x6dc1878346804f)) (q (w 0x9a040c8a302a6 0x13d40de402781ca 0x2fa401d40dd8322 0x8f44a7403b8982) (w 0x4e201bc4cf006e 0x2d9207ac2830d0a 0x52c21041158786 0x12ac430411d8ece))) (q (q (w 0x5761b7814d1662 0x304290824d1381 0x92413e81b503ba 0x5be4c087af0b62) (w 0x2c1f480891761 0x23447a89d1174e 0x43c4ac40898802 0xf841a183a3174e)) (q (w 0xd3c45982610f9e 0x1b5404489c9085e 0xbe4122816f0efa 0x26043cc87670ab2) (w 0x1d8c0a989f117f2 0x1a3c30d86c10e06 0x1bac3d386ed0ede 0x208428986ef0dce)))))) (q (q (q (q (q (w 0x1dfc26e84ad0892 0x1e2c458878d0b62 0x1782087c0130f0a 0x27020b7c39d07fa) (w 0xc14280868f02ea 0x208427987890dde 0x92454884a5047e 0x1e1449f85b115d2)) (q (w 0x5c605b80c10026 0xe7c4ac80230db5 0x8e20183c30746 0x5d6248816f02e2) (w 0x12440ba840902e1 0x1e3c3c6878b0fe2 0x5d60108ab682e3 0x6263b784910bc2))) (q (q (w 0x1dbc248816f0046 0x8c20481888047 0x1df405e876f00f6 0x43c3c387d502e2) (w 0x8e3c788b10efe 0x1e1c3d187cf1019 0x15b41a68a83094a 0x274c1d182d7005e)) (q (w 0x2f43b781530e9e 0x1e141b7893f0482 0x1ee18e86050026 0x16bc2e889150e99) (w 0x12942fc85f70ab2 0x11d416685a71122 0x4c3c2836f0286 0x100c241410f863a)))) (q (q (q (w 0x20320b8c6050902 0x129400587a3045a 0x2724521802f1202 0x1124087876f0daa) (w 0x115c1d181710f0e 0x181403d877d0b4e 0xdbc458878d0046 0x4c3bf87850f16)) (q (w 0x2a6c14789f08047 0x2f3c0d98534805f 0x10d203dc0bd0ede 0x1cc41cd85ed10a6) (w 0xdac1b886030cda 0x2b642e08738821f 0xd3c1c784e507e2 0x156404489c9085e))) (q (q (w 0x1bb43b18bf91302 0x16c473810f0872 0x1aec3818c1f0a6a 0x9141eb874d0c66) (w 0x1b5401787670182 0x12b4289876f02a6 0x1e3428e878f0b62 0x13742248785070a)) (q (w 0x8c03d83150026 0x165c34e410f8efe 0x18142b28b17165a 0x1ec18a85ab021e) (w 0x4c3bf84dd0892 0x124434d410f8046 0x4a63f880130252 0x8c087878700f6))))) (q (q (q (q (w 0xd0a011c98f0efe 0x68c3f8815305ae 0x3241208261050e 0x8c069877d062a) (w 0x1ee00987850efe 0xb9c045845b129d 0x9141d6808905ae 0x12b4292811d0ab2)) (q (w 0xdbc26e83150f1e 0x2ada087c1530f0a 0x169c58b83a3030e 0x1dbc36a810f0c0a) (w 0x13742248315017a 0x22c43c6878b0026 0x34c3be80c900f6 0x4c3bf87850046))) (q (q (w 0x8542ce821280f7 0xb5c2b481ad1236 0x54c2d583150692 0x3dc1f48208821f) (w 0x54c18a824511aa 0x16ac05e876f021e 0x34c3be80c900f6 0x1dfc00987850046)) (q (w 0x43e2f5897880f7 0x5bc08781750785 0xd2c09487f10922 0x32403d87870faa) (w 0x8c069877d062a 0x263c3bf80130f0a 0x2acc58a84868047 0xfbc07f80ab015a)))) (q (q (q (w 0x140408e819d02a2 0x1e141b7823f0f12 0x2be203dcbe111f6 0x8d416f85bf063e) (w 0x12b43be807b0456 0x1ee0a687850ca6 0x1e3c3e486ff1795 0x1e345f0849d00f6)) (q (w 0x1b5c238886080f7 0x16c4256867707da 0x1bea087c2c3029a 0x30405b866d11e6) (w 0x9240698a330336 0x5341b78b310586 0x1e2c01180130f0a 0x2c5d3863e8253))) (q (q (w 0x15ac46d842b06c6 0xca43a781870746 0x1a5414a41718daa 0x12940b84175808a) (w 0x53422887a30f12 0x1d3c0ba878506de 0x1ec06287830f1e 0x1dbc01180130892)) (q (w 0x2fea0b8c787017a 0xfd41d188690ad6 0x12940ae83a508e2 0xb0c0a680130f0a) (w 0x8c06287830e9e 0x1a520aec0bd0ede 0x57408e818981fe 0x1df436a817101a2))))))) (q (q (q (q (q (q (w 0x43c3c7874f0252 0x1ec06287831662 0x53422480bd0ede 0x1e2c1b780230f0e) (w 0x1ee29a80130f0a 0x1bba087c3f510c1 0x3340878b51082e 0x12b436b87a310b6)) (q (w 0x53402d874b06de 0x1e3c17987d0823b 0x2f43b7849d023a 0x2f843c5893f0efa) (w 0x8c3c2878d070a 0x47603d87870026 0x239c46684df0351 0x572094c05b029a))) (q (q (w 0x1df41b7812901a2 0x1b34125878f127e 0xb0c0a680c50f06 0x4c3c284490f0e) (w 0x4a603d8023023a 0x4a436b810f10b5 0x1e2c1b78b310e96 0x16c0a680130f0a)) (q (w 0x8c3c3811d00f6 0x1e0c36687890a66 0x1124161814d018a 0x1e1c03d811d0f0a) (w 0x10aa03dc0230026 0x1d14020410f86c6 0x2f8424780bd0ede 0x1e34252807b0026)))) (q (q (q (w 0xf0c3a283a28083 0x1e3c3928760817b 0x15643c487c915fa 0x176c2be823f0b5e) (w 0x8ac05e854d0806 0x123c3f88a1b02de 0xe143c5807b17c2 0x10400987850f1a)) (q (w 0x843f18788823b 0x2f42a684410242 0x286c247816f064a 0xa7449f877d0fe2) (w 0x123c3c58041023a 0x1e143c6838517c2 0x1ec0098023065a 0x12443a782628083))) (q (q (w 0x27143c1878f017b 0x1e143be80d3018a 0x8c020807b0026 0x2b440ec866a823b) (w 0x7bc17a4121867a 0x1b6c4ac85310b8a 0x5761928a768253 0x67c2078ad10e3d)) (q (w 0xe8c0ae8bc303a6 0x182c1cd83a50252 0x3240688b5d0f06 0x3bc06080c5016e) (w 0x55416185c7065a 0x16c4252811d00f6 0x12cc25880410046 0x4820b8c0130f0a))))) (q (q (q (q (w 0x1ba42e78a170ed2 0x18ec3d787cd0d52 0x12cc0b886350c66 0xb0c00987850b62) (w 0x1e42090c0230082 0x5c62d383290d02 0x8cc48c8ba71785 0x11414a87c70812)) (q (w 0x4740b8878f0242 0x1ec3f88155094a 0x2dc0ee80f28323 0x1a1c0fe881f0f5e) (w 0x2584180897b14d6 0x16c4161824901a6 0x1b54094818881e7 0x8c19680c50f06))) (q (q (w 0x203c22384f68337 0x23bc037808d09f2 0x66c3be406f929e 0x4c3c284b101e6) (w 0x40425280410b8e 0x1d9c03d87f102aa 0x3ce01181910292 0x2a4c0cecb35088d)) (q (w 0x1e3a0d4c40902aa 0x5243b381a901e6 0x1ec01180130322 0x13f2079c7f1094a) (w 0x24fc0e24191833a 0x1ba437a85ce833b 0x29244a741b38b62 0x1820dbc32d04be)))) (q (q (q (w 0x23404383a300e2 0x8f44778b1b0156 0x1e0c2488129036e 0x12942e3832d018a) (w 0x5243b3840902aa 0x1ec02d87f10242 0x104079819d0efa 0x1c600987850046)) (q (w 0x7c07c8bd50745 0x203c0308b1b022e 0x23bc039808d0f62 0x1f4c08e401f847a) (w 0x1fc4079c1710352 0x8c00980710f1e 0x2e2a038c4a500f6 0x260404e80a107a2))) (q (q (w 0x1a8435387cd0c4a 0xc0c33485370442 0x2762d8855105fa 0x1d9c0cd87cf0785) (w 0x74c12f8067013a 0x182c30f84910cd2 0x30405b86030f06 0x154418182fd018a)) (q (w 0xb0c2e3832d0dae 0x16c403d87f102aa 0x10403886cf0efa 0x19e00987850046) (w 0x36c5d380ff0f8d 0x1be0aa806e813b 0x1d4054812d022d 0x1bc26483c3101e)))))) (q (q (q (q (q (w 0x1d9c2048243013a 0x1b3c3be80670292 0x8c02080130f0a 0x1ec3f8815500e2) (w 0x1be26580f280cf 0x8c00980670f1e 0x1582033c7f100f6 0x11f44c088b30732)) (q (w 0x1f3435f835d14e6 0x1a9460481690a82 0x67c44b86a10d46 0x1ad437c8a530f4a) (w 0x180c336860b0e62 0xbf406280c1016e 0xb0c36b85510606 0x55400f40a98b62))) (q (q (w 0x22740d8401f8812 0x253c34f82870786 0x554052801f176a 0x12443c140a58812) (w 0x74407b80c5022e 0x2e9c00f806d133a 0x1d9c20480a501c2 0x4040aa80a90292)) (q (w 0x1e14367877d0fe2 0x10403d84dd0026 0xcb4033829d00e2 0x4c037401f8046) (w 0x7c3c7807b0046 0x12fc4a7401f8fe2 0x1fc434a8233013a 0x4c3c286cf0efa)))) (q (q (q (w 0x11403880230082 0x7c14a840900b6 0x1b240c8402380f6 0x1e3c3f8815f1566) (w 0x16c20482430046 0x1ec00f8045052a 0x8a416b40138026 0x1e3a00fc8a30102)) (q (w 0x17a2011c46d1052 0x1ce43ee404190aa 0x19e18783d2808b 0xc7455882b31485) (w 0x272434d406f894a 0x25d2038c9b30c0a 0x11cc3f6407b8b26 0x1c5a040c14708ea))) (q (q (w 0x1a444038a4f0b6a 0x235419f88ae813b 0x2a62478be0814b 0x1dfa05bc4cb02e1) (w 0x13aa060c78d0036 0xfd431540c590d6 0x1f435240db88e2 0x3845e4825c80fb)) (q (w 0x12bc1f640f384ba 0x1b44ac8694822f 0x17c208ec00b00be 0xdd402041218d12) (w 0x2a020c4b30ab6 0x68c14441299002 0x28e43980a2825b 0x57e222848f075d))))) (q (q (q (q (w 0x6f20b4c40311a5 0x1314013409b8136 0x1cec60d869082e3 0x51c0c8ca55130e) (w 0x7c426085c28337 0xd0422e419d8746 0x7165da8a02836f 0xbda0e4c4d5139d)) (q (w 0x132c05e41d988e2 0x28e24b80a2817b 0x23d45da830903a1 0xe8a0eec08d0802) (w 0x2a0f0c531115a 0x1cc0368bb50236 0x1ce36a80f912b2 0x2e4c4a78b1103d1))) (q (q (w 0x1ce03989c909b6 0x46e0cd86451079 0x32a0f1c51704d9 0x3942998505006e) (w 0x20742cf826c806f 0x592065c01305e2 0x2cc10389a1014e 0x24bc00580610362)) (q (w 0x2a540138039007e 0x16b420c8363071a 0x9540e28bb501ca 0x3643c341e98026) (w 0x91c5d6884681b3 0x33c4bf821904d2 0xc040a6819504ee 0x3b20f8c01300b6)))) (q (q (q (w 0x7c415a8c0f1096 0xa6413b85190ede 0x142413881950602 0x1e3c3bf814d00b6) (w 0x1e34299878b03ca 0x7a20f8c013047e 0x14cc26e8b750be6 0x1df412a823f0f1a)) (q (w 0x29a0f9c01303e2 0x1840d881650462 0xdf40138039125e 0x296c4ca808308ba) (w 0x7145da842d0932 0x2b740c280df03d2 0x137411f841904da 0x9542d6878d0a66))) (q (q (w 0x4c0f981f10efa 0x261c52a811a8073 0x1aa438787cb01ba 0x18f441687cd0c02) (w 0x20e31986390c76 0x10b410381b714b5 0xe416e81e9038a 0x7c43be825515ba)) (q (w 0x1e3420c85470a66 0x36400984dd047e 0xf742f140398f1a 0x60c0e8856f0afa) (w 0x16541a08b9704da 0xf9c3188a5b0b1a 0x151c30b880508b2 0x29e009816d0832)))))))) (q (q (q (q (q (q (w 0x1e3206cc5a90da5 0x154201cc039014e 0x19945d6819f0b72 0x1aac57b89d50f3a) (w 0x1b5c06a88230e1e 0x2e8a053c14d095a 0x1d1c3be811b927e 0x1f143b780a70f1e)) (q (w 0x1e1426e84490a8e 0x8fc3bf878d0072 0x1e2c03e833c836f 0x15bc2be8533042e) (w 0x16f42168b9307fa 0x26b42ef82b50b2e 0x151c2fd88051412 0xe43c284230a12))) (q (q (w 0x1e1c247823f0efe 0x6de009878d036e 0xf9c318859703c5 0x1124009816d0a8e) (w 0xe43c681b70036 0x6de00987c08073 0x78e164814711d1 0x9b20f8c01304b1)) (q (w 0x7820f9c24702ce 0x9fa0fcc01305c6 0x2de20fdc8e511fe 0x7f613f827b031e) (w 0x81e1cd80bb0c1d 0x24da104c55b0cf5 0x102c403842908be 0x1c3c21b82ff1512)))) (q (q (q (w 0x18cc31e87a711ca 0x1dbc3cf817501de 0x299c49d84310892 0x1e1c069814d11e6) (w 0x84e47288448423 0x1994002887f0a55 0x18cc16380ef001e 0x34c49d88e50426)) (q (w 0xeac522400586de 0x240c21f803a801f 0x2a2439d403b888a 0x1eac30e870b083a) (w 0x9dc07686550cba 0x53402d819512fe 0x14245d180130602 0x8fc40a87870072))) (q (q (w 0x1b145a68442842b 0x225459d88630192 0xd143b383f90446 0x8fc02d819509ae) (w 0x20543c3814d0832 0x4c10a878f0b4a 0x8e40e442159746 0x91445681f9147a)) (q (w 0x252c1ca876707de 0x3400b889b0016 0x108c0768a190cba 0x65440a878700b6) (w 0xb8c0a985310166 0x4c06780c90ede 0x9f40f984548393 0x18cc31c87ab0c02))))) (q (q (q (q (w 0x19a0f9c013032a 0x100447a89d11396 0x22b40fc8995011a 0x7cc54d8767048a) (w 0x20543c381530392 0x2e8c009876f05c6 0x8fc28482150efe 0x1e744ff40678ede)) (q (w 0x69a0e4c0cf0d42 0xa6c1b481c90c4e 0xcb40a181010192 0x1caa0d3c01309ae) (w 0x1c3c53885d51512 0x18d431e89370f5e 0x1e3c0d380ef04ee 0xcb416481e30532))) (q (q (w 0x11d40a1805b04e2 0x1eb446c41a7832a 0x1d4432e870b1512 0x6540a180bb01da) (w 0x19d411340ed8026 0x13c40c881d507f2 0x1c3c06e8455037a 0x18f441687cd0c02)) (q (w 0x50c02d86330c72 0x3b407740dd832a 0x11d40a1805b01ba 0x2e4c2ca855481bb) (w 0xb40258b170746 0x4c2d2831d0c0a 0x69c3bf80dd0f1e 0x8fc03380390a12)))) (q (q (q (w 0x1c7a016c7851746 0xf6423d844f0eda 0x1f9c47488d70972 0x65416481410602) (w 0x21602d80850b62 0x2143c789cb12ad 0x19c11f80390a12 0xb43c38445037e)) (q (w 0x120421440678f0a 0x19c3c58085923e 0x10640168787088a 0x1004055402d8f0a) (w 0x1dfc0178767048a 0x19e0698bff095a 0xb6016811b047d 0x3763488b9903f9))) (q (q (w 0x111401d81bf01bd 0x3845c2403b8b5a 0x3b600982550356 0xe0c0f080630085) (w 0x7440ae81ab0122 0x554248811901ee 0xa4c3e0404381c2 0x219c47e40638026)) (q (w 0xad401b81e90ece 0xcb420c823f04da 0x17cc299803b0f0e 0x4c016877d04aa) (w 0x117c599865c8123 0x7a43b38a0d150e 0x17cc0488167006e 0xcb411f82550ede)))))) (q (q (q (q (q (w 0x1df401d87870a66 0x15d2048c013005a 0x152c11e83c707aa 0x95429981b1038a) (w 0x15f2070c0130b5a 0x714136820f0a2a 0x3840e589530462 0xa41b9862b07de)) (q (w 0x1d9c05a862f0192 0x20c47e80bb11ce 0x24408082c908ea 0x16c12a85c70bca) (w 0x1064299878b047e 0xec3c38035065a 0xe4016877d0f0a 0xfe431540838026))) (q (q (w 0x7a43b3836910ce 0x17cc07280370536 0x14cc11f805b04aa 0x1e1c01a832d0832) (w 0x4c016877d0076 0x72c0f48a0c806f 0xfc1c381b10946 0x394194896d0536)) (q (w 0x95429980390b8e 0xb43be803b0b5a 0x20c3c780370026 0xde1968785047e) (w 0x1ddc5be895501bd 0x16b401b877f0526 0xb43be82550f0a 0x8c404440378026)))) (q (q (q (w 0x7c40398bb503ba 0x1dbc06481510be6 0x29c3d184210ab2 0x9542f284ad0a4a) (w 0xe426e80350862 0x1df4299878b06de 0x8fc02d8037005a 0x43c005403b8026)) (q (w 0x2b2c1d180ed04ea 0x17cc0c3879f0daa 0x1df419485a704aa 0x175201fc013005a) (w 0x18d449b87af148a 0x1dbc16484751026 0x142401d878f007e 0x1b2c21884dd0892))) (q (q (w 0x1d2c1b780db1662 0x16c299878b0072 0x1df401a8037047e 0x2a01dc013005a) (w 0x124412a80430a5e 0xfe00981550daa 0x29dc1e9841b1501 0x10e01081550922)) (q (w 0x10b4319840b1685 0x3245d380ef06c6 0xf0c01f88c30086 0x17cc2488021176a) (w 0x16c299878b04aa 0xd401b8431047e 0xec3c3802d0efa 0x3f41d1403f8026))))) (q (q (q (q (w 0x88c03e8b5a8087 0x4d44f6804280e7 0x2da2021c3c302b2 0x12c41fd87af08f6) (w 0x1e8c46686350966 0x10c0e8407d81de 0x2a040304043976a 0x23405684810836)) (q (w 0x9b453681ef010e 0x1e6c0218183047a 0xb43be82550042 0x32400981590812) (w 0xb24039876700fa 0x108c284803f0ede 0xdbc11f805b0072 0xd4299878b006e))) (q (q (w 0xec3c3802d0efa 0xd7c3c840218026 0x152c491832912ee 0x169c2658bd30306) (w 0xb43be80210f1e 0x86009803b0f0e 0x36c4ec80b5040d 0x50c25681171662)) (q (w 0xee2d8836f00b6 0xe401d80630f0d 0x14cc3c58037047e 0x843bf86630ede) (w 0xde009802d0efa 0xdc3c78ba712c9 0x843bf829312aa 0x4c016877d04aa)))) (q (w 0x15440b5819e8043 0x1a441cd8b5d0c1a 0x2cc406d87a30aba 0x5342568525022e) (w 0xb62d8836f00b6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1026874047126208553),(2,170158299035692591615178423727513623822342),(4,125358822826131),(7,4021840617514879008812),(9,53),(10,1315079681447624741),(13,16980385985),(14,567038502562249392802302664745),(15,106115221397544),(16,1876181),(17,76771401668444378297237526),(19,69521425950588290358050857),(21,1139536065151549495),(22,38388006922706997456937001),(23,53332622360593),(24,65289927277976610376171665),(26,100609676443681),(30,77078097834450904772182199),(32,4686022490507453284431),(34,172883715191818427759699143814965610512416),(37,17114521772),(38,1477228511097069575),(39,1333121018260430853),(40,14647975832659765116932),(42,9335083944373386748061),(44,2398355975301677449233),(46,79723788034088),(47,79723788017704),(48,75325540171817),(49,15101075639),(50,14021056788617746849869),(51,4422077848227684806142431786098743),(52,1032479775422553786822154231825),(55,1148524020469309535),(56,9408798850427991097501),(59,8117526766917321523252),(61,1148539963522310316),(63,1022608294705032899583736995880),(64,37782510954693659789369373),(66,8523409190731657158866),(71,8302003207706040836241),(75,113260906021007),(77,89463499208690977533468680),(78,20771155050723648655201906370292318237),(81,139103322169501),(82,67102504265087619664421014),(84,139103322218710),(85,8043717261627418091656),(87,463926292795531286),(88,1270064574820999191),(89,118208037281844),(91,140202833535133),(94,140202833780893),(96,15100510272),(98,7139715218935050282448373504278556),(101,1139529467276066973),(106,119989466688488443333648413),(107,292768063391186961),(108,1040449725517127830),(109,4612122909927138394120),(110,51509532183223251808581183219144400918),(111,118209782145156),(115,968374534258720808),(120,38387896273750158593155101),(121,1148519072331235368),(122,4665503911648129457602633107906601),(125,76169411036720840517574803),(127,80274080735272),(129,1531292598890307652),(132,1441203012411834397),(133,9335115471767049961629),(138,8302025743848535851153),(141,125899920302121),(142,64381203559728006187499560),(144,11474446838077609197630),(147,1026939476592181380),(148,1026939476591558788),(150,74355948497810652570968104),(151,1932114065640579157),(152,1873554075673985065),(155,9408839363031146307636),(175,1139534415682789589),(177,9408807852129016610960),(180,15101280465),(182,139101174472756),(183,123709823770781),(184,69521536631052732615360553),(186,119857303846921),(187,13134568224772871004165),(190,95118829191208),(191,90718635196456),(192,95118829854772),(193,125905692565556),(194,125905155432500),(196,981871040228630568),(197,1026915284114505769),(205,14943448036599069679645),(206,343045504242122885878859804968518721970352),(207,1819524072808636460),(208,732949363068065805943653335046),(209,100617059360808),(210,100616522227752),(212,9408852909568182952081),(215,1040435979809603719),(217,7707630123940087290879244996411420),(218,1720444882952609847),(219,15101075640),(224,968374537145409671),(225,472950223541218124266982146088),(226,968374537145385126),(236,1837537373954220110),(237,1711436586065436741),(240,7859240820288339026065),(242,1148557008570081332),(243,8322211925),(246,38386973868998525683163140),(250,8707732500884695056524),(252,7859240823037118095505),(253,68627683438511852894578252223651176470),(255,63477898215842392940002299460090019884),(257,38388006841624609830469661),(258,4095465449378181201964),(260,2576175538225075444892966731825181),(261,101717106917416),(264,4543787151456851658674990221688860),(265,215422725435855409591183736854),(271,15385156547615750807578),(277,11879702568),(282,12483698728),(287,1876008),(288,12953460776),(296,2029371555881054167044),(297,19042574141505591390339090),(298,12282388532),(299,12550823988),(301,4612235510914549817373),(307,846777896962129972),(308,103366442500148),(309,101167016476724),(310,103366039732276),(311,103366442385460),(313,314474552120465860267145093161),(315,2287643984012358369288),(320,15975159621249294188566),(322,9408879915220947337256),(323,855785096552431766),(329,106115288719412),(330,1179657),(331,106115287646248),(332,105565532897321),(339,1148539963723669556),(340,160950945486661509220533534742),(341,1148541614736203933),(343,1148524020133584948),(344,140204712583220),(360,38385719337267581029810204),(362,106115557187636),(364,1603340847884836949),(365,102815344336948),(366,139100905914420),(368,106115557072948),(369,106115556941876),(370,557135888831655108978899394705),(374,103915459944500),(375,1139511322648936488),(376,139100905775156),(389,1927609368179474524),(391,12953575596),(392,9076811516241478590662),(393,1031430430359216180),(397,9076667382909312073768),(400,140200551833772),(401,609137833626438655983547187375),(405,77077212075463598836686900),(408,4685909891720541683777),(412,37783433323425292444385340),(422,17114579119),(427,812115869738448601275930050566),(429,3210102802482377187336),(443,56630687752199),(444,3763523147339181645830),(445,9408852909568586080413),(446,9076798001593970188423),(448,1148541614467678398),(452,1126023616599310493),(453,123709488275639),(457,846777893941313576),(459,12913153249393488019533),(461,224306412503116),(464,1531277205459083332),(467,123709488275616),(468,1585320401457225760),(470,106115624304785),(472,139102516682909),(473,66498853138102191693479968),(474,15385147562957692182545),(475,125358352932996),(478,77076695566629534834950196),(479,130307430326404),(482,360325355732647944),(484,38387896273750158727315488),(500,932349587209011350),(501,1148541614803321047),(509,3542180230654153293840),(519,38388006873149807692054560),(520,102762089251001896788328454),(522,14648255077280829718532),(526,122112945055167462204842022),(527,1040453574143393927),(530,1071986468787331217),(542,1878060425154437205),(552,311998672632262977013724397576),(554,1333122118241820708),(560,1837521980522930254),(562,314466089861098491197576781853),(564,21104030009139818044563183467112267805),(576,123709890928846),(586,8302034751047588880529),(602,14020088499305101885472),(603,4612235510913610252317),(604,19647332181198188725927944),(606,140203236532443),(628,38388006895683750760792096),(630,631407757716949871962086228020),(639,123709823844512),(641,3394583760616229994504),(642,968387731620339857),(645,1278037),(648,1603338098971279396),(659,123625283092460846325055492),(662,1736860),(663,66497856856305024539598900),(664,986405429000274077),(667,122113314269310597273714705),(668,2695441),(673,123155771826209),(680,38387896201692564689485856),(681,76473007492139706985095220),(683,122113314134169622902423593),(689,886403153092134329877170602060),(696,140200686092304),(709,1927607717301207090),(716,77077212075463599038013581),(720,9408947487359112798260),(729,4095636594410358448172),(733,8781713155056945725626),(750,77077507516135194125549774),(751,10469515297),(755,140204712845364),(758,115465919361883271307444302),(759,4685936918815461326880),(761,1031422182813835316),(766,1148544363515281623),(767,12986944728738264948768),(768,3481897),(771,3449113),(772,213858904293420),(774,1842040971433844782),(775,224851335888900),(776,959351393092788276),(777,15385147558010427047996),(780,38388006882169101574660118),(784,3318031),(787,9408969986663806894132),(790,314473645684265489936201023517),(792,139104060145843),(795,373829008393240583),(797,3514649),(798,3547417),(800,15385147562958229315620),(801,3350811),(802,1819489987679600669),(804,3252517),(806,3350821),(807,123709488275649),(808,3252519),(809,4685936918815998222391),(812,3449129),(815,3547433),(817,106115154288692),(818,217707194990636),(819,213861052039244),(820,222105241501740),(821,224854020571180),(825,1807988108998335414281),(827,38388006895682650913603616),(828,220458121805900),(831,1148541614467506348),(832,123709957972125),(833,8782597832933219882372891819712544),(838,1878068120661958733),(839,3547447),(840,222657145061452),(842,981871040161447976),(843,139103590686805),(853,3547457),(854,1616826354777866278),(855,1603336999258169389),(857,67299307009266403943104664605489987616),(859,3318111),(863,3449161),(864,3481929),(865,197367706468360),(869,217709342736460),(871,4686035996358532931639),(872,4686022490508392587311),(874,117110270566547),(875,51682885238791),(878,828757999954927668),(880,3514709),(882,2810153),(888,32945590051500394952376348),(901,3514721),(902,1148557008100360244),(904,9408947485158680010804),(906,1878069770868924493),(907,4612235510912603635741),(908,3800484193329906098217),(911,37783433354935644885319712),(913,38387896273771049448300582),(921,1261055727171272711),(925,1824027674583752780),(926,3726656681889508229128),(927,3579082725450399875080),(928,7221379674953011108132994792587316),(929,17114456236),(932,1139516820946296884),(933,436896997912608776),(935,140202431127709),(936,218256749289476),(940,8117414157133615865989),(941,1720444883154198590),(949,153935990145041),(952,1585320401457127441),(953,9298230995219213844621),(954,68916446482411162749247630),(957,1139534415548350621),(960,140203706294465),(969,828757449729155124),(970,9076653869361651695668),(971,123709554950301),(972,1720444885033271358),(974,27179327494),(975,120411020501149),(976,3416421),(977,3468379737510031573000),(979,3383639),(980,4685936919365754150934),(981,3383607),(982,1783495277937418316),(983,3416445),(985,1589839396126687324),(986,37783433354953239219109920),(987,37783433323428041827393568),(989,140203706269907),(990,1265563178176782358),(991,3468379744107101339665),(993,4612235513112969232461),(994,1139540462594072733),(995,8301741978034516303912),(996,140204712829133),(998,3383679),(1002,10805313600),(1003,1715907196182986784),(1004,3542202753600629358668),(1005,29319919527919614859411478),(1006,38387896273767753061204000),(1011,38387896273771049649627177),(1012,1148519072331612310),(1013,3416405),(1015,29319919527907518755242016),(1018,463918595073040422),(1022,135802304004148),(1023,17114325164),(1025,1860020734655873062),(1026,139103590645948),(1027,3320765255823988736044),(1028,9408839381174766108724),(1029,103366442246196),(1031,123709890871453),(1032,835624),(1034,123709488275613),(1035,1603336996103946245),(1036,405370700942639110),(1043,9408852906269245440157),(1046,3383655),(1047,1585320401322909713),(1048,314474552415622775944287592494),(1050,7121298999746991915048),(1055,8153915791976446951432),(1056,3121509),(1057,11437553318590417354790),(1061,2629929),(1063,15533946486947016081437),(1064,3449175),(1067,3579091732649654616072),(1074,37783433305411993916112928),(1076,37783433305410893599178784),(1079,1441187618913329169),(1081,139102919516317),(1082,11806488200064608370720),(1084,38387896215219308503482400),(1085,1107986675685048372),(1088,2576175537620538743601358491303982),(1096,29319919527919614054105110),(1106,1531279404817883218),(1107,218254266122244),(1109,118210452439092),(1110,7859236316688711655569),(1115,3173083196499941277700),(1116,846777897297674292),(1117,140202162528413),(1119,15385147566807593812028),(1120,106115557081140),(1121,103915527053364),(1123,12987070831177568526368),(1125,101167016550452),(1127,71333560125763489279221905),(1128,12987070831177568362525),(1130,12953534641),(1131,38386863053417298511839264),(1132,1585335794821480477),(1134,1148553160883396798),(1135,1261038134985228295),(1138,15237402456538739040278),(1139,153934379614230),(1140,38388006873149807557795872),(1144,172884213632034435382883422740594383126536),(1148,9224480046622218576019),(1152,8043753310768690602117),(1154,4649007398023202455628),(1156,76169411045734638318485556),(1157,153933574225937),(1158,37782916814591228576940092),(1160,1441220604597764125),(1163,1148524020200898612),(1164,936844940499099784),(1165,1040432131183337622),(1168,1148557006153965620),(1170,869298094525046944),(1171,7121298999747529670801),(1173,38387490413869084560539692),(1174,2140043014223769698320),(1176,103365099290675),(1180,1720444884026351671),(1181,4611978784842451255318),(1183,56630687752233),(1184,9408708773487305965734),(1185,93694038664121072536961028),(1187,1022420481855488052),(1188,140204511650014),(1190,93694887245879708083363862),(1192,7674714826158011121799),(1194,1031425481684066356),(1195,1148541614467752086),(1202,1148524020133707828),(1203,8781650092566125265041),(1205,1139540462862049332),(1206,1148536114761842854),(1208,846779545021554828),(1209,1720444885033402430),(1211,1130533264211607716),(1214,1842126184927125536),(1217,1148536114828992564),(1218,4685909893919564873760),(1220,1396163717401862163),(1221,170428463505427),(1222,12987079838376621940768),(1225,1148555360443678927),(1226,14967038156),(1228,311998672410875029833604776012),(1229,33551012250551835888664620),(1230,936844940499099788),(1233,828760199649271860),(1237,1603350193599430733),(1238,139102986289204),(1239,14094708658021262041135),(1240,1477236208819634217),(1243,108211847827261846859669536),(1244,3137817),(1245,12987070831176964505665),(1247,68916889244808477129572509),(1253,14429642884),(1254,1720444884831576111),(1256,7674638256168252850309),(1258,11806488200064071442464),(1259,1441220604597739537),(1263,1639378441399271473),(1264,8117495237321145188509),(1265,1396146124343336982),(1267,8117540287062052216884),(1268,14020088501504192159789),(1269,1711436584052072507),(1271,4021840609816753848364),(1275,1612345298024915023),(1276,8191322743263783526545),(1280,1860038328989499447),(1281,968378385771675814),(1285,107606942186589563183054925),(1288,8782592869688267454514465069146144),(1289,115465402853049207104331808),(1291,11806488233050628382752),(1292,3099287206958534279172),(1297,631423777755100336857372131380),(1298,1148555359436914878),(1302,309514329740872988338164072470),(1303,7748194942240954539450896461865004),(1304,14093884496543492988990),(1306,76170591758970140204089500),(1307,140204712501300),(1311,932341890627543180),(1314,4021840617514677665836),(1317,9334908288592877338781),(1318,27179786246),(1319,1819489987813892140),(1321,1819489987478298665),(1322,1585320400316006429),(1324,869298094457880628),(1325,139103053717710),(1327,945824578020921707974638534718),(1329,210561845985288),(1330,3579078225696647258134),(1332,114859759342597481028755488),(1335,1585335794821365789),(1338,123709958094993),(1340,140202833731774),(1341,3579082718850914066440),(1345,140203706294462),(1346,17114456254),(1348,1585335794821341216),(1350,11806208975237504278545),(1351,14093884498192558989367),(1356,7674683292164526555269),(1357,153938137628689),(1360,8302025731200729169972),(1365,11437553318590417354774),(1371,15436906537),(1372,11806353092076257116189),(1376,6936718953624775114885),(1377,1441256895997812796),(1378,1148518522240155798),(1381,1148513574035103796),(1382,1148515222295814196),(1385,38386715538020300621275180),(1386,38388006954232195318456352),(1390,1139536611752910900),(1391,828762948495523990),(1395,37480131907821365579317276),(1398,7708048547674324777418367776727048),(1400,15053115173532311601228),(1402,11843381705806361255968),(1403,11806208965891655467037),(1409,15385147574503101579341),(1410,732948758531360015135107252228),(1412,14020088513049064382509),(1413,999917878961578119),(1415,38386900045993434027507756),(1419,140204243116222),(1420,1477234009930588228),(1422,1648378493358686257),(1424,100615448576132),(1427,2924897),(1432,4612122917624860950560),(1435,11806353092076257009681),(1438,1441205211435089968),(1439,11437445242095434915881),(1447,1531292599561445461),(1448,1540300898462031959),(1449,10920927390935567114248),(1452,180325276221481),(1455,1585320400853245984),(1457,1585336894333091919),(1459,1612356293946564646),(1461,10920675176161825038344),(1462,115465033918169381509677135),(1463,140202833838225),(1464,140203236532407),(1465,14020088513049668362285),(1466,1139528917520515229),(1467,9408852908468671774877),(1475,1783494178157273166),(1477,1216014784571498502),(1478,140204511649982),(1480,1639370194458083389),(1482,855785096552431751),(1487,1878056576125411410),(1488,180326282944580),(1489,1876070),(1491,12282159236),(1494,292767513970974726),(1498,12819292332),(1502,27448221702),(1505,67102135280663800793243798),(1512,4686035998007800348727),(1516,119696643221686663910785053),(1517,7674638256168252833927),(1519,14228693133),(1520,16980295892),(1521,119996218165268932655816722),(1522,114859759342613973703311405),(1523,1720444885033271343),(1526,8781663611061588770958),(1534,222656943792151),(1538,1477288986585784361),(1540,37783433323410446352719904),(1541,14130777953351474946080),(1544,4612140935321771155488),(1545,84628128169806164329422880),(1547,3579082731498989207584),(1550,7708187255893969360900892949749789),(1552,1477234009796354089)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755536 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14c0dd80190721 0x200a00cc6bb0caa 0x1c5c19b86a10b06 0x2c7201bc1470592) (w 0xa9449c81951426 0x21d419b8a53083a 0xe639b814d0602 0x13ac27884a9001d)) (q (w 0x2634609400f9426 0x4c0a883bc8077 0x1e342a3896a807f 0x843c1845f08da) (w 0x3c2e640438026 0x1c3c3ab8765001f 0x16c447482c70d06 0x293c2ab4053829a))) (q (q (w 0x237c52689eb14d2 0x1c14355863d0f5e 0x2f6a039c14d0e1e 0x1f60a880330b32) (w 0x25543c9812b1011 0x1f4005813713a2 0x2b3401f81510656 0xfbc252882f0ece)) (q (w 0x1e3c03989bb09d6 0x843c1850900a6 0xcb414c8043029a 0xfe009877d047e) (w 0x1eac3e686a90071 0xec39d86330c76 0x5342758b6316be 0x6d461087ac8073)))) (q (q (q (w 0x237c5268a53114e 0x1f3435f88751316 0x30c355868f0c7a 0xe438787030e0e) (w 0x1e140f2878f0602 0x10c01f81e70f1a 0x8fc0108783029a 0x1e3201cc0130efa)) (q (w 0x1e0c22f846d100a 0x2e442e8403f8042 0x18d43d780438b9a 0x1bc4097830a80a7) (w 0x34c5e88023060e 0x8e00985b10bca 0x1cec01d872d00a5 0x2d8c2d884eb1512))) (q (q (w 0x6545b5845480a7 0x1f343cc85ed15a6 0x10c3ab874d0cbe 0x16c4348872d0e6e) (w 0x1d64030407380b6 0x113405584a11616 0x139c1f783f500e6 0x2d8c26e80210a12)) (q (w 0x1624075828080e7 0x16c61085030d8a 0x14cc3c5819506a2 0x17342e8854105a2) (w 0x4c2d880210f06 0x1d4c35f8b5880fb 0x843c1835100fa 0x9f40c2893080fb))))) (q (q (q (q (w 0xa406781930016 0x10c3ab868f177a 0x1f439d839b0e5a 0x265403984a909c6) (w 0x52c3b38245003a 0x2cc2258b6300a6 0x16c40a980230f0a 0x8fc08084dd0a12)) (q (w 0x1e343bf82e3007e 0x7600980210f06 0x15c2029c06f09d5 0x1e3c02980738296) (w 0x1dfc171803f003a 0x2cfc3c5401d8026 0x28c452285331606 0x17440ef82d10eb6))) (q (q (w 0x40428485b10b9a 0x1e343bf82e3007e 0x1c3c34780210f06 0x1c0c3e687050f5e) (w 0x1df411f8039003a 0x1bc3ed401d8026 0x1df43c280d3081a 0x22ec00982e300e6)) (q (w 0x843c1801d0f1e 0xe43bf82e3007e 0x112c02a401d8026 0x1dfc00e802117c2) (w 0x14b200ec4dd0072 0x233a00ec01d0042 0x15ac4c940398a96 0xc0c129858a807f)))) (q (q (q (w 0x2e409782c70a3e 0x19dc19884e915aa 0x10340a685b1095a 0x2d7c01d40538026) (w 0x1a9435486070e16 0x843c1403b829a 0x1be00982ec80ab 0x99a039c0130301)) (q (w 0x4c135407d8026 0x22600987928107 0x9a2048c0130f29 0x4c14940a78026) (w 0x2b600982d48157 0x9b2070c01305c1 0x4c13740ed8026 0x31e00980c681fb))) (q (q (w 0x5e2087c01305a5 0x4c12a41178026 0x4ae00982568233 0x60a097c01302f5) (w 0x4c0c241358026 0x506009816c826f 0x22e20aec01305e1 0x4c43d416b8026)) (q (w 0x5e600988c282db 0x25920bdc0131181 0x4c46541818026 0x61600989088307) (w 0x251a0c3c01305b9 0x4c45541918026 0x2ce00980b2834f 0x189a0d5c0130e81)))))) (q (q (q (q (q (w 0x4c51b41b18026 0x6fe00985e68377 0xa9a0e4c01314b1 0x4c38841d58026) (w 0x77e0098a1883bb 0x268a001c0130005 0x4c48b41e38026 0x7a6009892083cb)) (q (w 0x2a820f7c0131305 0x4c4aa41f18026 0x7f6009861083e7 0x1c32103c0131609) (w 0x4c565420f8026 0x886009880a842b 0x1b72113c0130ff9 0x4c15842298026))) (q (q (w 0x8be00989ac845b 0xc4a119c013055d 0x4c56e42378026 0x8f600987488473) (w 0x198a121c01309d9 0x4c51142498026 0x93600989e68497 0xb6a129c01305c5)) (q (w 0x4c2d042558026 0x966009829684af 0xd20bfc01302fd 0x4c10540358026) (w 0x5f6009817c8417 0x20d212ec0130725 0x4c177425f8026 0x1de009807684c3)))) (q (q (q (w 0x39a00ac0130029 0x4c18d40e78026 0x996009828484c7 0x17ca133c0130aa5) (w 0x4c29742698026 0x9ae00e87868027 0x27aa0a2c14500b1 0x107452986870f5e)) (q (w 0x24c1bf8bec84db 0x1f62049c4c90ace 0xcd2137c47708ce 0x1d94355868f083a) (w 0x1a441cd860d14be 0xc040ca855d0ab6 0x2f9213ac47708ce 0x1adc1cb427d8f5e))) (q (q (w 0x2f942e6866913de 0x1dbc2ef82028503 0xa0e261837a8407 0x1e32091c1230701) (w 0xa1601087830d2e 0x9dc13680cf1499 0x9b602d83010972 0xa3e18080eb04fd)) (q (w 0x1d944f58281151d 0x1eac34787af0d42 0x9d4136828f0d0e 0x6543f3855d0ab6) (w 0xc04218801d0a12 0xa1401087830b62 0x1a0a136c26b047e 0x1d943ae86ab04fa))))) (q (q (q (q (w 0x11dc2d8830114be 0x9b45d1427588ce 0xd940c8851a84db 0x1a0409a854b0112) (w 0x1694010804b03ba 0x1e0c3c7850b0986 0x8411f829904da 0x259a0c8c32d04d6)) (q (w 0x125408a880f0ace 0x1e2c3b384a50812 0x24fc06b86cf06d2 0x111c101827301a6) (w 0x45618087830f0a 0x2dda0eec34d0429 0x9b617c8a79101e 0x64411f811b0f09))) (q (q (w 0x64612c81b68237 0x2941a48269061d 0x9fc13c80c9048e 0x91e2628253036e) (w 0x166c1c4837d0745 0x146c4bb800b0b1e 0x152c0fa8bdf00f2 0x59c10b8349061e)) (q (w 0x16c0108455037a 0x1a040598253032a 0x4dc0764167898a 0x2354052812b1396) (w 0x1eac12382f90692 0x65412981670caa 0x1f5428581b7098a 0x8fc08d877f003a)))) (q (q (q (w 0x2e8c13580210f06 0x59e49f8784803b 0x2fc3b781610f2d 0x1dfc0108783088e) (w 0x76135811b003a 0x81a02fc05f0f8d 0x46e326860f032e 0x1cbc1cd84670085)) (q (w 0x30c05c811a8087 0x7600e877c8237 0x4c634681db0261 0x103408d86e50a4d) (w 0x10a08dc0b90186 0x2c455541318262 0x93c15d821f0c86 0x2d9a058c8070736))) (q (q (w 0x65e39185830d5a 0x7420edcbe10f19 0x2cc00581c11496 0x267408541d18232) (w 0x99c203849f00ea 0x3942a3803102a2 0x85c1118767003a 0x8e40e24031847e)) (q (w 0xd408c84b9031a 0x42e11f801d00b6 0x8e4076813703a1 0x574018810b05f2) (w 0x464010844b0a16 0xa1402a878d003a 0x42e0aa81708063 0x1d9c4fc81350071))))))) (q (q (q (q (q (q (w 0x8fc00e82170446 0x26ec032892a8073 0x1aa43f587af0e16 0xe419d83c90d46) (w 0x129415a82c70576 0x21e44c2840f0ede 0x11b42d880350e2e 0x14cc3c580550062)) (q (w 0x1cea09ac787003a 0x294c432886907ea 0x8fc2d88035065e 0xc4236813505fa) (w 0x5c600e878700aa 0x1ebc3e6870b001d 0x16c432b86550cba 0x6f4008812e801f))) (q (q (w 0x1994324800f0372 0x2c22007c23f0a12 0x5c400782c70fae 0xc0c17e8a03031a) (w 0x1e1c236813505f2 0x16c402a80350232 0xe2007c01d0062 0x1dbc262808f00de)) (q (w 0xc402a801d08f2 0x8fc1118767001e 0x1dbc26280388023 0x4420782b50592) (w 0x3c018801d006a 0x27bc38083968023 0x2c244f585cd0c1a 0x1ebc3cc826f081e)))) (q (q (q (w 0x1a8c2ae855b0f9a 0x4419d83c90d42 0x15421880350a12 0x14cc3c580310b62) (w 0x4600784dd003a 0x4417c810b0a15 0x15400e8533001e 0x135c07a400f847e)) (q (w 0x5440f7832912da 0x14cc08c82230ece 0x3c3c7801d047e 0x7dc30680428023) (w 0x241410a8453096a 0x13ac1e7806504d2 0x1fac3d7870b1376 0x4459e86a30d52))) (q (q (w 0x46428480bf0ede 0x1e3c00e8431006a 0xc43c3846d001e 0x9a410a401180aa) (w 0x3b2018c01d0232 0x2c09d8137021a 0x2cc01881c1041a 0x25b4072816302ca)) (q (w 0xc626b801d0232 0xc407a81510a15 0xbe40f7896d09ae 0x8fc29981190022) (w 0x1e3c02a801d065a 0x9a42854011801e 0x4433f801d0232 0x3c3c7801d00aa))))) (q (q (q (q (w 0x4615a80a6801f 0x2192007c00f0f09 0x464256846d0022 0x460f385b1003a) (w 0x1afc3998b5106ad 0x1d343a9863d0f4e 0x2e408d81310eae 0x8fc284805b06de)) (q (w 0x79c2d8840d0082 0x74299878b006a 0xe6a018c055001e 0x1d2c60b80db0236) (w 0x1e1c236805b06de 0x79c11f80350a12 0x74299878b00aa 0x2dc285400f801e))) (q (q (w 0x154018878f001e 0x69c3c2400f803a 0x3c00e82710efe 0x3e007877e8063) (w 0x1dbc3b38253124d 0x4409e81430296 0x8dc01881b70f0e 0x1e0c00e800f0156)) (q (w 0x7cc5d340118042 0x2ac008878f0fd2 0x3e00e8119001e 0x17409980f90d29) (w 0x460a880e3010e 0x1cfa00eca310b65 0x1cec1fc805706a6 0x7643378879044a)))) (q (q (q (w 0x1b4433586090cd2 0x25ca010c5b10bde 0x19a200ec5b1003a 0x782018ca890d66) (w 0x3243b380d902a2 0x1c2c01889e30436 0x743b287630d1e 0x75c15a80210f16)) (q (w 0x53443a8337142e 0x1e2438b876f0832 0x7600785b10602 0x210c00a8817018d) (w 0x2c431486470402 0x2dcc54486790cce 0x262c3ad89731462 0x1f343d087af0e16))) (q (q (w 0x1a8435186a90f56 0x1e2438b814d003a 0x7600785b10602 0xe941b3800d03bd) (w 0x1cfc1e28ae7019e 0xecc1fc84a9095e 0x5d41a781510ece 0x12744398b75137e)) (q (w 0x3c3c684190202 0x3bc0008750801b 0x191433986650f3a 0x1a3c31e898b135e) (w 0xcdc15c887503ae 0x5428740018602 0x19142a289cd0afe 0x66c52a864b0e5a)))))) (q (q (q (q (q (w 0x75c000870f0e3a 0xc040a6833710ea 0x13ac0f689e28003 0x295405d81090c8a) (w 0x1d8c347870b0336 0x343b780010eca 0xad443a801d0f12 0x3c180814d066e)) (q (w 0x1e340ae800c8003 0x2ec0288bd8801b 0x1dba00ac70b14aa 0x181c4c58015001a) (w 0x1a8435286a90f56 0x1df4180801d0002 0x1e0c007814d0006 0x2d400a40018f0a))) (q (q (w 0x6000877e801b 0x5605980110239 0x20a000c0010f0d 0x37c0b6401d82fe) (w 0x16b4001820b003a 0x600780010232 0xa1c0d18187014d 0x82c08c8261176a)) (q (w 0x1e1c00087848043 0x2d3c38a8a5e8003 0x11c5c540318fd6 0x2e7a01cc0a1013e) (w 0x21e427587050b02 0x5341fc88568083 0x6243b3404386aa 0x21cc0ba8043008f)))) (q (q (q (w 0x10e00787890166 0x71c49c82d90ac1 0x18cc08787a10f9a 0x25f44ef81d70c6a) (w 0x1cb439b833b066e 0x1cec01d84610d32 0x11ac3c68043095e 0x534180878908da)) (q (w 0x2732021c00f0202 0xe6c403897d1372 0x75c2d88c11142e 0xc0401d83370676) (w 0x53453d403b829a 0x1e344398175008e 0x10425780b30076 0xc040a689850086))) (q (q (w 0x3c3c483550efa 0x1e1c001850b0f0e 0xee3bf800f0002 0xa2c00580891769) (w 0x16b408c80e50166 0x142c020c0e70416 0x401d87870006 0x97a000c785001e)) (q (w 0x2a01dc1410482 0x32021c22104ba 0x940c5400d8c7a 0x153c318807c804b) (w 0x96401d830f02fa 0x96400f40518282 0x14fc3ce8668803f 0x1e640da87b5060e))))) (q (q (q (q (w 0x11d40a187890b62 0x2c9c5444055801e 0xafc335405d9356 0x343aa4065859e) (w 0xe6c03285d10eae 0x1e2c28086d100ba 0x129425484af083e 0x50c3c485b100aa)) (q (w 0x36007802908ea 0xa629e87b31511 0x236438187cd0019 0x1d9c07f8950801b) (w 0x1e2a02ac3ef07f2 0x1294254841f03fe 0x50c23a8029001a 0x1f3400787890b62))) (q (q (w 0x1c0c16782bf105a 0x10c02a8a6f096e 0x106412c85b10442 0x2a644e58138801b) (w 0x12943b381570116 0x219418c83ef07f2 0xad40bd80ad096e 0x50c12085b1001a)) (q (w 0x1e1c00f876f08ea 0x69c00f852d0f1a 0x43c287870006 0x144000400d801e) (w 0x3c3c38003001a 0x1d742e5843c8003 0x1f34018400d8aa2 0x1b44b88a98803f)))) (q (q (q (w 0x11a2014c1510016 0x23a40cb88d70a7a 0xc042d882c90e3e 0x3c3c44055832a) (w 0x4329877e80cb 0x68c56f406d9022 0x6945ca407d8416 0x2e9c01040878416)) (q (w 0x82c010c119003a 0x23e036878d0efa 0x16441df83b70645 0x117c2248429085e) (w 0x29c11582b50cee 0x4218801d03c6 0x27e007820b0232 0x14c381807f0f15))) (q (q (w 0x27c3c1846d118e 0x53412d820b0ede 0x23c2d8877f0efa 0x14e00084ad00da) (w 0x32c217854f0049 0x96007849d0f8a 0x1b2a036c51d156d 0xea40f380c517c6)) (q (w 0x11943f7407f829a 0x534256821d058a 0xc0c17e8664811f 0x2862dc862c813f) (w 0x181c385875b00fd 0x1a943548af50f9a 0x28433289d50d42 0x23c0a684ad016a)))))))) (q (q (q (q (q (q (q (w 0x12b406a808f013e 0x1dbc224802480ff 0x4218878d00fe 0x79c3c180530efe) (w 0x302c5f340258002 0x18340ec804480ff 0xb4478874b0576 0x1e24604807f00b6)) (q (w 0x42d884ad029a 0x94029877f001e 0xb60c1818a804b 0x722022c0510f19) (w 0x2ac3c68141047a 0xbe450040518efa 0x239c3b38633075a 0xec43b78143005e))) (q (q (w 0x34c256878d0282 0x4012804500a2 0xa84167899a808b 0x1edc27487dd1122) (w 0x50c23a8a65145a 0x49a028c5b1095a 0x4441f440538b3e 0xa43ba8033085e)) (q (w 0x23451f80670802 0x1d9c12281f9115a 0x14c42248009005e 0x1443b7815304a6) (w 0x34c30c878905f2 0x401284ad0862 0x812014c00f008a 0x1f7427482a1059e)))) (q (q (q (w 0x1dbc0a184750cee 0x16c4014877d0492 0x9419684ad008a 0x79c3c140298002) (w 0x8a017c0290002 0x1e243c1805108da 0x2492011c00f01a6 0x2ac285825302a6)) (q (w 0xbc011877d0f06 0x9419680010052 0x8e560818a8003 0x84c1bb81991759) (w 0x96069836f0fea 0x2202000c0010f0d 0x2c8403e402988f6 0x46400e81e30daa))) (q (q (w 0x173442082d8805f 0x1460c88000808b 0x4602f80110015 0x17e24b815d0ef5) (w 0x19e22284190109 0x14b2042c0bf0f05 0x1e3426280a302be 0x298a046c7850002)) (q (w 0x11dc5c38a5f07e6 0xc0400084dd08ce 0x19a44d78874811f 0x1a1c3ae86a30576) (w 0x23a416381170c82 0x29343a8864b011e 0xd543b382950186 0x42047c0cf0f06))))) (q (q (q (q (w 0x18ca008c0b3098a 0x23c3b58635003e 0x1e0c00887670292 0xc0400084dd102a) (w 0x1544104878a8023 0xb2403388e901e2 0x80c3b785df0f06 0x16c400084dd0022)) (q (w 0x46180808d00ca 0x1b8c38e82b50355 0x302413a868311d2 0x3ac2d8800109ba) (w 0x2f944a6408f86aa 0x1d74355868f0f5e 0x2d4c128409f8eca 0x195c13f8aab0186))) (q (q (w 0x23c04f80310d0e 0x16c400084dd0f06 0xcb414c805b0602 0x1543c5403184e2) (w 0x2054033876f0bbe 0x426e80110062 0x2782008c065011a 0x1c54208403182de)) (q (w 0x1b41bc40558fd6 0xf2c02a86bd0722 0xc3c018845f101e 0x32406780a50692) (w 0xd540db815b00b6 0x152018c00f04a6 0x117c1e688a50c6e 0x1fac36084fb0722)))) (q (q (q (w 0xf1431a863907de 0xc41aa805b01de 0x7c2018c50b02b6 0x1a040b783a301f2) (w 0x2b044e54067898a 0x235405280f704aa 0xfea036c2530692 0x40c0c989b10136)) (q (w 0x1c5402a86010d82 0x250c343868b0fd6 0x1b417c830f03a6 0x203c1e580c301d6) (w 0x16c26e806708be 0xc41aa81b702b6 0x142c262864f0f06 0x1dfc028864f0f06))) (q (q (w 0x23403280010022 0x16c40068a2e8023 0x1e4005400d88ce 0x2f0c4f0811f0126) (w 0x343c5891b02f2 0x302400081550232 0x11dc22f80350b62 0x1af400f86ba801b)) (q (w 0x137400687d91742 0x11dc23383550002 0x5e43ac8096801b 0x201c0d6800b0796) (w 0x280c09c8027035e 0x3417c830305fa 0x131422f846708ee 0xe2c3c180e50232)))))) (q (q (q (q (q (w 0x10460481550166 0x3600080350b62 0x7e02c88b701ad 0x14144fc880f13c1) (w 0x103c15a801f0ece 0x69c3bf8035098a 0x43be804102aa 0x2f0c03980ec803f)) (q (w 0x6bc0d6800b02f2 0x7c17c8a03004e 0x10400680c30172 0x46426280b302aa) (w 0x41c5878301ca 0x142c3be81a70efe 0x43be838b0f06 0x1e14032808d0022))) (q (q (w 0x82c015877c801b 0xa42a84011801e 0xb2449d88e90e3e 0xc04006876f0bbe) (w 0x20c200fc0650b62 0x1d3438981b31356 0x1ea41b784b111ca 0x1b4400f81010d9e)) (q (w 0x34c00084dd0a02 0x1942d88301001a 0x1e34013c8110846 0x400684310022) (w 0x82c3be82590efe 0x9fc29189728053 0xc63d587cd11ca 0xcd433a85370449)))) (q (q (q (w 0x2dcc50588310d22 0x1a843a686d90e26 0x19428086d10062 0x10342d8830101a6) (w 0x3436784b10966 0xa43c180319022 0x3421880110f1a 0x1df412c877f0002)) (q (w 0x843be40118416 0x10c4000878d0056 0x440138021801e 0x3ec0fe4027801a) (w 0x74021800b0306 0xa40c280868053 0x46400e802f174e 0xcb42e380270efa))) (q (q (w 0x9e00680110042 0x1e0c00880310041 0x2e9a010c00d004e 0x89c07e809102fe) (w 0x1f400e8ba68053 0xa608c802902f2 0x2ed40be806f01f9 0x142c010877d0052)) (q (w 0x4600880270f06 0x400881910efd 0x862cf89be8023 0x4c07681eb0315) (w 0xaa009c00f023e 0x8641544027801e 0x7e18085df003e 0x3c0bc802103c5))))) (q (q (q (q (w 0xd9c0c580768043 0x22c4ce8a9900ea 0x102401081cb039e 0x55424880d70ece) (w 0x1e3400f8115001e 0xcb41808299004e 0x34c00884310002 0x4a00fc00d0efa)) (q (w 0x94c24889bf0b3e 0x482010c00f02c2 0x14fc21289430ab2 0x41408385d30a76) (w 0x242c07787670176 0x34c500874d0c66 0x6c3c685b10efa 0x843b7800d00ca))) (q (q (w 0x400f877f00b6 0x14fc0bb40278022 0x9ec06e860f0b0e 0xed43d5839b1312) (w 0x18d431981930f42 0x34c09f890b04ee 0x159c3b9402980b6 0x91453a8481147e)) (q (w 0x12c401487670812 0x137401384a50966 0x1dbc00d878d00ca 0x56c0b3878b0042) (w 0x1df4000801f0efe 0x3c00684310022 0xed40348ad2804f 0x18d42c2841306d6)))) (q (q (q (w 0x4fc48587bf0f46 0x16c032800d01a6 0x15a43b9899c8053 0x102412283ad02f6) (w 0x201a015c00f02b6 0x1ebc1da860115da 0x18d431c84b30962 0xac3b3890b0052)) (q (w 0x9c17c8307060a 0x59c3b7805b0f16 0x34c00884310042 0x1e342d8800d0efa) (w 0x7c3bf80650036 0x8c07640218002 0x8ec09580f7001e 0x94c0ad834911aa))) (q (q (w 0xdc402a86868047 0xd6c22f894306d6 0x16c1aa84ff0186 0xbe418781d3088e) (w 0x4421880650046 0x6c3c6877d01a6 0x400f877f02b6 0x340108783081a)) (q (w 0x6e01087830a16 0x7e007802d0105 0x14f4352884f0d95 0x1c7c19b84b30962) (w 0x1942d8800d0aa2 0x301421640218592 0xa4448d85910f16 0x1a940c680c90d7e))))))) (q (q (q (q (q (q (w 0x464546814501ae 0x6bc55b4023864a 0x22c48c89d100c2 0x46420481590462) (w 0x67a013c00f064a 0x212c57b40298f3a 0x1b5c014402b96a6 0x14e401c4029801a)) (q (w 0xfdc1a9806b16b2 0x188401484b3161e 0x8c17e802b033e 0x1dbc01387670446) (w 0x2a4117805f03ee 0x1dfc01a800d0862 0x19400d800100c6 0x77a011c01100b6))) (q (q (w 0x181c027876b0e66 0x88c43786a50cb2 0x1d9c20482e4804f 0xad40bc8325004e) (w 0x1dbc0aa84910026 0x18c3bf80350232 0x14440d040138846 0x5cc1ac87a10c02)) (q (w 0x2f8c45386350c72 0x194402d80b50dae 0x3bc0668be2804f 0x14f41a988bf0c6a) (w 0xbf43328027161e 0x4c16480210606 0x8c3c685b11812 0x44006806500b6)))) (q (q (q (w 0x18c3bf803504e2 0x2bc2009c01b0002 0x1f34346879916da 0x1a84351860f0f4e) (w 0xcec06180b901a2 0x16c4206822301ae 0x1ccc20a402183ce 0x18f442886650186)) (q (w 0x15443b2875f0576 0x79c2d8807f0f32 0x9e3de80ee8047 0x9e01380491499) (w 0x1a3431a87331499 0x67c5fe8027161e 0x16c4604830305fa 0x9e032800d03ce))) (q (q (w 0x1f0c27b83fb107d 0x12c4223840900b6 0x8c3b384a50966 0x30240aa80270042) (w 0x79c20685b10a16 0x1dfc01a80130f06 0x1374008801b00c6 0x3421880650002)) (q (w 0x360df878e8003 0x296c1d184d1041d 0x463e481bb0e86 0x43c2800d0f19) (w 0x2f84008878e801b 0x1e3400680010862 0x1dc44db8998801b 0x4e000814f105e))))) (q (q (q (q (w 0x6e15d82fb066d 0x27da010c2ff166d 0x7641d9836d0d86 0x1d4454d402388be) (w 0x1cfc38780170c7a 0x19ac3328023105e 0x2641fc89d70042 0x5200bc14d0036)) (q (w 0x5c00ac76702a2 0x14043a784d702ea 0x1e143be878f001a 0x52010c00100ca) (w 0x20b4385801309ae 0x1e3c01086a10d52 0x194280805d0f0a 0x4e000814d001a))) (q (q (w 0x5d439f83f9008d 0xd5423685fd0166 0x147400987830896 0x137403287850f1e) (w 0x4e000800d029a 0x27a200ac057002d 0xbfc49686af1082 0x2ae4488801b002a)) (q (w 0x5343c2877d0a02 0x1dbc23a80650592 0x241200ac00d0026 0x1c2c25a88d1136e) (w 0x1a8c354882d0f5e 0x5e00082c90d42 0x1dbc00b80150109 0x14040a6805d0026)))) (q (q (q (w 0x92a009c065001a 0xf8c1ce8235033a 0x10642d284c30622 0x17742fe800f088a) (w 0x141c20c844504ae 0x169400685c70a3a 0x1e3c3c280130f0e 0x11200ac00f0002)) (q (w 0xfc2dd85af0a76 0xe8c0e6845f0ad6 0x1a040ee828302d2 0x130c2d280650556) (w 0x1e0c28e8785001a 0x4c3c3878f002a 0x542968001001e 0x12ac1ba80808027))) (q (q (w 0x1ebc3858c1c802b 0x1ca439087270d56 0x54253805d0ac6 0xdbc2808081028e) (w 0x9400240158002 0x6641bb80d3015e 0x1142002c36f0fea 0x5e000814900ae)) (q (w 0x341b784dd0421 0x19405787830202 0x6e009877d01a6 0x6c010c0bd0f0d) (w 0x34c05787830f1e 0x403280130efa 0x2dbc53c84808037 0x543c380010f1e)))))) (q (q (q (q (q (w 0x1417c801b0ede 0x5c3b380af0f06 0x34009877d01a6 0x842ef400580ca) (w 0x14000878f029a 0x1df406980af0f06 0x23e2002c0650026 0x4b2005c00b0362)) (q (w 0x169c1058119064e 0x2e2d3800a801b 0xc840be81c302d5 0x69414682890066) (w 0x46400e81e30016 0x2e00685a70416 0x143c7820b01e5 0x8a428540138002))) (q (q (w 0x82c006801302fe 0x143c7800b0f06 0x4196851d0a0e 0x1e3a002c811001e) (w 0x38412f400b8002 0x2c120831d0096 0xea006c0050efe 0xa54228401383d2)) (q (w 0x3c000878901a6 0x1e34408813d02ae 0x79400687850026 0x143bf877d04b2) (w 0x169c01e400d8016 0x342d3826504c6 0x14005877f04b2 0xbfc0c78036800b)))) (q (q (q (w 0x54c038400d800a 0x3c001401384a6 0x4940f24015800a 0x1dfc055818103aa) (w 0x3c029801e802f 0x44c09d401b800a 0x1ec10a80a7012a 0x22407484d90ffe)) (q (w 0x6c003824d1202 0xa6400780090f3e 0xc21880050892 0x1e1c0078005065a) (w 0x1c3c54440078016 0x1d2c473809d0c7a 0x34c015800d14ca 0x1e243be878d0ede))) (q (q (w 0x3c002800300b6 0x1c2a180110f0e 0x63400c40078016 0x1b2c562882d114e) (w 0x32406680d10ac6 0xdbc228805d1662 0x1d2c08c878b0a02 0x4002805b0f12)) (q (w 0x2a144804009801e 0x4640d7874f0252 0x294a006c00f0652 0x96c3f7879d0b6a) (w 0x165c51284a50dae 0x1dbc51a84750592 0x242b2800d11ba 0xd42d384490f1a))))) (q (q (q (q (w 0xc2188329045a 0x1c3c3800f000a 0x165c51a40078016 0x4c2d18b8d162e) (w 0x1dfc224878b063a 0x54218877d02ce 0x2c3c380050022 0x2c0038017000e)) (q (w 0x123409140078f06 0x255c22283eb074e 0x7ea006c7850013 0x165431982f90f56) (w 0x15944a480ef1506 0x34c3c585df0b46 0x16c49f80bd0996 0x1e0c006877d000a))) (q (q (w 0x12006c0070016 0x2c5b8800f156e 0x1e2a006c00d000e 0x46002877d02ce) (w 0x442b287810efd 0x1c00587830012 0x18c3bf4009801a 0x1e003800d0012)) (q (w 0x1400780030f0d 0x2621180068007 0x1d544f5814d1421 0xe8423686e30dc2) (w 0x1df41aa800303ce 0x143c387890efe 0x2062006c00f000e 0x2c6402685ff094e)))) (q (q (q (w 0x1b7c3f586c10e0a 0xc0f383a11822 0xd543bf800d006a 0x1400387870f12) (w 0x36455b400d801e 0x2242b589cb0f76 0xaac02586810746 0x2c00684c30532)) (q (w 0x24296800f000a 0x4405b852c8023 0x46004800b001a 0x35c26581a90ecd) (w 0x343bf826d01a6 0x2c3be80110f0a 0x3405b80050012 0x2b0c2fa40138016))) (q (q (w 0x12f42b281690afa 0x14ec3c586a30b46 0x243438c86130b5e 0x1dbc16484790672) (w 0x1e140ed840d0026 0x1e243bf83550022 0x14003800d0016 0xcb4006c00f0012)) (q (w 0x584413878e801f 0x15c2000c001001a 0x11b4281825307f2 0x2fc0f3840d0ede) (w 0x1e1c001835500b6 0x1c006800b00ca 0x22ec0054003800a 0x46004852d001a))))))))) (q (q (w 0x2e1c39e83ef0001 0x30c1b58371114e 0x10341ad850b0172 0xd540088785088e) (w 0xc03280c100b6 0x3c00280070012 0xc5c11982428003 0x1df405581191282)) (q (w 0x94c000800d0016 0x3850b001a 0x0 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h10 h12 h15 h28 h36 h44 h58 h59 h64 h76 h79 h116 h120 h122 h124 h128 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4011 u60 60) u124 124)
  have u81 := (R (R Z4012 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u53 := (R (R Z4156 u60 60) u124 124)
  have u117 := (R (R Z4157 u60 60) u124 124)
  have good : Claims4 f s2755536 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1142 21),(R u120 Z2047 120),Z3318⟩,⟨(R Z296 u69 69),(R Z1367 u59 59),Z2356,Z3568⟩,⟨Z671,Z1560,(R u57 Z2490 57),Z3757⟩,⟨Z926,Z1811,(R u57 Z2924 57),Z4115⟩⟩,⟨⟨(R u65 Z67 65),Z1196,(R u121 Z2106 121),Z3388⟩,⟨Z379,(R u21 Z1449 21),Z2376,Z3614⟩,⟨(R u79 Z754 79),Z1592,Z2607,Z3786⟩,⟨(R Z962 u17 17),(R u101 Z1895 101),(R (R u121 Z2945 121) u122 122),(R Z962 u17 17)⟩⟩,⟨⟨(R u65 Z130 65),(R u120 Z1226 120),Z2221,Z3447⟩,⟨(R u12 (R u10 Z473 10) 12),Z1511,Z2413,Z3656⟩,⟨(R u12 Z789 12),Z1643,Z2773,Z3837⟩,⟨(R u116 Z1030 116),(R u101 Z1938 101),(R u121 Z3143 121),(R u116 Z1030 116)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R u10 Z1296 10),Z2330,Z3517⟩,⟨(R u79 Z555 79),Z1537,Z2439,Z3713⟩,⟨Z819,Z1756,(R (R Z2829 u53 53) u56 56),Z3884⟩,⟨Z1102,(R u101 Z1995 101),(R Z3209 u122 122),Z1102⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1157 85),(R u120 Z2057 120),Z3323⟩,⟨Z332,Z1389,Z2362,Z3575⟩,⟨(R u10 Z690 10),(R Z1574 u15 15),Z2541,Z3761⟩,⟨(R Z931 u81 81),(R u36 Z1822 36),(R u57 Z2928 57),(R (R Z4145 u60 60) u124 124)⟩⟩,⟨⟨Z88,Z1213,(R (R Z2166 u74 74) u122 122),Z3417⟩,⟨Z403,(R u21 Z1461 21),Z2385,Z3618⟩,⟨(R u79 Z763 79),(R u79 Z1598 79),(R (R Z2618 u52 52) u59 59),Z3792⟩,⟨Z972,(R u37 Z1907 37),(R u121 Z3039 121),Z972⟩⟩,⟨⟨(R u12 Z149 12),(R u57 Z1239 57),(R (R (R Z2274 u76 76) u100 100) u124 124),Z3491⟩,⟨Z512,Z1516,(R u79 Z2417 79),Z3663⟩,⟨(R u12 Z794 12),(R Z1656 u128 128),(R u120 Z2791 120),Z3866⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z1957,Z3166,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z261,(R (R Z1337 u74 74) u122 122),Z2339,Z3524⟩,⟨(R Z562 u76 76),Z1541,(R Z2457 u44 44),Z3719⟩,⟨Z894,Z1765,(R u120 Z2839 120),Z3944⟩,⟨(R u85 Z1107 85),(R u101 Z1999 101),(R (R Z3232 u59 59) u64 64),(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1170 85),(R u57 Z2074 57),Z3328⟩,⟨(R u79 Z343 79),Z1393,Z2368,Z3589⟩,⟨Z706,Z1583,(R (R Z2565 u52 52) u58 58),Z3774⟩,⟨Z943,(R (R (R u36 Z1842 36) u44 44) u52 52),(R u121 Z2937 121),Z943⟩⟩,⟨⟨(R u1 Z103 1),(R u120 Z1218 120),Z2170,Z3428⟩,⟨(R u1 Z417 1),(R u85 Z1487 85),Z2394,Z3637⟩,⟨(R u79 Z771 79),Z1609,Z2646,Z3820⟩,⟨(R Z985 u81 81),(R u37 Z1911 37),(R u57 Z3106 57),(R Z985 u81 81)⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R u57 Z1251 57),(R u37 Z2287 37),Z3501⟩,⟨(R u12 Z521 12),Z1521,(R u79 Z2424 79),Z3670⟩,⟨(R u79 Z805 79),(R u36 Z1723 36),(R u120 Z2795 120),Z3875⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1961 37),(R (R Z3181 u58 58) u64 64),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z286,Z1341,Z2343,Z3546⟩,⟨(R (R Z639 u5 5) u15 15),Z1545,(R (R Z2461 u44 44) u64 64),Z3733⟩,⟨Z898,(R u36 Z1774 36),Z2850,Z3960⟩,⟨(R u85 Z1111 85),(R u36 Z2016 36),(R Z3237 u59 59),(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1187,(R u121 Z2093 121),Z3337⟩,⟨Z353,Z1431,Z2372,Z3603⟩,⟨(R Z720 u74 74),(R u79 Z1587 79),Z2586,Z3780⟩,⟨Z954,(R u37 Z1879 37),(R u121 Z2941 121),Z954⟩⟩,⟨⟨(R u65 Z126 65),Z1222,(R (R Z2195 u44 44) u59 59),Z3436⟩,⟨(R u12 (R u10 Z463 10) 12),Z1503,(R Z2408 u15 15),Z3651⟩,⟨(R u79 Z775 79),(R Z1630 u64 64),(R (R u116 (R Z2697 u100 100) 116) u124 124),Z3825⟩,⟨(R (R Z1011 u28 28) u52 52),(R u101 Z1933 101),(R u57 Z3118 57),(R (R Z1011 u28 28) u52 52)⟩⟩,⟨⟨(R u36 Z160 36),(R u121 Z1271 121),(R u101 Z2311 101),Z3510⟩,⟨(R Z538 u15 15),Z1530,(R u79 Z2428 79),Z3707⟩,⟨(R u79 Z812 79),(R u36 Z1728 36),Z2806,Z3880⟩,⟨(R u21 Z1080 21),(R u37 Z1972 37),Z3204,(R u21 Z1080 21)⟩⟩,⟨⟨Z290,(R (R Z1363 u28 28) u59 59),Z2348,Z3557⟩,⟨(R u79 Z648 79),Z1553,(R Z2484 u128 128),Z3749⟩,⟨(R Z904 u17 17),(R Z1791 u33 33),(R u120 (R u116 Z2897 116) 120),Z4049⟩,⟨(R u21 Z1130 21),(R u36 Z2029 36),(R Z3261 u128 128),(R u21 Z1130 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u21 Z1143 21),(R u120 Z2051 120),Z3319⟩,⟨(R Z298 u69 69),Z1375,Z2358,Z3570⟩,⟨(R u10 Z677 10),Z1562,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3758⟩,⟨Z927,(R (R Z1812 u97 97) u100 100),(R u57 Z2925 57),(R (R Z4121 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z68 65),Z1199,Z2117,Z3394⟩,⟨Z400,(R u21 Z1452 21),Z2379,Z3615⟩,⟨(R u79 Z756 79),(R u79 Z1595 79),Z2613,Z3787⟩,⟨Z967,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z3036 121),Z967⟩⟩,⟨⟨Z139,(R u120 Z1227 120),Z2222,Z3449⟩,⟨(R u12 (R u10 Z474 10) 12),Z1513,Z2414,Z3658⟩,⟨(R u12 Z790 12),Z1653,(R (R Z2776 u53 53) u56 56),Z3840⟩,⟨Z1036,(R u101 Z1939 101),(R u121 Z3144 121),Z1036⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R u10 Z1305 10),Z2332,Z3519⟩,⟨(R u79 Z556 79),Z1538,Z2444,Z3715⟩,⟨Z823,Z1758,(R (R Z2830 u53 53) u56 56),Z3885⟩,⟨(R u85 Z1103 85),(R u101 Z1996 101),(R (R Z3210 u122 122) u128 128),(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1166 85),Z2064,Z3325⟩,⟨(R u79 Z334 79),Z1390,Z2365,Z3577⟩,⟨Z695,(R Z1579 u15 15),Z2551,Z3762⟩,⟨(R Z932 u81 81),(R u36 Z1825 36),(R (R (R u57 Z2929 57) u58 58) u59 59),(R (R Z4151 u60 60) u124 124)⟩⟩,⟨⟨(R u1 Z91 1),(R u120 Z1215 120),(R (R Z2167 u74 74) u122 122),Z3418⟩,⟨Z404,Z1470,Z2387,Z3619⟩,⟨(R u79 Z764 79),(R u79 Z1599 79),(R (R Z2619 u52 52) u59 59),Z3810⟩,⟨Z979,(R u37 Z1908 37),(R u121 Z3040 121),Z979⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R u57 Z1242 57),(R (R (R Z2275 u76 76) u100 100) u124 124),Z3495⟩,⟨(R u12 Z515 12),Z1518,(R u79 Z2418 79),Z3665⟩,⟨(R u12 Z795 12),(R Z1657 u128 128),(R u120 Z2792 120),Z3868⟩,⟨(R u85 Z1060 85),Z1958,Z3178,(R u85 Z1060 85)⟩⟩,⟨⟨Z262,(R (R Z1338 u74 74) u122 122),Z2340,Z3525⟩,⟨(R u12 (R u10 Z566 10) 12),Z1542,(R (R Z2458 u44 44) u64 64),Z3721⟩,⟨Z895,(R u36 Z1770 36),(R u120 Z2840 120),Z3950⟩,⟨(R u85 Z1108 85),(R u101 Z2000 101),(R (R Z3233 u59 59) u64 64),(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1171 85),(R u57 Z2076 57),Z3331⟩,⟨(R u79 Z344 79),Z1421,Z2369,Z3591⟩,⟨Z707,Z1584,(R (R Z2567 u52 52) u58 58),Z3775⟩,⟨Z944,(R (R (R u36 Z1843 36) u44 44) u52 52),(R u121 Z2938 121),Z944⟩⟩,⟨⟨(R u65 Z116 65),Z1219,(R (R Z2191 u44 44) u59 59),Z3432⟩,⟨(R Z455 u74 74),Z1496,Z2399,Z3639⟩,⟨(R u79 Z772 79),(R Z1627 u28 28),(R u120 (R u116 Z2674 116) 120),Z3821⟩,⟨Z989,(R u37 Z1913 37),(R u57 Z3111 57),Z989⟩⟩,⟨⟨(R u36 Z157 36),(R Z1256 u17 17),(R u37 Z2290 37),Z3505⟩,⟨(R u12 Z522 12),Z1525,Z2425,Z3672⟩,⟨(R u79 Z806 79),(R u36 Z1724 36),Z2797,Z3876⟩,⟨Z1076,(R u37 Z1962 37),(R Z3183 u58 58),Z1076⟩⟩,⟨⟨Z287,Z1352,Z2344,Z3547⟩,⟨(R (R Z640 u5 5) u15 15),Z1546,Z2474,Z3735⟩,⟨Z899,(R u36 Z1775 36),Z2852,(R (R Z4031 u60 60) u124 124)⟩,⟨(R u85 Z1112 85),(R u36 Z2018 36),(R Z3258 u128 128),(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1190,(R u121 Z2096 121),Z3339⟩,⟨Z373,(R (R Z1444 u76 76) u124 124),Z2373,Z3608⟩,⟨Z721,Z1588,(R Z2592 u122 122),Z3782⟩,⟨Z956,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z2942 121),Z956⟩⟩,⟨⟨(R u65 Z127 65),(R u120 Z1223 120),Z2217,Z3437⟩,⟨(R u12 (R u10 Z470 10) 12),Z1504,Z2409,Z3652⟩,⟨(R u79 Z776 79),(R (R Z1631 u28 28) u64 64),Z2753,Z3830⟩,⟨(R (R Z1013 u28 28) u52 52),(R u101 Z1934 101),(R u121 Z3132 121),(R (R Z1013 u28 28) u52 52)⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R u121 Z1274 121),(R u101 Z2317 101),Z3512⟩,⟨(R u79 Z550 79),Z1532,Z2429,Z3708⟩,⟨(R u79 Z813 79),Z1729,Z2823,Z3881⟩,⟨(R u21 Z1081 21),(R u101 Z1985 101),(R (R Z3205 u122 122) u128 128),(R u21 Z1081 21)⟩⟩,⟨⟨Z291,(R (R Z1364 u28 28) u59 59),Z2349,Z3563⟩,⟨(R u79 Z656 79),Z1554,(R Z2485 u128 128),Z3752⟩,⟨(R Z908 u17 17),Z1808,(R u120 (R u116 Z2898 116) 120),Z4054⟩,⟨(R u21 Z1131 21),(R Z2035 u56 56),(R Z3262 u128 128),(R u21 Z1131 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u21 Z1144 21),Z2052,Z3321⟩,⟨(R (R Z326 u5 5) u15 15),Z1384,Z2359,Z3572⟩,⟨(R u10 Z683 10),Z1566,(R u121 Z2516 121),Z3759⟩,⟨Z929,(R (R Z1813 u97 97) u100 100),(R u57 Z2926 57),(R (R Z4130 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z71 65),(R Z1205 u56 56),(R (R Z2138 u44 44) u58 58),Z3395⟩,⟨Z401,(R u21 Z1456 21),Z2382,Z3616⟩,⟨(R u79 Z757 79),(R u79 Z1596 79),(R (R Z2615 u52 52) u59 59),Z3789⟩,⟨Z970,Z1905,(R u121 Z3037 121),Z970⟩⟩,⟨⟨Z141,(R u120 Z1228 120),Z2250,Z3458⟩,⟨(R u12 (R u10 Z475 10) 12),Z1514,(R u79 Z2415 79),Z3660⟩,⟨Z791,(R Z1654 u128 128),(R (R Z2777 u53 53) u56 56),Z3854⟩,⟨(R u21 Z1044 21),(R u101 Z1940 101),(R u121 Z3150 121),(R u21 Z1044 21)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R (R Z1310 u28 28) u58 58),Z2333,Z3521⟩,⟨(R u79 Z557 79),Z1539,Z2450,Z3716⟩,⟨(R Z829 u76 76),(R (R Z1760 u97 97) u100 100),(R u120 Z2837 120),Z3886⟩,⟨(R u85 Z1104 85),(R u101 Z1997 101),Z3211,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1167 85),(R u57 Z2067 57),Z3326⟩,⟨(R u79 Z335 79),Z1391,Z2366,Z3578⟩,⟨Z700,Z1580,(R (R Z2562 u52 52) u58 58),Z3763⟩,⟨Z936,(R (R (R u36 Z1839 36) u44 44) u52 52),(R u121 Z2935 121),(R (R Z4165 u60 60) u124 124)⟩⟩,⟨⟨(R u1 Z92 1),Z1216,(R (R Z2168 u74 74) u122 122),Z3425⟩,⟨Z405,(R u85 Z1475 85),Z2388,Z3620⟩,⟨(R u79 Z765 79),Z1606,(R u116 Z2626 116),Z3816⟩,⟨Z980,(R u37 Z1909 37),(R u121 Z3041 121),Z980⟩⟩,⟨⟨(R u36 Z151 36),(R u57 Z1245 57),Z2276,Z3496⟩,⟨(R u12 Z516 12),Z1519,Z2420,Z3666⟩,⟨(R u12 Z796 12),(R Z1658 u128 128),(R u120 Z2793 120),Z3873⟩,⟨(R u85 Z1062 85),(R u37 Z1959 37),(R (R Z3179 u58 58) u64 64),(R u85 Z1062 85)⟩⟩,⟨⟨Z284,(R (R Z1339 u74 74) u122 122),Z2341,Z3528⟩,⟨(R u12 (R u10 Z567 10) 12),Z1543,(R Z2459 u64 64),Z3722⟩,⟨Z896,(R u36 Z1771 36),(R u120 Z2841 120),Z3952⟩,⟨(R u85 Z1109 85),Z2009,(R (R Z3234 u59 59) u64 64),(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z1180,(R u57 Z2080 57),Z3333⟩,⟨(R u79 Z346 79),Z1422,Z2370,Z3598⟩,⟨(R Z718 u74 74),(R u79 Z1585 79),(R u116 Z2580 116),Z3776⟩,⟨Z945,(R (R (R u36 Z1844 36) u44 44) u52 52),(R u121 Z2939 121),Z945⟩⟩,⟨⟨(R u65 Z117 65),Z1220,(R (R Z2193 u44 44) u59 59),Z3433⟩,⟨(R u12 (R u10 Z460 10) 12),Z1500,(R Z2404 u15 15),Z3641⟩,⟨(R u79 Z773 79),(R (R Z1628 u28 28) u64 64),(R u120 (R u116 Z2680 116) 120),Z3823⟩,⟨Z990,Z1931,(R u57 Z3112 57),Z990⟩⟩,⟨⟨(R u12 Z158 12),(R u121 Z1265 121),Z2299,Z3508⟩,⟨Z528,Z1527,(R u79 Z2426 79),Z3689⟩,⟨(R u79 Z807 79),(R u36 Z1726 36),Z2798,Z3878⟩,⟨(R u21 Z1077 21),(R u37 Z1969 37),(R (R Z3184 u58 58) u64 64),(R u21 Z1077 21)⟩⟩,⟨⟨Z288,Z1353,Z2345,Z3550⟩,⟨(R u79 Z645 79),Z1548,(R Z2482 u128 128),Z3742⟩,⟨Z901,Z1782,(R Z2858 u117 117),Z4039⟩,⟨Z1128,(R u36 Z2022 36),(R Z3259 u128 128),Z1128⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1193,(R u121 Z2100 121),Z3341⟩,⟨Z374,(R (R Z1445 u76 76) u124 124),Z2374,Z3610⟩,⟨(R Z722 u74 74),(R u79 Z1589 79),Z2594,Z3783⟩,⟨(R Z957 u17 17),(R u101 Z1889 101),(R u121 Z2943 121),(R Z957 u17 17)⟩⟩,⟨⟨(R u65 Z128 65),(R u120 Z1224 120),Z2218,Z3439⟩,⟨(R u12 (R u10 Z471 10) 12),Z1507,Z2411,Z3653⟩,⟨Z777,(R (R Z1632 u28 28) u64 64),Z2770,Z3833⟩,⟨(R (R Z1014 u28 28) u52 52),(R u101 Z1936 101),(R u121 Z3137 121),(R (R Z1014 u28 28) u52 52)⟩⟩,⟨⟨Z173,(R u121 Z1277 121),Z2325,Z3514⟩,⟨(R u79 Z551 79),Z1533,Z2435,Z3710⟩,⟨Z817,(R Z1737 u33 33),Z2824,Z3882⟩,⟨(R u21 Z1083 21),(R u101 Z1986 101),(R (R Z3206 u122 122) u128 128),(R u21 Z1083 21)⟩⟩,⟨⟨Z293,(R (R Z1365 u28 28) u59 59),Z2351,Z3564⟩,⟨(R u79 Z660 79),Z1557,(R Z2486 u128 128),Z3755⟩,⟨Z920,Z1809,(R (R u120 Z2909 120) u128 128),(R (R Z4062 u60 60) u124 124)⟩,⟨(R u21 Z1133 21),(R u120 Z2045 120),Z3263,(R u21 Z1133 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1156 85),(R u120 Z2053 120),Z3322⟩,⟨(R u79 Z331 79),Z1388,Z2361,Z3574⟩,⟨(R u10 Z684 10),Z1571,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3760⟩,⟨(R Z930 u81 81),(R (R Z1814 u97 97) u100 100),(R u57 Z2927 57),(R (R Z4138 u60 60) u124 124)⟩⟩,⟨⟨(R Z87 u74 74),(R Z1206 u56 56),(R Z2164 u122 122),Z3399⟩,⟨Z402,(R u21 Z1458 21),Z2383,Z3617⟩,⟨(R u79 Z761 79),Z1597,(R (R Z2616 u52 52) u59 59),Z3791⟩,⟨Z971,(R u37 Z1906 37),(R u121 Z3038 121),Z971⟩⟩,⟨⟨(R u12 Z146 12),Z1235,(R (R (R Z2273 u76 76) u100 100) u124 124),Z3488⟩,⟨(R u10 Z484 10),Z1515,Z2416,Z3661⟩,⟨Z793,(R Z1655 u128 128),(R u120 Z2790 120),Z3861⟩,⟨(R u21 Z1050 21),(R u101 Z1941 101),Z3158,(R u21 Z1050 21)⟩⟩,⟨⟨Z247,(R Z1336 u122 122),Z2335,Z3522⟩,⟨Z558,Z1540,(R (R Z2456 u44 44) u64 64),Z3718⟩,⟨Z883,(R (R Z1761 u97 97) u100 100),(R u120 Z2838 120),(R (R Z3915 u60 60) u124 124)⟩,⟨(R u85 Z1106 85),(R u101 Z1998 101),Z3231,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R u85 Z1168 85),(R u57 Z2070 57),Z3327⟩,⟨Z336,Z1392,Z2367,Z3579⟩,⟨Z705,(R u79 Z1582 79),(R (R Z2563 u52 52) u58 58),Z3764⟩,⟨Z941,(R (R u36 Z1840 36) u44 44),(R u121 Z2936 121),(R (R Z4166 u60 60) u124 124)⟩⟩,⟨⟨(R u1 Z102 1),(R u120 Z1217 120),(R (R Z2169 u74 74) u122 122),Z3427⟩,⟨(R u10 (R u1 Z408 1) 10),(R u85 Z1481 85),Z2390,Z3632⟩,⟨(R u79 Z766 79),Z1608,Z2639,Z3817⟩,⟨Z982,(R u37 Z1910 37),Z3105,Z982⟩⟩,⟨⟨(R u12 Z155 12),(R u57 Z1248 57),(R u37 Z2278 37),Z3500⟩,⟨(R u12 Z520 12),Z1520,(R u79 Z2421 79),Z3668⟩,⟨Z797,Z1712,(R u120 Z2794 120),Z3874⟩,⟨(R u85 Z1066 85),(R u37 Z1960 37),(R (R Z3180 u58 58) u64 64),(R u85 Z1066 85)⟩⟩,⟨⟨Z285,(R (R Z1340 u74 74) u122 122),Z2342,Z3545⟩,⟨(R (R (R u12 Z590 12) u28 28) u44 44),Z1544,(R (R Z2460 u44 44) u64 64),Z3724⟩,⟨Z897,(R u36 Z1773 36),(R u120 Z2842 120),(R (R Z3958 u60 60) u124 124)⟩,⟨(R u85 Z1110 85),Z2011,(R (R Z3236 u59 59) u64 64),(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z1182,(R Z2086 u33 33),Z3335⟩,⟨(R Z349 u69 69),Z1425,Z2371,Z3602⟩,⟨(R Z719 u74 74),Z1586,(R u116 Z2583 116),Z3778⟩,⟨Z946,(R u37 Z1875 37),(R u121 Z2940 121),Z946⟩⟩,⟨⟨(R u65 Z118 65),(R u120 Z1221 120),(R (R Z2194 u44 44) u59 59),Z3434⟩,⟨(R u12 (R u10 Z462 10) 12),Z1501,(R Z2406 u15 15),Z3645⟩,⟨(R u79 Z774 79),(R (R Z1629 u28 28) u64 64),(R u120 (R u116 Z2686 116) 120),Z3824⟩,⟨Z992,(R u101 Z1932 101),(R u57 Z3117 57),Z992⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R u121 Z1268 121),(R u101 Z2304 101),Z3509⟩,⟨Z532,Z1529,(R u79 Z2427 79),Z3706⟩,⟨(R u79 Z811 79),(R u36 Z1727 36),(R Z2804 u117 117),Z3879⟩,⟨(R u21 Z1078 21),(R u37 Z1970 37),Z3193,(R u21 Z1078 21)⟩⟩,⟨⟨Z289,Z1358,Z2346,Z3551⟩,⟨(R u79 Z647 79),Z1550,Z2483,Z3746⟩,⟨Z902,Z1785,(R u120 (R u116 Z2886 116) 120),(R (R Z4047 u60 60) u124 124)⟩,⟨Z1129,(R u36 Z2024 36),(R Z3260 u128 128),Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1194,(R u121 Z2102 121),Z3384⟩,⟨Z377,(R (R Z1446 u76 76) u124 124),Z2375,Z3613⟩,⟨(R Z723 u74 74),(R u79 Z1591 79),Z2606,Z3784⟩,⟨(R Z959 u17 17),(R u101 Z1891 101),(R u121 Z2944 121),(R Z959 u17 17)⟩⟩,⟨⟨(R u65 Z129 65),Z1225,Z2219,Z3443⟩,⟨(R u12 (R u10 Z472 10) 12),Z1510,(R u79 Z2412 79),Z3654⟩,⟨(R u12 Z788 12),Z1637,Z2771,Z3835⟩,⟨(R (R Z1015 u28 28) u52 52),(R u101 Z1937 101),(R u121 Z3138 121),(R (R Z1015 u28 28) u52 52)⟩⟩,⟨⟨Z179,Z1288,Z2329,Z3515⟩,⟨Z554,Z1536,Z2437,Z3712⟩,⟨Z818,Z1755,Z2826,Z3883⟩,⟨(R u21 Z1085 21),(R u101 Z1988 101),(R (R Z3207 u122 122) u128 128),(R u21 Z1085 21)⟩⟩,⟨⟨(R Z294 u69 69),(R (R Z1366 u28 28) u59 59),Z2354,Z3566⟩,⟨(R Z669 u69 69),Z1558,(R Z2487 u128 128),Z3756⟩,⟨Z923,Z1810,(R u57 Z2923 57),(R (R Z4076 u60 60) u124 124)⟩,⟨(R u21 Z1140 21),Z2046,Z3317,(R u21 Z1140 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
