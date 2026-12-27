import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s2613086 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 12885450816) (lf 286725) (lf 286725)) (lf 3154436111) (lf 132506252353681) (lf 25636626542)) (node (node (lf 13892706439) (lf 2031851) (lf 13892706439) (lf 13892706439)) (lf 103915996881045) (lf 15101305037) (lf 3162395)) (node (lf 1532059) (lf 12685058221) (lf 1007723) (lf 3539285)) (node (lf 96218610196615) (lf 8486466157489704943750) (lf 1007715) (lf 123154966773776))) (node (node (node (lf 4630814725) (lf 15033172035) (lf 4630814725) (lf 4630814725)) (lf 62125695672361) (lf 1531270608053633044) (lf 141304224751841)) (node (lf 10134659219) (lf 9076626847213796245654) (lf 17114587351) (lf 3244331)) (node (lf 1269903) (lf 1499311) (lf 16980484301) (lf 3539297)) (node (lf 57727112241161) (lf 1695939) (lf 1728691) (lf 876579))) (node (node (node (lf 11208302727) (lf 123159530176596) (lf 11208302727) (lf 11208302727)) (lf 97318390276241) (lf 16711868629) (lf 3219847)) (node (lf 117110136283283) (lf 4094124083) (lf 15906414757) (lf 3473719)) (node (lf 12953329809) (lf 565315) (lf 132507192058031) (lf 3375473)) (node (lf 828759099802173576) (lf 8707854109071898083468) (lf 8389615675) (lf 15771959336))) (node (node (node (lf 11342520453) (lf 126458870415456) (lf 11342520453) (lf 11342520453)) (lf 3691405331) (lf 14698569883) (lf 3211535)) (node (lf 14429642899) (lf 68723570810925) (lf 127008828350631) (lf 3211591)) (node (lf 12148121765) (lf 13758931077) (lf 62129722499121) (lf 3506557)) (node (lf 4094042157) (lf 62128917192721) (lf 141304224768237) (lf 16644472884)))) (node (node (node (node (lf 1204357) (lf 123158187999296) (lf 1204357) (lf 1204357)) (lf 11879702671) (lf 5704933395) (lf 17114816751)) (node (node (lf 82209907429036952849055752) (lf 17047576702) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 846776247694688404) (lf 16980353237) (lf 3178789)) (node (lf 14832328845) (lf 12953542839) (lf 2056427) (lf 3473751)) (node (lf 127004935774343) (lf 1712327) (lf 811059) (lf 138548129792016))) (node (node (node (lf 11074117765) (lf 1925187) (lf 11074117765) (lf 11074117765)) (lf 62126769446953) (lf 117112149942421) (lf 141304224555201)) (node (lf 12013756563) (lf 106115288719529) (lf 53332555735073) (lf 3457327)) (node (lf 999887088542466190) (lf 1144019870952112302) (lf 9298240007368015970476) (lf 3408231)) (node (lf 10920940892388331929636) (lf 1053962173398220994) (lf 16712130775) (lf 16912449571))) (node (node (node (lf 13356032135) (lf 131955623329876) (lf 13356032135) (lf 13356032135)) (lf 132503030833297) (lf 1843413) (lf 3293443)) (node (lf 117110136283269) (lf 1532083) (lf 129757540286628) (lf 3277117)) (node (lf 811043) (lf 1614019) (lf 140203773452495) (lf 3539313)) (node (lf 876589) (lf 7449731143) (lf 16980599003) (lf 139649252048936))) (node (node (node (lf 9731940485) (lf 16644833376) (lf 9731940485) (lf 9731940485)) (lf 12550856883) (lf 68725987057755) (lf 3391763)) (node (lf 2214780949) (lf 106115557187765) (lf 1071983720075411622) (lf 3162443)) (node (lf 1368103) (lf 56630687883271) (lf 13577312605488510795824) (lf 3408255)) (node (lf 11879686309) (lf 14027448465) (lf 141304224653533) (lf 12214362166)))) (node (node (node (node (lf 1597587) (lf 131954281152576) (lf 1597587) (lf 1597587)) (lf 16040452263) (lf 14295916691) (lf 141304359002337)) (node (node (lf 7674638247921714299016) (lf 16913465468) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 170427993702422) (lf 140202833862863) (lf 3309863)) (node (lf 990879889287708812) (lf 1581239) (lf 13429734148749316948012) (lf 3277149)) (node (lf 819750800968704134) (lf 1712265) (lf 2023651) (lf 12214255651))) (node (node (node (lf 7231862348606289805445) (lf 16107724912) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 91882494649641645491191824) (lf 1761367) (lf 9482770506747171700960)) (node (lf 3556941843) (lf 136902151184565) (lf 193520556703776) (lf 3391797)) (node (lf 6510092321) (lf 175926222913568) (lf 62129856897071) (lf 3539303)) (node (lf 97318121824421) (lf 6241755205) (lf 16577781975) (lf 105564391079976))) (node (node (node (lf 1140924421) (lf 123159664394326) (lf 1140924421) (lf 1140924421)) (lf 132504104607889) (lf 136354475983060) (lf 3449251)) (node (lf 5838659603) (lf 16845856923) (lf 61029942616135) (lf 3408193)) (node (lf 10773096719422698307588) (lf 1613893) (lf 8855513644349823500462) (lf 3252619)) (node (lf 1433773) (lf 13893165199) (lf 16846119099) (lf 13087703092))) (node (node (node (lf 13758472325) (lf 15772467302) (lf 13758472325) (lf 13758472325)) (lf 33538661720085) (lf 68725987057741) (lf 3277079)) (node (lf 1261025489326342152) (lf 139100906021045) (lf 62129454243881) (lf 3293515)) (node (lf 56628540153895) (lf 15503843527) (lf 141303419363505) (lf 3539327)) (node (lf 11611185293) (lf 15101206733) (lf 1153060609606910140) (lf 123157516910646)))) (node (node (node (node (lf 2483101701) (lf 14227767363) (lf 2483101701) (lf 2483101701)) (lf 62125695688745) (lf 8043744303020015894674) (lf 141304358969537)) (node (lf 1204243) (lf 12416639143) (lf 14967070935) (lf 3457321)) (node (lf 990895282853150860) (lf 2089153) (lf 16175177901) (lf 3440993)) (node (lf 1384489) (lf 12175328519692063703106) (lf 2056403) (lf 14227767331))) (node (node (node (lf 4764803079) (lf 16913031292) (lf 4764803079) (lf 4764803079)) (lf 106114751783057) (lf 188022327394326) (lf 9482761497348356702400)) (node (lf 5704687637) (lf 1116994424628740264) (lf 1859683) (lf 3522869)) (node (lf 1581217) (lf 12953526449) (lf 69826438291503) (lf 3178861)) (node (lf 6789194545579406164104) (lf 14832738501) (lf 140754200477880) (lf 117659019165736))) (node (node (node (lf 92918464454791) (lf 131955757547606) (lf 92918464454791) (lf 92918464454791)) (lf 3691421747) (lf 12765696388745191374874) (lf 3383707)) (node (lf 47832446984211) (lf 68723570860085) (lf 13208364209916567371846) (lf 3522881)) (node (lf 11611218085) (lf 13758931077) (lf 62129856946257) (lf 3375485)) (node (lf 1925295) (lf 1712209) (lf 1711436586065690716) (lf 126455917625396))) (node (node (node (lf 96216999387271) (lf 139653412798566) (lf 96216999387271) (lf 96216999387271)) (lf 1387141674136010772) (lf 15101305051) (lf 3424537)) (node (lf 153933775536136) (lf 139101174472885) (lf 1925227) (lf 3391829)) (node (lf 56628540137479) (lf 15503777927) (lf 1085498367919390896) (lf 105562780467216)) (node (lf 8707709976289488437388) (lf 132505178579089) (lf 2089087) (lf 131953610063926))))) (node (node (node (node (node (lf 286727) (lf 13087801408) (lf 286727) (lf 286727)) (lf 11142328842871013425166) (lf 1728595) (lf 210015244730478)) (node (node (lf 1187857) (lf 16912449643) (lf 1187857) (lf 1187857)) (lf 846777897163571364) (lf 16980386013) (lf 3244315)) (node (lf 1794203) (lf 139100905971885) (lf 1941739) (lf 3359063)) (node (lf 127005338443943) (lf 14027382981) (lf 1007699) (lf 126453501706256))) (node (node (node (lf 78582687194285503361908741) (lf 15033983072) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 35737416605713) (lf 1531274456545656852) (lf 141304224751809)) (node (lf 10403094675) (lf 106115288719541) (lf 17114587343) (lf 3260715)) (node (lf 14966546575) (lf 17114259631) (lf 16980484269) (lf 3228003)) (node (lf 26940786647049) (lf 1794255) (lf 1126035161941164210) (lf 1925155))) (node (node (node (lf 13355786375) (lf 126458065109076) (lf 13355786375) (lf 13355786375)) (lf 132503030833321) (lf 1843415) (lf 3227907)) (node (lf 12147925125) (lf 4094124059) (lf 15839543492) (lf 3506487)) (node (lf 303139) (lf 581699) (lf 140203907735759) (lf 3441009)) (node (lf 828759099802157192) (lf 1695823) (lf 8523833435) (lf 131952670539816))) (node (node (node (lf 11342585993) (lf 15033262176) (lf 11342585993) (lf 11342585993)) (lf 12282405043) (lf 9224371956933029675162) (lf 3440913)) (node (lf 12282159239) (lf 11658630518499585720364) (lf 131407143297191) (lf 3227975)) (node (lf 11611185285) (lf 14295801989) (lf 62129454063665) (lf 3539325)) (node (lf 7315267629) (lf 12396716465226540220432) (lf 141304224768189) (lf 138550545711156)))) (node (node (node (node (lf 1597573) (lf 126456722931776) (lf 1597573) (lf 1597573)) (lf 16040468655) (lf 6107619411) (lf 9445881521099734106334)) (node (node (lf 97316510998665) (lf 16644964464) (lf 97316510998665) (lf 97316510998665)) (lf 846777897163456660) (lf 16980353229) (lf 3227941)) (node (lf 10805747853) (lf 1581243) (lf 1941613) (lf 3490135)) (node (lf 127005875364007) (lf 1630345) (lf 679987) (lf 139647641436176))) (node (node (node (lf 11074183301) (lf 1597547) (lf 11074183301) (lf 11074183301)) (lf 62125695639569) (lf 14832804037) (lf 141303956250849)) (node (lf 14161240211) (lf 136902151184567) (lf 193520556802128) (lf 3178801)) (node (lf 1318945) (lf 1581121) (lf 1957999) (lf 3424615)) (node (lf 10920940888539839889416) (lf 5436448837) (lf 16712130743) (lf 17046683683))) (node (node (node (lf 1122313) (lf 16644735060) (lf 1122313) (lf 1122313)) (lf 106114751733905) (lf 16711950549) (lf 3326211)) (node (lf 954862087049461892) (lf 1532059) (lf 15839297700) (lf 3309885)) (node (lf 1351717) (lf 1630403) (lf 140203773452463) (lf 3359091)) (node (lf 483375) (lf 16040730831) (lf 16980598971) (lf 100067638165556))) (node (node (node (lf 11611021453) (lf 138553498501216) (lf 11611021453) (lf 11611021453)) (lf 12282388627) (lf 68725718605909) (lf 3522835)) (node (lf 2214780937) (lf 12953559227) (lf 1108012517094375590) (lf 3195211)) (node (lf 30239724216359) (lf 12027664488512300269574) (lf 13577312605488242360368) (lf 3441023)) (node (lf 12685025453) (lf 132506252353743) (lf 141304224653501) (lf 13087719478)))) (node (node (node (node (lf 106662426886276) (lf 16644571200) (lf 106662426886276) (lf 106662426886276)) (lf 1958063) (lf 14698602707) (lf 141304359002305)) (node (node (lf 7674638256168252850316) (lf 17047683198) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1396146124410372118) (lf 15101321423) (lf 3375401)) (node (lf 990895282853200020) (lf 17114341559) (lf 13429788191944845393964) (lf 3318163)) (node (lf 1035927981531660455) (lf 114362498449544) (lf 2023635) (lf 12885426211))) (node (node (node (lf 1105927) (lf 2031683) (lf 1105927) (lf 1105927)) (lf 106114751783081) (lf 188022327492678) (lf 9482770506747171700928)) (node (lf 5704425491) (lf 136901614280873) (lf 1585320401323032608) (lf 3424565)) (node (lf 53330676293649) (lf 1441187618913386528) (lf 69826572574799) (lf 3228009)) (node (lf 101716168335525) (lf 7315497029) (lf 16577781943) (lf 11274838056))) (node (node (node (lf 2751537157) (lf 126458199326806) (lf 2751537157) (lf 2751537157)) (lf 7084346957107568115856) (lf 1794139) (lf 3457285)) (node (lf 3691175943) (lf 1548349) (lf 57731273252903) (lf 3440961)) (node (lf 10773132750418740527108) (lf 1459208065340948484) (lf 9372026984762365821102) (lf 3449251)) (node (lf 1532077) (lf 16040845519) (lf 9372081034554964132026) (lf 116560312827956))) (node (node (node (lf 13758734477) (lf 131956831289446) (lf 13758734477) (lf 13758734477)) (lf 1387141674136125476) (lf 68725718556749) (lf 3326231)) (node (lf 153933775552532) (lf 16980091067) (lf 197919610052710) (lf 3342667)) (node (lf 56627600613383) (lf 13893165191) (lf 141303419347121) (lf 9663963152)) (node (lf 15906218149) (lf 16174948557) (lf 1153060609606779068) (lf 126456051843126)))) (node (node (node (node (lf 4630585349) (lf 14228676692) (lf 4630585349) (lf 4630585349)) (lf 35737416622097) (lf 1744981) (lf 141304358904033)) (node (lf 1543675923) (lf 12416639127) (lf 17114587355) (lf 3522857)) (node (lf 1319063) (lf 1532087) (lf 139104396091597) (lf 3473761)) (node (lf 26940786663461) (lf 1695949) (lf 2056371) (lf 14362001443))) (node (node (node (lf 4764917767) (lf 17046683715) (lf 4764917767) (lf 4764917767)) (lf 132504104607919) (lf 14967038151) (lf 3162371)) (node (lf 10182981059645083369476) (lf 1116998273120780456) (lf 13060772241828601151522) (lf 3359031)) (node (lf 1843361) (lf 17248559281) (lf 69826438094895) (lf 3309933)) (node (lf 828759099802173604) (lf 15906480325) (lf 2056315) (lf 123156577386536))) (node (node (node (lf 9731907719) (lf 16644751446) (lf 9731907719) (lf 9731907719)) (lf 3959857203) (lf 14967087323) (lf 3178761)) (node (lf 47832446984199) (lf 35738221977645) (lf 13208364209916567371814) (lf 3547567)) (node (lf 99517145063557) (lf 1745093) (lf 62129856913489) (lf 3391869)) (node (lf 128655344124076) (lf 62128917192783) (lf 1711436586065690684) (lf 12080472116))) (node (node (node (lf 113809185431687) (lf 16107044971) (lf 113809185431687) (lf 113809185431687)) (lf 101716973740197) (lf 139103053766869) (lf 3473689)) (node (lf 155035032051730) (lf 12953559213) (lf 893035) (lf 3424597)) (node (lf 88859811084653856798556166) (lf 127008023109831) (lf 9445818464107209818288) (lf 13087408144)) (node (lf 1433647) (lf 16175079633) (lf 210015244730478) (lf 16644489270))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 116561118134336) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879702695) (lf 5839167571) (lf 141304358887647)) (node (node (lf 44533509398537) (lf 16913358972) (lf 44533509398537) (lf 44533509398537)) (lf 846777897163571348) (lf 139103053717709) (lf 3211553)) (node (lf 12550627475) (lf 16980091061) (lf 1958123) (lf 3408215)) (node (lf 100616656707719) (lf 1630405) (lf 1007667) (lf 131951059927056))) (node (node (node (lf 10000343173) (lf 15435874371) (lf 10000343173) (lf 10000343173)) (lf 62126769446957) (lf 14295916741) (lf 141304224686305)) (node (lf 14161191059) (lf 101717107974313) (lf 9371954918371161194702) (lf 3309867)) (node (lf 1237135) (lf 2089143) (lf 15906480301) (lf 3342691)) (node (lf 57727112224777) (lf 1794243) (lf 17114800375) (lf 16107044899))) (node (node (node (lf 11208351879) (lf 14227955796) (lf 11208351879) (lf 11208351879)) (lf 106114751766673) (lf 16711950551) (lf 3252619)) (node (lf 14295408773) (lf 8254890043) (lf 15839543460) (lf 3522871)) (node (lf 319523) (lf 680003) (lf 140203907735727) (lf 3457393)) (node (lf 385069) (lf 5436465223) (lf 8523833403) (lf 16644374568))) (node (node (node (lf 1155085) (lf 15772418144) (lf 1155085) (lf 1155085)) (lf 12550840499) (lf 1810525) (lf 3457297)) (node (lf 14429642887) (lf 11658900736126696767532) (lf 1108016365720846534) (lf 3293511)) (node (lf 12148056197) (lf 1630279) (lf 13577312605488510992464) (lf 3359103)) (node (lf 4094009381) (lf 15101206735) (lf 139105067180253) (lf 139650057355316)))) (node (node (node (node (lf 1204359) (lf 12885778496) (lf 1204359) (lf 1204359)) (lf 1433767) (lf 5839151123) (lf 141304359002361)) (node (node (lf 6493974569610265067656) (lf 138554572243056) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1499191) (lf 140202833862875) (lf 3309861)) (node (lf 14832279693) (lf 17114341563) (lf 68727060930637) (lf 3539287)) (node (lf 127005338427527) (lf 1712325) (lf 1666398938913718322) (lf 11274616867))) (node (node (node (lf 13221666949) (lf 1925315) (lf 13221666949) (lf 13221666949)) (lf 62126769446929) (lf 14832803989) (lf 141303956250817)) (node (lf 7748434236364146507923) (lf 136901614297257) (lf 1585320401323032608) (lf 3211569)) (node (lf 4362346513) (lf 175926223011888) (lf 69826572574823) (lf 3457383)) (node (lf 10920940892388331929608) (lf 6241787981) (lf 17114783975) (lf 98967321215016))) (node (node (node (lf 1140924423) (lf 138552693194836) (lf 1140924423) (lf 1140924423)) (lf 132504104607913) (lf 2040021) (lf 3350935)) (node (lf 1237015) (lf 2056379) (lf 1892455) (lf 3350935)) (node (lf 29140078370853) (lf 1728707) (lf 131407143362735) (lf 3391859)) (node (lf 876591) (lf 14966972615) (lf 17114816731) (lf 105565196386356))) (node (node (node (lf 13758505101) (lf 139653010145376) (lf 13758505101) (lf 13758505101)) (lf 837769598330101906) (lf 53332555767885) (lf 3277077)) (node (lf 2214764553) (lf 139101174472891) (lf 1108016365720617126) (lf 3244363)) (node (lf 56628003282983) (lf 12027736546106338197510) (lf 13577312604388730732592) (lf 3473791)) (node (lf 15906250925) (lf 123709085573265) (lf 139104127525053) (lf 116560447045686)))) (node (node (node (node (lf 1089541) (lf 138551351017536) (lf 1089541) (lf 1089541)) (lf 1450033) (lf 14430134419) (lf 141304358969585)) (node (node (lf 7674638256168252850312) (lf 139654889193596) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 170427993604118) (lf 17114603743) (lf 3408169)) (node (lf 990895282853200012) (lf 1581231) (lf 16980517101) (lf 3375457)) (node (lf 1035923583082487942) (lf 647245) (lf 2023603) (lf 548899))) (node (node (node (lf 1543577607) (lf 2031811) (lf 1543577607) (lf 1543577607)) (lf 97318524493969) (lf 188022327492630) (lf 9482770506746634698944)) (node (lf 3556941829) (lf 136902151184553) (lf 15101321437) (lf 3473717)) (node (lf 1297089473536073744) (lf 12953559225) (lf 69826572574767) (lf 3309929)) (node (lf 101716705222821) (lf 14832771277) (lf 16712130745) (lf 13087604776))) (node (node (node (lf 2751602697) (lf 14362173526) (lf 2751602697) (lf 2751602697)) (lf 8855301943827497320616) (lf 6241869907) (lf 3514795)) (node (lf 5838659591) (lf 35738222026805) (lf 61029808365639) (lf 3473729)) (node (lf 99517413531813) (lf 14295867589) (lf 9372022478413690945710) (lf 3187075)) (node (lf 1925293) (lf 16040714383) (lf 2072701) (lf 117659824472116))) (node (node (node (lf 1216014783430647814) (lf 16644882534) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 1387141674136125460) (lf 12839492374438441861196) (lf 3375385)) (node (lf 153933104447496) (lf 106115557138605) (lf 1621357445551800360) (lf 3178833)) (node (lf 30239724199943) (lf 15503909063) (lf 1153054011731837136) (lf 98965710602256)) (node (lf 15906349229) (lf 14027432081) (lf 1139548160517701820) (lf 12214689846)))) (node (node (node (node (lf 2483200005) (lf 14362001475) (lf 2483200005) (lf 2483200005)) (lf 62126769446959) (lf 1531274456545771588) (lf 141304358904001)) (node (lf 5570224147) (lf 100617327796375) (lf 140202699579599) (lf 3162411)) (node (lf 10403111055) (lf 17114292407) (lf 139104396091565) (lf 3490145)) (node (lf 22542605918217) (lf 1679555) (lf 1859795) (lf 15033172003))) (node (node (node (lf 4765048839) (lf 17047249022) (lf 4765048839) (lf 4765048839)) (lf 132503030849681) (lf 9076798001593970114710) (lf 3187075)) (node (lf 12147925139) (lf 1116998273120764072) (lf 1892579) (lf 3408183)) (node (lf 12953329809) (lf 9445602263833815416992) (lf 140203907735783) (lf 3342701)) (node (lf 792726454291169416) (lf 15906611405) (lf 8523849851) (lf 126455112319016))) (node (node (node (lf 11342520455) (lf 138552827412566) (lf 11342520455) (lf 11342520455)) (lf 3557187603) (lf 14832853203) (lf 3326217)) (node (lf 10256777044238822162438) (lf 68723839311925) (lf 13208337187768711561254) (lf 3178821)) (node (lf 12148088997) (lf 1613957) (lf 62129856716849) (lf 3416479)) (node (lf 1417261) (lf 53331750412305) (lf 1711436586065559612) (lf 15772057652))) (node (node (node (lf 11745239183) (lf 16108052592) (lf 11745239183) (lf 11745239183)) (lf 103916265447589) (lf 14832853205) (lf 3490073)) (node (lf 155037179789339) (lf 139101174472877) (lf 909419) (lf 3473749)) (node (lf 88859811120685952352403462) (lf 127007486173319) (lf 1153054011731607728) (lf 116557896908816)) (node (lf 3288719399) (lf 15101206673) (lf 210015244730478) (lf 138550679928886))))) (node (node (node (node (node (lf 1106053) (lf 117660629778496) (lf 1106053) (lf 1106053)) (lf 1450159) (lf 6107603027) (lf 17249067247)) (node (node (lf 82209907429036952849072136) (lf 17046683755) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 828761849185206420) (lf 14832804045) (lf 3277089)) (node (lf 14698111123) (lf 16980091053) (lf 1925347) (lf 3424599)) (node (lf 127005875314855) (lf 13356277897) (lf 811091) (lf 16644177936))) (node (node (node (lf 11074084997) (lf 15436636262) (lf 11074084997) (lf 11074084997)) (lf 35737416572945) (lf 14295916693) (lf 141304224686273)) (node (lf 14161207443) (lf 136901614297269) (lf 1843297) (lf 3326251)) (node (lf 1826959) (lf 2089135) (lf 139104127393965) (lf 3359079)) (node (lf 10920688686960707141640) (lf 1925339) (lf 16712130791) (lf 2031651))) (node (node (node (lf 13355901063) (lf 15772319828) (lf 13355901063) (lf 13355901063)) (lf 132504104607917) (lf 2040023) (lf 3260675)) (node (lf 14295670933) (lf 1548475) (lf 15168209060) (lf 3178813)) (node (lf 417827) (lf 811075) (lf 132507191861423) (lf 3482023)) (node (lf 483373) (lf 7449747535) (lf 17114833147) (lf 138549740404776))) (node (node (node (lf 1207006484530069517) (lf 131956428636256) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 12148170899) (lf 53332555817045) (lf 3522833)) (node (lf 963870385950048390) (lf 11658900734477227950124) (lf 1108016365720846502) (lf 3342663)) (node (lf 810742502202318980) (lf 56630687948871) (lf 13577312605488510992432) (lf 3383707)) (node (lf 7315234853) (lf 16174948559) (lf 139105067049149) (lf 105565330604086)))) (node (node (node (node (lf 1597575) (lf 15772155968) (lf 1597575) (lf 1597575)) (lf 11745419407) (lf 14698586323) (lf 141304359002353)) (node (node (lf 7674566190327676371080) (lf 139654083887216) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 170427993702438) (lf 15101321435) (lf 3227943)) (node (lf 846764701211852940) (lf 12953510063) (lf 68727060930605) (lf 3391835)) (node (lf 127005875298439) (lf 1613961) (lf 2056439) (lf 12080021539))) (node (node (node (lf 13221798021) (lf 16107044931) (lf 13221798021) (lf 13221798021)) (lf 91882494582086001678942224) (lf 990909030104334484) (lf 141303956119745)) (node (lf 1220629) (lf 106115288703145) (lf 193520556802080) (lf 3375413)) (node (lf 6509830161) (lf 175926223011872) (lf 62129856897103) (lf 3506535)) (node (lf 10920940892388331913224) (lf 7315529805) (lf 17114783959) (lf 100066832859176))) (node (node (node (lf 2751537159) (lf 139652204838996) (lf 2751537159) (lf 2751537159)) (lf 132503030800529) (lf 2040033) (lf 3416479)) (node (lf 3691175955) (lf 12550824091) (lf 57731273482279) (lf 3375425)) (node (lf 29139809902597) (lf 1859779) (lf 140203773255855) (lf 3506547)) (node (lf 10994736881380318609442) (lf 16040714439) (lf 17114816699) (lf 12080144436))) (node (node (node (lf 11610988677) (lf 15435915366) (lf 11610988677) (lf 11610988677)) (lf 1482805) (lf 68725987057749) (lf 3211543)) (node (lf 1261025489326342152) (lf 12685107381) (lf 9076870067985174806694) (lf 3260747)) (node (lf 30239321546759) (lf 14430101703) (lf 141303419363565) (lf 3506559)) (node (lf 12684992677) (lf 132505178595473) (lf 1153060609606910172) (lf 117659958689846)))) (node (node (node (node (lf 1409359877) (lf 139650862661696) (lf 1409359877) (lf 1409359877)) (lf 35737416622121) (lf 14698569875) (lf 141304358969569)) (node (lf 7674638256168252833928) (lf 101717107957927) (lf 140202699612375) (lf 3424553)) (node (lf 990895282450497676) (lf 17114341551) (lf 16175177933) (lf 3408225)) (node (lf 1035927981531652230) (lf 745549) (lf 2056419) (lf 1597475))) (node (node (node (lf 2617319431) (lf 16912449603) (lf 2617319431) (lf 2617319431)) (lf 132503030849705) (lf 1540278906820018198) (lf 9482770504547611443392)) (node (lf 5704425477) (lf 864792845495992488) (lf 9445746397716005126304) (lf 3506485)) (node (lf 1319057) (lf 12953559217) (lf 69826438291535) (lf 3342697)) (node (lf 101716168319113) (lf 15906513101) (lf 17249018041) (lf 116559507521576))) (node (node (node (lf 9740061023700435124228) (lf 15772336214) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1466419) (lf 6241869851) (lf 3547567)) (node (lf 5838921751) (lf 68723839311931) (lf 61029808136231) (lf 3506497)) (node (lf 95119098552453) (lf 1679557) (lf 1974385) (lf 3219847)) (node (lf 1532079) (lf 8781650092566125265038) (lf 68726792364093) (lf 123157382692916))) (node (node (node (lf 9731956871) (lf 138553901154406) (lf 9731956871) (lf 9731956871)) (lf 1387137825643986964) (lf 12839492372788973043788) (lf 3408153)) (node (lf 153933775552520) (lf 12953559221) (lf 197919610052648) (lf 3375445)) (node (lf 56628540203047) (lf 14430036103) (lf 1153054011731837104) (lf 100065222246416)) (node (lf 15906218125) (lf 132506252353741) (lf 1153060608667254972) (lf 15772074038)))) (node (node (node (node (lf 4630683653) (lf 14362894422) (lf 4630683653) (lf 4630683653)) (lf 35737416605737) (lf 1531274456545771540) (lf 141304224751857)) (node (lf 82814444134824463330082835) (lf 12282290327) (lf 14967038159) (lf 3195179)) (node (lf 1269911) (lf 2089147) (lf 132507057627309) (lf 3514795)) (node (lf 57727112241189) (lf 1794253) (lf 1859763) (lf 15435874339))) (node (node (node (lf 10134560903) (lf 117661971955796) (lf 10134560903) (lf 10134560903)) (lf 106114751766697) (lf 1761493) (lf 3195139)) (node (lf 14295408787) (lf 1531963) (lf 15906660517) (lf 3424567)) (node (lf 15100813457) (lf 1597507) (lf 132507192058063) (lf 3285391)) (node (lf 828755251310133384) (lf 15906480269) (lf 8389615707) (lf 11275165736))) (node (node (node (lf 9731907717) (lf 139652339056726) (lf 9731907717) (lf 9731907717)) (lf 3959873587) (lf 14967070931) (lf 3293453)) (node (lf 12282159251) (lf 68723839311917) (lf 13208364209916567142438) (lf 3293509)) (node (lf 11342749829) (lf 14295867589) (lf 62129722695761) (lf 3441021)) (node (lf 3288703013) (lf 62128917192781) (lf 1711436585126035516) (lf 131953475846196))) (node (node (node (lf 13892722831) (lf 2031723) (lf 13892722831) (lf 13892722831)) (lf 101716973625493) (lf 16980353243) (lf 3522841)) (node (lf 1269907) (lf 16980123837) (lf 876643) (lf 3490133)) (node (lf 100617059377319) (lf 127008023044231) (lf 1153054011597390000) (lf 117657408552976)) (node (lf 7449485359) (lf 16174948497) (lf 25636626554) (lf 139650191573046))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x17d244bc3670865 0x1c6244cc2d30912 0x12bc44dc6790ea6 0x2e423780f3113b) (w 0x30c0ad828a913f 0x228e2de85fe9143 0x43a452c4050869 0x1072453c1ef03e2)) (q (w 0x76a454c5d90b06 0x17fa186c30d062e 0x1c0c21c43178b06 0x3dc455c6750cb2) (w 0x22be05c8274915b 0x1d9c38148b184b2 0x22d63b386ba9167 0x3cc14888b78cea))) (q (q (w 0x22ee05c88b984b2 0x1c5c45ec75d0eb5 0x230625785d9117f 0x230e02780530009) (w 0x5440e7816b051d 0x18f432286890d42 0x2316002863b0c86 0x231e2ca859f09cd)) (q (w 0x17f2464c0d701e5 0x14542f748cb8a5a 0x233e4598674919b 0x161414848d1886a) (w 0x1b0c46ac5ff11a7 0x1c2c32886550ed6 0x162c21a48d78e0e 0x236e12c829091b3)))) (q (q (q (w 0x107a46ec5c70bdd 0x1d9c3b248df880a 0xa240db828491c3 0x238e30688dc836f) (w 0x23963ef85150fc5 0x239e31186211011 0x76a474c58f0bdd 0x1f4a475c30b062a)) (q (w 0x2012476c7e1089a 0x17ca477c813089a 0x1bda478c5c70c26 0x23d638188f38ece) (w 0x1d7436848f78866 0x1864306881491f3 0x2254311881691f7 0x171c2f948fb91f6))) (q (q (w 0x23fe3b3871491fb 0x240e25889018eca 0x1d2e32c874b0b19 0x204a482c7530d65) (w 0x23ec44888930c26 0x24263a38708920f 0x22d4357490b8e5a 0x243e3ae86f8921b)) (q (w 0x145426149118e2e 0x245647f87029227 0xdd427549178866 0x246e38f871c9233) (w 0x247e258891d8dae 0x1f9a490c8f90d61 0x249640b8923864a 0x249e32786b104ed))))) (q (q (q (q (w 0x17ea494c7530df5 0x1d842ee492b8b06 0x12b648884ac925b 0x1b3a497c5c70be1) (w 0x22d436749318ece 0xcc449ac28f1267 0x24e611f81da926f 0x9da100c201051d)) (q (w 0x187c40a493b84b2 0x17fc29685bd1022 0x16a442f493d8c02 0x1d9c3a0493f8b4a) (w 0x250e28a85f69283 0xe6435287130de1 0x99c1424945839e 0x4a4a4c0c1128f))) (q (q (w 0xbe42f9494b86ee 0x73c32686a6929b 0x253e18b84328d4f 0x19ca4a8c3050be5) (w 0x1d7435846738c9a 0x20d641a801292a7 0x2556245851b0bed 0x255e37f871f0d6d)) (q (w 0x4a4acc42104ee 0x16cc276495b84d6 0xc14142495d830e 0x258618e81da92bf) (w 0x108a498c9310ec9 0x1c7c37f4963895a 0x169430685b892cb 0x25a615985b892cf)))) (q (q (q (w 0x70a4a5c34b1295 0x1d9c393496b849a 0x25b62e185fe8e4f 0x25be2c985a10541) (w 0xea24b8c5c908c5 0x162c210497388fe 0x1a9635281ce92eb 0x25424a0c9410ec9)) (q (w 0x41c23149778906 0x90c0e14107882e 0x1474121857e92f3 0x1d9418b843492f7) (w 0x257a4bec6590e06 0x9340e0495f84c6 0x2606499832e92ff 0x1774482c9050ebd))) (q (q (w 0x26162bc86349307 0x261e4028619109d 0x1d6a4c4c981051d 0x262e19788f991f2) (w 0x131a4c6c3bb0a51 0x17442d1498f86b6 0x264e2c582749323 0x253a4cac14b0351)) (q (w 0x194432a876b0e16 0x265e14786bf0d86 0x1c1a4ccc14b0989 0x26763b5899b8ea6) (w 0x162c2ff899f8866 0x182a4cbc9970b0a 0x1d4c35f49a18b8e 0x17fc14786bf8ed6)))))) (q (q (q (q (q (w 0x26963a886429347 0x130a4d3c0050d42 0x7cc29449a986a2 0x70a4d5c4c3098e) (w 0x26b629481ed03e6 0x76a4d7c105022d 0x1d4c34b43038606 0xc0a3a1c7430d2f)) (q (w 0x2694376430385e2 0x12c24d2c399000a 0x22fc2ee49b19236 0x23fe47f86ba9367) (w 0x26d632c86bb0525 0xa1a4dbc3631355 0x142c26149b984c6 0x26f608184629377))) (q (q (w 0x118e081847f08c5 0xa3a4dfc5210985 0xc1c0ed49c184b2 0x122c4b949c385e6) (w 0x149c01683c092e7 0x28c1d481db0026 0x46408a81030202 0x41a051c9731386)) (q (w 0x1a41d480130b92 0x27164b980a300da 0x27124e3c15d0989 0x24042ff49c5826e) (w 0x4a416583289393 0xca6326864a8597 0x2632325c2670159 0x70c26381ed0ae6)))) (q (q (q (w 0x15ce159815d098a 0xa1418d81ef03b5 0x4a326c263050e 0x9a42d1498d817a) (w 0x193c38b84ae9397 0x273e38f870a939b 0x1c0c21949d18d86 0x1b741a949d38cb2)) (q (w 0xe6437489d58c7a 0x27661c289ba93af 0x4c4a3c0bd128d 0x2f44af49db9142) (w 0x277e2f084c293bb 0x228a4f0c0c312bd 0x278e38386510ed6 0x279e20289e58866))) (q (q (w 0x168a4f4c14b098d 0x129422f89eb8b92 0xea429381da88bf 0x17dc2f985c90b96) (w 0x1762252c9731386 0xd4426349739376 0x27be0a5827693db 0x131a45fc8bf0965)) (q (w 0xcba4f8c1b3070a 0x27d625789f3923a 0x270248bc917095d 0x12ba4fbc6590d76) (w 0x1d7c2ec49f98262 0x27ee20f86fb0ca2 0x25ca4fec4050865 0x12bc38b864f0eb6))))) (q (q (q (q (w 0x262e4c585dc93ff 0x280613a8921065d 0x8342dc89f10321 0x27c627080490b4e) (w 0x16e24d9c9b3095d 0x27c62d389f10532 0x176a501c44d107d 0x8a41984a059376)) (q (w 0x28262e781da940f 0xccc505c8f90bb5 0x27441494a0d85ba 0x35c12c843913a3) (w 0x284622687ec941f 0x1eda509c44d109d 0x143c2ed4a15889a 0x15f410a8332942f))) (q (q (w 0x19fe32b867e9433 0x4e419e82fb11d5 0x28761f084b09437 0x1d7a50fc5a70b71) (w 0xd442ec84231252 0x24a626284c70a16 0x1bfc2ee8583083d 0x1adc32886550ebe)) (q (w 0x190c00246ff8d66 0x24a2511c6451443 0x1bec20f4a258296 0x9d43af858b0ca2) (w 0x16e237dc6ff0bba 0x289413b4a278556 0x17643af86510d66 0x1ace2de846f1376)))) (q (q (q (w 0x1d7e20288f7083d 0x107a512c20d0321 0x1ac437c82770b16 0x28ae1ec85749453) (w 0x3da516c2d30bb9 0x104c4c84a2f80aa 0x2e416e86fa9323 0x28ce28585789463)) (q (w 0xecc2ec4a3587b2 0x28e610a8330946f 0x1ba431e87390a21 0xac4c64a3b8732) (w 0x28f60578422931b 0x168a51fc2630505 0x76c13482cd859a 0x195c34d4a418316))) (q (q (w 0x1b12521c1ad0d37 0x99c00946c58cae 0x452522c2851142 0x2e449d4a478202) (w 0x195e32b86b89493 0x176235cc9a7039d 0x58451f49a78a16 0x293605c8a289497)) (q (w 0x2934211814b13d9 0x9d24f6c0b90df2 0x2e437fc5850dfe 0x1eb4518ca3105ba) (w 0x1a840e74a4d8f62 0x29462c4828e949f 0x1d6420f85830bb1 0x162c4fd4a538dee))))))) (q (q (q (q (q (q (w 0x1bb41cc4a558b0a 0x296617b89da94af 0x76a52dc2e903b5 0x291452ec30105de) (w 0x23e42ef4a458566 0x297e2c185dc91f3 0x193c37c875b083a 0x1d163a3874494c3)) (q (w 0x12cc2b68a638e36 0x183430a888c94cb 0x225430f888e94cf 0x166c1444a6794ce) (w 0x9040ed4a6992a2 0x76c29284c494d7 0x17342e781b30752 0x83414c860b0322))) (q (q (w 0x1241a585b90876 0x1ac43ae86768877 0x1ac64ba82768b9f 0x2902536c137012d) (w 0x2e413b4a4182c2 0x29c615a85b894df 0x17fa054c0a904d9 0xa9c51f4a738b0a)) (q (w 0x29de29185f494eb 0x131253cc6d30661 0xd442104a7b8a46 0x270445b80f894fb) (w 0x22dc07b4a7f8172 0x243c33b4a81852a 0x18f431d80049507 0x276e15989da8c7b)))) (q (q (q (w 0x1c2c32a86c30529 0x2a1e06b8437150b 0x10140b483650ffa 0x29d44c682849513) (w 0x263613182a714ba 0xac00980a51481 0x98c2708a75050a 0x12444285a7054e)) (q (w 0xb1c0ed4a418696 0x290426381611517 0x2214270818b070a 0x29061ba885d1512) (w 0x19ec34cc7470d31 0x2a361b284329513 0x18ee00289d50c75 0x233c21b49d581a2))) (q (q (w 0x101406b88c9151f 0x2a4414c87fc9523 0x1f8c05c83650262 0x2a4e1ba885d1482) (w 0x20541558a0f0ff9 0x21740b483651526 0x2a4e52087e306ea 0x9e40ed82d3148d)) (q (w 0x26ac0a581f300da 0x4bc3c484c70986 0x269254ac8850256 0xf6c027805301a2) (w 0x2a5425880f901e6 0x19d435787150f8e 0x1ff432c81870316 0x119423684670e06))))) (q (q (q (q (w 0x1d7c219888d141e 0x220c0b488150c5a 0x2e420288370f52 0x275254ac5a70b72) (w 0x3cc210804f00a6 0x101433a86f701f2 0x275623681310172 0x28a254bc4051519)) (q (w 0x1c1432c864f13aa 0x1f1c4f48a970e06 0x4c454887fd030e 0x2e45498385152a) (w 0x13841b28a410fc6 0x20dc3d4837510ba 0x27564e884368c9f 0x28a623780b90ebd))) (q (q (w 0x1964520c715095d 0x2a562af84b29527 0x245a3adc9cd0eb5 0x245e098840508de) (w 0x14245044a9986ca 0x195438e84ae9413 0x2a6e199871d8dae 0x3ca54ec18b1319)) (q (w 0x1f9254fc41f1506 0x1f32550c889131a 0x2a8430c880f131a 0x16144b9498d8316) (w 0x1b0c20e829306a2 0x196432a86f70eb2 0x35c21b87030e16 0x25ce20286190fce)))) (q (q (q (w 0x95c2c28a2d0509 0x1b0c20f8293015e 0x196432a86f70eb2 0x35c21b87030e16) (w 0x205c3f287ff0562 0xd2c54c898d12e6 0x1014270804902d2 0xd944f2836508de)) (q (w 0x51c5374973880a 0x13844ec498d8286 0xd94514897293b3 0x26ec52a86b292e7) (w 0x217c05c84e1070a 0x11bc51888070c32 0x1ace1ba89f112e6 0x27fa4ddc2b314b1))) (q (q (w 0x2796403813108de 0x1be620f89cd0df1 0x279423789ff8b06 0xe144dd88070262) (w 0x1f5427080490696 0x193c4f889730d66 0x2a740248a2506ea 0x1f5442b80490696)) (q (w 0x193c4f889730d66 0x29140c849bb86ea 0x28a61a8841c93cb 0x2792516c0d301ed) (w 0x26ec0578a9d041a 0x25cc42b86b30faa 0x27c41ba80490696 0x35c46b464f8c9e)))))) (q (q (q (q (q (w 0x23ec20284330fce 0x188c1ba88070baa 0x29ba359c3650c9e 0x10841a889e914e6) (w 0xd2c54e87cd0172 0x1abc40784e10092 0x1dac38186590dee 0x101421987070ca2)) (q (w 0x201c47d86b306ca 0x193c31183750baa 0x13844e689ec8d67 0x101437c47078262) (w 0x1abc4c6863a92e7 0xd0407980d101aa 0x19d407c801b08da 0x2e437b84210262))) (q (q (w 0x10cc3818659080a 0x26ee3838365080a 0x292432280191441 0x19640e786af0d42) (w 0x34c16a82db043a 0x262449b86bb019e 0x9641478a7f1176 0x262608183a88d43)) (q (w 0x4dc051811507ea 0x1d4c33c40a39386 0x3cc4f2c6d3139b 0x4c03480a293d3) (w 0x3ca4f6c8570132 0x1c64328867901ba 0x1bb41cc83db0962 0x190c32086450cde)))) (q (q (q (w 0x1dfc4f688c30c7e 0x2e41a5804f00aa 0x20743cd88550d42 0x194453c46418262) (w 0x191607c86438cf2 0x1ee411483710c82 0x1a843f781870316 0x20743cd885510b2)) (q (w 0x119423684671376 0x1240b480b90e0e 0x117a320c1310c3e 0x28c4e2806912b6) (w 0xf641f083710eea 0x1c5425784b108ca 0x1f2c381818b0cb2 0x1f7c20289970866))) (q (q (w 0xd2c3ea87e50fba 0x1240b484a706ca 0x4a328c13109c2 0xa9c337c9dd13c2) (w 0x289233cc0490696 0xd2c33c830513b6 0x1acc32086510092 0xdd4327860d0c3e)) (q (w 0x83425246418b4e 0x16e414c87f70ca3 0x19041b8834b0b4e 0x215c32846798c9e) (w 0x1a862028a868ca3 0x19e41b8834b0ca2 0x5a41ba864f0c82 0xaac3f7464186ca))))) (q (q (q (q (w 0xdd4501464f900e 0x129233cc6410ca3 0xd2c1b8844d108e 0x20fa252c20d0c82) (w 0x1bb64cb86b386ea 0x213c0b483650fda 0x1c1e32084a50c1a 0x10cc20189df0b45)) (q (w 0x12c438a86590e06 0xe0e1b283d90706 0xea438cc3570985 0x100c2d185c90bc2) (w 0x1c5432c87030866 0x230e42383650696 0x1df4423834b1389 0xe0c46184b107c2))) (q (q (w 0xdd41b8883f08be 0x169c383818b052e 0x18342708049094e 0x2014098861f1092) (w 0xe0e32084a50c46 0xd9422fc9970ca1 0x1294306884f02d2 0x19bc3f647078c82)) (q (w 0x1904024834b0e0e 0xa405143838706 0x131c3be852302ce 0x12bc1f084650986) (w 0x28e42387150962 0x19643818765129d 0xe1432880a30cdf 0xd2c0c3818b06e2)))) (q (q (q (w 0x213c270804906ca 0x4c430f88490c1a 0x129431188050706 0x117c3f640a38c82) (w 0x5a41b2884f0146 0x28e252860d0c82 0x12c21c1c8cf01ed 0x1134051445f8aba)) (q (w 0x10dc2c582928147 0x1c1e1b184c6894b 0x1292461c58b086d 0x3da381c6bb0e06) (w 0x256e199894f93ca 0x262a4cbc0d70e05 0x2a4c381498b8b7a 0x29744ed49bb81ae))) (q (q (w 0x26ec41f49c58306 0x5a4098836506ea 0x1b44c449bb8c82 0x1df409b81190226) (w 0x1854376884e9313 0x1fb44f8816906ca 0xd2c0248847153a 0x2622376c44d0c82)) (q (w 0xccc02a80af05a6 0x19d436780f701e6 0x20fc06b87030cb2 0x2124114837506e2) (w 0x1edc4dd84650dda 0x4c454e87ed138a 0x1240b483650696 0x1bb6320844d108e)))))))) (q (q (q (q (q (q (q (w 0x3cc05782f70509 0x4bc04a877c8e07 0xa4c12b87030256 0xe2c38586550d86) (w 0xd9406b84390712 0xac40b486750ca2 0x81410786ed100a 0x1904226818b0fda)) (q (w 0x19644cb86788ca3 0xd940c587ed0ca2 0x1946226864102d2 0x211c024834b1539) (w 0x15ca32ac641089a 0x194432a81910716 0x124226884713e2 0x1946051864109c2))) (q (q (w 0x1fb232ac1390231 0x5a450786798622 0x19041b286510fa6 0x4c41148a0c8ddb) (w 0x61c3db86ed100a 0x28c4268a0f0fda 0x19443e9836502d2 0x1b3a376c9d90c82)) (q (w 0xb74114833313a6 0x160c2de89870262 0x1fb40c387b70dda 0x28c42689f1141e) (w 0x19443e9836502d2 0x2d407c46ed8c82 0x1854451884e8e07 0x85451a49899092)))) (q (q (q (w 0x1d6419984b10bb6 0x26224ddc6cf0e2a 0x16f44dd86590eca 0x2014427813105ba) (w 0x1bb4424862d0c2a 0x27c432887d309c6 0x1acc0518641109a 0x3fc08940a38c82)) (q (w 0x28e22680a28c83 0x25a328c1370eed 0x196609b806b0482 0xcba359c06b0125) (w 0x1d5434046ed8da2 0x6c60d884c48d03 0x262621c89150961 0x168a4ddc2490125))) (q (q (w 0x2b24e9c41104d6 0x12ca4ecc0bf01fe 0x1d9c34949db923a 0x187c2be46bb8d76) (w 0xb4416785a293bb 0x143c17085da85a3 0x2786113833293bf 0xa1a4f6c2f514b5)) (q (w 0x29c20c49f182ca 0x69c02a8780814f 0x131c1df814b0122 0x1245124a218986) (w 0x28d64868274944b 0x24ce19889330529 0x1fc44288a0f0fad 0x25a41b28169089e))))) (q (q (q (q (w 0x283e2d380a3144a 0x128430585090875 0x13842d38a0f06f6 0x169c2dc829909c6) (w 0x138e15385b88877 0x10ec507c44f10d9 0xeec262443b8146 0x28960518a0e8777)) (q (w 0x2e4522c44d1081 0x29661928a2494ab 0xcca52ac0a314a9 0x28844d54a5b93d2) (w 0xe241c287670d26 0xdd442889970716 0x8a443284e106ca 0x64410782050fe2))) (q (q (w 0x183430c880914b2 0x6640b4861510ce 0x10ec51286170092 0x28d4149420f8146) (w 0x5a416e825914aa 0x1864404860d10d6 0x83c3dd81870fe2 0x10ec51286170146)) (q (w 0x13844e287d689c3 0x2194024834b01ae 0x83c3dd81870fe2 0x10ec51286170146) (w 0x10ec512861710a2 0x180a107c3750146 0x76a21dc4d90b02 0x168a270c9ed1496)))) (q (q (q (w 0xe9c283882d014e 0x161c26c40a78a12 0xcf4122830c8ecf 0x265e03e8094905b) (w 0x13aa4e2c7530ed5 0x107a510c5a7097a 0x27b2512c8a511ea 0x76a51ac2f9110a)) (q (w 0x138252ac2eb05f6 0x154a270c309061e 0x14e44a24a59879e 0x161c26e4a798a6e) (w 0x2a1e25e84e694ff 0x162438f872f09b9 0x1c2e21b89d50e16 0x1d924e2c9c50e55))) (q (q (w 0x91c475476591e6 0x1d1c39648f3867a 0x14ac1b284ee9527 0x2a7617a88ea9533) (w 0x2a8619e824511d5 0x18bc50f4a9d953a 0x5a41b284ea9547 0x29fe53f8436954b)) (q (w 0xa2a553c4830be5 0x17c2554c025004e 0x10144294aab8a2a 0x10c2754aad9086) (w 0x2abe2cf82828087 0x12558c59f050d 0x8ac3c543298652 0x1dc04a4ab3911e)))))) (q (q (q (q (q (w 0x25861918960956b 0x2ade131820d0541 0x1e1255cc9310c01 0x1b623c2c229044e) (w 0xa408c46d98db6 0x2af60f482549577 0xf5a326cab70c99 0x24244524abf80fe)) (q (w 0x2714300472d8e5a 0x1cae3a9872a9213 0x76a38cc5170e31 0x21d2176c2fd05da) (w 0x12f4272475389e2 0x28962028a24938b 0xbd617a82470679 0x76a560c5970991))) (q (q (w 0x14242e94ac3863e 0x155628285548ba7 0x15421c0c34b0701 0xd3420c45518a0a) (w 0x154e28285528833 0x2a2294c5030a51 0x16ac27140a9859e 0x138e2828a58859f)) (q (w 0x1442289c4fb0a25 0x5140be451189f6 0x5ee0a2817a82fb 0xdaa1a9c34106a5) (w 0xd0c1b6436b8686 0x12ee27f84ba86db 0x54a0a8c14302a1 0x140c4d641538286)))) (q (q (q (w 0x296606b8924935b 0x29e2550c13d1541 0x4f454e4a7989fa 0x23160a188c4953b) (w 0x12324c6490009 0x191c002463f8c7e 0x8e3298022800b 0x27a323c669013d)) (q (w 0x1a740e7409f8cd6 0x19a634f81ce8ca7 0x80a0e7c6a3039d 0x1ba41cc42038d52) (w 0x1a7637583988cd7 0xe6234fc6ef0731 0x1bcc1cc46a38de2 0x116638784588733))) (q (q (w 0x12ea354c7230975 0x1d342c644bb8e4a 0x16363a7858c8dd3 0x1162323c75d0c8d) (w 0x1d7437444598eba 0x19963a386648dd3 0x80a011c7470045 0x1c7c33e42038e8e)) (q (w 0x199e36d86668cfb 0x194a04fc6db013d 0x1d5433546538eaa 0x18fe3ab863e8cd7) (w 0x1a72334c7570cd1 0x1d44345469d8eae 0x1a3e3a8868e8d17 0x1cca36dc7510dc5))))) (q (q (q (q (w 0x1d4435446e38ea2 0x1639f80048d53 0x1a7a0e7c73f039d 0x1c4c32f469f8e7e) (w 0x1b7e38986de8cbf 0x1922372c7130dc9 0x1c4c35146498e26 0x1976366865c8d47)) (q (w 0x4a1d0c3a10025 0xd24009434d869a 0x1b363cb80128693 0x4a375c82b0025) (w 0xd2c009433f867e 0xd3e1a780128697 0x4a1cec39d0025 0x1ed400943a5874a))) (q (q (w 0x1bc640d80128ddf 0x4a379c8030025 0x20f4009470f9072 0x1c7e41880128e27) (w 0x4a391c81f0025 0x209c00947258fd6 0x1cfe41180128e67 0x4a3a3c7d10025)) (q (w 0x441d440138ef6 0x2e00583a88023 0x12ea007c00f0751 0x52435443a98292) (w 0x97412d86b88977 0x1aa613c8275029e 0x2c00780111069 0x16cc275474d9102)))) (q (q (q (w 0xa423a8c1870e9f 0x17ca3aac7710d8a 0x99c143475783ea 0x14b43ec475d82ba) (w 0x56c143477b8fbe 0x1e5e46b88a482b7 0x15b23dac18709cd 0x1541f081af0e86)) (q (w 0x101c4d247438456 0x2a0c21147d18812 0x25d413a47eb81f2 0x1bea401c953121e) (w 0x8e40ed46fb8dfe 0x33c5114245848a 0xf6c1ef83988dff 0x207e11483329037))) (q (q (w 0x208e0a281430351 0x172424c841308c5 0x209e33f874888c7 0x99c20a80e10159) (w 0x1e1a056c0bd01fe 0x19c220ac881048a 0x144a338c0dd000a 0x12ba289c6a30e76)) (q (w 0x119c4b6882b9202 0x20e613082909063 0xc443fd483d819e 0x2a0e233841c92eb) (w 0x1ffa562c467095d 0x107a563c3110632 0x1c5448788e1062e 0xa42564c4af0e2e))))))) (q (q (q (q (q (q (w 0x172c2f94acb8b16 0xb9c0e786c8959b 0x16002866c839f 0x1372173c1370ef1) (w 0xef42f9466d82e2 0x127c24c874c8d93 0x3c00886f2959f 0x16141474ad18016)) (q (w 0x2c007871295a7 0x17c04b4ad59112 0x16c55a4ad780d2 0x2c1f48096956b) (w 0x23256cc06900be 0x2b7603b8adb80d6 0x3e256fc3df0965 0x34c37f41a38346))) (q (q (w 0x2b8647086748dff 0xb8a571c46f0965 0x3a420f4ae58d8e 0x2ba628085d895cf) (w 0x20d2575c5c10bb9 0x20d2576cad7156a 0x17f2577c0e101ca 0xd0420e41ff83fe)) (q (w 0x98c15d4af1868a 0x7fa579c28b0512 0x1aaa569c1fd15a6 0x1bd2118c2310ca6) (w 0xa1257ac3e30cd6 0x268257bc2630546 0x13ec5744af98c1e 0x7860f085de95d3)))) (q (q (q (w 0x2ea575c2d715d5 0x2dc07c4005800a 0xbe457b40bb80a6 0xa8c17c8a3e95f7) (w 0x1c44059847695fb 0x2bfe52b869f1446 0x17ea580c51d11d5 0x17fa581c50109fa)) (q (w 0xdd42724b058b8a 0x12c41e385fa960f 0x2c260178348878f 0x107a516c04f1459) (w 0x78204ec0b3013a 0x67414941e183c6 0x3e454481ae9617 0x2b464078ad0961b))) (q (q (w 0x2c3e3fc82510eed 0x24a588c5c50bf9 0x23f2589c07f07de 0x441a548fd8c1e) (w 0xeac1d788a8962b 0x1764285857e9153 0x1ae616f86b8962f 0x139a580cb010afd)) (q (w 0xb5c1974b198a7a 0x85c10f86a49637 0x15040c584e6963b 0x2c0078722963f) (w 0x2bb2590c8570022 0x142c5154aed826e 0x5a40d54a2b8a56 0x2c9658289449647))))) (q (q (q (q (w 0x2c9e4e686d3065d 0xcc2594c31b03b5 0x11fc3a64ab99572 0x19fc05d4b2b8916) (w 0x2cbe2e585f4965b 0x235645a88e111a9 0x2bde17b80c715ed 0x1d32598c8e10bfd)) (q (w 0xffc5804b338b92 0x17ea580c62704a2 0x8440ed4b358a56 0x165c2e584eb09ca) (w 0x2cde2fb85f30a3a 0x2ce61f383f30e99 0x228a59dc5cb0be1 0x1504276482b9056))) (q (q (w 0x2cfe2de89b2967b 0x139a5a0c00f1611 0x185429e860b0b2e 0x182c2cb84e49687) (w 0x18545a1853d0146 0x2d1636287309687 0xa52505ca0b065d 0x101c54148b7916e)) (q (w 0x22240088ad49507 0x2d1e3b8860095ab 0x2d2630f830512a9 0x3da5a5c60d125d) (w 0x2d3e0d68b4d9512 0x12ba5a8c0af12bd 0x8ec0ed4b5388de 0x226c2584b55848e)))) (q (q (q (w 0x11bc3fe4b5781f2 0xdbc1bb8b1496b3 0x44007871e962b 0x22d41484b5b90fa) (w 0x3041a54b5d8d9e 0x143c47c833296bf 0x8440c848f985be 0xcc25b0c4eb09ca)) (q (w 0x24ca5b1c8d50d9e 0x23842fe4b6582e2 0x1546109855096cf 0x2542364c6c91695) (w 0x24042fd4b6988ca 0x16f42fd4901895e 0x92411e8ac296d7 0x2dbe03e809296db))) (q (q (w 0x29741424b71847a 0x2db42be4b73818e 0x2dd61e5855296db 0x1cea5bbc03d06d5) (w 0x1cee28883530dbe 0xa4a5bcc177051d 0x293c32486ff02f2 0x5a40e04b7b8d4a)) (q (w 0x14ac26d4b7d80c6 0x139410784e696ff 0x2e062d285f9041f 0x23a5c1c2dd0bb5) (w 0x10642d1410d821a 0x10e0208042970b 0x10d25c3c5170afd 0x245421a4b898b06)))))) (q (q (q (q (q (w 0x14b43004b8b895e 0x26cc2c18b8a971b 0x2e4655884c6971f 0x177a5c9c3d90725) (w 0x164426348bf917e 0x14d42e28944972b 0x10cc30085ff0792 0xa2a5cbc8b311c2)) (q (w 0x5842624b9982c2 0x13042174b9b8a32 0xa142cd85a10bea 0x2e7629589c48983) (w 0x28e27280a309cd 0x16e25cfc4bd0989 0x12f42614ba18c2a 0x2e961a8850b1747))) (q (q (w 0x2e9e45e8a610bbe 0x28825d4c0c913e1 0x187c2dc4bab831e 0x142c1ec857a975b) (w 0xbac1228a1a975f 0xbfc24488f085d7 0x27264e484ae9763 0x2ece2d384bd0145)) (q (w 0x13625dac5330bf5 0x2eb25dbc4391216 0x1372474c51511d2 0x25042b2490b9216) (w 0x2a824a0c52d1196 0x30c4f842eb85d6 0x26764ce88ca93e3 0x2e2a550c3011495)))) (q (q (q (w 0xcca5dcc4690816 0x10da0f0c2df03c2 0x12f42d14bbb81ae 0x2efe12c8274977b) (w 0x17ca578c46f15e1 0x4c40794bc185fe 0x183446b883a9787 0xd0c1a28bbb01ae)) (q (w 0x2f1e2958bb2978b 0x2f261a283431775 0x10ba5e5c6231299 0xdc42724bcd86b6) (w 0x2f462d68549179f 0x12f4583c5b1160d 0x2f560f9816697a7 0x19b61a383430cd9))) (q (q (w 0x17c25ebc6131781 0x2f6629185c705fa 0x2f325edc5c712ed 0x148c5a54bdd8912) (w 0x2f8636c833297bf 0x20725f1c58f0b71 0x2e45484be5888e 0x2a9e3108aa69523)) (q (w 0x2f9e3a586af04e9 0x1f3a5f4c2b10509 0x1c3432b88b1060a 0xcba5f5c2d31792) (w 0x2fb616e8b5d96ba 0x10f25f7c2590dd1 0x145426240e581ca 0x2fce292816697e3))))) (q (q (q (q (w 0xd041a280b90841 0x9f613e84c497eb 0x182a5fbc5bb0dd1 0x2fe62d285518aa2) (w 0x28725fdc0d701ed 0x16642f94bfd825e 0x30061fd84b697ff 0x15ea59dc5151675)) (q (w 0x7dc294457b840e 0x300e25e84c683ef 0x14a250bc2df142d 0x169c5de4c0583ea) (w 0x30262278832980f 0x200440c81311521 0x25a415a87cf089a 0x20843f483430b72))) (q (q (w 0x1dbc3004a919812 0x14b43f48bc9139e 0x169c41285a51076 0x4c41984a919522) (w 0xac440082291817 0x113440c8bf50f9e 0x19b2606cc091042 0x16e42d3882509e2)) (q (w 0x1b644878a93181a 0x2f2438687050e12 0x2f9454887b30fd2 0x17ec5e388248cdb) (w 0x10cc4e7876f171a 0x302441083450686 0x20dc30c883b0b7a 0x15a23d9c66d0c46)))) (q (q (q (w 0x2f1431a48258e8a 0x19b42ab8c090bf2 0x2f223d9c7b30fd2 0x113440c8af111ea) (w 0x23d660488210fd2 0x20ec336860d106e 0x2d1a336cbe50f66 0x240c30047b38d8a)) (q (w 0x111c47a881c9207 0x16542da828491eb 0x187c2e38aaa8b6b 0x2f245f588d71076) (w 0x20dc226881901ae 0x19b441787e911ea 0x25a336c447103a 0x16e23f4c3f900da))) (q (q (w 0xc144a148f58562 0x171c1828aaa9523 0x2d1e1f3857c95e3 0x2f162bf83cb0aed) (w 0x20ca5e4c5470aed 0x2f54261466d8cda 0x6fa5eac59d098e 0x8a45f04be5830e)) (q (w 0x145430785ee97d7 0x61c1504c098b8e 0x1d442cf82a0981b 0x30460f88166981f) (w 0x304e152815d1371 0xcba60ac061037d 0x35c3f34c1785ba 0x306e05c88c89833))))))))) (q (q (q (q (q (q (q (q (w 0x1bc260ec8d90525 0x211c007800b0022 0x30861058552983f 0x308e0ae82650505) (w 0x15da49cc2331271 0x17dc4e18541046e 0x309e2d684e4984b 0x1f324e5c5b31395)) (q (w 0x2302614c0b912a2 0x59a615c46f0b7a 0x130c0f7802f805e 0x250c2f78597098a) (w 0x1d42616c61f0a2a 0xfa455f4c2f897a 0x30c62de8900957f 0x270c5974c3388de))) (q (q (w 0x11bc5304b2f83b6 0x1044060864a94c3 0x35c46c82908c97 0x2a2a61ac8b3116a) (w 0x2a2e2f985ef03ea 0x2d6e43e800b16b5 0x6e601580250371 0x17c261bc5250991)) (q (w 0xdb261cc59705fe 0x273c4524c3b878a 0x51c202858d187b 0x11bc5c5458d8292) (w 0x2d440794c3f880a 0x2294386867f0262 0x2bc2328a2496a3 0x2d443c98afb1796)))) (q (q (q (w 0x16342dd85bd0f52 0x2a840ed458d854e 0x1e8c0668ab70636 0x1e6257dc2a70b56) (w 0x16362c68c41889a 0x11343cc8afb16a1 0x2dcc3cc4afb854e 0x228c3b7891b16a6)) (q (w 0x1ea42c680cd156e 0x16ac13187a315f6 0x10e22c6c131054e 0x5845944afb86ca) (w 0xc8418182831653 0x2d4615382630f46 0x28407180c30d99 0x2dce59380f28d9b))) (q (q (w 0x208a0dcc1eb0371 0x1a5c48d85df152a 0x1b4436986d7117a 0x304c3c682290666) (w 0x16343d586150f4a 0x111c3cc879b08de 0x1e7409882cf089a 0x1b3414282d3089e)) (q (w 0x2d443d482a704c6 0xa9c3d184e08b1b 0x132a270c58d0f26 0x1e8c52e458d86a2) (w 0x138415385ab156e 0x15411386448d9b 0x25408580908c8b 0xa0c3d18b288217))))) (q (q (q (q (w 0x16ac55b82630d9a 0x13863d384e1054e 0x10d2366c18b150d 0x15407c4a879256) (w 0x2ca654984da952b 0xa4a5a8c5a1050d 0x274421a4c4381ae 0x35c622c40513a3)) (q (w 0x111c226879b0f32 0x13843c88147028a 0x311e06b88a489c3 0x29ea3cdc4470f35) (w 0x242426d4c4982c2 0x312e35f85fc9213 0x16e2626c0af1251 0x232a627c5a50c2e))) (q (q (w 0x5146214c518b7a 0x186447a4c43828e 0x237e23788de98a7 0x308a59ec1831679) (w 0x1e9a174c2af05d2 0x11343d344e189c2 0x150c5a347998f32 0x31564da8692968f)) (q (w 0x2e0262bc6190b71 0x24346214c598a7a 0x13843c781431492 0x11bc227879c921b) (w 0x263435b8965083e 0x13843c780b9080a 0x23323ccc7a70f32 0x11b456f4c438c4a)))) (q (q (q (w 0x316e3078aaa95bf 0x31763d385ab144d 0x317662e890d0f21 0x317e2d582ad0b71) (w 0x1e941ff8137132d 0x15410a82290ee6 0x3e419989c30096 0x1e8c227879d0262)) (q (w 0x1b4435b867d0172 0x13843c7898d12a6 0x107c23285f305a6 0x1adc3a589650b76) (w 0x51c05c898d0d5e 0x317c3c684050292 0x1e643d4890d0f22 0x1e3c62e87930f4e))) (q (q (w 0x26343c7477389c2 0x29f41c9478d89c2 0x28840c58b750172 0x13c4025879f1766) (w 0x208c0d3879106ca 0x1a644b289c113fa 0x1ad435b88b51166 0x514114878d0d5e)) (q (w 0x13843c784050286 0x197440d41458f4a 0x3e450e84b100ae 0x1d2c33e891b0b86) (w 0x4c413b86af0d6e 0xc00081470172 0x1e843ca81490286 0x1e94270878f080a)))))) (q (q (q (q (q (w 0x188c3c981450f56 0x183430f86210f3a 0x1e9c3b987990f52 0x166421740019882) (w 0x50e49386bc8007 0x10ca0a2c3ad08ed 0x51e1e383c50b06 0x1e9a0a4c5b30d99)) (q (w 0x2a6454340018002 0xd445d143c78872 0x6000879a89c3 0x155232ec46f0df5) (w 0x1b362bb857f0796 0x17da3b9c48b0bdd 0xbfc555478d8a3a 0x1e4617f89548f1f))) (q (q (w 0x2a408185d30b45 0x43d342d185a2 0x12ee1a384ba8003 0x7da1a3c3470751) (w 0x184c5ec41f7877e 0x184e2d28c528753 0x1e423c9c5ad1741 0x16b45a147918c4e)) (q (w 0x28e2d380a28f2b 0x2bc23ccc61f11d1 0x171c364479b8c1e 0x13ee27d85128d93) (w 0x23e2289c12d0c89 0x16442764645844a 0x16945d044e989d2 0x1b2630686c889db)))) (q (q (q (w 0x1e1a3cec4731151 0x20d23cfc7c500c6 0xe623d0c7c500ba 0x2a423d1c46708da) (w 0x445a047a58906 0x5cc02781aa8f4f 0x18ee000863a82e7 0x15fa3d4c6111341)) (q (w 0x255c13c47ab8492 0x1194169841f1047 0x2892454c5ef0be2 0x23e63f388e981ae) (w 0x202c568853f0145 0xa4c4a8817108fe 0x187c12b859b0b3e 0x11fc4a8490d9692))) (q (q (w 0x187c4a149578b92 0x2bc47c498d860a 0x16e42d485b5100e 0x23e6182861f059e) (w 0x145455585970989 0x201447c830504fe 0x187c4c684650912 0x2a46223880694fb)) (q (w 0x130c2a3838d0ae9 0x2aac0b0859703b6 0xc1430f85151676 0x1c34362890d0512) (w 0x29f454880d7114a 0xacc3d88305101e 0x119447c82a70fce 0x120c4048489100a))))) (q (q (q (q (w 0x255c5a48ad1131a 0x22cc60e48f98c3e 0x233c452490d916a 0x29aa53ec0f3131b) (w 0x308c0df81c3040a 0xb041474a6b82ba 0x294652884da9533 0x2692578c0d10869)) (q (w 0x229421980d106ce 0x3245af49a58002 0x3241c2842e8193 0x16bc209843c9683) (w 0xe64235841c9687 0x2d7e00083290c76 0x2e8606c82610525 0x10742ee801f0d71))) (q (q (w 0x445e890f083e 0x77e0ef81528d73 0x22925ecc60d1341 0x160c5da4915922a) (w 0x15ac0f184fa976b 0x170c2fd44fb8aca 0x1b9e373836c9883 0x17ba629c25b115d)) (q (w 0x16742174c5d8a46 0x12c41d684ae98c3 0x29e60008a7898c7 0x18f2354c0010d51) (w 0x431f463d8002 0x1f4600087d08c7f 0x288a194c0010651 0x43244a238002)))) (q (q (q (w 0x1a9600086a48c93 0x293a353c0010d4d 0x43294a4f8002 0x19a600086688ca7) (w 0x2c92338c0010ce1 0x44a24b258002 0x2c760008b1c928b 0x73a118c0010461)) (q (w 0x457f41cf8002 0x16000800495ff 0x2dea37fc0010dfd 0x45cb4b7b8002) (w 0x2e5e2328c2c8003 0x2122632c1850381 0x317a633c84d0c3e 0x1a440bd4c698c3e))) (q (q (w 0x1a7c388417b8c92 0x1a920a2c1450d23 0x88c4a24c6b8c92 0x2e4500422395ea) (w 0x1ed625e87b498db 0x163c2cd817f0541 0x15e20bfc5f5165e 0x196a637c1f303d2)) (q (w 0x1a3202bc0570c7a 0x1ffa32dc1510c92 0x31c662f85b90b4a 0x1be2639c5a517b1) (w 0x169c43c4c7588ce 0x35c53e4c778b4a 0x2c007873e98f3 0x15d263dc8650022))))))) (q (q (q (q (q (q (w 0xe6263ec51b07e6 0x162426d4c7f8652 0x320636287270526 0x5dc29c8c4b1381) (w 0x28fe1528a3e9907 0x1daa606c5b31819 0x5c42fe81a90d2e 0x32162de852d09e2)) (q (w 0x140c50f88711332 0xce450f4c878a0e 0x35c1484c898676 0xc443fb4c8b84b2) (w 0x140c28485f0991b 0x32462d987b4991f 0x324e273804909c9 0xdb264ac5070a0a))) (q (q (w 0x22021b6ca570db6 0x5c44e04c899912 0x140c1ad84c2992f 0x312c6454c998a0e) (w 0x222442b85bd0a5a 0x5742d285a90fba 0x21f426285b90fee 0x141c281824d18be)) (q (w 0x221464488710672 0x220419d8337191e 0x140c4cc81a89897 0x321c44449998a0e) (w 0x323464788850632 0x15d41c684c2990f 0x312c3e08c8710fa 0xce419d83371102)))) (q (q (q (w 0x141c2818505042a 0xce633f80f4866f 0xcee44282ff191d 0x2e4a625c44f10c9) (w 0x28d46474b9386ca 0x2f3251ac1d9110a 0x35c4864c87815e 0x323606b84389913)) (q (w 0x17ba373c3290dcd 0x130a64dc5030a12 0x75464ec4c5005e 0x10d264fc5070a06) (w 0x10042ba4ca181b2 0x1632651c8650c56 0x35c5b1458d8a06 0x235c21c4b638262))) (q (q (w 0x141c28189c6994b 0x21940518880938f 0x2202653c5070a0a 0x329e6538ca9889e) (w 0x22ea655c9c70fb9 0x211c656c0d70262 0x1284244886510ae 0x25a43fb87dd096a)) (q (w 0x2f6430685ef18be 0x203c28185050a12 0x32aa657c5a5066e 0x11bc19b880f1462) (w 0x32bc4428c99108e 0x12543054cab9102 0x32ac4328617195f 0x22042d285050a12))))) (q (q (q (q (w 0x98c05382a09957 0x111c42b40a78b56 0x219410a8b631963 0x1a9a659c337101e) (w 0x1e8c65ac2d505b6 0x2b2450085390a6e 0x33415082571572 0x29c3ee80b914fa)) (q (w 0x13e4098844710ae 0x329c43882151052 0x211c19b880f10ca 0x32cc3fb85ab055a) (w 0x220465588891952 0xcb227cc881089a 0x326c44248299242 0x326e2378a309243))) (q (q (w 0x16dc654c3ff0ae9 0x95412985030a0a 0x32ae0ec833703aa 0x29c2378a310fb9) (w 0x2d8c30f87f7110a 0xffc42388570aea 0x140c282844d088e 0x954129880f042a)) (q (w 0x32ac0ec833703aa 0x140c2828ca309f2 0x75427c825504a6 0x328e44081d9066e) (w 0x29fa655c14f035d 0x248253fc36901b6 0x32a2490c46508de 0x328c44488810c2a)))) (q (q (q (w 0x75427c825304aa 0xcdc28181d90a0a 0x16fc23585d889f3 0x32a62ca82829947) (w 0x13e428385030361 0x32ce29889448363 0x4c4490858d12c5 0x15d41ec840110ca)) (q (w 0x94c40785030a0a 0x9bc0b3833704aa 0x13e40ec8195000e 0x2e40ea81b1194e) (w 0x219464d888484a7 0x203c129862b0c3e 0x7540d882551102 0x10620eac1d9066e))) (q (q (w 0x1f7413185a3088e 0xe9c284841b03aa 0x16ac0ca800d0a0e 0x13e40ec81b10326) (w 0x211a0c9c881194e 0x22040c981b1889a 0x141c28184c48327 0xb3c1568c9e83ab)) (q (w 0x203c09889f484a7 0x2f6425a833510ca 0x323c16985050b4a 0x142428185ef08ca) (w 0x139c64a8190866b 0xad464f43378b4e 0x21c227cca35096b 0x21f428380a3171a)))))) (q (q (q (q (q (w 0x140c28281930aee 0x111622288568b1b 0x1634490c48310c9 0xb4c19786cf11c2) (w 0x142428185ef191e 0xcd444484f9101e 0x4c44904335910a 0x17bc27c880f066a)) (q (w 0xcd62818509110a 0x141c0ec8505066d 0x12d615884b4866f 0x215a27cc9811915) (w 0x326c27c88470882 0x1f7416e87f70262 0xcd425a880f0566 0x112c423444184a6))) (q (q (w 0x1f7416e87f71162 0x203c22088650566 0x16361298335096a 0x1abc45a8c8b0889) (w 0x1f7422088650b1a 0x110612987f70566 0xcc436986971331 0x32ba222c2290262)) (q (w 0x163628285090b4a 0x2224642814b03a9 0x13c422288650b1a 0xcdc114887102e2) (w 0x12d440784410f82 0x64c2bb887d066a 0x94c3fb85030a0a 0x266c45281b084a7)))) (q (q (q (w 0x14b406b8b6b0ed6 0x16942d4888910ae 0x28c43881b18b72 0x64c2bb887d0a0e) (w 0xcec12985030a0a 0x11944fa43359896 0x142464785ef05a6 0xcd440781310a06)) (q (w 0xcd40d88884866b 0x21f428380a310e2 0x140c28281930aee 0x16e20d8cc4b04a6) (w 0x94c0d887f70b56 0x30cc57388a48363 0x3264423846f080a 0x1da43b5890f1336))) (q (q (w 0x14b4311888516d6 0x18bc43280a310e2 0x18b443e85070a0a 0x32c40d886191112) (w 0x23643aa860084a7 0x65219ac0d711ae 0x168c20c800d138e 0x7642848263014e)) (q (w 0x188443280a3074e 0x16ac28385050362 0x6562c288ca814f 0x1bdc32b88e114de) (w 0xd440a584210e02 0x1f7405c84c303aa 0x11344238405014e 0x140c21883350fee))))) (q (q (q (q (w 0x141405188710a5a 0x222430f887d0a0e 0x6c431088650c1a 0x29e0d885b71962) (w 0x756487871716a5 0x111c42b8405083a 0xd44226884708de 0x29c44285030986)) (q (w 0x185c43281310a0e 0x766129880f0362 0x130c227838d1309 0x64c28385030a0a) (w 0x76405382530362 0x236426b89a2814f 0x35c19a88d7194a 0x4ac17b833c8327))) (q (q (w 0x235c46c87548363 0x94e06b81d99146 0x137a19bc99f1195 0x24c4196433b968a) (w 0x1bfc52743a798a2 0x111612d82728883 0x6aa147c25f051d 0x37c4ec44b589ae)) (q (w 0x19c226bc41104d6 0x2cc31d44df813a 0x1416353881a8a07 0x141e527816f1445) (w 0x12bc25884691035 0x34406a83288a13 0x16360298a228aef 0x16a62e082d90bb5)))) (q (q (q (w 0x206c2584617928a 0x1f060988c168eab 0xec434f871108e9 0xe401b84a488eb) (w 0xff425b44a581ae 0x1f760578c128e23 0x132a053c0a71101 0x160426d4387870e)) (q (w 0x203e29688cb0fef 0x1b1e32986c705c9 0x29fa423c3db0f45 0x66c139485782f2) (w 0x1b1432b832d1382 0x35407a419b8db2 0xda421b4865809e 0x15b2438c5770652))) (q (q (w 0xe4a43ec79d0a1a 0x1dc1c0488187fa 0xe061c9809507a2 0x5f21e8cc3b0865) (w 0x5f60d581af03fa 0x3d2442c055035d 0x34431d4889809e 0x17ea490c34301aa)) (q (w 0x26062fa89638b76 0x176a3d2c6250f49 0xd0431d49858b82 0x6b24d1c0d11333) (w 0x77c0d649c78452 0xec431d41ad8356 0x276600d863a83bf 0x300251ac61117b5)))))))) (q (q (q (q (q (q (q (w 0xb5c4c24a7f8c36 0xb16162874a930b 0x13aa573c5c717ad 0x16ec2ff4bd7831e) (w 0xc2418781da97b7 0x740d74c17814e 0x13fc3a5401d802e 0xf242b24c4b8a02)) (q (w 0xb6c13c4565878a 0x5344624c85829a 0xca41a348c584b2 0x323e1e284b0868f) (w 0x108264ac14f0c75 0x1f9a0efc41f03be 0x29c4b04c9985fe 0x88410c8a4e92c3))) (q (q (w 0x11cc2358a568443 0x329e28a84ca993f 0x1112657c4830fe1 0x53c49d444585b2) (w 0x1e3e3c787de9277 0xbe4658caab0ff1 0x30460148c10996f 0x2c662d684bd1631)) (q (w 0x1ea265cc5970985 0x20e23d4c5ad0a96 0x148c0b3483981b2 0x32f6114856c9977) (w 0x76a186c0a70619 0x29c47541db814e 0x26de05389b691d7 0x286a326c0a70c99)))) (q (q (q (w 0x29c2b94a1b814e 0x270e05389c28ae7 0x26aa52ec0a714b9 0x29c4f649ab814e) (w 0x29560538a5493db 0xbb2479c0a711e5 0x29c18142ed814e 0x2b0e0538ac28607)) (q (w 0x20b2005c0a70015 0x29c122482d814e 0x3e053800e848b 0x2c02008c0a70021) (w 0x29c59b4b01814e 0x2b660538ad8966f 0x2d5254ec0a71539 0x29c5b64b55814e))) (q (q (w 0x2c560538b1496db 0x2a2a175c0a705d5 0x29c49c4a8b814e 0x30960538c249273) (w 0x29aa597c0a7165d 0x29c3d34a6b814e 0x29e053817e8f4f 0x1d1a0bfc25f0589)) (q (w 0x194c57242c58016 0x2c008872495cb 0x3306008870e997f 0x15f2173c13905cd) (w 0x14641864cc38a56 0x4400782c4998b 0x18ee43e863a858b 0x21f60ac85190995))))) (q (q (q (q (w 0x1bbe00580110ddd 0xc2619e83091271 0xbb6184830f05d9 0x2b0a184c9771011) (w 0x148c497430f864e 0x331e05c87ca92ef 0x2e42664c2dd0bbd 0x16141394b9182ba)) (q (w 0x333603183929997 0x3306005800f1981 0x333e16a82db0d49 0x1772668c0b90fad) (w 0x6040df4ccb9996 0x335605c87de99a7 0x70266bc15d147d 0x5746014cd9849e))) (q (q (w 0x270c11a808c99b7 0x1a40888119023a 0x337603e808c823b 0x337e11b824303b5) (w 0x44c035810103b5 0x76a670c9c30232 0x2a84671c3210636 0x29661898a5899cb)) (q (w 0x182a673c12f0ef1 0x11fc568460b879e 0x33ae01081de99d3 0x225a5a3ccdf168d) (w 0x55451f4ced9166 0x33be18185f2947f 0x1162678c3b70725 0x33ac13b44598b7e)))) (q (q (q (w 0xc1c2fa4cf38842 0x33ac13c4cf58a46 0x1bbe00786ee99d7 0x196a65fc00f197d) (w 0x33ca32dc02105b6 0x6c4d24cf3921e 0x14c42b549a581f2 0x309628a8c2499ef)) (q (w 0x33e6606859f0ea1 0x318c2bb83c50731 0x3a405b84b1158a 0x257c40a4cfb8686) (w 0x337c0e0495f8fce 0xba449c81c299fb 0x172c0ed42e982ba 0x33fe11f88ea9273))) (q (q (w 0x340606f80e30e7d 0x340e05980b70651 0x6fa682c34113ad 0x138c3da4d078312) (w 0x33f23dac5b3185e 0x33e4606838b04d2 0xfac25b4cfd830e 0x21f467143eb8c4a)) (q (w 0x342e29a85669a13 0x2334686c5151971 0x5460f281509a1f 0x1bc08781eb0375) (w 0x1d1c671811f114e 0x1f82453c0e301be 0x138c2734d11889e 0x1f8462787e49a27)))))) (q (q (q (q (q (w 0x7dc0184c139826 0x298c2b540318996 0x26c16b86b894c7 0x2e2c4d985390e2e) (w 0x16f42028c3316a6 0x26e4f3836908de 0x344235cc0d50c91 0x4c45c54d158fba)) (q (w 0x26a68cc0cd1a2f 0x26e3e787d90262 0x346404d8187181d 0x101423789e706ca) (w 0x4743a3409b8b56 0x18c01980df026e 0x11941ed877515fe 0x318c2588a1d158a))) (q (q (w 0x1c5405b81311716 0x101406688a51166 0x31a43ef87cf015e 0x84c2714c0f8fc6) (w 0x61c67c8c0d118e 0x229467d843299f3 0x33ee20289cf1236 0x1f6467d876f1719)) (q (w 0x31a43ef8c0f19f2 0x34543eb809b0fc6 0x26e3ee87e10bf2 0x18ea607c0af1825) (w 0x288c3228a4f043a 0x10745758c3f01aa 0x1c6c48788bd0e8a 0x1f8c2378b530e2e)))) (q (q (q (w 0x31c430a860d0fbe 0x1f5c05980b70262 0x1f3c1468405181e 0x26c3ee87e10fca) (w 0x18ee18887cc8137 0x28fa04dc09b0fba 0x1f761908ce314ba 0x28fe098846f1591)) (q (w 0x338a607c44f0e7d 0x229a0dcc29f0372 0xa7e3ee829f0236 0x106c05081b90195) (w 0x43a0dcc7dd053e 0x47c08d874700de 0x1f7407180df19c6 0x1dbc407406f8372))) (q (q (w 0x46e38489cf1526 0x284065802b1829 0x47e3ee806f0836 0x1dbc634880f0fbd) (w 0x1c244e787e31526 0x1f5c51288a508de 0x6e63f087d9089e 0x1c5c21b8b930965)) (q (w 0x107c37b890f1166 0x1f5c3f1813108de 0x1f9462f8c4f0c1a 0x1d1c012802d0372) (w 0x47c0b48185030e 0x1014066806f0142 0x1be3ee87e10136 0x1d441098cfd09c5))))) (q (q (q (q (w 0x16ac150859f118e 0x6e622787d6823f 0x1f743f0809b147e 0xf646668774853f) (w 0xd441b284b1143a 0x246c21084330262 0x1dac3b7890f1336 0x1d1e2028b8d0ed2)) (q (w 0x120c453c3211515 0x1f7c3a387d70c42 0xa7c3f14a3f98d2 0x17e408f87d9147e) (w 0x16ac150859b0136 0x1be03787dd0fc2 0x1f7403783250fc9 0x18843a387d680df))) (q (q (w 0x31a43ef87d918be 0x1f8404d829f0fc6 0x1be3ee806f030e 0xa7e2c084b91251) (w 0x4c43f1846f0df1 0x113c62f87d70c1a 0x26c202806f0fca 0x228a037c7dd0fc2)) (q (w 0x107c37b809b91c2 0x1f74037863a8e8f 0x17ec5e387d880df 0x29ea3eec8cb0c77) (w 0xa943f04a3f82b2 0x1be0378b93855a 0x2292609c06319b1 0x150427349e393c6)))) (q (q (q (w 0x313e23c874c987f 0xfaa666c4930e99 0x4bc3c343eb8926 0x33f604a878699b3) (w 0x297268ac2531125 0x34563fd8d15064e 0xa4461ecc3d0d85 0x345468cc28304ae)) (q (w 0x1fec06b815d0ff6 0x11bc2028d169a2b 0x1bc68a4d1b81ae 0x2b7602c8adc9a2b) (w 0xa0a68cc3051a31 0x34643fd4d1d84ae 0x76a68cc89102ba 0x29ec0ed4d1f8a46))) (q (q (w 0x345406b8d189a43 0x348268ac06f0ff6 0x8141818c23155e 0x334a68cc1bf0386) (w 0xb41a481db0f42 0xa0c2638a7b04ce 0x664611828b155e 0x152c5c04c2382ba)) (q (w 0xe6442b832899a7 0x57468c4857912e 0x7fe0ff8d0a9a33 0x1c2a19cc3390e19) (w 0x341a685c36902f2 0x18344b44d0780ba 0x26c38a4d218b4a 0x34960988d2396a6))))))) (q (q (q (q (q (q (w 0xa2c132815503b5 0x2b72693ca5d050a 0x129407b4add8482 0xda40bc890a9a53) (w 0x10143d18aff10e2 0x119c23680b70166 0xf6c1b389889217 0x34ae2378a9e9313)) (q (w 0x34b606180bd0e1d 0x34be405861910f1 0x2f2e3118be31795 0x2f8e26283571809) (w 0x2ac4698c38f0ae5 0x34ce4b4815d1722 0x34c625e8d3119b5 0x57414385951a65))) (q (q (w 0xa4c52e8d1c9a67 0x1740df81690302 0x30f405e80c30e7e 0x136a68ec7f101ae) (w 0xb4c0b485df0ab2 0x1ddc0318a6b037e 0x34c425987f307c2 0x1fe439387170ec2)) (q (w 0x13b437b890f12ca 0x1ffc638829f083e 0x10143fe8d2508de 0x34cc68e8131015e) (w 0x4c463c815d089e 0x2bc227815d1a3a 0x2f439f429f9a66 0x2024174805d00c2)))) (q (q (q (w 0x251c02e870e94d7 0x205417b82e91142 0x4bc5a948a188de 0x18c48787770e2e) (w 0x1ff43f382e9083e 0x29ac45080af080a 0x2284474844f1a66 0x34cc057829f14d6)) (q (w 0xa7e68a806f089e 0x22865c8875d0691 0x1c4a535c0bd0e49 0x29ac06b8797017a) (w 0xc144a3801294d7 0x29ac4504013825e 0x3484535c05d00c2 0x3454037829f1a32))) (q (q (w 0x11e42408010853f 0x344614f8d109a2b 0x1f9418c8d170f99 0x34443eb846f13c6) (w 0x1f2c20287e301ae 0x1e5a4f1c06f053e 0x34763e58d1181ae 0x1f844f189670fca)) (q (w 0x15a14fc06f053e 0x3d414a883d006e 0x1c3433a812d0d8a 0x35c4528c3518f2) (w 0x8543cf81bc93c7 0x664197832d025a 0x3d400d84209a67 0xb4c14480af13c6))))) (q (q (q (q (w 0xa440b482571a66 0x1b640cc8405052a 0x243c386867f0d8a 0x19b406b88a50e0a) (w 0x1fec157881302ba 0x190c07b49e38566 0x114625384509a67 0x278e14f806f13c5)) (q (w 0x34d64f181b90fc1 0x2eec42b803d02f5 0x22d44598727052a 0x7ec05980b70d9e) (w 0xb4c4e18b73065e 0x1f8c2db85c70be6 0x1194237846d08ce 0x1f94098866d080a))) (q (q (w 0xad43e68d350f2e 0x66414f80d70fc2 0x2e2c4f1806f0f96 0x1f3469a8131080a) (w 0x1f2c14f80d7056a 0xf64f187e100de 0x273c549876f0875 0xd9c29b84330e12)) (q (w 0x5ee2408c4e80df 0x29fc0bd831f168d 0x132a14fc4950276 0x1d3221dc51706ae) (w 0x23aa246c48d0922 0x215e2f884918a46 0x1abc4f1c8b31149 0x1d625a3c27514ff)))) (q (q (q (w 0x16145a34b7393c6 0x2e416e8b731706 0x313e29584e896e7 0x2eda69ac187023d) (w 0x195c6294bb786ce 0x77410e8771128a 0x338c1d38c5100de 0x11ac23982dd080a)) (q (w 0x30f4645406f9462 0x25e269bc0d7187b 0x338c43e8159071e 0xcac2fc863312f3) (w 0x34ee19288929a73 0x90c6714d399a72 0x6f41c78d089a7b 0x338a69ecd3d0532))) (q (q (w 0x18cc69e8d3f82b2 0x34e669c83250656 0xb7469eca7f1161 0x224469c87fb01ae) (w 0x23846284d39807a 0x34f26a1c6af1a83 0x113c69c4d3d81ae 0x57c1ae8b949a8b)) (q (w 0x303430388c69a8f 0x173c07948c7830e 0xcac4bc86349a93 0x351469c8325055a) (w 0x9d406b8a7e92f3 0x9bc3f8825919a2 0xf416e8d451a73 0x1c5c2554d4b92f2)))))) (q (q (q (q (q (w 0xf464d8d4a9a9b 0x37c071870e9a97 0x35460988c789a9f 0x21ac4bc8cad0ff9) (w 0x25e66a2803d1a96 0x28407380070195 0x3516299894481cf 0x352e239846b1289)) (q (w 0xc446a9cd370ff5 0x113c01e88131aab 0x34dc3f84d5792f2 0x355c40483111ab3) (w 0x224a6abc979007a 0x107c37b88e11146 0x1014448846f0172 0x204c01e8d570632))) (q (q (w 0x90c2bc4d5b92f2 0x12ac671852b07b2 0x238438b87e716d6 0x1bdc487850b01ae) (w 0x2e420f89fb144a 0x101431a88170b7a 0x205423784a7007a 0x35761928d5712f2)) (q (w 0x22cc6ae8c470fcd 0x11bc05c841f0dee 0x25e401e8405102a 0x15644fd49799aae) (w 0x11bc20285bd16d6 0x243c47087170956 0x11bc202841f0dee 0x357618887f8988f)))) (q (q (q (w 0x2e42378a2501ae 0x4bc1f084b29abf 0x358e1c784ca9ac3 0x1ffa6b2c28d158d) (w 0x357c6238d651916 0x11bc20f87010d8a 0x275a6afc0b9080a 0xc444bc49d787b6)) (q (w 0xa4c1258b7c9acb 0x1c3409786c50f12 0x96406b88a518f2 0x357c6b28b7d8ffa) (w 0xad430c862d0172 0x356c6ab803d12f2 0xf461e884aa92f3 0x1d343fd83571a11))) (q (q (w 0x3004247849304a6 0x224c51884650276 0xc843da4c01807a 0x342403788749a13) (w 0x222c01e88931066 0x1bc69e87fa80df 0x1be01e82dd1802 0x21a4037829f10d1)) (q (w 0x300619287fa853f 0x8b452d8d5781ae 0x12dc1fe8787025a 0x28c423284950276) (w 0x21a4037829f1116 0x2e444882dd12f2 0x204c64d803d1026 0x12aa037c891007a))))) (q (q (q (q (w 0x2eba14fc41f1222 0x2dac2ec84ab0a56 0xb4c45849118b7a 0x356e18c8892975f) (w 0x1be0378d550079 0x1ba6b2c97918be 0x326c69c4d67889e 0x359c01e8d3985ba)) (q (w 0x2e44744d699aca 0x1f9c4048d6b88de 0x359c01e8d651ad2 0x317c63c87fc9acb) (w 0x21ac40a80b90262 0x25e401e8d671aca 0x1b146454d6580de 0xe2c0e04d678e02))) (q (q (w 0x357a6b4c1870ea2 0x113c3f84d5f8bf2 0x35be62f8d371adb 0x35c601e806f12f2) (w 0x23846af824d1221 0x1d8448787170dee 0x2e4237841f12ca 0x359c6384911880a)) (q (w 0x35c4237841f1222 0x25e401e84050172 0x24460378d65056a 0x1b1462f8c8b0ff9) (w 0x29fc5374d5f8e02 0x2e5412c80d70296 0xd4462f85b90ffa 0x25e42028d5f0842)))) (q (q (q (w 0x24440378d65056a 0x31fa037c03d0172 0x313a488c36906ce 0x165c51f497986ca) (w 0x33ca053c5f5014e 0x8b41984b9592a6 0x1fc04a4c4f8266 0x4cc48f8c4e99e7)) (q (w 0x11d420f4d5f87c2 0x196c5374d658842 0x359232dc0b904ea 0x14cc3004d65921e) (w 0x1dbc21084751acf 0x289438289cf121e 0x35c605c8405114a 0xd946178b8d10e9))) (q (q (w 0x1bdc45988e10866 0x664202865b0842 0x1894445803d0172 0x184444986291026) (w 0x344419806f10d2 0x196e06b87fb01aa 0x30bc23a836710e9 0x10cc210841f06ca)) (q (w 0x1abc35b88b312ca 0x11d605c8833080a 0x232c1b38d650ed1 0x16146848875066e) (w 0x35c3fd84750cb6 0x2e42ea84051ae2 0x224c312888b007a 0x20cc03788690c22)))))))))) (q (q (q (q (w 0x1e1c3cf888088eb 0xd944ec80f9025a 0x10cc1a880d101aa 0x243c4cd8421114a) (w 0x1dc43b4876b0cfe 0x204c23a839712da 0x21a430886291126 0x20cc0378199080a)) (q (w 0x2ae223ac03d0172 0x6c4eb465b8436 0x1142440c0f10962 0x27624ebc41b0862) (w 0x11d26b2c0d501a2 0xda44ea447593ae 0xfdc5994d7382f2 0x337a1f5c3eb1886))) (q (q (w 0xfac621857f0b96 0x7ec35343eb8a2a 0x270c66f8bc887ef 0x337c5e242f385e6) (w 0xbce28a82f31676 0xfae09d848307d5 0x15ac1698be10e91 0x21d42e4852d0be6)) (q (w 0x4b41168c2f0e9a 0xf641c483e507e2 0x120c38884b70f0e 0x224c1f5888b0276) (w 0xc1c67143e5864a 0x1d3429085f707d7 0x11d41f28493091e 0x21a403784830ff6)))) (q (q (q (w 0x243c675880287cb 0xccc36883f192a6 0x1a0e51186828ad7 0x14841ab8cb90bdd) (w 0x1c4623286f88bdf 0xf469b89d707c9 0x1b1e0f286c687cb 0xbb6154813905d9)) (q (w 0x11d41f288131aa6 0x70a1f2c06f007a 0x3244430447580c6 0x1dbc62088cb0a56) (w 0x35c445285c3139e 0x5a44844b339042 0x29ec2cf84b90542 0x338c43081590a5a))) (q (q (w 0x16ac59980cd1a6a 0x219c2ea803d055a 0x1884306886d0c3e 0xf46ac83e500de) (w 0x242603783e50c42 0x29a599c2ad1a69 0x11945644bc58a46 0x338c1838523014e)) (w 0xf9430f87f9055a 0x29f40668d3700de 0xf405c89090262 0x14f)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,68623971428222434434324402108595978284),(1,1130524467044843668),(2,25389877416323669033009156),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,626453277144474638746330603553),(14,10920940892388331790341),(17,128450877253388956818538501),(23,887308094182588581),(24,76171181955672715442585733),(30,6235476935654773530676),(33,1108012517093875847),(43,19948751844240868136501252),(55,9297920179767735935061),(77,27717001341),(78,1531274456545288211),(79,130869245464505973024653331),(81,1121527164602957921),(83,5212997730259285078363087666061377),(84,100067639189659),(86,14429888659),(93,1261054627659644933),(100,959376134184804486),(114,9076798001593970114695),(115,7896161326736329597077),(131,1126021967399051411),(133,7674638250120938897544),(134,66800826099900788803485832),(141,12655038453846815596582),(142,5131994374424177701526197203173509),(143,628948804112468715316786282646),(161,1400648624526098452),(162,2515281262251981731508037960171586),(163,7748752081750438496603893685411872),(164,130857387352239),(168,1315084628981489668),(169,1315079681447600132),(173,6789217068525546537093),(185,10920940922624901677063),(189,136354543149262),(190,6004321182859828938078344638955526),(191,15237452002731642806327),(201,572024229798273079),(202,1720444884228038707),(205,130868618320259408172826665),(209,10330397380201561718804),(214,732948758678933967724783665156),(216,9445602261634590834721),(219,6936791021115222950025),(220,136901278040116),(231,37480611392548597437677612),(234,1535796198920331296),(236,572025877991710742),(237,12483674284),(239,841824919413288674461464182788),(240,114859759342597481028755488),(251,138554573168781),(255,945897415875457571913424764975),(256,1396146124410445839),(257,15680227885003563122702),(263,9187586565073077551230),(272,14610330271413866733609),(273,152464114477142015958780054190553332850734),(280,277330607695589446404865884176),(290,106115355779217),(297,69827377684535),(318,1062973769558466741),(327,170428262178854),(335,3579082728200118861844),(354,981897982156111924),(357,628940642424331266672850813070),(358,1108009767241474226),(359,140754199961781),(360,628949711360424914528582926491),(371,10805051408),(372,869295895300350088),(373,140750441873553),(374,1153060605781270697),(377,1153060609002692777),(378,77380144655275690485457056),(385,139100905971886),(388,77380587633843036320694336),(390,17114341548),(391,2089132),(395,25636626515),(404,1842008532686258180),(410,69826371051575),(411,38387896287281850008354886),(412,188567720722440),(413,11474370266987869290534),(415,80273342496835),(419,3763581683684949934084),(420,108311694327940),(421,109411205955716),(422,116008275722372),(423,124804368744580),(425,178125984538628),(437,1468220762757849094),(438,262474119257666047147430658054),(448,569517103277352646072343863432),(449,188568391827464),(451,129755728085129),(460,15053020595190753755202),(462,112709740839044),(464,113809252466820),(466,120406322233476),(467,38388006967746290789089328),(468,140204712665261),(477,124258572869796),(483,7748727293939270622022412823879702),(488,7140255030003477060620525169688582),(498,9150346227178059522133),(501,16980091063),(504,8457975279314839623995480422367238),(507,1842068461975978028),(522,1116998822943662096),(524,981902380739747986),(541,16174915748),(544,262463237744594295481530769412),(546,1387177408666705956),(552,136353804877921),(556,15385147558010829815834),(559,12987016795678822506528),(561,16980336855),(570,828759099802157201),(582,1148554259522642124),(584,16980484289),(594,12618969110134265028615),(598,1535780805421957152),(602,732894054785826105828500078600),(605,26643054691),(608,626464158657640977000998150292),(619,14295687315),(623,6896247072203837819586968520015876),(624,15839584325),(625,1144046262788087982),(628,130857387475110),(630,140204444623032),(636,3210026235790281318432),(637,61147003104704681136571173945312116802),(641,25692477882694733395968004),(642,2292174757820739162940200808988716),(643,17613609726801645310645872814238875652),(644,1010265462141191375150966652960),(648,1639371844329504812),(649,35736879530001),(660,1135039063399170220),(680,633902378359595187678180262094),(681,1144046262788145326),(682,1144045712428351662),(690,13577312604388730724423),(693,115709630678875857147204843247051011670022),(697,77682782190773638266167432),(699,1842020080779714564),(701,9445818464107209818287),(710,14647012054641986838534),(724,1711436585125765173),(730,1121532109519233172),(743,2531609),(745,1144052860663316666),(759,140754468700365),(773,77380661420849020725223623),(777,140204444229813),(779,517249969098023311461261407400700556984364),(797,945861452287701431454226194484),(798,1751936540138848260),(799,1769950938648330244),(800,990895282853150867),(801,154485746171936),(802,4612194975767178092576),(803,126033542186047456325828627),(804,1823994134176776196),(805,959366236768223379),(806,9076626847213997441172),(807,9187442420738211446838),(808,100066363097104),(809,1751958533056086060),(810,990898033511268492),(811,3547445),(812,936843841591451784),(813,4685968426418519146513),(814,4612122914324513988628),(815,3318029),(818,3481873),(819,3547409),(820,1769972931565568044),(821,14352044320389790793794),(822,1491011),(823,227057674674246),(824,25994340335139282386731012),(825,3350807),(828,116561185243190),(830,3514649),(831,3547417),(832,3186971),(833,1274554979637575684),(837,3252517),(839,3252519),(840,12876304794493026664514),(843,3449129),(844,3481897),(845,3547433),(846,14499618272979467206722),(847,14794766178158820032578),(848,391859901523484710),(849,14942340130748496445506),(850,1819512527466643500),(851,1842030525603495980),(852,51177427936563469212387987541813526534),(856,102770058244436240212721684),(857,7674638263316085088398),(860,14942254549157745410052),(861,2548009),(863,3137847),(866,3547447),(867,37480611406061045989883941),(868,1148557009912176828),(870,77380624486822979638263982),(876,3547457),(877,3252551),(879,3318085),(881,3252585),(882,3318087),(883,30830486412040401280090116),(884,1878068121400131634),(885,80273342496875),(886,228702781145120),(887,981897982156013608),(888,954843394345042004),(889,864771401797632064),(892,3579082728200118468628),(893,4612100396326377136148),(895,1787965339640979460),(897,1261037034869424133),(899,124259109470341),(901,257522661221316976361771155478),(903,1134987379439861884),(904,8153897776478224121876),(905,1143994578694602878),(908,16175087821),(910,176478126571552),(911,1080944183911415920),(913,963850593599782998),(914,819735405523927094),(915,3383655),(917,3449191),(918,197368176353302),(921,1035908187637710950),(925,4132561606656395673604),(927,1008886589873487968),(929,34156139369260885760835601),(930,3481969),(931,4686035995258887225364),(933,1860053722890649650),(934,136354073264332),(935,1040455772025577638),(936,1040455772025577641),(937,1117019159009239081),(938,1010265461698437987236273733664),(939,9445872513899875238061),(941,209463475404832),(942,828761848581095571),(943,414379000178720788),(946,3137877),(947,13208364209916567248966),(953,1153060609606910157),(957,8855473082259450224692),(962,1080943079768596521),(966,9445872508950931800237),(967,77380587633843586009530420),(968,139104395829441),(969,1148554810352263352),(970,9408961006405741690977),(971,572004987136565270),(972,1139547611097432248),(973,140204713058485),(974,14021056788617746849869),(975,136348636086288),(976,1116972981131706408),(977,123314344747336099095494722),(978,139104395993269),(979,981897982156251301),(980,9408979015306290380975),(981,9445818463005818855569),(985,20871897198),(986,9372026980360896495785),(992,1441220606745387061),(1000,262468981064678267941168398340),(1006,945861452287701431454964391988),(1012,8892253978219376681096),(1013,3394583752916426981384),(1019,13208422760010325221414),(1025,15384967400829514850324),(1031,115465624213973144286584870),(1037,123314603042287727034376258),(1039,11806425149670160670752),(1041,1535760461839237140),(1042,15680241429891399680048),(1043,3023129),(1044,169878909059120),(1045,572025878663102496),(1046,77380661164111953577377937),(1048,572010485097603104),(1050,136349240836228),(1052,170430141227027),(1054,20804198419),(1059,1010193228122421061515146305602),(1067,1153060609606557884),(1074,1261055727171174407),(1080,1012738319093439253098075930628),(1086,132504305901737),(1088,3925312289969836740056860433898634691578347540),(1090,10920940892388331913233),(1092,1261030437128667143),(1099,1540287703248683087),(1100,1139548160517644349),(1101,2892057),(1102,154487894016032),(1103,4612122914324044054550),(1104,6789217063576334811268),(1105,25636626557),(1106,188022327517206),(1107,1153060609606779063),(1108,5192923331761277002917761473871892),(1109,154487222747158),(1110,391851652635869192),(1111,1387155418501259314),(1112,1387155418501275701),(1113,3383639),(1114,3383607),(1115,154485075001366),(1116,247727118711177236),(1117,382836208453287958),(1118,3416445),(1119,37782916796576829731733536),(1120,4612235516962065317920),(1121,1540278906014556182),(1122,421967748591690496340153399992239440052228),(1123,77682892790150197620842646),(1124,1261055728110796820),(1125,1720444884832100455),(1126,1153060609606951132),(1127,2810137),(1128,154487222845462),(1129,170432557146134),(1130,227057674412054),(1131,188574767439894),(1132,188022327238678),(1133,170427993726998),(1134,1153061709319864540),(1135,12544348973408069525524),(1136,3383679),(1137,1148557009912430812),(1138,1067452076055724084),(1139,1157564209166024768),(1140,414379000178597908),(1141,1581228),(1142,12080283700),(1143,12885590080),(1144,1148557007965921468),(1145,9445818439364976771232),(1146,1153058410314866869),(1147,187472571678790),(1148,9335174030108285902912),(1149,1157562001888608320),(1150,1148557009375428796),(1151,2892087),(1152,4686022494356415152160),(1153,572017632325795872),(1154,3121461),(1155,141295700901952),(1156,77679719387175579852398677),(1157,11327819770384600176577520075467604650978519212053),(1158,1860034478551121942),(1159,3416405),(1160,2150190460839210870385628521054212),(1161,139104396001476),(1162,194069641469974),(1163,4612122915425703477313),(1164,1108012517094514854),(1165,3514721),(1166,2892097),(1167,176478126473248),(1168,3210075781434435624964),(1169,140200617967670),(1170,105561572507702),(1171,1878030185027371028),(1172,68310359903299754909147156),(1173,210015244632147),(1174,1927609368179343420),(1175,1153061709319864508),(1176,3137857),(1177,2398324453952576552982),(1178,176475307655206),(1179,2398324455052759318560),(1180,139105066664108),(1181,11363442076524398936069),(1182,115461898521152841749160000),(1183,136905774579798),(1184,38387896287284599928447056),(1185,1153060609002799292),(1186,262470492037476332793191841836),(1187,103366442524819),(1188,959370087072440467),(1189,118210855846020),(1190,9445872513898734166197),(1191,176473763921928),(1192,1153060609606779061),(1193,3416373),(1194,1153060609002676412),(1195,140754468692149),(1196,25692699239112873404039188),(1197,2398346971950310670344),(1198,1071983718196240553),(1199,58035228558554230237429814),(1200,17114259628),(1201,210023566270574),(1202,3514709),(1203,140204713124024),(1204,1153058410314768553),(1205,8892199939422498881672),(1206,25636626523),(1207,950360688727212182),(1208,9335052421375286984858),(1209,3579082729299831422996),(1210,16644579382),(1211,1153061709319471277),(1212,127004733988935),(1213,9445872508950126370985),(1214,227057674674198),(1215,8892199939422498898056),(1216,115461750888668854173556846),(1217,1391681012522254396),(1218,1711436585125814331),(1219,9482747966750613733440),(1220,34155954870289456265691158),(1221,4686035995257544867872),(1222,154487222870038),(1223,15168348324),(1224,9076816018191838306482),(1225,1387154318989631508),(1226,10921215642752396894246),(1227,7674638264415596716168),(1228,342311506039324676),(1229,3449175),(1230,1544804499364651111),(1231,210562315862086),(1232,9445881522749001547998),(1233,3210075780331836850180),(1234,255940360163923422203080779271278263142644773264982022),(1235,1711498158918287452),(1236,15839543365),(1237,1135039062660972740),(1238,76171182140342292813521032),(1239,8117414171976418877580),(1240,235851754373152),(1241,4612235510914415558688),(1242,1860016886029533206),(1243,9298240001319292731525),(1244,828762948898160788),(1245,72845455256526777146785932),(1246,1126021967399051474),(1247,139103389196484),(1248,170427993727014),(1249,16980091054),(1250,135255904018630),(1251,89464680084053315413131272),(1252,572024229395660832),(1253,9224412492627606724791),(1254,3449113),(1255,3514711),(1256,3210102794234831880214),(1257,9224480046622218576019),(1258,26297162157928486757777430),(1259,136345952116821),(1260,2804215883863232159750),(1261,1445708812874547232),(1262,9335174030111373131952),(1263,14020088513050473570349),(1264,11806208974137992675345),(1265,227054990303254),(1266,2629913),(1267,572025877991956550),(1268,176473763921940),(1269,9335160511064878760114),(1270,106115557138606),(1271,1387199398496583700),(1272,101167217918085),(1273,194068164870176),(1274,436899745752383520),(1275,227052842557478),(1276,193520556802113),(1277,37783433354950489835978772),(1278,188022327517254),(1279,4538335941879644028948),(1280,2398346974700297781268),(1281,136903559659604),(1282,14020543417295574089788),(1283,1441214007527940128),(1284,140204578291884),(1285,4612235516959917572128),(1286,37783433354935644281241632),(1287,139654687866976),(1288,136901412159542),(1289,139654687866964),(1290,136900472635432),(1291,14020088513050473668653),(1292,792359005287501326795510612000),(1293,140750441873584),(1294,1585329197751205905),(1295,140754200355000),(1296,136904701427878),(1297,1787965337157812228),(1298,414379000178327572),(1299,1153058410314866871),(1300,1531332181376016466),(1301,1153054003207970897),(1302,1261038134985228295),(1303,1261030437799772177),(1304,563000536660975669),(1305,1085498366040080493),(1306,140204712927413),(1307,14020088513049064480837),(1308,175933739245600),(1309,277331515939624790701357154348),(1310,1531305793096949828),(1311,139103388934313),(1312,226505905635360),(1313,15975348768584749072392),(1314,136904230830164),(1315,990895284665188492),(1316,1387155418165714980),(1317,846777897297813677),(1318,58035080926042198874169384),(1319,1783483730447679532),(1320,108210298332288151586267174),(1321,15200680126069894455316),(1322,12953559214),(1323,14610298737421724516418),(1324,9408663705598751670295),(1325,2398346971950310670356),(1326,12685058222),(1327,1711436584052219964),(1328,15385147560759206117436),(1329,13023910283276955811888),(1330,279807093712985204193264795680),(1331,1157562001888608368),(1332,77380587498732848476881044),(1333,628929157260105539871549612117),(1334,936845489248239752),(1335,1387155418031472676),(1336,1153058410314866857),(1337,25636626483),(1338,1121499673590669476),(1339,1139548159443697837),(1340,314470321470415540720478142508),(1341,139103388934308),(1342,391859898973077524),(1343,169880385658902),(1344,247718872373968904),(1345,1531277205727518788),(1346,188569935462422),(1347,14094852773213029195798),(1348,2433305),(1349,1153060609606779054),(1350,188029843726418),(1351,1265559329550417942),(1352,136902083264576),(1353,3481959),(1354,1261030437799755793),(1355,188029843726421),(1356,1396149423549374502),(1357,3579082717203525926944),(1358,1153027619828441233),(1359,3394583760613008392212),(1360,101167352160429),(1361,1121523315909337272),(1362,1108012517093335079),(1363,1139548161390158012),(1364,846777897163235461),(1365,1153060609606951100),(1366,1035945576267300947),(1367,1022420481855627428),(1368,1022418282630906004),(1369,9372026932528314458153),(1370,936845490254913671),(1371,9076626847213997645974),(1372,572017630178050080),(1373,8117414159882596286597),(1374,8855301943827497287845),(1375,1071978770998018193),(1376,138004548583588),(1377,17114185900),(1378,1585320401255964704),(1379,12953042998),(1380,4685909894469320441876),(1381,170429872791574),(1382,1153060607593251003),(1383,136354408882380),(1384,981897982156210240),(1385,14094708658021262041135),(1386,1144034165945630846),(1387,936845490254913669),(1388,8043699247229109936261),(1389,6494033124651959435400),(1390,779215655006249095),(1391,12987016787981436035104),(1392,3137817),(1393,12987070831176964505632),(1394,32038895677780574549164076),(1395,140204712886465),(1396,208915598762076),(1397,1711436584052072507),(1398,1117007068609527953),(1399,136353871487108),(1400,188022327492627),(1401,74960485212607560323203220),(1402,277330608654923736974124138512),(1403,117110941868213),(1404,9408979023553701462238),(1405,188029843726358),(1406,1139516820879220900),(1407,20605184100368234123130393486312914948),(1408,139104395731089),(1409,25636626539),(1410,25636626491),(1411,130857387704535),(1412,108312969494662),(1413,93693780387184392930508809),(1414,31433842382078812738453512),(1415,7121262964898364047376),(1416,210015244632123),(1417,8892262985418631422092),(1418,981902929958592644),(1419,940911810001611834206425399388),(1420,140203907670182),(1421,1441220604597854240),(1422,14905446628855839596585),(1423,9076883578784056795311),(1424,981902380337037398),(1425,10921224649951181832200),(1426,7748194937404771573581172024131628),(1427,154485746270240),(1428,15680227915793647288358),(1429,139104865722574),(1430,1950105370647330821),(1431,1139540462862188716),(1432,27717001338),(1433,9372067512757542789270),(1434,210022760964218),(1435,633901773749088904827306033340),(1436,136355616866513),(1437,1153060609002537147),(1438,9076883578782177681577),(1439,4686035998008135876640),(1440,8117526774614909689990),(1441,9408839397120100843670),(1442,2941239),(1443,26297272793355833229623316),(1444,1139547611097309365),(1445,1148557009912430780),(1446,163279624388616),(1447,31433842382079912250097672),(1448,950360688592978068),(1449,1585335794821406752),(1450,132504104681649),(1451,436893146467696648),(1452,9297978721614351212598),(1453,1080983771162443888),(1454,2398346975799809409046),(1455,462804790350056342200316504162916678811652),(1456,74357461319984127709347974),(1457,4685909891719199383600),(1458,31132238179530654026563606),(1459,227057674961006),(1460,1153060609606459485),(1461,210015244755054),(1462,9445881516151394664593),(1463,7674638264415596716172),(1464,8892267488468502978700),(1465,37782916751536984160641046),(1466,1144046262788169902),(1467,1468220762757849127),(1468,1396172513025081391),(1469,421967749342159459622661963987299036446724),(1470,343036697214118310594413753208270053875732),(1471,13208945174268498165798),(1472,1148554810150936802),(1473,14020088513050138124341),(1474,619044376919506660841263349906),(1475,1153054009718317232),(1476,188024743452694),(1477,3579082729299630096406),(1478,210015244656743),(1479,37782510945686459863269398),(1480,882806694182461588),(1481,101717107875892),(1482,8457975279314839592468633763332102),(1483,9335174030107480490077),(1484,846777897163530388),(1485,132506319233197),(1486,135255433986159),(1487,15839584420),(1488,1396163716931960851),(1489,15839584452),(1490,15503040581),(1491,15385624957713340080188),(1492,959367887847833733),(1493,1121523314097315975),(1494,1139547611433148600),(1495,1387212594783641653),(1496,140204712829121),(1497,136905171460193),(1498,1720444884227874895),(1499,33249297426094277419196438),(1500,4612122917624860639254),(1501,1540278906820018231),(1502,1126035162276708530),(1503,1387141674270367764),(1504,1153060609606779073),(1505,1261061226339942420),(1506,626464157735285758366718435478),(1507,136904700715105),(1508,9445818463005751771311),(1509,9335174018563480944821),(1510,120960574963860),(1511,1108016365720846543),(1512,140203236540623),(1513,15973802199),(1514,950367285595668612),(1515,9076838540037124972679),(1516,9408979025203304448222),(1517,25637642367),(1518,139102516822164),(1519,1148557009912037549),(1521,9298240001318218866852),(1522,8523224525001905701000),(1523,36875853429412795251048468),(1524,9187347846801680384148),(1525,15975389310328519335968),(1526,37781330187413863870496790),(1527,15385134050509878386741),(1528,139104396001444),(1529,8744680027829260558468),(1530,186922681524277),(1531,1878139039900123186),(1532,633902378359608698477062373582),(1533,1261055728110796808),(1534,193521630584849),(1535,1153060607593439420),(1536,17114791990),(1537,15503753380),(1538,1135039063399170237),(1539,1126036811544150194),(1540,140204713058524),(1541,175928370536496),(1542,8523224525002509721750),(1543,1121476580557750368),(1544,98967322140813),(1545,1085468676608802961),(1546,828755251310133381),(1547,12953510060),(1548,864791189852258327),(1549,10330568541177865740320),(1550,12618969110134265266198),(1551,981901280825409620),(1552,1144046262788145329),(1553,9335169497371063525545),(1554,9445872508951670259881),(1555,1148548762367180998),(1556,633901773896568260375270129685),(1557,4686036004055785578528),(1558,9335174030110164943016),(1559,127006882062505),(1560,4686036005155297263648),(1561,4686036005155297206304),(1562,27716673591),(1563,1017926228882333860),(1564,1153060608667312321),(1565,1468229559052197894),(1566,391859900516835350),(1567,9076883578784056729766),(1568,210015244632155),(1570,3210116305033713991702),(1571,38388006967742993730805780),(1572,139103388999853),(1573,227056332455986),(1574,68310360011387797246804053),(1575,1441214009675620369),(1576,1720444885033427047),(1577,1387155418501308469),(1578,1337599329254555670),(1579,1148554810687496376),(1580,1148554810352263394),(1581,1148557009979580604),(1582,1153060609606779053),(1583,140754199961769),(1584,1022438075987951764),(1585,193520556679200),(1586,6789226074625289552007),(1587,9482747966750479745108),(1588,1139547611097129129),(1589,262463237744553761983627837444),(1590,3136239259495308869664),(1591,1085498366040055973),(1592,9445854463212917866550),(1593,1148557009912447198),(1594,3579078224600491098132),(1595,136905774579814),(1596,391859900516663316),(1597,1008926177124515936),(1598,1153060609002946765),(1599,262470492037476332790507159556),(1600,1072180899670766655730818007062),(1601,4686022490505305563183),(1602,11363487112520941248532),(1603,120960574963733),(1604,227054990057510),(1605,170430141227061),(1606,188022327394359),(1607,1585320400450543648),(1608,130857387352233),(1609,1108016365720846471),(1610,188187742376975085190313558022),(1611,1396172513025105961),(1612,1139514621787897910),(1613,563003285440045109),(1614,1062973768954380456),(1615,119688268305299409180672066),(1616,1540278906819895315),(1617,1711436585126027349),(1618,572004986129932310),(1619,139104395755684),(1620,1112492474403037348),(1621,89464347812967061796225029),(1622,3579060210200840953909),(1623,1139532213974204470),(1624,77380587633840837364678710),(1625,18777597050402363529304283675741339692),(1626,15089914069593136472110),(1627,633901773896446657694215831606),(1629,9335119953376042066052),(1630,111225344855152482161532969),(1631,981897982156128310),(1632,1135026966690889852),(1633,1153054009718079599),(1634,140203907719361),(1635,819754093932625941),(1636,14020088505352482988085),(1637,114859316620739711664037924),(1638,1117016417613070540),(1639,14905446628856040955950),(1640,1008905279020638229),(1641,1148554809681133743),(1642,1080962874132307989),(1643,103366375415977),(1644,136349106315297),(1645,127006747828393),(1646,6494042131851214160008),(1647,132503634845865),(1648,9335043388883304874129),(1649,1499308),(1650,12349530293),(1651,864770299802419233),(1652,9335047910078071439424),(1654,1860043276791988303),(1655,9445872513898734067886),(1656,1067465824917815432),(1657,7674777876553801015432),(1658,139104999932077),(1659,111225344837137533896097839),(1660,76775645023117014453264534),(1661,15827783850135449673749),(1662,74961075454363176883257360),(1663,12953460905),(1664,1008906931979452512),(1665,1842018981268070406),(1666,3911115110478942609412),(1667,1040432680335081607),(1668,1144046262251085993),(1669,31435871731117793959133191),(1670,139105067212996),(1671,1153060609002799300),(1672,69824827531319),(1673,628947897750357090495676924070),(1674,123709890871443),(1675,3579082729299630366742),(1676,1139511872942579848),(1677,4612122915425703436343),(1678,6715425560588031008820),(1679,139104127238318),(1680,1148557009911980201),(1681,572025878663045152),(1682,572025878663045185),(1683,828761848916811924),(1684,846844688952788766475688263687),(1685,37782510914158511813476372),(1686,1135006621899997308),(1687,9482747976646218530880),(1688,9482761497897508184233),(1689,292760366205812744),(1691,47834460512309),(1692,67706561076259851942240309),(1693,16644497534),(1694,391859900852396085),(1695,12282306725),(1696,1860056473481912423),(1697,1391682112235380839),(1698,21103786620225480697436294949256937516),(1699,16577273989),(1700,169876694155284),(1701,2535563671855448907461402672087084),(1702,228704928890960),(1703,1135007721545826428),(1704,3579060210200840953876),(1705,1116992768985178165),(1706,1116998816299130933),(1707,140204376252439),(1709,16644579454),(1710,131954348261430),(1711,62128917061649),(1712,1585329197751697425),(1713,15839035529),(1714,3210075780334722670601),(1715,210015244656719),(1716,8523413676736950698153),(1717,4612122915425703354421),(1718,136901412257846),(1719,77380439695046093960814645),(1720,172884047721946163153932044653359773687830),(1721,31133049957870936080433159)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613086,get4 s2613086 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613086 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x318c1ed8b8d06d9 0x238438b89fd0962 0x2f8637b890f1166 0x19d45ca88e114e5) (w 0x77c00d80f90cee 0x101463a8be10842 0x29f406880d5014e 0xf448480b90262)) (q (w 0xd0c47b8bf4814f 0xf420280a711ef 0x1e2c32c8ce2814f 0x12c402583d907c2) (w 0x243c33f871701f2 0x18c1c046598e02 0xf843c581370482 0x22cc4d2438187b2))) (q (q (w 0x12c439087150cfe 0x2ccc43c8ce30702 0x10142188a7d019a 0x29f21c0c3511076) (w 0x107c236838101aa 0x299c3ff86590842 0x34dc0988c75014e 0xf94037860d0baa)) (q (w 0x101401e89090172 0x2ccc5c6880a814f 0x22cc47088a5019a 0x1bcc015811c8703) (w 0x33e407180df17ca 0x16045db40df80c6 0x202c29688cb09f6 0x4ac097877901be)))) (q (q (q (w 0x1c5415688010962 0x119c23684650e82 0x1f9c1c086f7083e 0x188c306861f1022) (w 0xf420280b907ca 0x22944e7876f1212 0x1bc2ea80a7120e 0x37c254888081bf)) (q (w 0x108438a86751002 0x1bdc20f846708da 0x187c40887e70702 0x183405385d5120e) (w 0x2e41f2806f0c46 0x37e484803d080a 0x38e67183071789 0x107c23280df019a))) (q (q (w 0x1f9c15683810dee 0x204420280b90c1a 0xf42ea89070c3e 0xf94053806f0c46) (w 0x175405389071a22 0x2e401e40a780de 0x47662f8d6c81bf 0x31a41c0c44f10cd)) (q (w 0x29c6b7803c89f7 0x1e9c5f8465987ca 0x233468785970b92 0x1be423282f30bde) (w 0x196403780a70262 0x1fe232cc40501be 0x29c1f2865918be 0xf9232cc03d1a6e))))) (q (q (q (q (w 0x3ca3a0c0a718be 0x1d046b648818cea 0x23845c6474187ca 0x1084484c6f7120f) (w 0x28844598a96934b 0x131c07c81b30cea 0x108425e83511aca 0x19b43f98be1143e)) (q (w 0x31d405383e518be 0x1be42368a7d01aa 0x101406f86590262 0x23840ca4a978e82) (w 0x3e433b8675172a 0x2a5c4d283411aca 0x1be406880d508da 0x10143a0813114fa))) (q (q (w 0x34dc32c80df007a 0x128c65f40df807a 0x28fc56141958936 0x1fcc5d984bd0a96) (w 0x37c08e8c5f0ffe 0x126e03783e5014e 0x11941ec84ad083d 0xc9c1878a8b12f6)) (q (w 0x153c5fc44ad8b8e 0x17cc0ca89c317b2 0x12b437c84650bde 0x317c3ff85a50b8e) (w 0x474098849b099a 0xf9401e84050172 0x1be06f80a700de 0x37e05480ff1709)))) (q (q (q (w 0x1be01e8d3700dd 0x6fa0cac48b19d1 0x29240b4804b0296 0x19fc32b829301ea) (w 0x101421a870d0d8a 0x126e06b82590172 0x1f9a256ccff1435 0x126e24d84ad18be)) (q (w 0x1c342f98657175d 0x1014512843508ca 0x19662e3854f8172 0x1dbc3a0cb350145) (w 0x25ee4e785970b76 0x269660c8c3d0fcd 0x2a5e62f849b056a 0x2a5a599c44f1011))) (q (q (w 0x2312053c03d014e 0x36c6b948c5829e 0x2a9e17f8aa6952f 0x231259aca1f10c1) (w 0x1c0437b86c502fe 0x9d413b814f068e 0x5fe12c87010cae 0x13940b4836513a9)) (q (w 0xa4087434789ce 0x1794291816701be 0xa623f84c3098e 0x15341e983d50595) (w 0xf4e10985528597 0x163c2d58c991961 0xea61d4830c975f 0x76c22e82c90b45)))))) (q (q (q (q (q (w 0x1b242f9852315a2 0x270c2d285c7125e 0xb2e16583d28593 0x2292517c12f145d) (w 0x25ee06b854f12f6 0xe3401782470afd 0x145425e84c3098a 0x25ec3d742478c46)) (q (w 0x29c1234bb78f5a 0x1f7c4bd87f8978b 0x17ca5e2c623178a 0x273c232876f12c6) (w 0x18024b1c8a5144a 0x107c5ecc6f711c2 0x2f865d9852b080a 0x124623284910bed))) (q (q (w 0x2e44bd8c9917c2 0x2fd631185b90556 0xe2c2718c21132d 0x5a451083710712) (w 0x2ecc3ee858513a2 0x19fc3b78a2f0eea 0x35c452870d139e 0x2f142ab8bf50f96)) (q (w 0xaac5db85f9080a 0x29c31188f50b72 0x19fc5178774932f 0x35c452870d0282) (w 0x4e44cb4bb78f96 0x2f160978a94932f 0x1be25fac3ff0afd 0x2c043bb812f172e)))) (q (q (q (w 0x226c5e24b97880a 0x107a50ec12f143a 0x2fe620289099212 0x124605c8c990922) (w 0x1fcc2488b970ff1 0x344405c826f014e 0x188c5138623132e 0x9441ff8cc2972f)) (q (w 0x1624517877509b6 0x5c448689d10cea 0x2a4c3d68c1981ae 0x1f2c06b88a50e12) (w 0x308620288f50fb2 0x22942c48b290e11 0x1dec0b880d713a2 0x1c2620287d90f96))) (q (q (w 0x1dee3118c2111ea 0x1dec594cd110f5d 0x29c4cb8b97144e 0x67407a477b8c46) (w 0x27443868a490cfe 0x9644cbc8a514fe 0x2e5e05c840501ae 0x288219cc3391149)) (q (w 0x1fc2610c36502d2 0x96c1104c43972e 0x1a6c32b81af14de 0x310e2278c429963) (w 0x310c65cc44f0f75 0x330e16982789887 0x310e6218623144d 0x113c31188f50fad))))) (q (q (q (q (w 0x1dee053877b1886 0x130c26282fd005d 0x310e28a82fd9556 0x2eba248c4910ff1) (w 0x34443f984910aae 0x1dec2d585a70c46 0x35c3968c188923 0x10143ec87cb0e12)) (q (w 0x287454e87768e13 0x2bc55588e90ff2 0xbe44a68be908ca 0x163c31187090562) (w 0x1dec2d585a70b2a 0xbe442b47098922 0x1c244a6c7ad0e5b 0x163c31180a70922))) (q (q (w 0x1cb43eb47098ef6 0x1dec2c7844f0c46 0x1ffa248c4910e12 0x289c384cd370752) (w 0x1962396c4910c46 0x188c47a465981ae 0x1dec1d487e48ef7 0x1cb63968491175f)) (q (w 0x2acc5e28a890351 0x52c0578a9d0f16 0xbe46548be91556 0x5c469b87e50562) (w 0x16ac63b87c90ffe 0x1cb42c785950b4a 0x2a262488623014e 0x2a7615882ab0f95)))) (q (q (q (w 0x2ace06b82591889 0x163c2d28aa710d9 0x124654484910e5a 0x1ec2396c3190f91) (w 0x2a260538491172e 0x16ec40888cb1015 0x17cc616876f1766 0x258c23289cf0a56)) (q (w 0x9bc2028a25086a 0x7a45364aa78172 0xe341c7802f03e2 0x2f143bc84c3098a) (w 0x179420f87010cfe 0x9bc3d8840508ca 0x338a2f2c5970172 0x17942fb8a6d8a46))) (q (q (w 0x1b6c0a78cb08bcb 0x15941e886db8dce 0x22cc3a2871701d6 0x1bf448786f917f2) (w 0x1d7c20f87010dee 0x2aac232850b1022 0x3442f285f30be2 0x1ec42028aa701aa)) (q (w 0x29c54487e71002 0x270a553c4910172 0x195c354c6a903f6 0x22a438080d5029a) (w 0x11942f6841f144a 0xb4c05c8801080a 0x1f9c1f58aa69153 0x28a553c4911512))))))) (q (q (q (q (q (q (w 0x232c2fd880b0a56 0x3f260cc5970b76 0x9d416180fd8d02 0xd4c12e809f0dba) (w 0x13c487842103be 0x119c386870500a6 0x10d419c8a7f08da 0x1a0605c8405144a)) (q (w 0x1da448789a90841 0x10142cb85e11832 0x2c8a4d4c61f1022 0x1b9c34d8a21029e) (w 0xd9438080eb1016 0x107c37c8bf90786 0x1ec423281950ebe 0x101405c80a71002))) (q (q (w 0x2c8e06880d50922 0x12a42c2894102f9 0x32c407c8a6f0d1e 0x2e433f869b0cae) (w 0x159449e836c82fb 0x1c343a487710866 0x119c2368801080a 0x12a464a817c8953)) (q (w 0x107c210846d1aca 0x1a0406880d50172 0x1b6a254c801080a 0x1be45fc83d101d6) (w 0x10cc06880d50172 0x53c0be43d1880a 0xf443d1857700a6 0x1d1438b84330aca)))) (q (q (q (w 0x1bdc37e890f1166 0x1a0406a84a90e02 0x17d20bec801080a 0x2c8c0be850b07d6) (w 0x187c40886811352 0x2e440087b1154e 0x124454487e7014e 0xc8e19189c282fb)) (q (w 0xf462e388111556 0x2ecc2a4854b0591 0x5f449242c9897a 0x124459984911512) (w 0x6541e784ea82fb 0x16ec4e88c2902d2 0x14ac3f385fb0b0a 0x101425e8bb3059e))) (q (q (w 0x5c416787e68953 0x1cbc254880b101e 0x29c3d88cfb0ede 0x5f43e688f91022) (w 0x124459945658922 0x28c40545658aca 0x2544295852d0b2e 0x2894182846512c6)) (q (w 0x2ccc347c8f91022 0x17ec5e3880a8db7 0x22944e7876f1196 0x1f342b286da927b) (w 0x292a2b2c49102fa 0x1b6e55b8ce30606 0x33406b87e7054e 0x5f43e685651283))))) (q (q (q (q (w 0xfa41c945658922 0x28bc1a8804b0ef2 0x1a6433e841d035a 0x1b043618365121e) (w 0xa54385868d0d7a 0x1f9c68581710c92 0xb24291880b12c2 0x200405387b1080a)) (q (w 0x24bc23280b3016e 0x6540be87cd060a 0x159440b85c71852 0x23a449141ad8922) (w 0x25dc561492388ca 0x25424b1c3270606 0x5f43e681ad1246 0x12442b288170b8e))) (q (q (w 0x171c0be87cd0612 0x6b62488565102e 0x6b406b8a590fcd 0x6b62488565102e) (w 0x2b1402783db15fd 0x3dc5c584b115be 0x1c3433f80b7080a 0xc2645288b30e2a)) (q (w 0x11942f484e10839 0x76c2a68ad089c3 0x1b403581010206 0x2ecc27081190226) (w 0xa9c4af44e191ce 0x5c44e845658fce 0x24f427085851016 0x243c0958305080a)))) (q (q (q (w 0x4bc3bc88a50e0a 0x2bc2b280d70612 0x200447c881111f6 0xc2647385d50f62) (w 0x171404f80fd0db9 0x24f40ef83530b0a 0x2894210846d08ce 0x23e44088801080a)) (q (w 0x243c02780530e1a 0x1ec419c88a50e0a 0x175447d80a70612 0x5f43e681ad11ce) (w 0x5f43e689410922 0x16144ce409f8922 0x23e44e888a51022 0x205c2028a891a3a))) (q (q (w 0x169c40581710b4a 0x1f9c06b80a70f62 0x27e248809f0b56 0x22944e7876f1605) (w 0x3f651387f4814f 0x188c05388870cb2 0x1f6a053c09f101a 0x27c40680a70ef6)) (q (w 0x188c06b80fc814f 0x29e053809f101a 0x1af407a8b0b1491 0x312c37486750d5e) (w 0xaac3df87f504b2 0x2e427f8501056a 0x5f6227886281fb 0x23aa0d6c7690c05)))))) (q (q (q (q (q (w 0x17c41588ca903e6 0x6b45f787db05f2 0x13fc27e8501080a 0x1694443858f0c46) (w 0x203405385ab0fea 0xe342bf409f813e 0x2cec61c84c316aa 0x15340ed40a78a2a)) (q (w 0x17242e58523197e 0x11942f985f70bde 0x1fcc5d98c9917c2 0x16e405c82ab1a6e) (w 0x2c3c5fa41ad8c46 0x1c0433f8bc50eee 0x14546168465083e 0x34443d784f10ff2))) (q (q (w 0x23d420280b9035a 0x188c2dc82ab056a 0x28a401441ad813e 0x1f742dd85f308ca) (w 0x101425e82470fbe 0xaac5db84310836 0x1c1448782b50f5a 0x35c45289cf0ede)) (q (w 0x16e417f80af153a 0x1f7a014c62311ea 0xa43ec84f11602 0x1c3433f8a2f0eea) (w 0x1eb454e80d7114a 0x188c47a85b9056a 0x14c5d081de8053 0xa419c88650342)))) (q (q (q (w 0x1c14362867f121e 0x2a7406b88a50e1a 0x23d420281ad0f5a 0x16e4155866d056a) (w 0x1f22014c09f0c46 0x1c220d6c7af0cb2 0x188c2dc80290556 0x22a2014c029175e)) (q (w 0x29b42f842478bce 0x16e413782b70bca 0x16e413782b707d6 0x25ec3f344918052) (w 0xa4405849118be 0x2af40f880928923 0x15341ea83e9005e 0x17a40ca8ba3098a))) (q (q (w 0x338a0cac4bd0c3e 0x1f9c4d4819519ea 0x2e5c3bc82e71766 0x2e413787b1143a) (w 0x13820cac61f1022 0xb2c3bc890f01ce 0x4ac09782d30e0a 0x35c63c8d3d114a)) (q (w 0x17e4218841b0fce 0x10145d980b904de 0x82c6b440e78c3e 0x2ecc07382ad0f6a) (w 0x65430f85f9097a 0x39e014880b0922 0x30b412385e51555 0x1ec415b84f11022))))) (q (q (q (q (w 0x27c07385b904de 0x317c4d241958052 0x10820cac029032a 0x148c265835117b2) (w 0x1f9c123cce302b2 0x14b405c84051a6e 0x187c40884f10f62 0xa404f80e7032a)) (q (w 0x1dbc254868e81cf 0x1f9c06b88a5139e 0x16144e84195859e 0xc2419c81a1127a) (w 0x204404f84050f62 0x34620d0c0d711f2 0xc261598cdb071e 0x1f3440581950342))) (q (q (w 0x338a0cac02901ce 0xc841818a7502c2 0x39c3e681950fce 0x17ac55741958052) (w 0x34641c784c70996 0x1ec44b482b302ba 0x23e4408819509e2 0xa404f80e70f9a)) (q (w 0x1f3432c87e681cf 0xada0cac96918be 0x13c440888f907a2 0xb2440581950f62) (w 0x39c47d88170b72 0xa604f85d50052 0x32e46b68b970371 0x16e415582b511ea)))) (q (q (q (w 0x2922073c02911ce 0x35c5598a7f033e 0xa40738b32832b 0x1fcc6888c768053) (w 0x1fe2073c5a70b56 0x16442c7819f9886 0xad415886230b56 0x1f7c47282fc8343)) (q (w 0x175427881a1032a 0x39c31185910b1e 0x153a0d0c2b50562 0x6843d787ad01ae) (w 0x16ac2c782b1056a 0x6540cf41a18c46 0x6560cc862304de 0x67e311858f0f1d))) (q (q (w 0xa1423280af11d1 0x16540cf82f91796 0x67c65b87ca833f 0x16442c784f1032a) (w 0x68407386230b56 0x34dc24d87ae81cf 0x39c31181a10b56 0x25320cac09f0052)) (q (w 0x12b20cfc6230b1e 0x6540cfc19f0c46 0xa404f81a101ce 0x6560f7816681cf) (w 0x13c415b88f91021 0x30f43e641a18332 0x27c0d087b10566 0x1f9c06b85a71016)))))))) (q (q (q (q (q (q (q (w 0x68601485ab01ce 0x204455988f90f99 0x202c04f84f102e2 0x16ac07387e70b4e) (w 0x4c07842c98052 0x12c031805d015e 0x1f340ae8d19050e 0x2294386867f1a6e)) (q (w 0x1ec42278d471012 0x1f9c06b81a10592 0xa42ca85ab01ce 0x1fd406b80fc8027) (w 0x23d4014c2ab0fb6 0x39e20285a7143e 0xa620282b10051 0x1c1414984d31775))) (q (q (w 0x101412c8bef0d7a 0x2aac43d40fd81ae 0x1f6c0cf82f909e2 0x163c2d587f501fa) (w 0x39c43780290b72 0x140427f880d0c46 0x15f2009c09f0026 0x5bc4e840298a7e)) (q (w 0x32ec263409f81b6 0x59426340db8986 0x57c60140e786ba 0x1dc440740fd86ba) (w 0x6862cb80da833f 0xb2639388e1101d 0x13aa17ecc170ff5 0x4c6aa43d19a26)))) (q (q (q (w 0xbb617687fa8923 0x21d425e8c4911d5 0x124600984910fc2 0x2bb224dc2af1845) (w 0x3fc036874d07d2 0x12a608981190206 0x12b60098d550fc1 0x2292269c1711565)) (q (w 0x13fe06b84e1950a 0x58460b450182e2 0x4c28087fb15fa 0x2fdc2f944ad895a) (w 0x27442328705099e 0x35c12c8a25114a 0xf9417680b9080a 0x1f82176c01310fe))) (q (q (w 0x12b43e282ed0936 0x275c43442ed8026 0x1244176862907cb 0x22c2176c2ff0026) (w 0x1a240a8ca4902a2 0x126e2e782788923 0xa2256c357137d 0xbb4409402987ce)) (q (w 0x11fc2f940138026 0x133e28e81da85db 0x165c2e58b1f0bee 0x14fc5e7454f8be6) (w 0x2e409886f88acb 0x17962a385748b8b 0x15fa2f3c93114e5 0x13141c685e983d2))))) (q (q (q (q (w 0x17140094603993a 0x19666168465080a 0x1aa2301c6030985 0x180c2cb8aab05a6) (w 0x1454227882110c6 0x19644328c850c3e 0x107c380867f0cae 0x4c6168465080a)) (q (w 0xc9c4e146598172 0x1a3e28a892f0d13 0x4c455582d313e9 0x113c30187d70b2e) (w 0x187c61684650cb2 0x131232cc5150026 0x2ce42f4cc9d0bd2 0x17dc2f8847f0b2e))) (q (q (w 0x7a426246a98a2a 0x17943a646dd993a 0x2334245847f1672 0xc1c4e18c9d0b2e) (w 0x179632c85150d52 0x1aa62e4847f0be9 0x1f84374c4650b89 0x1bda384c62510d2)) (q (w 0x31bc210852b16ce 0x327426184c506a2 0x1c242fa85970b76 0x224c28a86a91672) (w 0x4c20283eb0c1e 0x25e2384c7e10172 0x1c246a9477582d2 0x179632c87e10bca)))) (q (q (q (w 0x113c3dd86e91859 0x10142f287c50f5a 0xfa404745e58026 0x243c05d81de8cb3) (w 0x1ba63b887690cfe 0x1c262cb85bb0e81 0x25c047820904a9 0x1d061ee84b08413)) (q (w 0xada3bcc5351a89 0x223c4b3878f864a 0x25123dac0130656 0x1f760ed83c303f6) (w 0x17242e5852315aa 0xb6c16a85f30bee 0x20ec443856b05a6 0xd0440186d09003))) (q (q (w 0xb4c1a0c56b0666 0x34440085c70be6 0x29f4009840501aa 0x1714232846d0bde) (w 0x1014009813118ea 0x20062e58d1e8ad7 0x1ed400982290ad5 0x148c4e18b4a8ad7)) (q (w 0x21b23dac3271586 0x283c3c7844f12ce 0x17942b580130656 0x35406883408ad7) (w 0x1e3e53685f48683 0x17142328d370ffe 0x203e43684050026 0xd06202834114b5)))))) (q (q (q (q (q (w 0x19fc05d857701e5 0x10841e187010f46 0x13141a883570f4e 0x165c2e485e10986) (w 0x20ec20285c5101e 0x4c41a082d3110e 0x8a4310860d10da 0x15ac00985d514ce)) (q (w 0x178629087728ad7 0x25822b5c0b90ad5 0x18342e3846518ba 0x113c3dd81ad0b8a) (w 0x10142b587c90c1a 0x2f6c2f941ad8026 0x323c219456b85a6 0x87c3828717164a))) (q (q (w 0x15ac1a083f1042e 0x31d443d882f0dd2 0x10142e2846d08ca 0x4c453e80d101aa) (w 0x1ba42ff456b8026 0x23da3b9c5bb0262 0x1dcc2f9480f880a 0x344114834105a6)) (q (w 0x29f42b5846501aa 0x4c20281310b8a 0x1f74377456b901e 0x17dc2e485cb0a46) (w 0xb4c16d82d50be6 0xfc437646ef8f7e 0x3442f786ef0fbb 0x31d4232846d01aa)))) (q (q (q (w 0x101409885c514fa 0x15ae2b5880f0026 0x2182377c6d9140d 0xd945c68601173a) (w 0x1bdc45988e10866 0x6842f9482f880a 0x77c2328351002a 0x1014417841f0842)) (q (w 0xce20d0c82105a6 0x68219cc0d5009e 0x17ca0d0c339089e 0x20ee2c785ab195e) (w 0x10d422b86470e09 0x9740688a251ae2 0x684410886308af 0x1014169883b089e))) (q (q (w 0xcb20d0cd370baa 0x101441083f10da2 0x2d1a323c0130452 0x684323825d01a2) (w 0x15ac1c0844f0672 0x15ac65c85e5035a 0x2e320d0c1ad0bca 0x6821c0cc970d7e)) (q (w 0x1dcc3c741a18172 0x1f742e2846505a6 0x4c419c868101a2 0x15ae009880f080a) (w 0x325c3008bc710e5 0x3645ca86bd0ed2 0x1fe412c8797013e 0x15ae40784050ad6))))) (q (q (q (q (w 0xf6c58684f106d9 0x10cc2588d65029e 0x1c34390842103be 0x1ba458186ef0e02) (w 0x31d453e846d01a2 0x101409885c50672 0x2eca340c229101e 0x1a042b542cb8596)) (q (w 0x3594210456b8026 0x101433a86f701f2 0xb6c50046bf94fa 0x1afc470800114e6) (w 0x4c42e28c7508da 0x64078013080a 0x15ae2b587bf0f86 0x77c1a8801501b5))) (q (q (w 0x101441786bf8842 0x1ba63dd83391042 0x115e2ea840508ad 0x107c2cb84650f1d) (w 0x1014169882f0dd2 0x191c410886308ae 0x20842d5833908ae 0x1afa323c7bb10c6)) (q (w 0x364430817f097a 0x9643cb809f0702 0x1eec20286470fe2 0x15ac43388631042) (w 0x6b40d080b90c42 0x15dc423409f8bca 0x3cc05d84af0962 0x1b4c36b89cd1236)))) (q (q (q (w 0x1f3c3ed81311816 0x1eb42f287df0452 0x27c0dc8013013e 0x5fe02780f681b3) (w 0xf6c40d8aff0aee 0x2b7c25784b108ce 0x1b4c36b89cd1236 0x17540988c0b016e)) (q (w 0x4c11487cf0fb6 0x27c3d685e50fbe 0x27e04f81b901b2 0x4c467d86d70661) (w 0x2f7a06cc0130452 0x1a242f941a1860e 0x17cc40085f6835b 0x874667456b9386))) (q (q (w 0x1a26241856a8c8f 0x258235fc54b0291 0x14bc65946e98a46 0xfd403683c08ddf) (w 0x1dce29083570916 0x1f843dfc3251aa5 0xcca3eec09f1126 0x9ca400c133123e)) (q (w 0x1a04445480f829a 0x3fc06546818026 0x58c0f88119022a 0x1fec671882f94f6) (w 0xb4c25e841b172e 0x1a04434813b0906 0x17943f087c50fba 0xc1c417483b813e))))))) (q (q (q (q (q (q (w 0x1fec095848319c6 0x8a420d8b970682 0x1f7434088691116 0x17943f087c50026) (w 0xd0641d809f097a 0x32aa2f3c5e71401 0x1a4c37b81df00a6 0x101422b8339120e)) (q (w 0x1a04114883310fe 0x1f1427887e10026 0x27c445834110ea 0x1e3a0efc7dd0bca) (w 0x77a1a0c4830b2e 0x77e04f87e10172 0x2ae05584610831 0x115e12c882904e9))) (q (q (w 0x2c7a230c4971685 0xd143e844978b66 0x17961a186e6868b 0xba2340c34313b1) (w 0xab446342e9855e 0xdb61a1836c8dcf 0x1a3a1a1c3431221 0x13f4377468f8c1e)) (q (w 0x1f462058c748ddf 0x2d7a254c1370951 0xc144a347dd868a 0xa2c24484c09053) (w 0x1a02260c305018e 0x4dc56e40398072 0x1e3e4e1878e8d03 0x2a2a417c5a71759)))) (q (q (q (w 0x354443647a98f52 0x20ee00987ff089e 0x27c423c2a719c9 0x231e30689629153) (w 0x20ea472cd510025 0x20ee04f88a9118e 0x27f425883c50bc9 0x19fc4cd891b0176)) (q (w 0xf163b8876b0ede 0x4c453e80cd0db5 0xb2c50e86508db7 0x1be45b4861f0ff2) (w 0x33406883c50e12 0x1fc4098833914fa 0xcac20284cd089e 0x250a165c5f90026))) (q (q (w 0xce6182861f0e22 0x1fe4114852d1571 0x4c09884050672 0x2aaa165c2cb0fe6) (w 0x35b219cc51504fa 0xd5c3d342cb8596 0xb2e68882ca878b 0x15fc2ba820b03b5)) (q (w 0x19462cb83e71892 0x27c41d88a90595 0x113c36d87ba8597 0x4c59482a70b56) (w 0xb2e41d809f0596 0x1ffa36dc621143d 0x38a388c2ad0f6a 0x29f42e280cd08ca))))) (q (q (q (q (w 0x38e0098131080a 0x18343f287ff10da 0x472388c71118e2 0x1c4408ec621094e) (w 0x34dc3eb47118596 0x239e69b87e49077 0x113c38888e51075 0x17dc2e584ce8e23)) (q (w 0x15f2267c9c30be6 0x32fa2a3c3e70a8e 0x151c46685ef0b92 0x1fe430f84cf046e) (w 0x10142e284650002 0x35b4000c0130fea 0x22a3c2ad0f96 0x55c671400181c6))) (q (q (w 0x61c67c8d01182a 0x55e202824681c7 0x172c123ca3f03b5 0x55a2e2c78f0b2e) (w 0x31a407188610a5a 0x43f884fb0bf2 0x12c42ad86008003 0x22cc4e787150ede)) (q (w 0x17e467c80cd114a 0x38e3ef87db007a 0x11940abc3210b89 0x1f5c3e581310df2) (w 0x151c08e84050002 0x344438882cb0026 0x17ac6b140018e22 0x317c66b8d1902ba)))) (q (q (q (w 0x29ac68c411d8566 0x4761598d21023a 0x37a000c2cb0002 0x2a343a840df8206) (w 0xb2e00083e48207 0x55a1f2c48f1999 0x469b87fb0906 0x43f081df0596)) (q (w 0x151e2cb85f489f7 0x156e299852d0bc9 0xc141a08c4919c5 0x416587fb09f6) (w 0xb2c68888928597 0x2d1426e42cb8002 0x137627881a88683 0x275a2e2ca3510d1))) (q (q (w 0x26d433a45ef8002 0xb2c2f785c48e23 0x9da000c00109f6 0x179c19742cb829e) (w 0x2b546888cbe89f7 0x145459d86508b8b 0x2d244ab85c51556 0x1fe22f3c61f060a)) (q (w 0x3663fa87af01b2 0x342e582651709 0xdc42a68b6103b6 0x2ecc62484ad0b8a) (w 0x16d420d8431097a 0xc142db8957015e 0x27442c4890a8b6b 0x162606b84051716)))))) (q (q (q (q (q (w 0x16222e2c0d70e15 0x21e40b884f11312 0x4c433685d50b6a 0x1e5c44787c9110e) (w 0x4c2f380d901ae 0xde40c68a208b13 0xa4c35d81a88b6b 0x16d443c817109e2)) (q (w 0x5840b281db0e26 0xa2c12b82650296 0x8a42c48947050a 0x35c3cb87c9111e) (w 0x179c057830501b2 0x344443640d98026 0x27c45480d91ada 0x1c543aa409f8002))) (q (q (w 0x10d45c588b308ce 0x19fc51640d9880a 0x10d406c870d1a06 0x34ca06cc0d7080a) (w 0x73a2c4c055025a 0xcbc10b821f160a 0x1b5c3b781311816 0x42ea80b919f6)) (q (w 0x224c00987c510fe 0xcc204fc09f10d2 0x11943fc82290e3a 0x4c430685c712a2) (w 0x87e0ef8013064a 0x10142f3c0d71a2d 0x254423280130bdf 0x1e6c10f860d0b8e)))) (q (q (q (w 0x2e2a10fc09f03be 0x4c406b895108ca 0x171c20283250f5e 0x27c30681df0026) (w 0x3643fd421f843e 0x1e6c0b0888b12c2 0x2bc098830515e6 0x77c009832b0002)) (q (w 0x1f14419887f013e 0x276c62740d9843e 0xa22099c13307c2 0x243412b8693132a) (w 0x1fc32c421f93a2 0x12f42a48b808ca3 0x5c4278821e8cb3 0x178463d865910c2))) (q (q (w 0x101406b830512ae 0x1fc430685c7015e 0x4c3cd88670452 0x1eec00081df064a) (w 0x27e04f80d910d2 0x12da06cc13b096d 0x113c04f421f87da 0x178629a8ab887db)) (q (w 0x166c1428ce30575 0x744195830512a2 0x120c34480130fc2 0x27c00080af0172) (w 0x81c254468987da 0x1fec06b85890f0e 0x44c08081db19c6 0xc1424182290276))))) (q (q (q (q (w 0x2bc1828af302c2 0x1f1431488130002 0x27c34486251116 0x1b3a04fc1df07da) (w 0x44e6058101986a 0x22d445989cd1a51 0x2de20efc6cf0da6 0x34721f6c5390f66)) (q (w 0x278c36744a98172 0x23fc259468981ae 0x17cc16084650522 0x175419782d3039e) (w 0x302c112821d0ac6 0x171c3478cd50d12 0x331c25480d711ce 0xf4009813118be))) (q (q (w 0x405c87db013e 0x38c5c687d8839f 0x12a467d82ad0ede 0x183430f87e519aa) (w 0x2e409887db039e 0x334404f80130002 0x27c08e844f0002 0xd7402e83488027)) (q (w 0x38e5c8875d1a32 0x4c00080b90fc1 0x89410e86a6823b 0x9941938246839f) (w 0x224c0ae82890b3e 0xa943fd83051a22 0x4c04f8001015e 0x4057811d01c6)))) (q (q (q (w 0x14ac3004001813e 0x2384219836509d2 0x134421940139166 0xc0c56681da813f) (w 0x4762cb85f281c7 0x338a123c3550e99 0xc5a160c5f10a3a 0x234407943558ee2)) (q (w 0x13a640d89b08953 0x9740688d4904ed 0x17862f086a48d13 0x12a620680d10951) (w 0x178616a82db0bc1 0x10ca347c8ab01e5 0x1b943518c3b08aa 0x178632385e08d77))) (q (q (w 0x1aec22a80d50869 0x156c33744558d46 0x4c46058ab90d9e 0x19be22788408ab7) (w 0x18340d646bb9096 0x145430141ad8b8e 0x213a301c4bd0c3e 0x212411483251572)) (q (w 0x4301844d0fda 0x1b965d9852b0262 0x1c2e11481311571 0x1b9438ec44d0d75) (w 0x103c3a646e58002 0xdc42e587559396 0x16cc0a484e503b6 0x130c4c781f3095a))))))))) (q (q (q (q (q (q (q (q (w 0x76a0a4c4bd06b6 0x171c35f8bd10eaa 0x524295870b1126 0x130c0f985151116) (w 0x12f4256835b131e 0x5263fd80011096 0x5243aac44910d1 0x52637280011096)) (q (w 0x40a48a150f89 0x188c1558a1e8293 0x12c2372c7ed100a 0x226c079475d94c6) (w 0x1b923d9c4b10f2f 0x1f260a48001089a 0x204a41dc3ff0af9 0x1f240a4887992ea))) (q (q (w 0x36c0158aba8293 0x12f4244835b131e 0x212a06dc12b05fe 0x221e00087c98892) (w 0x1d5c46e48a990d2 0x14742fa47578b8e 0x12c2455cce31386 0xf242f24147828e)) (q (w 0xcbc32383308793 0x1a406281188bcb 0x234625e898e8c8f 0x9d429a8455199d) (w 0x2ed42578c630962 0x4c39088d9150e 0x19fc4a988b311c2 0x33407986770cea)))) (q (q (q (w 0x259c424884f19f2 0x201463482ad0262 0x2064422884b1082 0x14d60c38001099a) (w 0x61c15686e7023d 0x318c22a84b0823f 0x246c1e185e1095e 0x1dbc3a6888b1336)) (q (w 0x13ec293851d0ed6 0x224c0988ce30bfe 0xab443f88331026 0x166c26680cd181a) (w 0x149e2e385c90b76 0x19d445988e1078d 0x204c449813101e6 0x17cc2e3852718be))) (q (q (w 0x61c2d9811d0bee 0x7e42c589ee823b 0x1d344cd80730206 0x139c2ff83cf0ed6) (w 0x165c2dd85c90ea2 0x18dc28e8cdf0bea 0xc94671831b1126 0x40e08e81870b66)) (q (w 0x40a08ec3550869 0x52429a8489089a 0xc9427d88928207 0xf1e62f88130262) (w 0x2e7a103c20703b5 0x9e40a583c70bd6 0x40e0a4810305a6 0x61c44983550025))))) (q (q (q (q (w 0x1abc32b844d064a 0x40e0a485350206 0x14d4081844d10d1 0x40e00088ed0292) (w 0x28421e3c4891849 0x40e08187fb0002 0x1f24293c62118bd 0x112c3f645358002)) (q (w 0x408185350ff6 0x188c50f41038292 0x1fec2f5c2b50a6b 0x40e0a481030622) (w 0x4e47083170025 0x1ea20a4c1ef03b5 0xc5e2e38611092a 0x4a2ffc6490bc9))) (q (q (w 0x1dd45434611830e 0x1902310cc8d121a 0x344c5104641817e 0x169c0de8235097a) (w 0x1cfc0c481bd049e 0xb4c0a586470c82 0x254c244827504ee 0x2f0c35e88690f02)) (q (w 0x12c2fc825911b6 0x35c079812b01ea 0x1d4618b88928dcf 0x1d442258317109d) (w 0x6b218bc0010906 0x21a4420886d0912 0x6b600080d71786 0x2102225c44f0f91)))) (q (q (q (w 0x2f0c000844b0dce 0x40c06b80f3025a 0x1b9c18b81ac8dcf 0x22d464541ad8206) (w 0x6b4373c675062f 0x238431041ad8206 0x23ba310c0d71166 0x287a0d6c001035a)) (q (w 0x18a43e48751856a 0x1a0447546298002 0x12243238641106a 0x4ac097878705fe) (w 0x442580d701e6 0x19d2314c62910d2 0x224a314c6290c42 0x17ac42586291762))) (q (q (w 0x23b40818001035a 0x1b9c5e141ad8002 0x35c409888710d2 0x1a060008a448c53) (w 0x2f0c33a88b511b5 0x18a436d80d70d02 0x6b4081828d056e 0x3ca314c00111de)) (q (w 0x442586e701b6 0x18a408181ad01ae 0x273c3b88a8681b7 0x14ac64586c30d8a) (w 0x213a0d6c0d71766 0x1c740d6844d0752 0x18a406d81030002 0x40e610843881b7)))))) (q (q (q (q (q (w 0x36e00080db11d9 0x6b616d822508ad 0x2a2a22bc06319e5 0x2cc2314c3270912) (w 0x441a446818b76 0x1b6e1b1835f001e 0x2d4076804f0bfd 0x1dbc4b640ed8162)) (q (w 0xf6c3518455139e 0x12bc63184b10bca 0x184409886cf0e2a 0x21fc41988131116) (w 0x22a41e384cd0ff6 0x122434088a6878f 0x179435c80f688ab 0x2d4367867501da))) (q (q (w 0x4c422a80ed8162 0x20cc409888b0f8a 0x133a22ac7fb10fe 0x11543fd84890642) (w 0x212c45480db078e 0x112431b43c78002 0x442583c70bf2 0x1154312886888ab)) (q (w 0x91c2174455878e 0x1aa42cb85990aca 0x74428e83071156 0x2bc24485b319c6) (w 0x1fec2fc84a70c6e 0x41e384551096 0xf22123c97501b6 0x3dc21c8a87009e)))) (q (q (q (w 0x5fe06a817e878f 0x26f2123c2470fc1 0xf2624485c9081e 0x1b0c36289cf0239) (w 0x1f8408ec0d711b6 0x47c62f4247848e 0x10be2268246823f 0x12c0e082151815)) (q (w 0x4c4367867501ee 0x47c4208013019a 0x20141568527030e 0x17ac000842f0fda) (w 0x19fc1aa411f848e 0x2c405a8131078e 0xd56459843511c2 0x156a1e3c0010cdd))) (q (q (w 0x4c4076835501aa 0x2d42668229078e 0x1edc42288190162 0x1aea076c0011092) (w 0x270c16043558002 0x238400987090316 0x2862009c2470c3e 0x133c2a7854105a6)) (q (w 0x12c425783d908ca 0x4c400986cf0e2a 0x1b94076861f06aa 0x169c000842f0fda) (w 0x4e08f80db048e 0x4a076c6b311d5 0xbb460f4013823a 0x4c00088ec823f))))) (q (q (q (q (w 0x91e2e386288027 0x2552160c1070021 0x4c44942ed8646 0xf1e2448c8686ab) (w 0xd1a217c32506a9 0x2f74201859d0c0e 0x35c05782470b5a 0xd5421787fb04b2)) (q (w 0x36e000884b01b6 0x128c6394247889a 0x47a217c54906ab 0xc9c21789c30d92) (w 0x91c427860d0b8e 0x36e06d80130002 0x1f8208fc4850589 0x1d5c561424781b6))) (q (q (w 0x11ec08f42c58fca 0x18342178327058a 0x36c3e982470fca 0x10d2009c0010026) (w 0x1034650411f8816 0xb1609b8ce0848f 0x23a217c16b1381 0x173c5df445580ee)) (q (w 0x18c0e044a381e6 0x149e06b8a2e8383 0x3e21aac54306a9 0x12245e0449b8936) (w 0x156e48688808a9f 0x275414985870681 0x2eca1a0c5c50b16 0x2f240ed45c58a96)))) (q (q (q (w 0x165c2e58a3f19be 0x35c1a045cb8a2a 0x13ba2e7c1710683 0x6362a6818d06fa) (w 0x250c616859704f9 0x9f628a88cd0f32 0x11da1bec2170661 0x14c2bb44778d22)) (q (w 0x1536029870289df 0x51e47088b3028d 0x10cc21a803b06d9 0x2d405883288077) (w 0x17fe1f48cf286db 0xe4a308c06305d1 0x1c0c324462586b6 0x12bc63184768c53))) (q (q (w 0x17d40578cc28d03 0x12da348c59718c2 0xb4c49746b9827e 0x1b9605884a88d77) (w 0x1b9e06a83690871 0x2212381c40d15e1 0x31c5e647098456 0x187c31388128e3b)) (q (w 0x8bc32986aa8eaf 0x13c1b488ac8d57 0x235c5c4477581aa 0x21520c9c0d70326) (w 0x1ea643f8799888e 0x107a3e4c53f1389 0x2e407948819326 0x141e0b58506910b))))))) (q (q (q (q (q (q (w 0x1442443c50b1705 0x1240c848a78766 0x1f52454c4e709ca 0x307a455c7d30002) (w 0x108a46ecb210002 0x19fc05b80f90036 0x239638b890f0e42 0x309a473c35b0995)) (q (w 0x3ca1bdc54906f6 0xd0247bc0f7002e 0xca21a0c17906d2 0x22d44e6883d11ee) (w 0x12c247cc6cf0da6 0x19d438a80f7010a 0x40419880d7186a 0xffc1248096810b))) (q (q (w 0x17d42e386368203 0x169c4e248fb8bee 0x16c41b887c891ff 0x203e170880e920f) (w 0x107c01a801b0689 0x242e07980f90846 0x243610d821d15e9 0x24463f780010fd9)) (q (w 0xcb248fcb310d9d 0x4b44f0492385ba 0x161444384ca927b 0xb7413c82750296) (w 0x250628a8b9e910f 0x16e24a6c5c718b5 0x2ddc26c49578c5a 0x113437844d989b6)))) (q (q (q (w 0x258e2028d2a92bf 0x25b6116812d0665 0x2fb24bbc12d1529 0x111c41a497984b2) (w 0x2cc05b864892f7 0x139410885529327 0x2a4c0cf499589d6 0x26aa0cfc6c10d8a)) (q (w 0x26761a4834f0aae 0x26724d2c44d1069 0xe944bd89a511ba 0x2d821d2c3a1073a) (w 0x9c1c9499d8b4e 0x130c0f983b702ce 0x2c1d249a99356 0x115602d8454936b))) (q (q (w 0x26f64a988bd1995 0x26fe000846f1129 0x178e2cd85e30509 0x6ba4e2c44d1125) (w 0x7cc36649d5969a 0x213a4ebc1d103d2 0x26f438b49c5938a 0x16ac155895693b3)) (q (w 0x137611484dc92af 0x124edc2d90a0d 0x14c02789e18e06 0xbe617c8c0493c7) (w 0x83e25e8c77041d 0xcc210bc2171815 0x10724f7c7210db2 0x101420f80b31332))))) (q (q (q (q (w 0x12ca50ac90f08de 0x2c7450a879d13de 0x10140bf841f1326 0x2ec3ed87cf0faa) (w 0x22f4575890f0262 0xdbc005479d88de 0x158c55c436f962a 0x2a9421c4a159206)) (q (w 0x10e606b88b31912 0x22aa50cc21303b5 0x289e3f1841b088e 0x13c408d819f1839) (w 0x289c476411b82e2 0x1b143958a50944f 0x15f40fa8a188e57 0x25ca50cc2c70afe))) (q (q (w 0x32043ac497388de 0x7b436e4a298ec6 0x27fe4ff88c0945f 0x17f43b8872b0ed5) (w 0x23cc11d8a548e57 0x4e411dc62d1436 0x2a7251fc7e1146b 0x111c3ea8a3f1a22)) (q (w 0x1f8418c87e511da 0x16f4628863a947f 0x18ee37b88e1144e 0x18ec20f8cfb0edd) (w 0x11bc3ea84051146 0x289c3ed88ed088e 0x1f7c18c87e50fc2 0x18ee3f081b9147e)))) (q (q (q (w 0x2e1a055c0ab05a1 0x145c5d142d187e6 0x28fe3cb84b28fbf 0x291606b83250f95) (w 0x2e8a042c1310109 0x24744b64a4b8a32 0x15bc2f9491d9ac2 0x167458385990bea)) (q (w 0x25b600f8d048b33 0xf02469c8d30bf9 0x2be2038c35900e2 0xd662a1849d0b5e) (w 0x127620880bf1799 0x150e02e83730c49 0x24a2e0c5c11289 0x29545234a5180ee))) (q (q (w 0x2682523c239048a 0x26862e38a8b0426 0x1abc52cc8e116d5 0xb1c0f5820694c7) (w 0x29ae1fa8454840f 0x2662536c30b0489 0x29d6210841f0762 0x29fe2d9837917ad)) (q (w 0xa644b083d309cd 0x1c6413185b3050a 0x1d3c1e782c70022 0x105c05281d3097a) (w 0xb1c14c8284950b 0x2a142734a8984c6 0x12f42d980a51512 0x98c25e85b3059a)))))) (q (q (q (q (q (w 0x7d405e8288859b 0x62c0ed8161098a 0x2a161668263097a 0x1824262851907a5) (w 0xa842d181db04fe 0x98c05080a50642 0x139c3a783cf059a 0x2862d984bd150a)) (q (w 0x58426281f50511 0x29419081da814b 0x98c25e82cd0142 0x9fe25e8a7e8143) (w 0x9fc37880010e45 0xb3625e80e70142 0x13940c780e70695 0x28425e85b309ce))) (q (q (w 0x131453f8b08879f 0x10641cf85291356 0x12f42d98a090b46 0x14f416680a104c6) (w 0x29fc1a442cd879e 0x58405284c7005a 0x2a160508263097a 0x130c2b782cf1069)) (q (w 0xe841a489951513 0x12f42d9827f0696 0x2a1416683cf0142 0x9fe19084bd01ce) (w 0xb3626387070691 0x13940c7834b02ca 0x9fc05084bd09ce 0xe9438f43cf8b66)))) (q (q (q (w 0xb3616681650e0f 0x5840528429098d 0x138c30489610b46 0xb340c7874f0642) (w 0x9fc0508263097a 0x2a22052c3cf0b66 0x29453f80e706b6 0x28425e827f079e)) (q (w 0x16cc1bf8bd6814b 0xbc429f8528831f 0xd8414484c50016 0x12f41a4802d1612) (w 0x131c0b2897a805b 0x2a140ed8991005a 0x16cc27584e50316 0x2940c780a104c6))) (q (q (w 0xb60528375097a 0x207a050c41313d5 0xe8c2a940a5929e 0x271c42c418f8ba6) (w 0x58461b427f8f72 0x2f4061870685e3 0x1edc00087b88693 0xdfe36d84c286c3)) (q (w 0xf3e425800110b5 0x1b6c1bf8bf31805 0x33c45d1437f897a 0x169c021837906ae) (w 0x75c2e94429897a 0xd6c52541d789c6 0x18260bf8a228a7f 0x59414282670749))))) (q (q (q (q (w 0x100435c46db8516 0xcb40f185da8d73 0x208c21041e385be 0x83e266820e865b) (w 0x29a38fc2b512d5 0x81c50c40a78c4e 0x208e0a08a468e9f 0x1a22113c2270b11)) (q (w 0x35c2ad45898162 0x5161d681448ab7 0x73611181cd1219 0x25b2111c0b90fc5) (w 0x1a2620e841f15d2 0x3623efc3570fbd 0x2daa06cc479091e 0x93c22b409f813e))) (q (q (w 0x243631688f488af 0x1dac074899b0869 0x253e29688cb1202 0x3e407b80d31a05) (w 0x1cc28f83c092d7 0x101406b8b8a80e7 0xd74263451f88de 0x16c425e891892db)) (q (w 0x14545608aaa9233 0x1b453549918c4e 0x27ae0358114938f 0x10d24c6c0d71319) (w 0x2c741984a1981ae 0x1b640bf88c91326 0x2dc07a48c98cfe 0x78c2834a4780a6)))) (q (q (q (w 0xa54130825f0b0a 0x78e146866d0522 0x57c1b18c61098d 0x11d6125847486c7) (w 0x2a4c362876d11a5 0x113442647318e62 0x234e153864c8edb 0x26ac004839f0831)) (q (w 0x56a525c59d17aa 0x13b20adc263054a 0x1c840a342a5855a 0x29d2535c6750cfe) (w 0x51c37b84210036 0xe42104a85880a 0x1c5448788b313fa 0xe62028a850e2e))) (q (q (w 0x1ff2542c44f1121 0x1f1c40a82290226 0x22445d9853d111a 0x268a544ca8510d6) (w 0x1084442817f0176 0x1b44369890f139a 0xc9454449a3880a 0xffc5b64a898632)) (q (w 0x4c454080550f12 0x2a144358613102a 0xb3c3fe817101ae 0x1eac3c44a8d9122) (w 0x2a042658055071a 0x1514561851902c2 0x4c406b8171151a 0x184c16788150ffa)))))))) (q (q (q (q (q (q (w 0x2a364488a8510d6 0x1c1405d834313f9 0x29ac05d49fd8cee 0x321453a82d5128a) (w 0x27f44a9890f07e2 0x11b406a89a306fa 0x1be43e88a7d0952 0x3e21f8c4050262)) (q (w 0x3542548a6b0072 0xe6542886b14fa 0xec2bb8b2d0e19 0x29f423680390732) (w 0x220c09886f90fa2 0x2a144358405106e 0x12a664b84f28077 0x265a279cd111129))) (q (q (w 0x1f1c202822301ae 0x299a3f1c7e304b2 0x265e2ab88911a22 0x13ca4d1c2290225) (w 0x46a4fec8771512 0x268c40a411b81ae 0x223408d88950c26 0x2244542886b0fc6)) (q (w 0x13ca4d1c9fd0f8e 0x1f8c4d18997151a 0x1ff2279c9fd0f8e 0x1f8e40a84f30622) (w 0x13cc3fe8847144d 0xfc401d48479122 0x220c1118325112a 0x1ff4542886b106e)))) (q (q (q (w 0x1f8c423826f09e6 0xc9431a403b8f8e 0x205465687fd18be 0x224401d8a8510d6) (w 0xad41888b7c8447 0x2244542886b0446 0x13da111c0b90076 0x11b401c86a30e6a)) (q (w 0xa9444a87d10df2 0x1bc0988cad0ffa 0x21ac20288371106 0xec0cc8891150a) (w 0xe611185570172 0xe440a89570445 0x304c3c4406f9122 0x31e44e8812f02d2))) (q (q (w 0x1bc3fe825901ae 0x88c01c8815056a 0x2a1443584050172 0xba201cc03b1122) (w 0x2fa2037c0f10096 0x6c403780af05ee 0x35c452870d0cfe 0x18b412683110ffa)) (q (w 0xec48685950566 0x1be4488039144e 0x1c545fe86110f11 0x223406b88a51166) (w 0x21ac18887fd00de 0xe44488a27150a 0x554683406f8076 0x3c66938ac30692))))) (q (q (q (q (w 0x6c61598d31143d 0xec4488039144e 0x15cc52e8aae8447 0xacc0e181bf040a) (w 0xe44488a2702ba 0x64c44a42a58076 0x25a416785a50ffa 0xec01c8891144e)) (q (w 0x2282111c22310ee 0xa94030805d0692 0xe451382b30446 0x34b2111c8910076) (w 0xec15982a1030a 0xe451382630b56 0x30c6a742a59122 0x224401c8a27054a))) (q (q (w 0x19340ad8d4e854b 0x289c2d582b3054a 0x56e01d88910072 0x22540ad8d110ff9) (w 0x289c159822309da 0xe644880390076 0x22c1228105021d 0x17442078bbc8077)) (q (w 0x15940ed8cc104d2 0x14fc25e85b3092e 0x33c4261408b8fbe 0x4c40ea415b86ae) (w 0x1c5c33f879c8447 0x10741d58ae30e42 0xe420281310446 0x9a63e987d51156)))) (q (q (q (w 0x1f3c33f817f0a05 0x2dc20e82690262 0x1f543e98405083e 0xa963908b5284d3) (w 0x22ac01c813104d2 0xe40ea87d30faa 0x1f5409887d31156 0x3cc27780f883ab)) (q (w 0x106c23781d484d3 0xfc60988ae283ab 0x125e298816d09b5 0x18ec3e68d1b144d) (w 0x97c5ae44ef8f96 0x23e428444f385ae 0x1b5c0ba84f79236 0x35c10e8c0b1266))) (q (q (w 0x13dc36b41758262 0x35c0ef44f781ae 0x22cc461829083bf 0x129c0dc4503916a) (w 0x14c64c986a48373 0x1b3c36b891b028d 0x11bc202841c828f 0x15ce28c87aa8acb)) (q (w 0x13464f384d11865 0x10142378a451715 0xf409884d10fca 0x18ec3e681d50f5a) (w 0x23b40dc87d7144e 0xf63ed84470faa 0x23b40dc84ef0fad 0x23b2268c4470faa)))))) (q (q (q (q (q (w 0x289c22387d5122e 0x18ec3e681b90fae 0x181c61987e489df 0x13444ae852b18be) (w 0xf43ec84ef06ca 0x23b40ea81310f5a 0x1f340dc87d7088e 0xf63f08a270c76)) (q (w 0xe1a0dcc06b1375 0x5640dd8be503da 0x61e0c38c2f12c2 0x7560ed8a091395) (w 0x2ad21c3c3bd1355 0x23ca268c25107fe 0xc2a744ef85fe 0xec61d88a368007))) (q (q (w 0x2e622a7c52d0eb9 0x16ce18a88eb13da 0x3372303c4bd1735 0x2d72308ca551046) (w 0x18ee09888d711b2 0x353204dc09b0d5d 0x107c4fd890f0ab2 0x61c684455988de)) (q (w 0x1936016803c830f 0x213237cc44710b1 0x23aa3c4c85d0072 0xbd6158862d05ea) (w 0xe430981d9111d 0x111c42c80d70002 0x1134424479d807a 0xbd43fc879d0f57)))) (q (q (q (w 0x357217ac03d0622 0x107c38086c51916 0x219c000803908de 0x212405c8859080a) (w 0x107a3cec447089a 0x113c3ce47ad88de 0x8340a4479d85ea 0x1d3c1c8897f0e3e)) (q (w 0xad4126833d058e 0x2e432e41498c5a 0x14ac5b58ac6858f 0x1ddc58783ff0afa) (w 0x23846b587af178a 0x237c38086f70cfe 0x33142bf433d8172 0x132a2bec25107fe))) (q (q (w 0x1543f58351198a 0x18b42be877f025e 0x108a2bec1490f72 0x22d44878a53114e) (w 0x1bfc39e82930d7a 0x5c46418a4f0d4e 0x16f449484bd10a6 0x52c0a7857d10be)) (q (w 0x2efc524880f05b2 0x1ee442a846f0172 0x2c5a2bec2590292 0x1dfc2c1825107fe) (w 0x25943b18bc5083e 0x15f435b86570cfa 0x11bc19e87b90c9e 0x19b40a4862d0656))))) (q (q (q (w 0x29a19ec0b90556 0xcf43c4857d85fe 0xbfc0ec8788867b 0x1e220ecc83f01ae) (w 0x20fc0ec8253014e 0x29c18c884e814f 0x8ec155833d0fda 0x111c17a879d089a)) (q (w 0x76629e820e814f 0x1e7405389571ad9 0x1cfc04c863e841f 0xffc2688ad70d0a) (w 0x1543c0813504a2 0x291c60d886501ea 0x210406b80b9131a 0x1eec223844d10a2))) (q (w 0x255c336820f089e 0x1e74053832b0292 0x8340cb40a785ea 0x29e09c80a681eb) (w 0x5265c585831391 0x80a0cbc1710ab5 0x80429c817715a6 0x80e1d9873a8403)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(1,77380587498746593379098772),(2,25389877416323669033009156),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,139103724535895),(14,10920940892388331790341),(17,128450877253388956818538501),(20,1153054011261837488),(22,15503646901),(23,887308094182588581),(24,76171181955672715442585733),(28,138546787311701),(29,477901681208546733089560338569),(30,1474612),(33,1108012517093875847),(43,19948751844240868136501252),(55,1135013217291657301),(56,1062970472298815621),(57,8892321549808993599661),(66,436896996973273105),(69,9298244507667698999420),(77,20737679485),(78,1531274456545288211),(79,945889557857643583224289091666),(80,9335160511064878801074),(81,1121527164602957921),(82,34154552751081376205422600),(83,16711688304),(84,100067639189659),(85,5152356035464600917849042652135579),(86,14429888659),(93,1261054627659644933),(100,959376134184804486),(108,140752589643984),(109,1139537711398051893),(111,619044376919488645341228990619),(113,9445872497403442348204),(114,9076798001593970114695),(115,15168086149),(118,7674714826159017828494),(120,77077876478020671612764329),(122,126456052375686),(126,15503532165),(128,8892109854234201129096),(129,12618694469723980357654),(131,1126021967399051411),(133,7674638250120938897544),(134,66800826099900788803485832),(137,436896996973273136),(141,4685981958110806728745),(142,69824827285557),(143,188022595969046),(153,508960090381361169),(161,1400648624526098452),(162,307041169708493863709477290050),(163,11843381705806361255968),(164,4685909894469454659606),(168,93098061391701701283872772),(169,1315079681447600132),(171,139102986363049),(173,124258572877960),(185,10920940922624901677063),(186,2535581006945450578922962223030319),(189,136354543149262),(190,16710983776),(191,1261055727171272711),(195,1080990916511457449),(198,9076838540037728886919),(199,76776087835077566113726638),(201,69825901289527),(202,851279296895164548),(203,3800421122591070355476),(205,130868618320259408172826665),(207,11474446833129404293158),(208,140204713124013),(209,10330397380201561718804),(214,4169256924874264649748),(216,1135044010798653609),(219,6936791021115222950025),(220,8892267487368991350926),(224,828759099802173585),(230,18611342099260499994968268333807779889),(231,15089945617330784911409),(234,77077544414123640489361580),(235,76776087835077566113988807),(236,1148554810352263294),(237,12483674284),(239,1445703312832987143),(240,114859759342597481028755488),(241,63144820938417279697267733924419911684),(251,138554573168781),(255,945897415875457571913424764975),(256,1052364497245899770231578312751),(257,504463086280081412),(259,1548465),(260,4868293345967529398097962876371080),(267,1441205211434967081),(271,77379554490089513927573649),(272,14610330271413866733609),(273,1535796198920331329),(275,35736879546385),(280,277330607695589446404865884176),(290,106115355779217),(291,188022327271443),(297,69827377684535),(308,123622995624126564679286804),(318,9445872513350387859624),(319,6004187518583481351833409825325064),(327,170428262178854),(335,3579082728200118861844),(338,1945623765011046432),(352,9224371956932157210771),(354,1139531663681945745),(355,563003285440004149),(356,15237582624166152822822),(357,11363433067675876753413),(358,8855455086006506766470),(359,140754199961781),(360,140753663271088),(371,10805051408),(372,106115020169352),(373,140750441873553),(374,9445881522748665733303),(376,1017926228882399405),(377,1153060609002692777),(380,8855504620655411175605),(382,136352395264054),(385,139100905971886),(388,1139547610426024105),(390,17114341548),(391,2089132),(395,227054990057525),(401,140204712632503),(404,1842008532686258180),(406,25692699239116721896062996),(410,69826371051575),(411,38387896287281850008354886),(412,77380587633869977376202933),(413,11474370266987869290534),(415,80273342496835),(416,468430991934283783),(417,262474421489161483201370275844),(418,32039670540121858879045636),(419,4990062091780815168226278605471766),(420,131953543258246),(421,109411205955716),(422,116008275722372),(423,124804368744580),(425,178125984538628),(426,1148557009912471759),(428,1148557009375387855),(432,1139528367697362984),(433,990909027352477829),(437,1468220762757849094),(438,1842008535035191302),(439,119861197504711),(445,1148544913740849359),(446,1441187618040913952),(447,571994192466255513928947007620),(448,4685981958108659228713),(449,188568391827464),(451,9298240007367479238852),(460,15053020595190753755202),(462,112709740839044),(464,113809252466820),(466,80273342496881),(467,38388006967746290789089328),(468,17114833089),(472,1711436586065436741),(477,124258572869796),(482,119860593467557),(483,139102516822037),(484,139103120875733),(487,139104865665236),(488,76775866424604137023193254),(489,139654084813006),(498,136354543165644),(501,16980091063),(502,572013781216280623),(504,12987070831176964505665),(507,1842068461975978028),(522,1116998822943662096),(524,981902380739747986),(532,136904701485191),(535,1396146124611772457),(540,15238118617401183100983),(541,16174915748),(544,262463237744594295481530769412),(546,1387177408666705956),(549,1843284),(552,136353804877921),(554,936836693155217543),(555,8892267506061293125777),(556,15385147558010829815834),(559,12987016795678822506528),(560,1148538315932745878),(561,16980336855),(570,869295894495002769),(571,307041169708493863709275947074),(582,1148554259522642124),(584,117277168079804643483648004),(587,108203030288100962167283753),(589,2213847999418753777672),(590,14765695123),(593,2213857015963857371156),(594,12618969110134265028615),(596,108814761251103211962933289),(598,16980394189),(602,732894054785826105828500078600),(605,26643054691),(608,139102516609205),(615,1153060609002799278),(616,1085473623806976135),(617,3800421139084684468265),(619,14295687315),(620,886463599641382996314285588558),(622,89464680079549715785760804),(623,6896247072203837819586968520015876),(624,391859900516712470),(625,1144046262788087982),(628,1062275868309898563590482837536),(630,140204444623032),(631,9445872508949119828128),(633,4611978784842451255318),(635,53337808911876694850844181255300579334),(636,3210026235790281318432),(637,4685765761686911057940),(639,47834460512294),(640,463918596079673385),(641,1860034479557894166),(642,2292174757820739162940200808988716),(643,2150098843603716459575852614696964),(644,1010265462141191375150966652960),(648,1639371844329504812),(649,35736879530001),(655,4612122915425703354400),(659,10330613578273650974737),(660,1135039063399170220),(664,262468980437398880948345544710),(666,1139547610426122424),(671,132506655039661),(673,959381083732123783),(675,1139540463332327612),(678,1261037035473600517),(679,314470925970277394523451949088),(680,633902378359595187678180262094),(681,1144046262788145326),(682,1144045712428351662),(684,309521886228307428463625256980),(690,12544348973408069525572),(693,140754468700334),(697,1153054009718055057),(699,1842020080779714564),(701,9445818464107209818287),(702,16980517057),(708,391842307055550483),(710,14647012054641986838534),(716,76473450461721297935818940),(724,1711436585125765173),(729,106115221594260),(730,136904701239431),(736,2535605765745977991584529250631724),(738,1148554809680715873),(741,9445872514449899380905),(743,3837386685926659776553),(745,1144052860663316666),(752,1000293939306801604551871209504),(753,9482766002593493065876),(754,122113314206249757130006560),(755,3579082729299630366775),(756,77380144848953566018568360),(757,1139547610426122409),(759,3579082729299831693367),(767,932341890627543176),(769,9335174030110903140520),(771,132506654777517),(772,983009019209995691255138500612),(773,77380661420849020725223623),(776,66498041373285356730941576),(777,140204444229813),(779,517249969098023311461261407400700556984364),(784,1860113648220561463),(786,117111948624008),(788,1002816059063739972813825572870),(797,38386973832963681686052886),(798,1751936540138848260),(799,1769950938648330244),(800,990909028627644563),(801,154485746171936),(802,4612194975767178092576),(803,8117526762517664243845),(804,1823994134176776196),(805,959366236768223379),(806,15503646772),(807,9187442420738211446838),(808,932333093527847048),(809,1751958533056086060),(810,990898033511268492),(811,3547445),(812,140204444541135),(813,4685968426418519146513),(815,3318029),(818,3481873),(819,3547409),(820,1769972931565568044),(821,14352044320389790793794),(822,1491011),(823,136903425523796),(824,25994340335139282386731012),(825,3350807),(828,116561185243190),(830,3514649),(831,3547417),(832,7139715221655244057045731404955680),(833,1274554979637575684),(836,7708157486396675288924312371314764),(837,3252517),(839,391851652635869204),(840,6247608626919592062976466960687140),(843,3449129),(844,3481897),(845,3547433),(846,14499618272979467206722),(847,14794766178158820032578),(848,391859901523484710),(849,14942340130748496445506),(850,1819512527466643500),(851,1842030525603495980),(852,139104060399804),(853,277330607474187983474303238160),(856,102770058244436240212721684),(857,7674638263316085088398),(860,9445818456959444811921),(861,1153061709319864381),(863,140203236188335),(866,3547447),(867,37480611406061045989883941),(868,1148557009912176828),(870,77380624486822979638263982),(876,3547457),(877,6936804533561963102321),(878,1062973768954421416),(879,3318085),(881,3252585),(882,47832312840211),(883,188023401275399),(884,140204713025719),(885,80273342496875),(886,228702781145120),(887,279808000370424893023302664236),(888,954843394345042004),(889,864771401797632064),(892,136905304703062),(893,4612100396326377136148),(895,1787965339640979460),(897,22951944211),(899,131951194325124),(900,10920981455571303825425),(901,4685981961959768596521),(903,1134987379439861884),(904,1265541735216627734),(905,1143994578694602878),(908,16175087821),(910,120960574963893),(913,963850593599782998),(914,819735405523927094),(915,3383655),(917,38387896273771601955577894),(918,106114147401768),(920,1616862092596797462),(921,1035908187637710950),(927,1008886589873487968),(928,1585320400450224145),(929,34156139369260885760835601),(930,3481969),(931,4686035995258887225364),(933,1860053722890649650),(934,136354073264332),(935,140753663295677),(936,1153058409308233897),(937,1117019159009239081),(938,16644743264),(939,141304224686144),(941,209463475404832),(942,34156213156237183216386080),(943,414379000178720788),(946,3137877),(947,13208364209916567248966),(950,138555176222804),(953,16980222097),(954,463918593126694919),(956,2576145827664243249198766473297964),(957,1139547611432755381),(962,1080943079768596521),(964,138552828133500),(966,9445872508950931800237),(967,1139548159443656878),(968,139104395829441),(969,1148554810352263352),(970,9408961006405741690977),(971,194065949966356),(972,16710983766),(973,140204713058485),(975,136348636086288),(976,1116972981131706408),(977,123314344747336099095494722),(978,139104395993269),(979,981897982156251301),(980,876630),(981,136905304703060),(982,12544348973407935283220),(985,436893146467713044),(986,17114833145),(991,1148554250260488245),(992,1441220606745387061),(996,1108018014988132550),(1006,56494725384528361937416607972364173316),(1007,16175128781),(1012,8892253978219376681096),(1013,3394583752916426981384),(1019,13208422760010325221414),(1024,3579028674007997480977),(1025,15384967400829514850324),(1037,123314603042287727034376258),(1039,11806425149670160670752),(1042,15680241429891399680048),(1043,3023129),(1044,139100570427539),(1045,572025878663102496),(1046,77380661164111953577377937),(1047,1139547611097522360),(1048,572010485097603104),(1050,136349240836228),(1052,170430141227027),(1053,1153054011731345553),(1054,20804198419),(1067,1153060609606557884),(1074,1261055727171174407),(1080,1012738319093439253098075930628),(1084,16643522614),(1086,132504305901737),(1088,102770058275970783923052564),(1090,1261054628464951318),(1091,114859316940513427484745748),(1092,1261030437128667143),(1099,1540287703248683087),(1100,1139548160517644349),(1101,2892057),(1102,154487894016032),(1103,4612122914324044054550),(1105,25636626557),(1106,188022327517206),(1108,74357719596934550942761128),(1110,391851652635869192),(1111,1387155418501259314),(1112,1387155418501275701),(1113,3383639),(1114,3383607),(1115,154485075001366),(1116,247727118711177236),(1117,382836208453287958),(1118,3416445),(1119,37782916796576829731733536),(1120,4612235516962065317920),(1122,51509734935509093791522631834990166022),(1123,140204713124021),(1124,71946615422703817642569457843688513568),(1125,1720444884832100455),(1126,1153060609606951132),(1127,2810137),(1128,15503892644),(1129,9187586534833151721620),(1130,227057674412054),(1133,170427993726998),(1134,9335034403677772824780),(1135,12544348973408069525524),(1136,3383679),(1137,1148557009912430812),(1138,1589821251701178373),(1139,15839436964),(1140,414379000178597908),(1141,1581228),(1143,12885590080),(1144,1148557007965921468),(1146,1153058410314866869),(1147,153933775552517),(1149,626472622134718654160500687036),(1150,1148557009375428796),(1151,136905171460294),(1152,4686022494356415152160),(1153,572017632325795872),(1154,3121461),(1155,132506655056079),(1156,38387564200846479514550292),(1157,6896712543703496560642099014533140),(1158,1121531563320287413),(1159,3416405),(1160,1139528367697477686),(1161,139104396001476),(1162,194069641469974),(1164,15503909030),(1165,3514721),(1166,4169401060404111048721),(1167,21542985850),(1168,3210075781434435624964),(1169,1441220604597805104),(1170,105561572507702),(1171,1878030185027371028),(1172,68310359903299754909147156),(1173,210015244632147),(1174,1927609368179343420),(1175,1153061709319864508),(1176,3137857),(1177,2398324453952576552982),(1178,176475307655206),(1179,2398324455052759318560),(1180,139105066664108),(1181,11363442076524398936069),(1182,1441187618913329169),(1183,136905774579798),(1184,139104396042404),(1185,1153060609002799292),(1186,262470492037476332793191841836),(1187,103366442524819),(1188,959370087072440467),(1189,118210855846020),(1190,140204713058492),(1191,2576168111189302646920581881675797),(1192,1153060609606779061),(1193,3416373),(1194,1153060609002676412),(1196,25692699239112873404039188),(1197,2398346971950310670344),(1199,1121476580557750356),(1200,17114259628),(1201,37782510923167360335659028),(1202,3514709),(1203,140204713124024),(1204,1153058410314768553),(1205,123622995615119366364069896),(1206,15167946885),(1207,950360688727212182),(1208,9335052421375286984858),(1209,4612122915425703165972),(1210,16644579382),(1211,1261043632543268881),(1212,4611978782643293782038),(1213,118207298977924),(1214,227057674674198),(1216,115461750888668854173556846),(1217,1391681012522254396),(1218,1711436585125814331),(1219,9482747966750613733440),(1220,34155954870289456265691158),(1221,4686035995257544867872),(1223,15168348324),(1224,9335137976572322480292),(1225,1824004582758588422),(1226,76775866424604137023455430),(1228,342311506039324676),(1229,3449175),(1230,75264155684695099590377606),(1231,210562315862086),(1232,9445881522749001416924),(1234,117107787350148),(1235,1711498158918287452),(1236,623994323687828678106798162085),(1237,1135039062660972740),(1238,76171182140342292813521032),(1239,8117414171976418877580),(1240,235851754373152),(1241,4612235510914415558688),(1242,8043708269820587851889),(1243,9298240001319292731525),(1244,828762948898160788),(1246,15385147558008749203492),(1247,9371513496330056687701),(1248,170427993727014),(1249,16980091054),(1250,17046683732),(1251,112710680453255),(1252,572024229395660832),(1254,3449113),(1255,3514711),(1256,3210102794234831880214),(1257,9224480046622218576019),(1258,31433842382078812738469896),(1259,9445877012551230136485),(1260,13023964316573926596644),(1261,170158797070203461017491916287379673071620),(1262,9335174030111373131952),(1263,14020088513050473570349),(1264,846777284107126996762873610244),(1265,846777284107126996764215910409),(1266,2629913),(1268,176473763921940),(1269,8117414164280642846865),(1271,194068164771872),(1272,101167217918085),(1273,194068164870176),(1274,436899745752383520),(1275,227052842557478),(1276,193520556802113),(1277,37783433354950489835978772),(1279,37782916796576830067048468),(1280,2398346974700297781268),(1281,136903559659604),(1282,14020543417295574089788),(1283,1441214007527940128),(1285,4612235516959917572128),(1286,37783433354935644281241632),(1287,139654687866976),(1288,136901412159542),(1289,139654687866964),(1290,38387564232378824536891424),(1291,14020088513050473668653),(1292,188022327492663),(1293,140750441873584),(1294,508960086958440465),(1295,140754200355000),(1296,136904701427878),(1297,1787965337157812228),(1298,414379000178327572),(1300,115154243070420634778779670),(1301,1153054003207970897),(1302,1261038134985228295),(1303,1017912483711918248),(1304,563000536660975669),(1305,1085498366040080493),(1306,136905372475576),(1308,175933739245600),(1309,277331515939624790701357154348),(1310,1531305793096949828),(1311,3579082725447983874068),(1312,226505905635360),(1313,15975348768584749072392),(1315,1261054627659563013),(1316,1387155418165714980),(1317,623994323245169878979963158696),(1318,58035080926042198874169384),(1319,1783483730447679532),(1320,7674638256168252833927),(1321,15200680126069894455316),(1322,12953559214),(1323,14610298737421724516418),(1324,227057674985582),(1325,2398346971950310670356),(1326,12685058222),(1327,1711436584052219964),(1328,15385147560759206117436),(1329,169883070341230),(1330,279807093712985204193264795680),(1331,1157562001888608368),(1332,77380587498732848476881044),(1334,12953460881),(1335,1387155418031472676),(1336,1153058410314866857),(1337,25636626483),(1339,1139548159443697837),(1340,314470321470415540720478142508),(1341,139103388934308),(1343,127008761110663),(1344,247718872373968904),(1345,1531277205727518788),(1347,14094852773213029195798),(1349,1153060609606779054),(1351,1265559329550417942),(1352,136902083264576),(1353,3481959),(1355,3800421137435417001991),(1356,1396149423549374502),(1357,3579082717203525926944),(1359,3394583760613008392212),(1360,101167352160429),(1361,1121523315909337272),(1364,846777897163235461),(1365,1153060609606951100),(1366,1035945576267300947),(1367,1022420481855627428),(1368,1022418282630906004),(1372,572017630178050080),(1375,1071978770998018193),(1376,138004548583588),(1377,17114185900),(1379,12953042998),(1380,4685909894469320441876),(1381,170429872791574),(1383,136354408882380),(1387,936845490254913669),(1388,8043699247229109936261),(1389,6494033124651959435400),(1391,12987016787981436035104),(1392,3137817),(1393,12987070831176964505632),(1394,32038895677780574549164076),(1395,140204712886465),(1396,208915598762076),(1397,1711436584052072507),(1398,1117007068609527953),(1399,136353871487108),(1401,74960485212607560323203220),(1403,117110941868213),(1405,188029843726358),(1407,20605184100368234123130393486312914948),(1410,25636626491),(1411,130857387704535),(1412,108312969494662),(1416,210015244632123),(1417,8892262985418631422092),(1420,140203907670182),(1421,1441220604597854240),(1422,14905446628855839596585),(1424,981902380337037398),(1427,154485746270240),(1429,139104865722574),(1431,1139540462862188716),(1433,136902083346496),(1434,9445854485204156858464),(1435,633901773749088904827306033340),(1436,136355616866513),(1438,9076883578782177681577),(1439,4686035998008135876640),(1440,8117526774614909689990),(1447,31433842382079912250097672),(1448,950360688592978068),(1449,1585335794821406752),(1451,436893146467696648),(1452,9297978721614351212598),(1453,1080983771162443888),(1456,74357461319984127709347974),(1457,4685909891719199383600),(1458,31132238179530654026563606),(1459,227057674961006),(1461,210015244755054),(1463,7674638264415596716172),(1464,8892267488468502978700),(1465,37782916751536984160641046),(1466,1144046262788169902),(1468,1396172513025081391),(1469,421967749342159459622661963987299036446724),(1471,13208945174268498165798),(1472,1148554810150936802),(1473,14020088513050138124341),(1475,1153054009718317232),(1477,3579082729299630096406),(1478,210015244656743),(1479,37782510945686459863269398),(1481,101717107875892),(1483,391859900516835369),(1485,132506319233197),(1488,1396163716931960851),(1489,15839584452),(1490,15503040581),(1491,15385624957713340080188),(1492,959367887847833733),(1493,1121523314097315975),(1494,1139547611433148600),(1496,140204712829121),(1497,136905171460193),(1500,4612122917624860639254),(1501,1540278906820018231),(1503,1387141674270367764),(1505,1261061226339942420),(1506,1261061224729313297),(1510,120960574963860),(1512,140203236540623),(1513,15973802199),(1514,950367285595668612),(1521,9298240001318218866852),(1523,36875853429412795251048468),(1524,9187347846801680384148),(1525,15975389310328519335968),(1528,139104396001444),(1533,1261055728110796808),(1534,193521630584849),(1535,1153060607593439420),(1536,17114791990),(1537,15503753380),(1538,1135039063399170237),(1539,1126036811544150194),(1540,140204713058524),(1541,175928370536496),(1543,1121476580557750368),(1544,98967322140813),(1547,12953510060),(1551,981901280825409620),(1552,136904700387367),(1557,4686036004055785578528),(1558,9335174030110164943016),(1560,4686036005155297263648),(1561,4686036005155297206304),(1567,9076883578784056729766),(1568,210015244632155),(1571,38388006967742993730805780),(1572,139103388999853),(1574,68310360011387797246804053),(1575,1441214009675620369),(1576,1720444885033427047),(1577,1387155418501308469),(1578,1337599329254555670),(1579,1148554810687496376),(1580,1148554810352263394),(1583,140754199961769),(1584,1022438075987951764),(1585,193520556679200),(1586,6789226074625289552007),(1587,9482747966750479745108),(1588,1139547611097129129),(1589,262463237744553761983627837444),(1590,3136239259495308869664),(1591,1085498366040055973),(1595,136905774579814),(1598,1153060609002946765),(1599,262470492037476332790507159556),(1601,4686022490505305563183),(1602,11363487112520941248532),(1608,130857387352233),(1609,1108016365720846471),(1611,1396172513025105961),(1613,563003285440045109),(1614,1062973768954380456),(1615,119688268305299409180672066),(1617,1711436585126027349),(1618,572004986129932310),(1619,139104395755684),(1626,15089914069593136472110),(1628,136900472733736),(1630,111225344855152482161532969),(1635,819754093932625941),(1636,14020088505352482988085),(1639,14905446628856040955950),(1640,1008905279020638229),(1641,1148554809681133743),(1643,103366375415977),(1644,136349106315297),(1649,1499308),(1651,864770299802419233),(1654,1860043276791988303),(1655,9445872513898734067886),(1659,111225344837137533896097839),(1661,15827783850135449673749),(1662,74961075454363176883257360),(1665,1842018981268070406),(1666,3911115110478942609412),(1668,1144046262251085993),(1670,139105067212996),(1671,1153060609002799300),(1672,69824827531319),(1674,123709890871443),(1676,1139511872942579848),(1677,4612122915425703436343),(1680,1148557009911980201),(1681,572025878663045152),(1682,572025878663045185),(1683,828761848916811924),(1685,37782510914158511813476372),(1687,9482747976646218530880),(1688,9482761497897508184233),(1691,47834460512309),(1692,67706561076259851942240309),(1693,16644497534),(1695,12282306725),(1696,1860056473481912423),(1697,1391682112235380839),(1701,2535563671855448907461402672087084),(1702,228704928890960),(1706,1116998816299130933),(1707,140204376252439),(1709,16644579454),(1711,62128917061649),(1712,1585329197751697425),(1715,210015244656719),(1716,8523413676736950698153),(1717,4612122915425703354421),(1718,136901412257846)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613086 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1842106c6c51595 0xf2034c05f00d2 0x29c445420f8546 0xa8e57b803c8477) (w 0x2d82155c4651799 0x3426182f5870a 0xac0b380cb03e6 0x14a219ec4bd0b4e)) (q (w 0x12f460184c506be 0xf5435943b382ce 0x156e0e88b750aa6 0xe92308c2291535) (w 0x10a408b81db020a 0x26ac0fb8161077a 0x2bc1a88ba31806 0x11bc20288df083a))) (q (q (w 0x41652e84bd01ce 0x19762848d0304d1 0x2442342c1370125 0x1cee226871f888e) (w 0x1f9a39ec99f16d5 0x25a4538803d1936 0x35b439d87fd0b4e 0x23845b587fe8f3b)) (q (w 0x237c3f386f70c32 0x111c66387ef1936 0x1e7469887cb807a 0x14ac39d87fd0fda) (w 0x113425e8d6d0146 0x1e7419582b68f3b 0x1f3456387e68f9b 0x326c3f647cd8bf2)))) (q (q (q (w 0x287c30c87e7089a 0x35b439d87fd0f9a 0x11bc50847cd807a 0x11343e587ec8f9f) (w 0x1ff425e80a30a56 0x156a3e5cd6d0e76 0x1ddc36e8c9d0bd2 0xf64095812f0a16)) (q (w 0x16f425589010bb2 0x1da445e876f1236 0x1f3c3ff852b16d6 0x1f3425e80a30f3a) (w 0x1cec3fe87cb1ada 0x19fc38b865c8bd3 0x2674380890f0066 0x19b41a88385083a))) (q (q (w 0x142c460465d880a 0x12f43fc865d1746 0x111c3f787af0fea 0x1e7439d87fd0fda) (w 0x1ffa36ecd6d0262 0x4c436e8c591866 0x14ac39d87fd0fda 0x113425e8d6d0146)) (q (w 0x33ec46f46dd8fce 0x1dbc487844d0fda 0x184c3ff8b6b0ed2 0xbc456147cb8fea) (w 0x1fd4098865d1356 0x152c3f3879d0f5e 0x16f43ff81d90ff2 0x111c3f787cb0dba))))) (q (q (q (q (w 0x12f4051852b0bd2 0x1fb439d87fd1ada 0x1cec3fe87cf089a 0xb5462945e99ada) (w 0xdf4667832e8cbb 0x1e7622387888dbb 0x15c46b4408b8116 0x15c625e82ad18be)) (q (w 0x16f43e08b670d9d 0x28c62c852b138a 0xb401e8c9b097a 0xdfc008408b8116) (w 0x274c0c785cd0cb2 0x74c0e884bd0b4e 0x301a1bfc02d0766 0x25821d9c5cd082e))) (q (q (w 0x441ab8ba30a4a 0xece13586590766 0x12ba20bc5291939 0xa64275452593b2) (w 0x12f42d38a4b070a 0x18d462f8a1f089a 0xb419584a70116 0x26541cd84168533)) (q (w 0x168c2e981d703a6 0x28c01685a70532 0x18d462f826b097a 0x75e19584a70116) (w 0xe7c4ca83851355 0x1c1c1d981d70746 0x22c25e85a714fe 0x326c42441d7888e)))) (q (q (q (w 0x16f4427426b911a 0xa660988c9b141a 0x7521d1cc9b0079 0x1edc11482990d7e) (w 0x2e8c0b1850b0746 0x25b41358a4b0f12 0x113407e844706ba 0xf425e808b03ae)) (q (w 0x209c2b4408b805a 0x3f611483e112ee 0x2e407e81370efd 0x1dfc19583890412) (w 0x14ac41f80b901fa 0x76c18e855283af 0x13ac1c9818b07d2 0x2e407e877f03ae))) (q (q (w 0x142c2238361107e 0x2e8c6088163004e 0x14ac2d3835d12da 0x12f404580130146) (w 0x1dfa07ec02d007a 0x30440f48685143a 0xf5418d81db14f6 0x2e4190855316ea)) (q (w 0x4c25e8361107e 0xecc223802d007a 0x22c05180fd0e0e 0x342207ec4bd14fe) (w 0x22c07e82ad12ce 0x22c01680130df2 0x180a07ec44d0bd2 0xb404580fd18d2)))))) (q (q (q (q (q (w 0x2e446f408b8bd2 0x2dac192881681fb 0x201407e86f711c2 0xf40098815089a) (w 0x12f4051852b005a 0x22e04585e91522 0x22e04583110bd1 0x142c051c5851705)) (q (w 0x195c3b084c504ea 0xcb438089650296 0xb7405c84050842 0x300c0f98ce283af) (w 0x169c27283851746 0x113c4354299897a 0xe2c10487808637 0xedc506812b025a))) (q (q (w 0x327420b850b03ee 0xf425e84e303a2 0x202443387bb0452 0x82618d886d0b7a) (w 0x63c42084250b45 0x105c1a881d303ae 0x62c14b839b1356 0x2cd410484eb132a)) (q (w 0xa6422788090c6a 0xc6c25e85a7099a 0x62e016803d0622 0xd7c4db837f0e0d) (w 0x12f41a881d71082 0xc44404802d007a 0x26a4601418f8636 0xb425e8bab031e)))) (q (q (q (w 0x242268418831f 0x7cc0b3839f03aa 0x12f45d18c031356 0x63c1c286bf005a) (w 0x113c25e818b1702 0x262f4808b088e 0x240c5c44f10a1 0x2142004c08b088e)) (q (w 0x4c0c5418f8002 0x22c01684470012 0xb430140098bd2 0x8264828b8283ab) (w 0xa5e5d1851919c5 0x174414cc45d180d 0x21040eb8850863b 0x11342278809097a))) (q (q (w 0xc6c14b83510622 0x111c016803d03aa 0x2604585e90012 0xab46488571030d) (w 0x302a004c5e90012 0x19041d2402d93d2 0x18643a8408b8c8e 0x30ac07489fa830f)) (q (w 0x9d20eac46f0b7a 0xb742c585830412 0x28e051827483af 0x142419985a9039d) (w 0x195c48d86d10ec6 0xb7409886b712a6 0xa5e19485088413 0x29621afc2690a11))))) (q (q (q (q (w 0x3f405c86f70ab2 0x201a07ec5bd080a 0x11bc64d80b9144a 0xdfe3b28b6a86c3) (w 0x2e440b880711be 0x122c60f439b9936 0x28ac0ea439f88fe 0x10141b0839b053e)) (q (w 0x17e4218846f0172 0x1f0449888a283ab 0x46b5803886c3 0xece4598a188747) (w 0x101421084390ded 0x21b44df85e6876f 0x2442f8405089e 0x10962d3890c8833))) (q (q (w 0x23aa22ec0d71229 0x9941a382450ab6 0xbdc5f482570b3e 0x109420285a7015e) (w 0x2894004813d01ae 0x26fc22e8d610f16 0xac450f862f10da 0x106440b8425111e)) (q (w 0xd1e004885f01ae 0xf442f83a3141d 0xe21a3c009068e 0xd1a20cc00111be) (w 0x13121a3c9c5088e 0x2c74605445d8ade 0x3c425e8cd2899b 0x35ac01e82b30f26)))) (q (q (q (w 0x2447780010072 0xb7427c4553868e 0x1e222acc13109f3 0x15be2188569889a) (w 0x36c00485530ab2 0x4c4197455984de 0x35c5e1867d0dae 0xfdc07845718012)) (q (w 0x3c642488450a12 0x19b428481750d4d 0x334a0bac131051a 0x31c69382850b3e) (w 0xb4c16b80f10566 0x4c4146866d0ae2 0x19fc39082b30f26 0x2f0c33b890f0832))) (q (q (w 0x1eaa078c00901ae 0x3c416f8a5b044a 0x2f0c33b890f0832 0x1e4c098800901ae) (w 0x147c42440f18566 0x1e4c0988009089a 0xfde01e82d78566 0x246c28482470651)) (q (w 0x1b5c0ef80171166 0x894199895b0d9e 0x19b40e482df07ee 0x4c400480d7051a) (w 0x19b40ef84f6802f 0x15a0e4c131051a 0xa3433680851072 0x19fc07b84a511ee))))))) (q (q (q (q (q (q (w 0x1c5445987210d8a 0x35c09884f302ea 0x113468d884480af 0x66400b80570012) (w 0xf407882d70012 0x5c690856e802f 0xd1c2a98559007a 0x200200bc347030e)) (q (w 0x277c30b4057845a 0x61e16d877881e3 0x66a0c7c18f1081 0x1dc4451419b84b2) (w 0x276a0cdc2dd0336 0x9cc146866d05c2 0x188c47a801283bf 0xeec60140138b4e))) (q (q (w 0xb5e0ec8346848f 0x26d21ddc4bd0959 0x1b3a1fbcb5b001e 0xca440f840d0766) (w 0x19b40ba850905be 0x35c09884f3051a 0x2f0a1d9c04f00a6 0x1c5433f88b313c6)) (q (w 0xa3433683b30e42 0x1c840ba43b381ae 0x3dc052867f05be 0x29609884f30766) (w 0x19d43628a4703c5 0x140c38686cf0eb2 0x3de20280d71776 0x29020bac00b0699)))) (q (q (q (w 0x4c40a441e38c42 0x11e41fb414981ae 0xfda1d9c4811a2a 0x2b7c63f43f78022) (w 0xa546108bba881b 0x1dc43b586c51336 0x11e600480d70bfa 0x17f423c820d0ee1)) (q (w 0x91a106c00901ae 0x89c3c04247897a 0xe3c29481ed0122 0x300c12381f7071a) (w 0x2406b84bd098a 0x83223cc44f0f76 0x114510420d8b7a 0x300c23c8385133a))) (q (q (w 0xf41468ac302c2 0xd1c2a58009097a 0x11e601c852b041a 0x3da0d8c1b10079) (w 0x1eec23c88ff06ca 0xe400488630362 0x1a8207bc44f1082 0x23fc273836502d2)) (q (w 0x31641a3820d0a56 0x21440c7803901ee 0x169c22788411012 0x3de22384bd0012) (w 0x20f451680bb18d5 0x1b1433f8b1b06fa 0x836146866d0db2 0x3da23cc5a712d1))))) (q (q (q (q (w 0xb4c4a340f7889a 0x1c1428588bd0bb6 0xe1438384371746 0x16d44ce80e706ca) (w 0xac414684bd0362 0x101400480d7084a 0xf430983470b7a 0x63c07b884100de)) (q (w 0x16ca037c431089a 0xd441db8437815e 0x138c5ba80430726 0x6c41e888a90322) (w 0x1094158828d097a 0x240c788410c26 0x169c07b8431089a 0x2142021c06f007a))) (q (q (w 0xac45518043088e 0x2eca021c03d01ee 0x10c25e815d08ba 0x1be2d3803d12d2) (w 0x20fa07bc00f02e9 0x2134223817584a6 0x1e4c5d68347089a 0xf400485a70566)) (q (w 0x1df410a883a8323 0x14f430a80850226 0x240218253068e 0x44a042c447107e) (w 0x2429e89dd042a 0xb4c59b41138086 0x329431d846506ca 0xffc089834703c6)))) (q (q (q (w 0x213463382270efa 0x111c41f80d7010a 0x4c400485a70f6e 0x23bc3d581910086) (w 0x24e2042c44d014e 0x2ecc30383390a82 0x1be4417861f097a 0x214021803d0002)) (q (w 0xb7c10687708227 0xd1c2de898b0bfa 0x1bc62c852b0f72 0x2423784bd1766) (w 0x106c089879d0262 0x215437c8043010a 0x346c004406f888e 0x21420d81130f3a))) (q (q (w 0xb5a037c06f0086 0x2044223880704a6 0x106c089879d00de 0x1be00480a7010a) (w 0x155c01e854b0209 0x1c14487806f0baa 0x10c00480d7114a 0x2161a380431766)) (q (w 0x23bc3db88450149 0x35c021806f010a 0xf41a386130012 0x6c40048253089a) (w 0x17540d840858baa 0x28b405d8344814b 0x1b4c45e89cd0d12 0x4160988c0b0da2)))))) (q (q (q (q (q (w 0xf7c28688250e35 0x27e4403411395be 0x1c5c1bf83470c26 0x2ecc295803d121e) (w 0x64604284470086 0x4c411481130209 0xd4421b8422820b 0x251c38384291356)) (q (w 0x41440382b105ee 0x111c07387b90322 0x17540378557007a 0x2ecc29584bd0012) (w 0x2143cc8043014a 0x44e22387b8820b 0x24069816f0529 0x1af404280a50226))) (q (q (w 0x2cc05b87dc82df 0x85c17141918f5a 0x6a20d8c6cb0d4a 0x12ac0b582190abe) (w 0x19240678bc315ca 0x78e146866d0362 0x2c440ed854b068d 0x8a106c52b057e)) (q (w 0x197c03381e300a6 0x52c1cb8d610362 0x58410681b11326 0x143c5d184c506a2) (w 0x1d8465185dd0a16 0x5bc0c886fd12ca 0x19dc34a87170ed2 0xf4146866d0da2)))) (q (q (q (w 0x2ecc25e800900de 0x29408987990086 0x16fc2038397010a 0x2e946514023820a) (w 0x8c48788bd1506 0xbd2011c043020a 0x6c2033c28d0066 0xa343368507126a)) (q (w 0x5be1c28a20820b 0x41415f81db0422 0x102405b80671326 0x58420e84230b16) (w 0x143c5d184c506a2 0xa3433685a70a16 0x2ecc25e8009007a 0x2e9c48781130f32))) (q (q (w 0x10c0378085014a 0xef44d783a480cf 0x76c019816503ee 0x300c5d189ab05e2) (w 0x2dc1a8854b1332 0x10741a380af0166 0x17642c185bd0f5a 0x22f45d382d300ce)) (q (w 0x17542ab803d121e 0x10c5d984bd00de 0xf6c6a68023072a 0x8e021806f0046) (w 0x19e2268447107d 0x214033846f0045 0x14ac55c40238086 0x4c40898bb30452))))) (q (q (q (q (w 0xf4223877b100e 0x106c3ce80010b4e 0x216021806f0046 0x1dfc04280631a31) (w 0x16dc30683470266 0xf43bd880700de 0x106c3ce80010b4e 0x29602184470046)) (q (w 0x76c1fb82650639 0x12b432c854b01c6 0x12f45d983471892 0x1e740528479010a) (w 0x155c021803d0836 0xf2042c02300de 0x1db41a380a5918e 0x23ba071c023010a))) (q (q (w 0x1db407181490026 0x10c004808500ce 0xac429a40138046 0x1c5422f4085807a) (w 0x23bc46a813116c6 0x38e06b8001066a 0x2ecc403852b0e15 0x240718113088e)) (q (w 0xc24042804300de 0x11343ce406f807a 0x171c2e28cee810b 0x21403783470c1a) (w 0x10c011801308ca 0xea415b4013807a 0x9bc004828d12ce 0xfda011c3470026)))) (q (q (q (w 0x31b416986c908fe 0x4c12c85a71342 0xfda021c60d0012 0x183436485f308b6) (w 0x152402189c30b8e 0x201c5d981310a96 0x155c009826f01b6 0x19c01185eb088e)) (q (w 0xd1c009826f01b6 0x1d3c1c48b3c8047 0x10e2e388fd1516 0x10c22d835511b9) (w 0x1e5415b844718fa 0x29c37c882f0a7a 0x2414685a70046 0x4c13780db089a))) (q (q (w 0x62a011c3470c1a 0x10e009826f01b6 0x5ba011c023088e 0x14544a08ba30366) (w 0x4c137882f0c06 0x8c2fc83d280df 0x111c03780431766 0x38e4fb86ae80df)) (q (w 0x243c3b8892b0841 0xd444e086bd0d8a 0x38c537814b1806 0x1bc1b88a2102d2) (w 0x2e412c8bb30a56 0x36c004802300ce 0x4c13784470086 0x11fc24583f68047)))))))) (q (q (q (q (q (q (q (w 0x1be16a8a008087 0x41623d848507ed 0x1aba0a4cc9b107d 0x11d43bf416f8872) (w 0x1c5c5248d610296 0x243c05382b50cae 0x2e43d688070e02 0x20fc3dc846f1936)) (q (w 0x1134227800910a2 0x4c0118085088e 0x266c08182928323 0x2dac3b8876b0d8a) (w 0x1edc5d980170a56 0x113c00982591082 0x35c0118085089a 0x4c0048d370012))) (q (q (w 0x24a40ac88ea802f 0x2e425e8583100e 0x1ee40c8846f1936 0x4c00b8851107e) (w 0x214223844d089e 0x2ac08740178046 0x4e44948c11067a 0xa342d383470b7a)) (q (w 0x11bc00b819904de 0xb1c16984bd0172 0x113c4288c9b100e 0x240098023010a) (w 0xc64223844d107e 0x214441f8c9b100e 0x214223844d089e 0x4a055c0130046)))) (q (q (q (w 0x2ac00b8009172e 0x43e53680948207 0x2f0c3be812b11de 0x1b0c33e852701e6) (w 0x2d840b480450526 0xe341c2838f1442 0x4c12c828d0b4e 0x2ac06b80170332)) (q (w 0x12f422788410012 0x9da0c8c44d0206 0x644601814b02de 0x2ac00982590b4e) (w 0xa4a0b7c4bd0012 0x964362865703be 0x1c57d8b608323 0x9bc14685a702ce))) (q (q (w 0x64438684bd0332 0x5bc05880b50296 0x35c2268103108a 0x8c04280170156) (w 0x45a0d8c0090026 0x3406f826d0532 0xe143d38b610b9a 0xd1c5d1865906ae)) (q (w 0x2dac0e981f303de 0x30440c887710362 0x9bc14685a70296 0x6640118085088e) (w 0x2405580d7002e 0x2ecc29584bd108a 0x1134081844f1082 0x5bc05a80b1015e))))) (q (q (q (q (w 0x28bc04840df8026 0xd1c0ec841703ee 0x1dc42938b6b0efa 0xa4c36186c50cfa) (w 0x28845b08169008a 0x13141c68385071e 0x14ac06f8c03048e 0x40c4208bb3097a)) (q (w 0x5c0cc80ab01ae 0x964137828d0b4e 0x113422780090026 0x2b8a004c023010a) (w 0x226c6b040138f2e 0x26c4584017978a 0x72440f402385ba 0x182c2a8404585ba))) (q (q (w 0x246159803c810b 0x159c2b683ad0ddd 0x2ae12c8a008137 0x27e45988e1013d) (w 0x11bc202894f188d 0x141448140df8b7a 0x1372081c52d07da 0xbdc01e411782e2)) (q (w 0x6462ab80a682df 0x1eda0d8c2b10079 0x1ef4089844d01be 0x1f0c22787bb0012) (w 0x43db41b38322 0x6cc3e38113089a 0x186441641138e5a 0x72636289c08367)))) (q (q (q (w 0x14c20ecc71d0079 0x28ca0efc17702f2 0x31c01e41e38a56 0x7de2a2857a818f) (w 0x35c3d785ab11a5 0x1b5c3e0420d819a 0x8345c542178cfa 0x44c3d88131149a)) (q (w 0x1edc3e3846f080a 0x83622387b9089a 0x44c3d882230831 0x1edc10680af0f72) (w 0x44e3e38447089a 0x8361ef850d117d 0x3e2111c2670079 0x26ca113c131042e))) (q (q (w 0xf2123c5bf08d2 0x55401e42678602 0x9b6141803c82ab 0xf2141c2870079) (w 0xa9c01e4285850a 0xa26144803c850f 0x32a145c28b0079 0x30c01e40cb84de)) (q (w 0x2f605e803c8187 0xf2060c0c10079 0x6dc01e4295855e 0x98e131803c836f) (w 0xf213dc27b0079 0xbbc01e426584ca 0x5760ae803c8533 0xf20b0c1610079)))))) (q (q (q (q (q (w 0x9bc15e416582ca 0xabe13782b8854f 0x59a158c26f056d 0xa0401e416784de) (w 0xace182803c8503 0xf215bc9510079 0x9bc05442b994ba 0xaf6167803c8153)) (q (w 0xf215fcaa90079 0x2abc01e42cf8606 0xb7e558803c85af 0xf2056c0ad0079) (w 0x29a401e42e395e6 0xbc6550803c85df 0xf217acbe90079 0x23d401e42f793e2))) (q (q (w 0xc0e3cd803c8603 0xf2182c26f1859 0x9bc5ea43098c96 0xcd64dc803c863b) (w 0xf219ccb410079 0x9bc017433d8f4a 0x326064803c805f 0x33421a3c6130079)) (q (w 0xba401e437184de 0xdfe4a3803c85d3 0xf21c4ccd70079 0x348401e43979a32) (w 0xede260803c875b 0xf21e8c8290079 0x9bc06d40e781ce 0xbe617c803c81b7)))) (q (q (q (w 0xf20cac26f0329 0x252401e426f8bc6 0xb36166803c87a7 0xf2203cb9b0079) (w 0x1b6c01e43498692 0x10665d4803c882f 0xf220ecb510079 0x181c01e44258b66)) (q (w 0x6c00c86b0807b 0x212c00488428853 0x8e452a803a886f 0x8e606988888077) (w 0x3c221cc4bd12d9 0xd5c1e041ff83fe 0x160c1d843c180da 0x107c21184091332))) (q (q (w 0x6c4458864e8763 0x121c1fb445b8656 0x3184264445d88fa 0xa4c217844088bf) (w 0x161c26d444184b2 0xea61d4885e88eb 0x6c4195893b0c9d 0x2aaa23cc2b50f72)) (q (w 0x2a64220447b9a1a 0x2a4c23a841e8883 0x110435e86c1121e 0xea442c84f10a5a) (w 0x79423c814b1322 0x20fc22d80b91492 0x207442a84650912 0xcac32781710362))))) (q (q (q (q (w 0x2442982b50f72 0x2c44363444185fe 0x1b143b8827504ee 0x7ec2ea825910aa) (w 0x11ec42c852d0ad6 0x188c195864f0362 0x23c442f800910a6 0xc41f445b85fe)) (q (w 0x270422d80af0172 0x193c0b881b10882 0x214c15a87b90656 0x280a001c6230012) (w 0x19a220c1b10172 0x14b426d85870842 0x214c182885909e2 0x243c1a887b90012))) (q (q (w 0x116e3608a930d7a 0x11942448423107d 0x5c40d883a908b6 0xad43dc832b0c9e) (w 0x11041a8800910a6 0x6c44e086bd121e 0x1ee4195864f02e2 0xea60048853056a)) (q (w 0xea435e89530005 0x193c0b881b11382 0x214c15a87b90656 0x38c0d840038012) (w 0x214c15a87b902e2 0x38e195864f0012 0x22f433e82390761 0x270435e86c3121e)))) (q (q (q (w 0x53c227885108de 0x113441f80b91492 0x1ee4004885302e2 0xc42e80e3056a) (w 0xe195864f0362 0x1caa071c0b50595 0x5c439542398b7a 0x67e0cf89c08597)) (q (w 0x24da1d4ca3510b1 0x40a1d8c177043a 0x2e463681ad05aa 0x214409880671062) (w 0x96440e8855089e 0x10dc00088528207 0x110602f808e835b 0x116e13282990511))) (q (q (w 0x33f223ac2df098d 0x1e1a23cc3d907c2 0x4e41f0847914da 0x1216238820c8903) (w 0x28e4a988bd0145 0x295a11dc23b1021 0x2d40748a2318c6 0xe6000803881d3)) (q (w 0x2b6a252c5950505 0x74e0e98787082a 0x10564a9890f1101 0x13ba255c15d0995) (w 0x2bc25244ad8c4e 0x201c00183a8894b 0x130610c8cf68753 0xc741a683e70a85))))))) (q (q (q (q (q (q (w 0xd361ad841101ee 0x9e44de80af0555 0x104420780f68557 0x128e06b84a281ef) (w 0x132628c81610995 0x23021a6c40f0699 0x78e2de890103c6 0x136e1ad84c919c5)) (q (w 0x94c26ec30f1125 0x13be475881289c7 0x1fec1ad84c909c5 0x136c21f844d10b6) (w 0x5c458c887489b7 0xa042fa44e382d2 0x165c2ce8489179a 0x224428a8ca70986))) (q (q (w 0xa06226835b09b6 0x332226dc1310a49 0x13de28581310eb6 0xd6c265851909de) (w 0x2244232844910d2 0x13be140844d0912 0x115c1288ad902cd 0x2ce4095812f0f0e)) (q (w 0x16f44e484578e9a 0x4bc04987868a07 0x7c40f183d50256 0x1d3428181e918de) (w 0x224c23e84871672 0x1124434831908ca 0x113424488910502 0xb7426d409389de)))) (q (q (q (w 0x13bc0a5809311de 0x106c23284891122 0xa04226844910d2 0x78e16e85248127) (w 0x12c44c283dd1475 0x1adc32b891b0ec6 0xcca0e3c1c7088a 0x246c36884b1039a)) (q (w 0xe0a0e6c6b712a6 0x15dc1948435009a 0x9cc13c858b016a 0x162416e8399039a) (w 0x27cc25841cd8262 0xb740e381cd07ba 0x1c6407b41c78262 0x24c1ad8bcd18c2))) (q (q (w 0x7a605f8aec839b 0x7a45e6841115d9 0x11c40e3878703d3 0x20cc2ab81e308d2) (w 0x24c21f885b10fe 0x112422688690262 0x71e20d88ef0502 0x2bc13c89b10d6d)) (q (w 0xb741ec83e7039a 0x21a420d88ef0262 0x78e140844d0892 0xaac2c2859d1409) (w 0xd6c4a988bd04e6 0x8540e341f18502 0x78c0f886d10666 0x23bc098828105ba))))) (q (q (q (q (w 0x112422688690836 0x254c44c86ec838f 0x145426186910b2e 0x23bc09881c71122) (w 0x1124434841b06b6 0x52c0498281089a 0x7c63138d0e83c7 0x96413b83170d5d)) (q (w 0x2f340578c170ff6 0x10fc42d82d1069a 0xa0422680930296 0x9340af835b10fa) (w 0x1e84632427783c6 0xaa61548199106a 0x127415482530ff5 0x93413b861d1126))) (q (q (w 0x224421f885b02be 0xd6c04981e303e2 0x50c64b4277889a 0x21d418887fb04b2) (w 0x2f3405781670a7e 0x24c13b87c5063a 0xa040a581e306b6 0x16243044143889a)) (q (w 0x1c3422b8a570cfe 0x140c219846908e2 0xe4c1b2830d1126 0x103c38c83c307ce) (w 0x2f3463081cd0806 0x540158163004e 0x224413b87c50286 0xd6c0a581e303e2)))) (q (q (q (w 0x1124434887f1066 0xa0421f844d10b6 0x9440f4402b8126 0x21a4097878707fe) (w 0x50e0498449089a 0x21d442d819705f9 0x10fc0a187c5015e 0x3184265851911a2)) (q (w 0x24c1ad802b131e 0x9a41cc4163889a 0x11c410b8705112e 0xb7405181d708d2) (w 0x58c477813109ee 0x21fc419841b0f8a 0x10fc42d844910d2 0x224446888750502))) (q (q (w 0x132c285844d194e 0xac4c78c61015e 0x15da0b1c09306b6 0x3cc1cc81978032) (w 0x85c3828897044e 0x28c0eb846908e2 0x23bc0e384f705ba 0x21a443f88330836)) (q (w 0xa0421f885b0892 0x329c44888d110ea 0x2bc265850b089a 0xd6c015898f18c2) (w 0x146460b40a38126 0x71e1ad802b0996 0x6f407981690e21 0x96424e80c50f42)))))) (q (q (q (q (q (w 0x9340e387fb01ae 0x10fc42d82810146 0x263c63080af089a 0x664049835b0056) (w 0x50c409402b82c6 0x1124434802b0262 0x4c43aa402b889a 0x238454340939026)) (q (w 0x74c47540a39166 0x24c095807700b6 0x1de3aa812f0f0e 0x1dc38380690115) (w 0x24c095802b1116 0x1a63aa812f0f0e 0x11741f48a6d15d9 0x1e1c049802b00d2))) (q (q (w 0x43a034c755025e 0x1fc1f480930256 0xac034849d08ba 0x1de3aa812f0f0e) (w 0x1fc03b803b01d9 0x2fc24e845d07d2 0x1d54097878700d2 0x1a6015812b0126)) (q (w 0x1fec359811b09b9 0x12f443a84d700fe 0x12241c8885b1356 0xec21f845d090e) (w 0x1e7c38380bf093a 0xd6c041805f00b6 0x2d5a01dc02b1116 0x2bc224886907c2)))) (q (q (q (w 0xf84481889280ef 0xf5c434852b0632 0x153a041c88b0892 0x25d2049c87509e2) (w 0x12c4390867f0a4e 0x20c249886907c2 0x1c04083730f42 0x24a040c88b001a)) (q (w 0x9c3e288d10456 0x222c1f0806900c2 0x2fec3fd40838056 0x19fc041883509ae) (w 0x224c1f084b10e42 0x12c034802b1116 0xc6421f885b0f0e 0xac040844910d2))) (q (q (w 0x216c01d878700d2 0x5ba040c391087e 0x20d408c805d032a 0x263c2618027077e) (w 0xd6c5e68c6101ee 0xac040845d093a 0x222c01d878700ee 0xee02580690056)) (q (w 0x1fec06b8171169d 0x1e1415384f10542 0xfc02e80410f42 0x12c445800d00b6) (w 0x114600400d9026 0x1e7a01fc81310fe 0x2cfc449803f123a 0x1194244889105ba))))) (q (q (q (q (w 0x3441a403f9026 0xfc24e8c61018a 0x10fc224885b10d2 0x1a4015888b06b6) (w 0x12f443a859f0b22 0x121c24489aa801b 0x59c0cc87a1093a 0x263c261802703e6)) (q (w 0x36015835b001a 0xd6c2558c05036d 0x301417140278056 0x3fc184403f897e) (w 0x132c0a589d5019a 0x1f1411484f1007e 0x26ac25e8875004e 0x127411184870912))) (q (q (w 0x1a4015888b06b6 0x3406388130096 0x35c67187fa808b 0x132c0a5816113aa) (w 0x1f1401f822909e2 0x167c25e802710ea 0xd6c24384891356 0x12c034802b1116)) (q (w 0x31c21f885b1026 0x13c43a14027801a 0x1e84275878710ea 0x16c020814b0a16) (w 0x263c26180e70b26 0x9c6308bcd059a 0x11241c58869008a 0x34063888b06b6)))) (q (q (q (w 0x4e401d400d8056 0x584187400d801a 0x31c0b7828b004f 0x2f341de82f88077) (w 0xac20883d30182 0x56c1db89aa807f 0x130c01f883506f2 0x341ad84bd01ce)) (q (w 0xec449403f8056 0x1f1401f88750236 0xa8c3fd800d05d2 0x216a01dc02b1116) (w 0xee01d803f887e 0x1c341698beb0f89 0x10745dd828502ba 0x7642d08403084e))) (q (q (w 0x204c015888b00d2 0x11621f885b0076 0x1143fd896f03b1 0x1161b280470092) (w 0xce463084110599 0xac1ad80450192 0xb3c0c68752808b 0x26ac1fb850b197a)) (q (w 0xe4c0ad84c307b2 0x1b543a2800d06b6 0xac4458069103e 0x1f14169803b1026) (w 0x1064142815d106a 0x10442078427083a 0x1142c985a10b3a 0xb4c54d404583b2))))))))) (q (q (q (q (q (q (q (q (w 0x45a023c263050a 0xa140a5825718aa 0x5c430882d30516 0x4141c3404981ae) (w 0x224c25e8bd10986 0x1fec0248b6310ea 0x1194034835b008e 0xec4098229008a)) (q (w 0x1124434802b1116 0x26b201dc03f018e 0x1f142558397077a 0xac1ad80450076) (w 0x10b4144403b801a 0x11e1de8c05008b 0x11c022c5ed0089 0x574255898f0b3e))) (q (q (w 0xa22023c02b06b6 0xac0228c05018e 0x12242944045877a 0xef4015804502c2) (w 0x167c13d898e808b 0x1e1c1f4845c8093 0x12cc390869b0e12 0x21d4278846507b2)) (q (w 0x1c1a03bc88b10d2 0x1fec22e837309ae 0x1dc1c983650b9e 0x21d421f84f110b6) (w 0x132c25e814b02ca 0xd6c02480450986 0x34034802b1116 0x11c3e284490076)))) (q (q (q (w 0x11e2968c30808b 0x1b5c3e28a071025 0x163411040498cfa 0x2e840d481ab04be) (w 0x35c0b8814b0526 0x5bc3fd82890682 0x22d434c8049041e 0x21fc41986750cf6)) (q (w 0x1263e2887509e2 0x23dc002826113a1 0x1fec06b817101e6 0x100c419841b041e) (w 0x584671400582fe 0x12400282bb0512 0x2f343e288750b42 0x11421f885b018e))) (q (q (w 0xec015888b00d2 0xd7c00e89e080ef 0x1b5c45986971236 0x207c44886cf0da6) (w 0x8a403b82d30566 0x1240bf80051026 0x20cc20d887509e2 0x216c01d806910fe)) (q (w 0x1684015888b087e 0x1f1402280c7179a 0x56c1e580f6800b 0xb341bc8c930726) (w 0x10442c9802b06b6 0x140ae898e803b 0x31c5e68c61003a 0x1d54022800d06b6))))) (q (q (q (q (w 0x1fec06b8b8e800b 0x170200ec8910626 0x2a6c4d98247043a 0x20cc00e88130c8a) (w 0x222c448820d10fe 0x216c03487550056 0xac22e83c3087e 0x5fc1b6401d88ca)) (q (w 0xc64409403b84d2 0x224400e82dd008b 0x11c43a401d800a 0x222c1ad89ab097a) (w 0x1194448875500d2 0x121c015801d1126 0x1e1c173808a803b 0x1de01d85088093))) (q (q (w 0x1c34459867f0e2a 0x2f343e284030866 0x127438380c506c6 0x26ac0ad836506f2) (w 0x21fc419835b097a 0xac445800d00d2 0x10fc42d80051122 0x21c2040c755003a)) (q (w 0x1c52041c03b119e 0x20c284839919da 0x11a40628bcd0806 0x1a443f883308e2) (w 0x216c015888b1122 0x21d43aa801d087e 0x5400287c50102 0xb842608c6a8107)))) (q (q (q (w 0x26f43a2817f088a 0x1c5c38d867f0cae 0x13c4284881b0e42 0x1a640b9408b8b12) (w 0x24e01d83290cf6 0x1c2416982dd0091 0x1c8438b869b137a 0x5404180930a12)) (q (w 0x13c443f8833000e 0x21d4015888b0f8a 0x22443aa85890102 0x1400e843f10b6) (w 0x3004449400780d2 0x11a45dc804701ae 0x216c3aa889100d2 0x21d4015888b087e))) (q (q (w 0x153404540158102 0x21fc419889d0076 0x10fc42d889100d2 0x222c3e280050eaa) (w 0x5404088750056 0xb8410c86a6808f 0x1a6413c81af088a 0x19ec05a805312a6)) (q (w 0x162401d83290cee 0x1c9c3b384328093 0x20e29783671166 0x12428483990e2a) (w 0x11c424e87070066 0x20cc0038015008e 0x1d54448806910fe 0x1400e843f10b6)))))) (q (q (q (q (q (w 0xac44587c509e2 0x68a003c08110ea 0x14342ef8a6504e2 0x5640d839908e2) (w 0x1c0c161868301f5 0x11a42df84590bba 0xec04180150816 0x19fc45e88b302fe)) (q (w 0x13c439087170e2a 0x2bc22f4015829e 0x96c2d482750a16 0x125c2c38434808f) (w 0xb64023404989e2 0x22cc39380490d4e 0x19dc33a8953117a 0x54284803b0aee))) (q (q (w 0x1c0a5814d029e 0x21fc419835b0f8a 0x222c448800500d2 0x20443a87550056) (w 0x1e00e843f10b6 0xc443fd80d71171 0x254c45e88871026 0x216c002889100d2)) (q (w 0xd6c63080af087e 0x65c2844015803a 0x19dc38b80f901e6 0x1a443f8833002a) (w 0x216c015888b1122 0x31840578755087e 0x741ad814b131e 0x1c69f88e6802b)))) (q (q (q (w 0x9cc2c28a0a800f 0xc4440982dd0412 0x21fc41980070a16 0x543aa802b1116) (w 0x1e03480051122 0x19f448d88f7052d 0xec36188da8077 0x249a023c0d70b12)) (q (w 0xa4c5e686bd015e 0x11c54b81790806 0x1c3fd825901ae 0x20cc015888b002a) (w 0x14448806910fe 0x216c04088750eaa 0xea003c01d087e 0x1a3a00ac9cf0dce))) (q (q (w 0xf643d9401d816a 0x1a400e83650c4a 0x143aa80b5001a 0xc9431b856a803b) (w 0x35c3fd83210622 0x1d54253802b003a 0x1e3a00ec0070912 0x7401f403b864e)) (q (w 0x1dbc6208476803b 0x2e2c38a89cf18c6 0x262429680a3086a 0x11e1f483f6807f) (w 0x8543c3852115da 0xcbc6058c4f1132 0xac445875500d2 0x1c244849d1026))))) (q (q (q (q (w 0x1c1e486cf0b8e 0x1fec0e88ce28093 0x224c31b81930ad6 0xac3aa84a70092) (w 0x10fc42d80db10ea 0x1260038489000a 0x191c383807b0901 0x1dcc0a0845307ee)) (q (w 0x12c43c383db028a 0x127417f84af17fa 0x106c38a80490912 0x34034887f1066) (w 0xac44587550baa 0x2e344494049800e 0x206470888b1762 0x202041c52d0145))) (q (q (w 0x1406d88750056 0x12421f885b000e 0x1240418d3a8117 0x216c00380db10ea) (w 0xac4458005087e 0x12445a88db0ff6 0x216c6ab8093800a 0x13a436b40a3887e)) (q (w 0x2fe29685e51882 0x15dc32480a31126 0x204c04980d501a2 0x20cc02488e10116) (w 0x1d5400e806910fe 0x36c43a802b1116 0x1c002843f10b6 0x10fc6ab885a8093)))) (q (q (q (w 0x3cc20183c68117 0x1c8433f808b086a 0x1a443f881b0962 0x1c0c194802b1116) (w 0x21d43738833003a 0x10fc42d800701b6 0x47a045c0050eaa 0x2fc449808b1aae)) (q (w 0x222c034887f1026 0x192419488e10056 0x1b9c419801d0e06 0x1406d88751166) (w 0x1d5421f885b000e 0x36c43a802b0102 0x10fc42d8007000a 0x11dc22983f6800b))) (q (q (w 0x1754015841b0ee6 0xf641ed8625079a 0x318c5fe84b10f0e 0x1240028715095e) (w 0x1a40068755000e 0xac445883310fe 0x360748274800b 0x9f200ec1610511)) (q (w 0x11343e240498c3e 0x1f140898cb880d3 0x79c2b340818baa 0x22e16d822504e6) (w 0xe43dc84470f89 0x1a603487b70102 0x161416988af0565 0x1362040c5fb1302))))))) (q (q (q (q (q (q (w 0x17f433485810dc2 0x2c2426240939622 0x2fe1788ce28147 0x270a060ca3d0511) (w 0xfcc28d895503ee 0x326249821e818b 0x36e2a686490db9 0x18f2074c38900d1)) (q (w 0x1fb207bc0cf01a6 0x442f40fb96b2 0x195c2484105909e 0x4c39080f781ee) (w 0x2e4146866d0966 0x43e2c58a9e8027 0x13c408b82c90d25 0x11942dd89c88227))) (q (q (w 0x216430f80491556 0x240d6814b0226 0x17c2089c1990262 0x145430f84c50b2e) (w 0x1cc208cc2b3022f 0x1fdc198827f01d6 0xb2416586cf0d26 0x216427882290a5a)) (q (w 0x47e0cc800910a6 0x45c23d89d7005d 0xb4c30f8009129a 0x14c24d402f8332) (w 0x12241824143816a 0x5160cc80b9107e 0x1b7c236835312b1 0x1b7412e809d0812)))) (q (q (q (w 0x126c027814301b6 0x3cc4a986d112ca 0x4c413c86b70cfa 0x214440e885500ce) (w 0x13e0a2802f089e 0x6940ce8b7f0ae9 0x10543f5838d0e52 0xd4421584b9107e)) (q (w 0x12426584c508ca 0x514027814b0a2a 0x187c0048853005e 0x66422788510262) (w 0x44a024c119005f 0xac181885f0566 0x1fbc0b8844f10a2 0x214c30f802f057a))) (q (q (w 0x1a2017c0490012 0xf14261404982ba 0x165c2e485cb17e2 0x2eb2027c5150c3e) (w 0x130c5c38591036a 0x187c1dc83b5194e 0x11fc59040db8a2a 0x13c46680db05e6)) (q (w 0xea401780690c3e 0x163c42b402f8aae 0xc17f86230b72 0x36e296870a809f) (w 0x24429896710be 0x201c017885900d2 0x36c0344113809e 0x13c403800910a6))))) (q (q (q (q (w 0x1b4208cc02f10b2 0xb4c232881f082a 0x1ba4306892f11c6 0x46442f80670172) (w 0x21640988113050e 0x1a40278807005e 0xac42dc41138316 0x47c42f860d127e)) (q (w 0x1a4004885302e2 0x201c01781130fde 0x47c42f80a5009e 0x201c08987ef02e2) (w 0x244298069009e 0x148c35d40a5805e 0x4c4306830f18da 0xc3f7880704b2))) (q (q (w 0xeb462f883f10a2 0x294226844f0b72 0x131a089c60d0b4a 0x5741cb82d7071e) (w 0x46615980a50122 0x214c0818c5f0fdd 0x7043bf41038012 0x4c41988c4f042a)) (q (w 0x1d240458092823f 0x23844a98d670e4e 0x47c36786d10db2 0x14b442a819f02d2) (w 0x285409882590762 0x214409881190a5a 0x13c40380a5089e 0x24429802f10b2)))) (q (q (q (w 0x40c2db811310be 0x217c08c804f100e 0xbc42c80a50226 0x56412081c28117) (w 0x24e156806319c6 0x1fbc0498c4f0efd 0x201c22788510116 0xbc42c80a5009e)) (q (w 0x19c4232809c805f 0x3e401a842902ae 0x254c48789cd110a 0x2e401786d10da6) (w 0x4c404587ef00ce 0x29440e844f10a2 0xbe08c804f100e 0xe2027c1c300d1))) (q (q (w 0x14425408b8aca 0x18bc30c886c8127 0x2960df8068813b 0xcba081c0c30511) (w 0x1e02089c37d196a 0x6e467141198262 0xf3c06382c4823f 0x2fc14384430f0e)) (q (w 0x338c0e88483025a 0x4840bd8114818f 0x1ac12481b91626 0x10041908ce30572) (w 0xa6c09441458f0e 0xa1c09681448253 0xe820a2c12b017e 0x424047845500be)))))) (q (q (q (q (q (w 0x1fc064812901fe 0xe7202fc3fd0926 0x44407f81230882 0x12dc03689c70692) (w 0x36402f83b307ee 0x514319812b07fa 0xc9406380bf050e 0x2fc14387870656)) (q (w 0xa1c0988869025a 0x12241cf405f817e 0x14540518912811f 0x28e387834f0e0e) (w 0x46205fc0091a5d 0x4f426840c7825a 0x42609b89c681b3 0x11ea088c9730071))) (q (q (w 0x4fc06441198c3e 0x48e5a980388193 0xe207ec0fd0071 0xf8402b41299a46) (w 0xb6098802c80af 0x1a2095c0b70851 0x904034413f847e 0x55e1218068828b)) (q (w 0x1a20aac15500d1 0x92c034415d8466 0x596126806882c7 0x1a20b9c2ad00d1) (w 0xa54034418b856a 0x6561278068831b 0x1a20cbc23700d1 0x18c034419d846a)))) (q (q (q (w 0x16602c806880c7 0x1a202ec05d00d1 0x604034419f9726 0x60e0c180688303) (w 0x1a20c4c18900d1 0x57c034415982b2 0x186030806882bf 0x1a20c2c18500d1)) (q (w 0x6ec03440918122 0x1a60de80688347 0xaea0b3c19902cd 0x66412a41a58332) (w 0x6ae0cc82ae8353 0xfa0ccc1990561 0xd2c272403f8072 0x1c4c1a787070a7a))) (q (q (w 0xe9405341b58b5a 0x1bc464d8c0e836f 0x16e20dcc0a3134a 0x1bca0ddc5ab02e6) (w 0x6de41a81b70372 0x2cfc05782d30509 0xa1c27687130222 0x28c23781b704c6)) (q (w 0x29c37981310e0e 0x446227873f074a 0x2eec57183ab0685 0x1c0438687210116) (w 0x34ac46480b3016e 0x35c5dc840509e6 0x13b4048808b8262 0x44439281930e26))))) (q (q (q (q (w 0x113c39f80a70de6 0x28c1d286eb067e 0x2439981b70e0e 0x1c8a051c83512be) (w 0x1c4a051c0a312f6 0x190c4b54111836a 0x2b3c1c2843c836b 0x132c26283570b22)) (q (w 0x6de265835d15de 0x6e643f800910dd 0x6f643f80a71019 0x65e0ab819703b5) (w 0xc20dfc7571285 0xbb2018c15f06ba 0x148447d41c18c1e 0x6760ce8b6e8387))) (q (q (w 0x28a0e3c2570521 0x2d920e6c06100ba 0x12419a41d18452 0x7661478b1c83af) (w 0x3541b48a8f10c9 0x76c0aa804e83c7 0x30fa0aac1810082 0x4405141818306)) (q (w 0x2582005c00b001e 0x55c2bf400f8f1a 0x5540d140118a32 0x1ac0a281f882ab) (w 0x564262415782b2 0x7cc02741838a46 0x73c1cc41e783da 0x1b403d83f6839f)))) (q (q (q (w 0x2a03dca51012a 0x31400541e980fe 0x316307835908c6 0xc8c005847f001d) (w 0x3e30783590382 0x3920abc52302ad 0xa2c2d0834906ee 0x167c06041c184da)) (q (w 0x30626584c506a2 0x243c45e8a5f0f59 0x1ec4bd41f188de 0x11a0f9c16315ae) (w 0x10e2023c1f307ea 0x326c3f841f382be 0x826132826c83ef 0x83602e80610221))) (q (q (w 0x4dc0358145012d 0x10e40c48110841f 0x60456141119232 0xf62d684bd007a) (w 0x3920c0cd610efd 0x1f72072c7071296 0x99c00e42178166 0x87e1a48416803b)) (q (w 0x88c00e422182de 0xde456183490146 0x16b427384eb0a96 0x80a112c4bd01ce) (w 0x7c453085df003e 0x2f0a00fc46f117a 0x19b43248993019e 0x1c40b340cf851a)))))))) (q (q (q (q (q (w 0x1840af804e83e3 0x1fa40f4809482bf 0x6560ca81e9826e 0x2fc2119c159009d) (w 0x1fc08f42358a8e 0x1ba08fc13707de 0x111c69d406f84b6 0x2ae41ed81ce846f)) (q (w 0x1bc27d81871206 0x119c2238833030f 0x8dc21887a908da 0x222a11bc1310172) (w 0x8de11b823f888e 0x1fea120c06b061d 0x28e404b4243888e 0x4dc1fa806d0db2))) (q (q (w 0x12c43cf87870e42 0xf0c1ed874d1abe 0x254c487812a848f 0xb40da86d10dfe) (w 0x1a8c52b81cf0bca 0x1bc23684670f46 0x91a0dac1310172 0x4c40da824788c6)) (q (w 0x90c336844710fe 0x119c0c34237846e 0x84682418788da 0x90e4a9880304f2) (w 0x1aaa0c3c0b9030d 0x240c1f68ab907ba 0x8de11b823e8497 0x146c2fa85970e31)))) (q (q (q (w 0x21fc4a283c30e9a 0x8fe16d82d31066 0x29e45bc81770675 0x10f41dd8ace849b) (w 0x21d41ba85990b62 0x1a74370836b049a 0x11b423384650862 0x93612c883310fe)) (q (w 0x2ae43b881fd0391 0x9340e4c53b0c02 0xb4c16d8463047e 0x31b403780cd01a6) (w 0x111c05c81311176 0x1194233846d046e 0x29e412541fd84b2 0x7f46048892847f))) (q (q (w 0x119411b84470ff6 0x92e2cd85f483fb 0x1e1c28a8157165d 0x1e7c0f48786849b) (w 0x93e1078ce283d3 0x12c41ee879f0f0e 0x90c37642558e42 0x11b423387a3196a)) (q (w 0xf74295890284af 0xcc410a822f0af2 0x1d3412a851b0db2 0x4c42ab84631672) (w 0x1ab400788930786 0x95c27d82db0cd2 0x3c449883310fe 0x1be09880b900de))))) (q (q (q (q (w 0x8be0fe8237088e 0x2ce410a821b03d1 0x252c28d807083d3 0x10841a8839306de) (w 0x4ac06e83450132 0x273407c804b006a 0x1b443698953121e 0x2ce40f48c0b005a)) (q (w 0x4c443f843108c6 0x11943d186730172 0xa34419887f08da 0x37623181e8805b) (w 0x14ec48183dd0499 0x8bc0fd89c3005a 0x7f400788930262 0x3e11b8465088e))) (q (q (w 0x17d459785970305 0xb60fd89c30a2a 0x13d2095c0b90155 0x32d44a28737047e) (w 0x20cc43f846d08ce 0xb5416d82590aae 0x374198412b8256 0x13d45bc88b50d9e)) (q (w 0x4ac0e486a30e6a 0x1fec06282591126 0x20cc43f846d08ce 0x3e00781310aae) (w 0x2ce43cf81950f0d 0xb4037800e81bb 0x70c3a6400f88ca 0x6d463683c305a6)))) (q (q (q (w 0x129c195846508c6 0x3c445883310fe 0x22dc5e1402d84b2 0x2e4123825680df) (w 0x3c445883310fe 0x1fec2e3878e8257 0x119409581fb005a 0xb40c38892805b)) (q (w 0x3c445883310fe 0x24c007c4470262 0x3c2188066805b 0x1c425400f805a) (w 0x4ae448846f005b 0x1b643e0400f801e 0x3e223800e830f 0xb20cac17309d9))) (q (q (w 0x1cc0f8402d8baa 0x11bc223802c8387 0x28414e80a8805b 0x2c209897108c2) (w 0x12f41dd891906f6 0x18dc30283750b62 0x2f4c48c82110ad6 0x224443a84a70656)) (q (w 0x2a050c465005a 0x16c423187df0f92 0x3fc05140a986ea 0x1b40848071022a) (w 0x118c09b874d0a36 0x7187fe 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16979255381),(1,1121513967912951894),(2,2031829),(3,16913465557),(4,2040039),(5,14631420108),(6,32156470480336280205981666358070735618411050713094),(7,7932536851990615334952),(8,1153054009718054952),(9,20771155055677524580056668564432879620),(10,583945313115939302248051122139003655208978),(11,4169401060402500108305),(14,97868145918004),(15,126035128885300009135210540),(17,4686035991409254129717),(19,17114112052),(20,1153054011261837488),(21,1974485),(22,118205889388637),(23,139104932773974),(24,9298239958433171284008),(28,8322211925),(29,1148557009979408567),(30,1148550411633197096),(31,172884047721946165269810483394343495532566),(33,139104328851662),(34,17114792000),(35,4868318111720413295702180814192680),(36,11073388584),(39,828759099466383400),(43,508960088569380881),(44,79723788034088),(46,9195020328),(47,100609676443681),(48,9195003944),(49,9731907624),(51,16710811732),(52,792724804889280552),(55,3578961114514552176660),(56,626472622171540079765139980433),(57,8892321549808993599661),(59,479164098140114835557433659434000871399456),(61,594277112988789785409853915271),(64,945879286637256328233278619733),(65,15237582624166085582870),(66,633902378359595187678180262087),(69,20771337624602265345217226194257633321),(71,139103053660244),(72,136901613223976),(73,2031700),(77,500914421643819640010615308132436888911916),(78,1157562006384918624),(79,124826276911212869209219154),(80,614090802967284866290102575157),(81,9798992004),(82,828753601908244520),(83,16711688304),(84,139104396042455),(85,2398346975800010735636),(86,14429610036),(93,1261054627659644933),(94,10000425012),(95,1157562001888428096),(96,102767402377213166832230452),(97,10000310324),(98,140204713058519),(99,123154966519841),(100,1153045214430617745),(101,954845044417790005),(103,1002816060207582238716318498820),(108,132504104345735),(109,4685981958111477899305),(110,1117025213369090064),(111,38388006967746292936794197),(113,1387137825644027909),(114,74357793343372403699499140),(115,15167692852),(116,103366374359080),(118,7674714826159017828494),(120,4237311749177297981555786200275051154778791982),(122,126456052375686),(123,1072081766130024073781512953860),(125,9298113876332685008950),(126,4685981954812272091189),(128,8892109854234201129096),(129,846774597487468596),(130,1144053407936053374),(131,1126021967399051411),(133,7674638250120938897544),(134,66800826099900788803485832),(135,3394583743570578161684),(136,8523364126143449907240),(137,123624471449220305413021728),(139,1139547611097170084),(140,1139547611097235644),(141,4685981958110806728745),(142,69824827285557),(143,132505044181137),(145,1585320400987529248),(148,572010484829167648),(149,138555108892765),(153,508960090381361169),(159,106114751766568),(161,2213848002167801380869),(162,97318390079528),(163,11843381705806361255968),(164,64685353331873199203819573),(168,93098061391701701283872772),(169,1315079681447600132),(170,56221839806623085169639464),(171,1139514071428767784),(172,11611185192),(173,124258572877960),(174,106114751782952),(175,101166882005032),(176,11611185204),(177,106114751537192),(178,132504104607784),(179,774709854475821097),(183,12953559092),(185,136901614297128),(186,7896161296496068296759),(189,136354543149262),(190,16710983776),(191,1261055727171272711),(192,106393367981131390320869462),(193,139103388934184),(194,100616522227752),(195,1950127364638253109),(196,127004801294376),(197,136902151184424),(198,106115287646248),(199,1139533865390080096),(200,16712081601),(201,69825901289527),(202,1148554810351869992),(203,132503634845736),(204,864792845494951977),(205,4686035980413466746921),(206,7674633752568625463336),(207,101717106917416),(208,140204713124013),(209,828759099600830504),(210,1116998273120780329),(212,8855301943827497320489),(213,1116994424627699753),(214,1139537163924963430),(216,136902151184436),(217,77078208348279411769082001),(218,18777495616068402064798836183643119669),(219,1117022464390086820),(220,876646),(221,140754199961640),(222,7517069376),(223,1139543211641372736),(224,609139043068906719014219448372),(225,4888645088677190119345994552746025),(227,170436315242518),(230,9799016488),(231,2292174755704676234238833057022001),(232,34155954726156673453654038),(233,74960522038530166714597392),(234,5192893603666888559323205893529653),(235,828762946682650664),(236,1000349247404609903721594560550),(237,12483674284),(239,2150190459327278751542655389589525),(240,114859759342597481028755488),(241,3800421137434477232135),(243,1067454278367510568),(249,15503237160),(251,67706561076258751088345141),(255,2341937569817591202135650259245628383423595000802405007413),(256,1052364497245899770231578312751),(257,504463086280081412),(259,1548465),(260,846779546632224820),(262,1040411787466358824),(263,936843839980765224),(267,56494725384528361937416607972565499908),(271,8855283933274593697844),(272,8855306451272730550324),(273,12013690932),(274,1148549861878317108),(275,4612122903328927678472),(280,277330607695589446404865884176),(281,828759100070363176),(282,9335137998564366975140),(284,38388006954236044212887590),(285,16107044928),(288,17113948301),(289,8458027275215042306548525858988052),(290,106115355779217),(293,1139540462862303411),(295,936849337538904104),(297,69827377684535),(305,12282388532),(306,12550823988),(308,123622995624126564679286804),(309,76171182027701718755057717),(310,846777896962129972),(311,9482766002593492795444),(321,828760198978109492),(323,136901614297140),(324,846774597487591476),(325,846777896022474804),(332,12685107252),(335,3579082728200118861844),(338,1945623765011046432),(345,16980090932),(347,1153060609606778932),(351,846777894210412596),(352,9224371956932157210771),(354,1139531663681945745),(355,563003285440004149),(363,1022420481855488052),(367,1022418281489924148),(373,140750441873553),(375,77380587498732847335899188),(376,101167352094772),(378,9187347846801478811700),(379,101167016222772),(384,1153058410314866740),(385,140204713058356),(391,2089132),(397,138555176222816),(406,25692699239116721896062996),(411,38387896287281850008354886),(414,139104395993140),(417,262474421489161483201370275844),(419,140204444229684),(420,131951395651636),(426,1148557009912471759),(432,572025878662881333),(438,1842008535035191302),(439,119861197504711),(440,1008859098793811989),(446,1441187618040913952),(447,103366442246196),(448,4685981958108659228713),(460,15053020595190753755202),(461,628938224572435297047140802613),(465,436896998315450421),(467,38388006967746290789089328),(480,1062970472298815633),(487,139104865665236),(488,139100570148916),(498,136354543165644),(501,16980091063),(504,12987070831176964505665),(507,131956026753228),(515,132506319167540),(518,3925084980185476497832361012339828235668865028),(530,106115221323828),(535,1396146124611772457),(539,14227914836),(541,16174915748),(549,1843284),(552,136353804877921),(554,936836693155217543),(557,102815344263220),(561,16980336855),(570,882806693041438772),(572,614071458125209349542170599505),(578,4612194978516762591264),(582,1148554259522642124),(593,3210003715043231006740),(594,1112490274036547605),(596,108814761251103211962933289),(598,1139543209829400736),(602,732894054785826105828500078600),(605,26643054691),(612,132504305901620),(614,122113314174719611936129065),(615,1153060609002799278),(617,3800421139084684468265),(623,6896247072203837819586968520015876),(624,391859900516712470),(625,9408956502794301677607),(630,140204444623032),(633,4611978784842451255318),(636,4612077867332788461600),(637,4685765761686911057940),(639,47834460512294),(640,463918596079673385),(644,1010265462141191375150966652960),(648,1639371844329504812),(649,35736879530001),(660,1135039063399170220),(682,1144045712428351662),(685,76775645059141412754555025),(692,138555176960124),(697,1153054009718055057),(699,1842020080779714564),(702,16980517057),(752,1000293939306801604551871209504),(754,122113314206249757130006560),(755,3579082729299630366775),(759,3579082729299831693367),(767,932341890627543176),(776,34155733486830477711319072),(788,1002816059063739972813825572870),(799,1769950938648330244),(804,1823994134176776196),(806,15503646772),(808,932333093527847048),(809,1751958533056086060),(810,990898033511268492),(811,3547445),(813,4685968426418519146513),(814,1387155418836852789),(818,3481873),(819,3547409),(821,14352044320389790793794),(822,1491011),(823,136903425523796),(828,116561185243190),(830,3514649),(831,3547417),(832,7139715221655244057045731404955680),(837,3252517),(844,3481897),(845,3547433),(847,14794766178158820032578),(849,14942340130748496445506),(850,1819512527466643500),(852,139104060399804),(860,9445818456959444811921),(866,3547447),(870,77380624486822979638263982),(876,3547457),(878,122113314174702018944639008),(881,3252585),(882,47832312840211),(892,136905304703062),(893,4612100396326377136148),(895,1787965339640979460),(900,10920981455571303825425),(904,1265541735216627734),(911,1139547609150963766),(925,139104932511798),(926,4686036005154626093126),(928,1585320400450224145),(930,3481969),(931,4686035995258887225364),(933,1860053722890649650),(934,136354073264332),(939,141304224686144),(942,34156213156237183216386080),(943,414379000178720788),(953,16980222097),(954,463918593126694919),(964,138552828133500),(968,139104395829441),(972,16710983766),(975,136348636086288),(977,123314344747336099095494722),(981,136905304703060),(982,12544348973407935283220),(986,17114833145),(991,1148554250260488245),(1007,16175128781),(1013,3394583752916426981384),(1019,13208422760010325221414),(1025,15384967400829514850324),(1039,11806425149670160670752),(1045,572025878663102496),(1048,572010485097603104),(1054,20804198419),(1084,16643522614),(1090,1261054628464951318),(1102,154487894016032),(1103,4612122914324044054550),(1105,25636626557),(1106,188022327517206),(1110,391851652635869192),(1112,1387155418501275701),(1113,3383639),(1114,3383607),(1118,3416445),(1122,51509734935509093791522631834990166022),(1125,1720444884832100455),(1133,170427993726998),(1136,3383679),(1138,1589821251701178373),(1140,414379000178597908),(1141,1581228),(1149,626472622134718654160500687036),(1153,572017632325795872),(1155,132506655056079),(1156,38387564200846479514550292),(1157,6896712543703496560642099014533140),(1159,3416405),(1160,1139528367697477686),(1165,3514721),(1167,21542985850),(1168,3210075781434435624964),(1169,1441220604597805104),(1170,105561572507702),(1172,68310359903299754909147156),(1174,1927609368179343420),(1176,3137857),(1177,2398324453952576552982),(1182,1441187618913329169),(1183,136905774579798),(1189,118210855846020),(1193,3416373),(1200,17114259628),(1201,37782510923167360335659028),(1202,3514709),(1203,140204713124024),(1210,16644579382),(1211,1261043632543268881),(1212,4611978782643293782038),(1214,227057674674198),(1217,1391681012522254396),(1219,9482747966750613733440),(1220,34155954870289456265691158),(1221,4686035995257544867872),(1225,1824004582758588422),(1229,3449175),(1231,210562315862086),(1235,1711498158918287452),(1252,572024229395660832),(1254,3449113),(1259,9445877012551230136485),(1266,2629913),(1269,8117414164280642846865),(1271,194068164771872),(1274,436899745752383520),(1276,193520556802113),(1277,37783433354950489835978772),(1279,37782916796576830067048468),(1287,139654687866976),(1289,139654687866964),(1291,14020088513050473668653),(1293,140750441873584),(1294,508960086958440465),(1297,1787965337157812228),(1298,414379000178327572),(1300,115154243070420634778779670),(1302,1261038134985228295),(1304,563000536660975669),(1306,136905372475576),(1311,3579082725447983874068),(1313,15975348768584749072392),(1316,1387155418165714980),(1319,1783483730447679532),(1321,15200680126069894455316),(1323,14610298737421724516418),(1329,169883070341230),(1331,1157562001888608368),(1334,12953460881),(1335,1387155418031472676),(1337,25636626483),(1339,1139548159443697837),(1340,314470321470415540720478142508),(1344,247718872373968904),(1359,3394583760613008392212),(1366,1035945576267300947),(1372,572017630178050080),(1375,1071978770998018193),(1376,138004548583588),(1377,17114185900),(1379,12953042998),(1380,4685909894469320441876),(1383,136354408882380),(1387,936845490254913669),(1392,3137817),(1393,12987070831176964505632),(1395,140204712886465),(1396,208915598762076),(1397,1711436584052072507),(1398,1117007068609527953),(1407,20605184100368234123130393486312914948),(1410,25636626491),(1411,130857387704535),(1416,210015244632123),(1417,8892262985418631422092),(1427,154485746270240),(1429,139104865722574),(1431,1139540462862188716),(1433,136902083346496),(1436,136355616866513),(1439,4686035998008135876640),(1449,1585335794821406752),(1461,210015244755054),(1464,8892267488468502978700),(1465,37782916751536984160641046),(1468,1396172513025081391),(1469,421967749342159459622661963987299036446724),(1503,1387141674270367764),(1505,1261061226339942420),(1506,1261061224729313297),(1512,140203236540623),(1521,9298240001318218866852),(1523,36875853429412795251048468),(1528,139104396001444),(1534,193521630584849),(1535,1153060607593439420),(1538,1135039063399170237),(1547,12953510060),(1560,4686036005155297263648),(1571,38388006967742993730805780),(1574,68310360011387797246804053),(1576,1720444885033427047),(1579,1148554810687496376),(1587,9482747966750479745108),(1595,136905774579814),(1601,4686022490505305563183),(1602,11363487112520941248532),(1613,563003285440045109),(1615,119688268305299409180672066),(1644,136349106315297),(1649,1499308),(1651,864770299802419233),(1661,15827783850135449673749),(1666,3911115110478942609412),(1672,69824827531319),(1682,572025878663045185),(1685,37782510914158511813476372),(1691,47834460512309),(1692,67706561076259851942240309),(1693,16644497534),(1696,1860056473481912423),(1697,1391682112235380839),(1701,2535563671855448907461402672087084),(1706,1116998816299130933),(1709,16644579454),(1712,1585329197751697425),(1715,210015244656719),(1718,136901412257846)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2613086 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x14543ef86a90015 0x28405488748213 0xea050c02d1122 0x14bc3ae403b8b8e) (w 0xec3fd81b507b6 0xb4448813108ca 0x36c44984f10452 0x14050884b1116)) (q (w 0xee43f8833001e 0x2a61ab81c30875 0x2c146428a790101 0x1b3c36888e112a6) (w 0x1d341e187a30226 0x4c423285150152 0x224c2318b390172 0x20cc233846d018a))) (q (q (w 0x1442580a110fe 0xec007802d1122 0xc1c0ab400f888e 0x25dc4f2893c805b) (w 0x2dc42aa85748077 0x4dc1fc806d0a2e 0x20648f832e80db 0x3c050c44310d1)) (q (w 0x11bc40a400f888e 0x11bc42140a99012 0x16407a411390ee 0x29240a581a3009e) (w 0x111c002405982c6 0x55e296890281eb 0x1f603e830b03b5 0xb9407c8ae11621)))) (q (q (q (w 0x29240a881e50032 0x1b2c34680b91162 0x1a940ee88ea836b 0x22d447082011622) (w 0x14b40da86af0d6a 0x55c1ed86a304b2 0x1754419887f1026 0x60c47541579116)) (q (w 0xb447541b5897a 0x21d40ab812f0f0e 0x119c0078813036a 0x21a407a884b08da) (w 0x3c4098975088e 0x83c03e4157888e 0x1e1c3cf816308f2 0x1f609c83d907c2))) (q (q (w 0x74a0dac06b11d5 0x3fc09080cb004a 0x23ac162806b022a 0x4e450e8787062a) (w 0x212c17f80b908ca 0x3c44581571026 0x6fc223886901ea 0x111c40982ff08ca)) (q (w 0x2b9c4494025801e 0x3c4098465004a 0x111c434812b088e 0xbec0a089ea801f) (w 0x3e221800e804b 0x28fc39088e501ed 0x23aa065c0b90966 0x1e7c02380ff004a))))) (q (q (q (q (w 0x1f4065812f0f0e 0x20cc007813908c6 0x10fc42588691116 0x23ac03181d2804b) (w 0x32c097878700fe 0x20cc007813900fa 0x21a421f884b1116 0x10f2012c0251656)) (q (w 0x944ba404781c2 0x4e4728012804b 0x23840fc850b14a5 0x23ac628815900d6) (w 0x30c4097878702c6 0x212c05c82c705a6 0x3c43a852d000a 0x4c57140cb9116))) (q (q (w 0x38610788ea8027 0x10f2009c07d0025 0x2342ce8127024a 0x1ac1ba879f160e) (w 0x1e1c0b188eb0ab6 0x10fc4258013025e 0x17e409c80cb0b62 0x222c0128891001e)) (q (w 0x4e4ba8d5b10d2 0x23ac28e80290d99 0xc6423183150e9a 0x1e44195875702ca) (w 0x260c5df40258026 0x12bc47286fe8053 0xb845278833113e 0xa416c88751906)))) (q (q (q (w 0x21a418c88930b7a 0x212c43f8891001e 0xffc0704029887e 0xa409787870f3e) (w 0xa6012801310d2 0x21a418c882b1125 0x11a03ec891001e 0xffc57684130932)) (q (w 0x1f4097878701ba 0x21a401485b106ea 0x4e012801302ca 0x9616c82e1149d) (w 0x4c05c843f1095 0x3c564401392ea 0x76a014c0b90262 0xc7c1ec820f033a))) (q (q (w 0x4dc47284b30482 0x221406980ce808f 0x1c8436c867f0bca 0x4c4023813113f2) (w 0x222c09987871126 0x4cc3cf800f10fe 0x3c002884b0052 0x21a400988131116)) (q (w 0x239448784de808f 0xf64127407d8e2e 0x1f46b084b30f0e 0x221407c80350096) (w 0x20cc0078431113a 0x1442580b90ff6 0x204c098888b008e 0x224a01ac8690026)))))) (q (q (q (q (q (w 0x326c44880c50052 0xd4409843f1096 0x3b2009c01310d2 0x1d3403f83e914da) (w 0x1e1c3b984630282 0x3c42580b9002e 0x204c00288691116 0xc440d540298026)) (q (w 0xa431882eb006b 0x212c05c80170f0e 0x14434888b001e 0x204c18c80131026) (w 0x1ac10981a88053 0xfa41eb8651012a 0x1d34567836f00fe 0x12c3b98463026e))) (q (q (w 0x2244195889d01f2 0x2e400b87871936 0x3c44588690262 0xa4002884b0026) (w 0x11e46d87fa8053 0xd609c80350959 0x25a03ec67f0549 0x12c1ff8251036a)) (q (w 0x2e45e280f90f0e 0x80a03ec07d0272 0x108c2ec858b01c6 0x254c48788bd083e) (w 0x12a40d7408d8172 0x231452782310dc6 0x11c069842f01d6 0xc44419887f0ff6)))) (q (q (q (w 0x3c04686bd0d2a 0xd444885bd0aae 0x2bb404c83191126 0x1e1c1ff881304a2) (w 0xb64170807d025e 0x4c01a8891058e 0x1442588690052 0x2cac03840359026)) (q (w 0x1e1c1f5811f008f 0x1c6055803b0ff6 0x100c537814b036d 0x254c487841f0b16) (w 0x1fea007c0b9001e 0x1e1c37f8047023e 0x2ec4428bc5149e 0x21fc368867706fa))) (q (q (w 0xb5416d82d31066 0x4c464d889100e2 0x145400740478172 0xd464d8891008e) (w 0x21a401480051096 0xc2007c4430026 0x4fc475401380c2 0x62c62b40299436)) (q (w 0xd651888408063 0x3a023c02102a1 0x7dc3fe400f888e 0x326c43b40618fda) (w 0x66c43b40719086 0x141e7407d8fe6 0x7fa046c00f1122 0x19ec45e88e10e8a))))) (q (q (q (q (w 0x2562de86770cea 0x16f40788d410eb1 0x3c6aa885a812f 0x204c2ea80071096) (w 0x2ae1b383368133 0x290a04cc0990119 0x26c09a874900aa 0x71410c816d04d2)) (q (w 0x13c404b80950396 0x25634f86870732 0x4d4682814f0e11 0x19f44b282690842) (w 0x2e435a86b70d32 0x1a7c3438399080a 0x9740a78a22812f 0x175c04b827504f2))) (q (q (w 0x78c07e84f1012a 0x11ac52b84050172 0x1754003409588e6 0x19740e783a6812f) (w 0x248a04dc2dd1a86 0x96c0e788a31262 0x327c04d84bb17ce 0x2e4202847308d6)) (q (w 0x21fc41980971096 0x216c44982dd0b7a 0x222c04c808d001e 0x10cc0108920818b) (w 0x1014452880304f2 0x266c003884b0172 0x298c5b587690ed6 0xb7406283950a66)))) (q (q (q (w 0x222c04c808d0baa 0x1e007885b1126 0x212c05c84050e8d 0x1c007885b012e) (w 0x232003c893011a 0x860078451012e 0x1a04bcb730071 0x216c002884b0f7e)) (q (w 0xac4254007801e 0x3e41218676818b 0xb7459340cb8172 0x6400d832c81a7) (w 0x32c06980f30aee 0xe6420280b905ba 0x2b0200cca3108e6 0x45416081f503de))) (q (q (w 0x2bb41c780ff00e6 0x1ac12481011626 0x14e432d401b99c6 0x1ae0288a23149e) (w 0x26404682dd09f5 0xfec00d40739126 0x11244258a3108ca 0x1cc09687870276)) (q (w 0x216c12987fb000e 0x224c0108869001e 0xf0200dc08d0132 0x119400d83e50a2e) (w 0xfec224884b1462 0x234039812d0f0e 0x264003802110d2 0x1fec23288e88037))))))) (q (q (q (q (q (q (w 0x12544258325096e 0xfec42d813b0892 0x21a4003800f0c36 0x1aa00dc01b0042) (w 0x2e40624021809a 0x17ea003c0070036 0x11bc4fa401b933e 0x50a026c03905ba)) (q (w 0x259c426406b829e 0x16e2039c173089a 0x5cc22685ab130e 0x273448d8076811b) (w 0x1de40f86d30dae 0x26642f893f0061 0x31612c8d4304e9 0x2172065c44f000d))) (q (q (w 0x62c014402f805e 0x113400340d38c46 0x2134069880481bb 0x1c017803901ba) (w 0xc4448840d3801e 0x38600481ad0236 0x201407083190209 0xe406980dd109a)) (q (w 0x8ec0078007005e 0x19fc010862881a7 0x1c8416d82d50bc2 0x860988bfd00ae) (w 0x412070c3e90015 0x240d681930f6a 0x1c0178039109a 0x102c34040e3801e)))) (q (q (q (w 0x414041803f0e2a 0x2624071891100e6 0x240d68819108a 0x1c0178039109a) (w 0x338a01fc131001e 0x414010877d005a 0x34406a891100e6 0x6b4069803f01ae)) (q (w 0x2064422884d0012 0xbc01c80dd1082 0x259a010c00f000e 0xfe003828d0332) (w 0xfc48881a112c1 0x8419580db020a 0x213400481ad1082 0xbc01c80dd01a6))) (q (q (w 0x1eaa010c00f000e 0x84007802f0072 0x86003844f000e 0x21b201fc1870e41) (w 0x2012039c84f0746 0x169401888090746 0x524428403180e6 0x1c603888608107)) (q (w 0x195c38b80590301 0xc0048701121e 0x1661468007001e 0x94537868b008d) (w 0x2642968c8314c6 0x1c004885310aa 0x160c1638259001e 0x2e402c87ad0846))))) (q (q (q (q (w 0x8406e883f08de 0xc443f74025801e 0x960078025008f 0x6cc42f8381008d) (w 0xb1c3bf82d30282 0x11bc0018025002e 0x214c41f88070172 0x1c004800f10a2)) (q (w 0xa2012c0dd0042 0x202c07e818b017e 0xc2023c0091086 0x8cc60b403184a6) (w 0x2ff43be816300c6 0x16f4465876f1236 0x62c01887ed011a 0x2492018c047100a))) (q (q (w 0x11e1d180fd158e 0x8406e80070062 0xc640394031804a 0x2442188050236) (w 0xc402388050cf2 0xc601280dd000e 0x16f420280ab1a95 0x320c16c82e1144a)) (q (w 0xa2023c5bd018a 0x208406b8047013a 0x24430837110c6 0xc443f840298316) (w 0x25448440298052 0x11e20285bd0156 0x1fc4023831310d9 0x20241b8802909a6)))) (q (q (q (w 0x218441088631082 0x1c00480250062 0x8ca012c0dd0042 0x338c02b877d028a) (w 0x128c02587ed02e6 0x4c406e8c9b044e 0xa6003802105ba 0x15842b187f701e1)) (q (w 0xdc199821d0aba 0x22b436b87610e5e 0x15dc1b683db002a 0xd0c01f85090962) (w 0xb74098848508d2 0x206401480b1016a 0x242ea8071108a 0x326c06e800f0106))) (q (q (w 0x560038021004a 0x4c400a803f095d 0x206403b8021004a 0xb7464d8131108a) (w 0x8406e80250106 0x2ac04d4015801e 0x11ac23984050b7a 0xc9443640299462)) (q (w 0x210469b87f10052 0x1c400a882110c6 0x1c004800f0106 0x8401280dd0baa) (w 0x219c135823b002b 0x5406e80210baa 0xc51a40158196 0x1c00a800f100e)))))) (q (q (q (q (q (w 0x3c06e883e8007 0xc22780828043 0x106c0078007005e 0x1b400540038042) (w 0x8635c80c9091e 0x29c012c02b1009 0xa600380150aae 0xc600a8191000d)) (q (w 0x7543f38195102d 0xe400a88090746 0x1c01480310006 0x29cc3a540318196) (w 0xe6c37b84d511c2 0x202c2de841f0ebe 0x18b440b80a91012 0x2e401886150c56))) (q (q (w 0xa40008039080a 0x540038009001e 0x47400140298006 0xc9c04784ce8063) (w 0x374426884f06aa 0xc60038031002a 0x374420813112f1 0xc06b80290062)) (q (w 0xc406e87ec8063 0xc600381bb0196 0xc0148d390071 0x6ec01880cb006f) (w 0x4743fe4031800e 0x11e01587ec807f 0x18ac01f803709f2 0xc00a80310c3e)))) (q (q (q (w 0x1fc202bc029000e 0xfc02b813104a6 0xc4315861f0052 0xfe0038003002a) (w 0xfc015c02b109d 0xc43158615006e 0x15a201bc015000e 0x54018861f001e)) (q (w 0x1134038403f800e 0xd8401f40578012 0xd9c39e40598052 0x101423580190a6e) (w 0x218c2268841006a 0xa402b80591042 0x1c018862b0c3e 0x6601f8003002a))) (q (q (w 0x31c1ff8063049d 0xc431580290032 0x660038037002a 0x299c4368c9b1425) (w 0xc430a862b0032 0x542ab80070052 0x1f9c1d180248033 0x542ab8007014e)) (q (w 0x29c59940258006 0x155c00380250053 0x11340d64025802a 0x1c004800f00fa) (w 0x64c02680468063 0xc400180150262 0x63a018c019004a 0xd618d844d089e))))) (q (q (q (q (w 0x113c3f880231081 0x94018803501ba 0x1ca011c007001e 0x664011800309da) (w 0x1c00a8557014e 0x182011c0dd0032 0x9400780231222 0x8e003844f01ba)) (q (w 0xb6417086530de9 0x14dc16383af07c6 0x27ec14f812f0a72 0x4a4237839b0b7a) (w 0x201401c84050172 0x2400781bd1016 0x29c00180dd0bf2 0x3e00380150aae))) (q (q (w 0x246c2c285c30019 0x51c040897d12a6 0x1b7436786d10dae 0x2064422806b0c92) (w 0x13442187750dca 0x4c406e80070012 0x360018019001e 0x45c1ae89d702cd)) (q (w 0x17e400682d30232 0x241b0884d18ce 0x155c098804d01ba 0xc0078019002a) (w 0x155c014400d800e 0x3e0068007002a 0x1c43c1862b0041 0x17e400a80070012)))) (q (q (q (w 0x119401d800101ba 0x2e400782dd0df6 0x19bc00340218072 0x84012c00d01ba) (w 0x6a010c0190006 0x144200dc53706ce 0x15dc1968097029a 0x1ce41cc84051a0a)) (q (w 0x1bec23584730cd6 0xa601c80b905ba 0x1a6421984b516d5 0x1ad445988e1013e) (w 0x14c0a782790d5e 0x16f400d85570052 0xe405c82dd080a 0x3c0108019002a))) (q (q (w 0x2082007c003004a 0x1c0be800f089e 0xc94011400d801a 0x29c0068817001f) (w 0x6600380150aae 0x3c00a800d0055 0x345078006802b 0x6400180391936)) (q (w 0x382001c00f002a 0x241c084400787ea 0x8ac1f08088801b 0x28a007c055025e) (w 0x4f412880d915ae 0x28c02d807a802b 0x1c122801995ae 0x561ff80148037)))))))) (q (q (q (q (q (q (q (w 0x76a00cc0070031 0x2442dc402182ba 0x116c0ed40238006 0xa616b84c4804b) (w 0x6140cf82070345 0x3014262402b8006 0x1622680048063 0xc203859f0039)) (q (w 0x7cc0c480a2806b 0x7ac0f38028806f 0xa60018049009e 0x39201dc05b0215) (w 0x1484061800b093e 0x23ec5ff82ef0b1e 0x2b423182b3056e 0x82c012400b8006))) (q (q (w 0x2afc03f85ff021a 0xb409b836f000e 0x12423180430916 0x2bfa003c00300c6) (w 0x965168bc50e82 0x5bc1bf82bf0145 0x68c02780410006 0xc024818d02ca)) (q (w 0x118c0568018805b 0x4f418582450006 0x4bc05d80248033 0x82012c46d08ce) (w 0x174132804f0052 0x1240b7822104da 0x8d2010c003031a 0x11bc44885150566)))) (q (q (q (w 0x124002884b08ca 0x269c060403f8006 0x106001890f117a 0x3132021c1311055) (w 0x634023c28b05ae 0x16f4021881302de 0xfc02480051096 0x27e2026c0031116)) (q (w 0x1eb2029c88b007e 0x160c5bc8b7b0166 0xb4c43a80410b0a 0x12443f801f007a) (w 0x22f4575890f1116 0x78400180051096 0x239436c86c5117a 0x4c402987210e2e))) (q (q (w 0x14425888b007e 0x6da00fc04d1126 0xf628a8bf10b3a 0x7c01c889110b6) (w 0x212c024802d1026 0x7e001888b000a 0x8f403c8b390075 0x28c2898b2f0f0e)) (q (w 0x9b417b80af02c2 0x17dc2fa824b04de 0x145415983d10d52 0x212c232846f1122) (w 0x11a016c003000a 0xb44fc403b8006 0x19b400f832b034a 0x133201fc88b0ff6))))) (q (q (q (q (w 0x22f451680cf15d6 0x1c5c47286d90cfe 0xfc020c1310e42 0xb443f80051096) (w 0x19b400f832b034a 0x76201fc7fb1116 0x19fc1988a2d019e 0x1c8447286d90d8a)) (q (w 0x3443a817113f2 0xacc098887f1096 0x224442d8003000a 0x694016803f0072) (w 0x222c002884b0656 0x3633687fb003e 0x119423781bf1121 0x336200fc0051096))) (q (q (w 0x2b444584af002a 0x5bc00f825310b6 0xc448888b1026 0x224200ac8131ab6) (w 0x5438a88e11146 0x204c6ad87fb001a 0x34409857d001a 0x43c388400d9116)) (q (w 0x2c448401581e6 0x17e431b846508de 0x212c688885b094e 0x2b3c003401f800a) (w 0xc024800b0ee6 0x167408180e4800f 0xc05685910b3e 0x1c41588908017)))) (q (q (q (w 0x12400f81330f0e 0x129c2ab85f90c6e 0x144258d1110b6 0x1e00188130262) (w 0xc3a00fc5570041 0x22442e382b314ee 0x14425846508de 0xc00f80071126)) (q (w 0x2c0c1830e8043 0x224442d82b30942 0x124002884b0072 0x142c4ff402d8006) (w 0x21421e403f898a 0x33401f85970b3a 0x2b444e81111786 0x1242ab85af0942))) (q (q (w 0x258a01fc0030262 0x18e401f885b01ae 0x212c253802d0baa 0x204c0988557000a) (w 0x8400f80071126 0xb62ab802c807f 0x16740ad80310511 0x3940e6894b0b42)) (q (w 0x1242d784a1015a 0x216a009c0030026 0xb42ea80130bde 0x212c010803f015e) (w 0x224c4098557000a 0x1fec006801f000e 0x359c05d840c800f 0x23844e6891b107a)))))) (q (q (q (q (q (w 0x1b4c36b8033116a 0xcc4418821f0d9e 0xcac0988229034a 0x21fc002884b0cda) (w 0xc3fd800d0aae 0x6450e87868027 0x1c6c01240218aae 0x3c3318665139a)) (q (w 0x3e232865500ca 0x7140b58153034d 0x195459583c300ea 0x18fc032868d0cc2) (w 0x28b404480871326 0x1c8433f869b0cce 0x8ac1f0800f1ac2 0x643c3812f00aa))) (q (q (w 0x8405780b70166 0x216c15980131026 0x212c33680391122 0x155c3fd887f000a) (w 0x3e0018007001a 0x4c400982d31315 0x4e002884b08de 0xc00cc16111d5)) (q (w 0xc2c24c801a8043 0x4dc056816f0016 0x1e1c01089290006 0x11bc623801710b6) (w 0x155c2de80051096 0x3c0098813001a 0x2b3c072400b800e 0xc26380e706ae)))) (q (q (q (w 0xa242ca859f0b42 0xc056816f0aae 0x2bc42d80030032 0x4c409800b04a6) (w 0x1c00687fb001e 0x128401381c08017 0xacc2d78319034a 0x212c01c889110b6)) (q (w 0x1c0068557000a 0x3e001800b1126 0x1e1c09b824108a9 0xfc46b0821f07b2) (w 0x21fc1958041034a 0x1c00685570ff6 0x3c237800b1126 0x11400180051096))) (q (q (w 0x1842005c00b1126 0xb4c0b788130262 0x212c007846f0016 0xc003800d000a) (w 0xbc0c98104800f 0x10dc42684470606 0xba005c003000a 0x2c006c039088e)) (q (w 0x2c38f87fc8017 0x822005c007000a 0x213a007c0030532 0x244276844702ea) (w 0x19a009c003000a 0x2bc037401784a6 0x5c41938ac3006a 0x5c427806701ae))))) (q (q (q (q (w 0x1421b88050026 0x55411180a28027 0x2bc0cb828302be 0x35c2028a9f001e) (w 0x13b42238d2510be 0x4c23780490122 0x5e0018131014e 0x1e6400cc04116a5)) (q (w 0x4c4053801308de 0x4c23785ef002e 0x33ec4964017814e 0x35c01d8a2505a6) (w 0x111c40b88070b7a 0x11bc024809109da 0x5200dc003101a 0xe34057857319ce))) (q (q (w 0xc3c00184c9006a 0x35c12988170c2a 0x6c0b88447100e 0x4c23780171016) (w 0xea009c0a70012 0x16f459f801585a6 0x12404884ed0ffe 0x1fb42ea80fb000e)) (q (w 0x1dda00bc003000a 0x2bc3f5857300aa 0x132401a8351071a 0x10c3ff8615061e) (w 0x3ec3f38131002e 0x1405380130fda 0xc00585d5000e 0x16f400a898a8017)))) (q (q (q (w 0x1400688488027 0xb7c5f18474802b 0x101454f80af0516 0x244223885901ae) (w 0xc00288490092 0x5c04586f8802f 0x4c400a85d508de 0x24439887b0476)) (q (w 0x2c3fc80051092 0x11d2005c0070cda 0x12402e838f0692 0x81456140158006) (w 0x540278029014a 0x213c00bc0030092 0x155c002883f0326 0x1c048800b088e))) (q (q (w 0x11bc009401b8006 0x4e0988d11005e 0x101401184a51a55 0x217c3c4863501ae) (w 0xcac2538005020a 0xc04880490262 0x29410281da8043 0x3c00a804f0052)) (q (w 0x8200ac0030092 0x24400d8013002e 0x2c22385570092 0x742009c003000e) (w 0x111c002883f01ae 0xe401740178262 0x13f45148ae88037 0x11bc0b880d70116))))))) (q (q (q (q (q (q (w 0x8442a80188043 0x13c400b801b08de 0x2c22381310026 0x52009c66d000e) (w 0x179a00bc0030122 0x6b44298aad0226 0x2400284470026 0x155c00b4013800e)) (q (w 0x1ff200bc0070016 0x6600380130e76 0x4c411489ef07e1 0x5fc10b890a8043) (w 0x1c5c472867f121e 0x111c3f781230e42 0xf7c1ed846f0262 0x5c00c80070042))) (q (q (w 0x2c00287ed0fea 0x213a009c0130cda 0x111c1a3883f0236 0xc00f8005086e) (w 0x3400cc005100a 0x5c4278852d0472 0x1b0c0e382f48043 0x35c6238cfb015e)) (q (w 0x5bc223801b10a6 0x2401081b91016 0x201a010c0030032 0x640b8844709fe) (w 0x23a405784248047 0x6c41a3844710be 0x84006846f0046 0xc02006c0030032)))) (q (q (q (w 0x2405f880b18ee 0x5c010800d0006 0x36009800b000e 0x1fcc3f780df0035) (w 0x143f684470012 0x2e00680070016 0x4c3f38347000d 0xc006800b0ffe)) (q (w 0x2e0018262800f 0xbc2006c00302c1 0xc17b40138006 0x66001833c802f) (w 0x2f2010c0030c99 0xc14340238006 0x9e0018090804b 0x17a014c0030091))) (q (q (w 0xc0cf402d8006 0xc600180e8805f 0x72019c00303ad 0xc112401d8006) (w 0x1c22388688007 0x2a0403180c6806b 0x13c0d1804b02d2 0xa4013800f032e)) (q (w 0x5c4270400f81ae 0x35c0048861001e 0x3e00280071082 0x214400780a71011) (w 0x1c4338869006a 0x1e2201dc443001f 0x216a00cc0050032 0x64227803f84a6))))) (q (q (q (q (w 0xc3a00cc00f0076 0x113c449861b0022 0x138c270401187f6 0x212c42d889301ae) (w 0x642278011000a 0x222a008c00f0076 0x3e0078011089e 0x3c008cd6d0ff5)) (q (w 0x155c00a400f800e 0x21a400ac027001e 0x14044304019800e 0x214400c88690012) (w 0x1c0028841006a 0xf3a00cc4430013 0x6401f87890036 0x113c004844b000a))) (q (q (w 0x14407740198012 0x285c35281df0c92 0x2734148883d0b0a 0x5dc0bc88b5117a) (w 0x24cc36786d10da6 0x4b4279822d0662 0x9e00380a08037 0x83c187403590b6)) (q (w 0x6c3cf878707fa 0x204c449887f0cda 0x3c01c80d7003e 0x1c00c884b10d2) (w 0x1a200dc035000a 0x41c0f6820d006e 0x12341fb85290b9a 0x131c262817b06ae)))) (q (q (q (w 0x224c01484bd17a2 0x7c00d8874803f 0x1c01a800110d2 0x64425800f0aae) (w 0x216a000c015000a 0x1443a884b0a02 0x1382000c0270002 0x212c449800302d2)) (q (w 0x4013885b01ae 0x1400785570032 0x42000c009089e 0x28a000c001000e) (w 0xcc00580170046 0xa40158001005e 0x24a001c0010062 0x346714005888e))) (q (q (w 0x222c4488001007a 0x8a40168ab8800f 0x401088750a5a 0x1e00380030013) (w 0x3644983250001 0x2bc00e4007800e 0x16f401689c8801f 0x4002800708de)) (q (w 0x16006844310d2 0x1e000800b001d 0x3e000801319c5 0x1642d84470009) (w 0x3e0008025001d 0x34944344005800a 0x1600280930072 0x8c3c3824915d9)))))) (q (w 0x338c003801d0a26 0xfec00180010016 0x469d80051116 0x340018009001e) (w 0xa3443c4003801e 0x780030002 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h28 h44 h47 h58 h59 h64 h78 h79 h81 h95 h100 h108 h114 h116 h122 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u31 := (R u95 Z1553 95)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2613086 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4065,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 Z1141 21),Z2057,(R (R (R (R Z3236 u31 31) u47 47) u59 59) u64 64)⟩,⟨⟨(R u79 Z344 79),(R Z4157 u60 60),(R u79 Z344 79),(R u79 Z344 79)⟩,Z1331,(R u78 Z2370 78),Z3441⟩,⟨(R u79 (R u78 Z647 78) 79),(R u78 Z1543 78),(R u37 (R u21 Z2720 21) 37),Z3715⟩,⟨Z968,Z1817,(R u57 Z2923 57),Z3909⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4085,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1195,(R (R Z2141 u44 44) u58 58),Z3302⟩,⟨(R u65 Z434 65),Z1391,(R u79 Z2427 79),Z3521⟩,⟨(R u95 (R u79 Z764 79) 95),(R u95 (R u79 Z1596 79) 95),(R u114 Z2796 114),Z3764⟩,⟨Z999,(R u101 Z1894 101),(R u121 Z2944 121),Z4005⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4115,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1220,(R u108 Z2252 108),Z3320⟩,⟨Z495,(R u21 Z1452 21),(R u114 Z2586 114),Z3577⟩,⟨(R u78 Z817 78),(R u37 (R u1 Z1666 1) 37),Z2839,Z3826⟩,⟨(R Z1040 u116 116),Z1957,(R u57 Z3112 57),Z4029⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4134,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u57 Z1251 57),(R u101 Z2320 101),Z3384⟩,⟨(R u79 Z551 79),Z1518,Z2636,Z3644⟩,⟨(R u114 Z927 114),(R u114 Z1757 114),Z2875,Z3878⟩,⟨(R u21 Z1078 21),Z2031,Z3186,(R Z4047 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4070,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1158 85),(R u57 Z2074 57),(R u95 Z3252 95)⟩,⟨⟨Z379,Z4161,Z379,Z379⟩,(R Z1339 u122 122),(R u78 Z2374 78),Z3488⟩,⟨(R u78 Z706 78),(R u95 Z1580 95),(R u101 (R u85 Z2746 85) 101),Z3721⟩,⟨Z972,(R u108 (R u100 Z1849 100) 108),(R u57 Z2927 57),Z3916⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4092,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1200,Z2152,Z3306⟩,⟨(R u65 Z449 65),Z1425,Z2450,Z3540⟩,⟨(R u79 Z772 79),(R u95 Z1601 95),Z2803,Z3786⟩,⟨(R Z1011 u28 28),(R u101 (R Z1904 u69 69) 101),(R u121 Z3028 121),Z4013⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4120,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1224,(R u108 (R u100 Z2260 100) 108),Z3325⟩,⟨Z505,(R u95 (R u85 Z1484 85) 95),(R (R u114 Z2592 114) u122 122),Z3602⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 (R u65 Z1692 65) 101),Z2849,Z3832⟩,⟨(R u21 Z1048 21),(R u37 Z1970 37),(R u121 Z3137 121),Z4033⟩⟩,⟨⟨⟨(R u78 Z284 78),(R Z4138 u60 60),(R u78 Z284 78),(R u78 Z284 78)⟩,(R u121 Z1274 121),Z2332,Z3403⟩,⟨(R u12 Z566 12),Z1527,(R Z2643 u116 116),Z3661⟩,⟨Z936,Z1785,(R Z2883 u64 64),Z3882⟩,⟨(R u85 Z1103 85),(R u100 Z2044 100),Z3198,Z4051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4075,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1168 85),(R u121 Z2100 121),Z3293⟩,⟨⟨Z402,(R Z4165 u60 60),Z402,Z402⟩,(R (R (R Z1364 u28 28) u31 31) u59 59),Z2416,Z3505⟩,⟨(R u78 Z719 78),(R u95 (R u79 Z1585 79) 95),(R Z2776 u50 50),Z3746⟩,⟨(R Z983 u81 81),(R u108 (R u100 Z1862 100) 108),(R u121 Z2936 121),Z3985⟩⟩,⟨⟨⟨Z87,Z4096,Z87,Z87⟩,Z1206,Z2170,Z3311⟩,⟨(R u12 Z462 12),Z1433,(R (R (R Z2460 u44 44) u47 47) u64 64),Z3564⟩,⟨(R u12 Z796 12),(R (R (R Z1631 u28 28) u31 31) u64 64),Z2813,Z3792⟩,⟨Z1016,(R u37 Z1910 37),(R u121 Z3039 121),Z4019⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4124,(R u12 Z152 12),(R u12 Z152 12)⟩,Z1228,(R u108 (R Z2272 u76 76) 108),Z3333⟩,⟨(R u12 Z516 12),(R u85 Z1493 85),Z2600,Z3615⟩,⟨(R Z906 u50 50),Z1712,Z2855,Z3854⟩,⟨(R u85 Z1060 85),(R u101 Z1997 101),(R u121 Z3150 121),Z4037⟩⟩,⟨⟨⟨(R u78 Z291 78),Z4149,(R u78 Z291 78),(R u78 Z291 78)⟩,Z1305,Z2343,Z3427⟩,⟨(R (R u12 Z587 12) u44 44),Z1533,Z2654,Z3668⟩,⟨Z945,(R u100 Z1797 100),Z2894,Z3886⟩,⟨(R u85 Z1108 85),(R u100 Z2048 100),(R Z3206 u122 122),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4081,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1189,Z2112,Z3297⟩,⟨Z406,(R u95 Z1372 95),(R u79 Z2421 79),Z3512⟩,⟨(R u78 Z723 78),(R u95 (R u79 Z1589 79) 95),(R u114 Z2792 114),Z3760⟩,⟨Z989,(R u37 (R Z1888 u5 5) 37),(R u121 Z2940 121),Z3995⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4100,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1216,(R (R (R Z2195 u44 44) u47 47) u59 59),Z3316⟩,⟨(R u12 Z475 12),(R Z1444 u76 76),Z2488,Z3570⟩,⟨(R u79 (R u78 Z806 78) 79),(R u95 Z1637 95),Z2824,Z3810⟩,⟨Z1036,(R u101 Z1936 101),(R (R Z3100 u116 116) u122 122),Z4024⟩⟩,⟨⟨⟨Z173,Z4129,Z173,Z173⟩,(R u57 Z1239 57),(R Z2299 u47 47),Z3341⟩,⟨Z528,Z1507,(R Z2615 u59 59),Z3619⟩,⟨(R u114 Z922 114),(R u100 Z1751 100),Z2862,Z3873⟩,⟨(R u85 Z1068 85),Z2011,(R (R Z3179 u58 58) u64 64),Z4043⟩⟩,⟨⟨⟨Z332,Z4153,Z332,Z332⟩,(R (R Z1314 u28 28) u58 58),(R u78 Z2359 78),Z3434⟩,⟨(R (R (R u12 Z591 12) u28 28) u44 44),Z1539,Z2700,Z3708⟩,⟨Z956,(R u100 Z1801 100),(R Z2908 u116 116),Z3903⟩,⟨Z1128,Z2053,Z3211,Z4061⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4066,(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z1154 u31 31),Z2064,(R (R (R Z3237 u31 31) u47 47) u59 59)⟩,⟨⟨Z353,Z4158,Z353,Z353⟩,(R Z1336 u122 122),(R u78 Z2371 78),Z3445⟩,⟨(R u79 (R u78 Z648 78) 79),Z1544,(R u101 (R u85 Z2736 85) 101),Z3716⟩,⟨Z969,(R u100 Z1845 100),(R u57 Z2924 57),Z3911⟩⟩,⟨⟨⟨Z61,Z4086,Z61,Z61⟩,Z1196,(R (R Z2143 u44 44) u58 58),Z3303⟩,⟨(R u65 Z437 65),Z1421,(R u79 Z2428 79),Z3522⟩,⟨(R u79 Z765 79),(R u95 Z1597 95),(R u114 Z2797 114),Z3769⟩,⟨Z1001,(R u101 Z1895 101),(R (R u121 Z2945 121) u122 122),Z4006⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4117,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1221,(R u108 (R u100 Z2254 100) 108),Z3321⟩,⟨(R u78 Z502 78),(R u21 Z1455 21),(R (R (R u114 Z2588 114) u116 116) u122 122),Z3578⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 (R u1 Z1672 1) 37),Z2840,Z3828⟩,⟨(R Z1041 u116 116),Z1958,(R u57 Z3117 57),Z4030⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4135,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u121 Z1265 121),Z2325,Z3394⟩,⟨(R u79 Z555 79),(R Z1521 u14 14),Z2639,Z3645⟩,⟨(R u114 Z928 114),(R u114 Z1758 114),Z2878,Z3879⟩,⟨(R u21 Z1080 21),(R Z2034 u36 36),Z3188,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4072,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1159 85),(R u57 Z2076 57),Z3258⟩,⟨⟨Z391,(R Z4162 u60 60),Z391,Z391⟩,(R Z1340 u122 122),(R u78 Z2375 78),Z3491⟩,⟨(R u78 Z708 78),(R u95 (R u79 Z1582 79) 95),Z2753,Z3722⟩,⟨Z980,(R u108 (R u100 Z1853 100) 108),(R u57 Z2928 57),Z3917⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4093,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1201,(R u108 Z2154 108),Z3307⟩,⟨(R u65 Z450 65),Z1427,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3545⟩,⟨Z777,Z1606,Z2806,Z3787⟩,⟨(R Z1013 u28 28),(R u37 Z1906 37),(R u121 Z3029 121),Z4015⟩⟩,⟨⟨⟨Z141,(R Z4121 u60 60),Z141,Z141⟩,Z1225,(R u108 Z2261 108),Z3327⟩,⟨(R Z509 u76 76),(R u95 (R u85 Z1487 85) 95),(R (R (R u114 Z2593 114) u116 116) u122 122),Z3603⟩,⟨Z883,(R u101 (R u65 Z1698 65) 101),Z2850,Z3833⟩,⟨(R u21 Z1050 21),(R u101 Z1987 101),(R u121 Z3138 121),Z4034⟩⟩,⟨⟨⟨(R u78 Z287 78),Z4139,(R u78 Z287 78),(R u78 Z287 78)⟩,(R u121 Z1277 121),Z2335,Z3410⟩,⟨(R u12 Z570 12),(R u78 Z1529 78),(R Z2644 u116 116),Z3663⟩,⟨Z941,(R Z1787 u36 36),(R Z2884 u64 64),Z3883⟩,⟨(R u85 Z1104 85),Z2045,Z3199,Z4052⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R Z4076 u60 60),(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u95 (R u85 Z1170 85) 95),(R u121 Z2102 121),Z3294⟩,⟨⟨Z403,(R Z4166 u60 60),Z403,Z403⟩,(R (R Z1365 u28 28) u59 59),(R u79 Z2417 79),Z3508⟩,⟨(R u78 Z720 78),(R u95 Z1586 95),(R Z2778 u50 50),Z3756⟩,⟨(R Z984 u81 81),(R (R u100 Z1867 100) u116 116),(R u121 Z2937 121),Z3987⟩⟩,⟨⟨⟨Z88,(R Z4097 u60 60),Z88,Z88⟩,Z1213,(R (R (R Z2191 u44 44) u47 47) u59 59),Z3312⟩,⟨(R u12 Z463 12),Z1435,(R (R Z2461 u44 44) u64 64),Z3566⟩,⟨Z797,(R (R Z1632 u28 28) u64 64),Z2814,Z3795⟩,⟨Z1017,(R u37 Z1911 37),(R u121 Z3040 121),Z4020⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4126,(R u12 Z155 12),(R u12 Z155 12)⟩,Z1229,Z2276,Z3334⟩,⟨(R u12 Z520 12),Z1500,Z2604,Z3616⟩,⟨(R Z908 u50 50),(R (R Z1735 u36 36) u50 50),Z2856,Z3861⟩,⟨(R u85 Z1062 85),(R u101 Z1998 101),Z3155,Z4039⟩⟩,⟨⟨⟨(R u78 Z293 78),Z4150,(R u78 Z293 78),(R u78 Z293 78)⟩,(R (R Z1310 u28 28) u58 58),Z2346,Z3430⟩,⟨(R (R (R u12 Z588 12) u28 28) u44 44),(R u78 Z1536 78),(R (R (R Z2668 u36 36) u50 50) u60 60),Z3670⟩,⟨Z946,(R u100 Z1798 100),Z2900,Z3898⟩,⟨(R u85 Z1109 85),(R u100 Z2049 100),(R Z3207 u122 122),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4082,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1190,Z2117,Z3298⟩,⟨(R u1 Z408 1),(R u95 Z1373 95),(R u79 Z2424 79),Z3515⟩,⟨(R u95 (R u79 Z756 79) 95),(R u95 (R u79 Z1591 79) 95),Z2793,Z3761⟩,⟨Z990,(R u101 Z1889 101),(R u121 Z2941 121),Z3997⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4101,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1217,(R u108 Z2201 108),Z3317⟩,⟨(R Z484 u14 14),(R Z1445 u76 76),(R Z2511 u50 50),Z3572⟩,⟨(R u79 (R u78 Z807 78) 79),(R u95 Z1641 95),Z2826,Z3816⟩,⟨(R Z1037 u116 116),(R u101 Z1937 101),Z3105,Z4025⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4130 u60 60),(R u100 Z174 100),(R u100 Z174 100)⟩,(R u57 Z1242 57),(R u101 Z2304 101),Z3351⟩,⟨Z532,Z1511,(R Z2616 u59 59),Z3620⟩,⟨Z923,(R u114 (R u100 Z1752 100) 114),Z2865,Z3874⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2019,(R (R Z3180 u58 58) u64 64),Z4044⟩⟩,⟨⟨⟨Z333,Z4154,Z333,Z333⟩,Z1316,Z2361,Z3436⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u78 Z1540 78),(R u37 (R u21 Z2710 21) 37),Z3710⟩,⟨Z959,Z1808,Z2909,Z3905⟩,⟨Z1129,(R u100 Z2054 100),(R (R (R Z3232 u47 47) u59 59) u64 64),(R Z4062 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4068,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1156 85),(R u57 Z2067 57),Z3245⟩,⟨⟨Z372,Z4159,Z372,Z372⟩,(R Z1337 u122 122),Z2372,Z3470⟩,⟨(R u78 Z650 78),(R u78 Z1545 78),(R u101 (R u85 Z2742 85) 101),Z3718⟩,⟨Z970,(R u108 (R u100 Z1846 100) 108),(R u57 Z2925 57),Z3914⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4089,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1197,(R u108 Z2145 108),Z3304⟩,⟨(R u65 Z441 65),Z1422,Z2429,Z3524⟩,⟨(R u95 (R u79 Z767 79) 95),(R u95 (R u79 Z1598 79) 95),(R u114 Z2798 114),Z3774⟩,⟨Z1005,(R u101 Z1898 101),(R u121 Z3026 121),Z4009⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4118,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1222,(R u108 Z2255 108),Z3322⟩,⟨(R u78 Z503 78),(R u21 Z1456 21),(R (R (R u114 Z2589 114) u116 116) u122 122),Z3579⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 (R u1 Z1677 1) 37),Z2841,Z3829⟩,⟨(R u21 Z1044 21),(R u37 Z1959 37),(R u57 Z3118 57),(R Z4031 u60 60)⟩⟩,⟨⟨⟨Z247,Z4136,Z247,Z247⟩,(R u121 Z1268 121),Z2329,Z3395⟩,⟨(R u79 Z556 79),(R Z1524 u14 14),(R Z2641 u116 116),Z3649⟩,⟨(R u114 Z929 114),Z1765,(R Z2880 u64 64),Z3880⟩,⟨(R u21 Z1081 21),(R u100 Z2042 100),Z3192,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4073,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u95 (R u85 Z1166 85) 95),(R u57 Z2080 57),Z3291⟩,⟨⟨Z400,Z4163,Z400,Z400⟩,Z1341,Z2411,Z3495⟩,⟨(R u78 Z715 78),(R u95 Z1583 95),Z2767,Z3724⟩,⟨Z981,(R u108 (R u100 Z1855 100) 108),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3981⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4094,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1202,(R u108 Z2156 108),Z3308⟩,⟨Z455,Z1429,(R (R Z2457 u44 44) u47 47),Z3546⟩,⟨(R u12 Z794 12),(R (R (R Z1628 u28 28) u31 31) u64 64),Z2811,Z3789⟩,⟨(R Z1014 u28 28),(R u37 Z1907 37),(R u121 Z3036 121),Z4017⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4122,(R u12 Z146 12),(R u12 Z146 12)⟩,Z1226,(R u108 (R u100 Z2263 100) 108),Z3328⟩,⟨Z512,(R u95 (R u85 Z1488 85) 95),Z2594,Z3613⟩,⟨Z894,(R u101 (R u65 Z1703 65) 101),Z2851,Z3835⟩,⟨(R u21 Z1052 21),(R u101 Z1995 101),(R u121 Z3143 121),Z4035⟩⟩,⟨⟨⟨(R u78 Z288 78),Z4140,(R u78 Z288 78),(R u78 Z288 78)⟩,(R Z1282 u81 81),Z2340,Z3417⟩,⟨(R u12 Z576 12),Z1530,(R Z2645 u116 116),Z3665⟩,⟨Z943,(R Z1788 u36 36),(R Z2885 u64 64),Z3884⟩,⟨(R u85 Z1106 85),Z2046,Z3204,Z4054⟩⟩⟩,⟨⟨⟨⟨Z35,Z4077,Z35,Z35⟩,Z1182,(R u121 Z2106 121),Z3295⟩,⟨⟨Z404,Z4167,Z404,Z404⟩,(R (R (R Z1366 u28 28) u31 31) u59 59),(R u79 Z2418 79),Z3509⟩,⟨(R u78 Z721 78),(R u95 (R u79 Z1587 79) 95),(R u114 Z2790 114),Z3758⟩,⟨(R Z985 u81 81),(R u37 Z1873 37),(R u121 Z2938 121),Z3989⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4098 u60 60),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1214,(R (R (R Z2193 u44 44) u47 47) u59 59),Z3314⟩,⟨(R u12 Z473 12),Z1438,(R u108 Z2462 108),Z3568⟩,⟨(R (R Z801 u14 14) u15 15),(R u95 Z1633 95),Z2815,Z3799⟩,⟨Z1026,(R u101 Z1933 101),(R u108 Z3088 108),Z4021⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4127,(R u12 Z158 12),(R u12 Z158 12)⟩,Z1230,(R u37 Z2281 37),Z3337⟩,⟨(R u12 Z521 12),Z1501,Z2606,Z3617⟩,⟨Z920,(R u100 Z1749 100),Z2858,Z3866⟩,⟨(R u85 Z1064 85),(R u101 Z2000 101),Z3158,Z4040⟩⟩,⟨⟨⟨(R (R Z326 u5 5) u15 15),(R Z4151 u60 60),(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R (R Z1311 u28 28) u58 58),(R Z2353 u14 14),Z3432⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),Z1537,(R (R Z2672 u36 36) u60 60),Z3689⟩,⟨Z953,(R u100 Z1799 100),(R Z2906 u116 116),Z3901⟩,⟨(R u85 Z1111 85),(R u100 Z2050 100),(R Z3209 u122 122),Z4059⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4083,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1191,(R (R Z2138 u44 44) u58 58),Z3299⟩,⟨(R u1 Z421 1),Z1381,Z2425,Z3517⟩,⟨(R u79 Z761 79),(R u95 Z1592 95),Z2794,Z3762⟩,⟨Z992,(R u101 Z1890 101),(R u121 Z2942 121),Z3999⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4102,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1218,Z2222,Z3318⟩,⟨(R u78 Z491 78),(R Z1446 u76 76),(R u121 (R u114 Z2516 114) 121),Z3574⟩,⟨(R u79 Z811 79),Z1658,Z2837,Z3817⟩,⟨(R Z1038 u116 116),(R u101 Z1939 101),(R u57 Z3106 57),Z4027⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4131,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u57 Z1245 57),(R u101 Z2307 101),Z3359⟩,⟨(R Z538 u15 15),Z1513,(R Z2618 u59 59),Z3632⟩,⟨(R u114 Z924 114),(R u114 (R u100 Z1754 100) 114),Z2869,Z3875⟩,⟨Z1076,Z2020,(R (R Z3181 u58 58) u64 64),Z4045⟩⟩,⟨⟨⟨(R u79 Z334 79),Z4155,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1325,(R u78 Z2362 78),Z3437⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1541,(R u37 (R u21 Z2716 21) 37),Z3712⟩,⟨Z962,Z1810,(R Z2910 u116 116),Z3907⟩,⟨(R u21 Z1130 21),(R u100 Z2055 100),(R (R (R Z3233 u31 31) u59 59) u64 64),Z4063⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4069,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u95 (R u85 Z1157 85) 95),(R u57 Z2070 57),(R u95 Z3246 95)⟩,⟨⟨Z378,Z4160,Z378,Z378⟩,(R Z1338 u122 122),(R u78 Z2373 78),Z3472⟩,⟨(R u78 Z651 78),(R u78 Z1546 78),(R u101 (R u85 Z2745 85) 101),Z3719⟩,⟨Z971,(R u100 Z1848 100),(R u57 Z2926 57),(R Z3915 u60 60)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4090,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1199,(R u108 Z2147 108),Z3305⟩,⟨(R u65 Z447 65),Z1424,Z2435,Z3525⟩,⟨(R u95 (R u79 Z770 79) 95),(R u95 (R u79 Z1599 79) 95),Z2799,Z3784⟩,⟨(R Z1010 u28 28),(R u101 Z1901 101),(R u121 Z3027 121),(R Z4011 u60 60)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4119,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1223,(R u108 (R u100 Z2257 100) 108),Z3323⟩,⟨(R u78 Z504 78),(R u95 (R u85 Z1475 85) 95),(R (R (R u114 Z2591 114) u116 116) u122 122),Z3598⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 (R u1 Z1678 1) 37),Z2842,Z3830⟩,⟨(R u21 Z1046 21),(R u37 Z1961 37),(R u121 Z3132 121),Z4032⟩⟩,⟨⟨⟨(R (R Z271 u5 5) u14 14),Z4137,(R (R Z271 u5 5) u14 14),(R (R Z271 u5 5) u14 14)⟩,(R u121 Z1271 121),Z2330,Z3399⟩,⟨(R Z562 u76 76),(R Z1525 u14 14),(R Z2642 u116 116),Z3651⟩,⟨(R Z930 u81 81),Z1782,(R Z2881 u64 64),Z3881⟩,⟨(R u21 Z1083 21),(R u100 Z2043 100),Z3194,Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4074,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1167 85),(R u121 Z2096 121),Z3292⟩,⟨⟨Z401,Z4164,Z401,Z401⟩,(R (R (R Z1363 u28 28) u31 31) u59 59),(R u79 Z2412 79),Z3501⟩,⟨(R u78 Z718 78),(R u95 Z1584 95),Z2768,Z3735⟩,⟨Z982,(R u108 (R u100 Z1859 100) 108),(R u121 Z2935 121),Z3983⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4095,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1205,(R Z2168 u122 122),Z3309⟩,⟨Z459,Z1431,(R (R (R Z2458 u44 44) u47 47) u64 64),Z3563⟩,⟨(R u12 Z795 12),(R (R (R Z1629 u28 28) u31 31) u64 64),Z2812,Z3791⟩,⟨(R Z1015 u28 28),(R u37 Z1908 37),(R u121 Z3037 121),Z4018⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4123,(R u12 Z149 12),(R u12 Z149 12)⟩,Z1227,(R u108 (R u100 Z2266 100) 108),Z3331⟩,⟨(R u12 Z515 12),(R u85 Z1490 85),Z2598,Z3614⟩,⟨Z897,(R u101 (R u65 Z1704 65) 101),Z2852,Z3840⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1996 101),(R u121 Z3144 121),Z4036⟩⟩,⟨⟨⟨(R u78 Z290 78),Z4148,(R u78 Z290 78),(R u78 Z290 78)⟩,Z1288,Z2341,Z3424⟩,⟨(R (R u12 Z586 12) u28 28),(R u78 Z1532 78),Z2646,Z3666⟩,⟨Z944,(R u100 Z1796 100),Z2887,Z3885⟩,⟨(R u85 Z1107 85),Z2047,(R Z3205 u122 122),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4078,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1187,(R u121 Z2109 121),Z3296⟩,⟨Z405,Z1369,Z2420,Z3510⟩,⟨(R u78 Z722 78),(R u95 Z1588 95),(R u114 Z2791 114),Z3759⟩,⟨(R Z988 u81 81),(R u37 Z1875 37),(R u121 Z2939 121),Z3990⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4099,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1215,(R (R Z2194 u44 44) u59 59),Z3315⟩,⟨(R u12 Z474 12),(R Z1441 u76 76),Z2485,Z3569⟩,⟨(R u79 (R u78 Z805 78) 79),(R u95 Z1634 95),Z2823,Z3800⟩,⟨Z1029,(R u101 Z1934 101),(R u108 Z3097 108),Z4023⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4128,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1235,(R u37 Z2285 37),Z3339⟩,⟨(R u12 Z522 12),Z1504,Z2613,Z3618⟩,⟨Z921,(R u114 (R u100 Z1750 100) 114),Z2859,Z3868⟩,⟨(R u85 Z1066 85),Z2009,Z3178,Z4041⟩⟩,⟨⟨⟨(R u79 Z331 79),Z4152,(R u79 Z331 79),(R u79 Z331 79)⟩,(R (R Z1312 u28 28) u58 58),(R Z2354 u14 14),Z3433⟩,⟨(R (R (R u12 Z590 12) u28 28) u44 44),(R u78 Z1538 78),(R (R (R Z2673 u36 36) u50 50) u60 60),Z3707⟩,⟨Z954,(R u100 Z1800 100),(R Z2907 u116 116),Z3902⟩,⟨(R u85 Z1112 85),Z2051,(R Z3210 u122 122),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4084,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1193,(R (R Z2140 u44 44) u58 58),Z3301⟩,⟨Z429,(R u95 Z1384 95),(R u79 Z2426 79),Z3519⟩,⟨(R u95 (R u79 Z762 79) 95),(R u95 (R u79 Z1595 79) 95),Z2795,Z3763⟩,⟨Z993,(R u101 Z1891 101),(R u121 Z2943 121),Z4003⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4114,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1219,(R u108 (R u100 Z2251 100) 108),Z3319⟩,⟨(R u78 Z492 78),Z1447,(R u114 Z2574 114),Z3575⟩,⟨(R u79 Z812 79),Z1659,Z2838,Z3823⟩,⟨(R Z1039 u116 116),(R u101 Z1941 101),(R u57 Z3111 57),Z4028⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4132,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u57 Z1248 57),(R u101 Z2313 101),Z3378⟩,⟨(R u79 Z550 79),Z1515,(R Z2619 u59 59),Z3639⟩,⟨(R u114 Z925 114),(R u114 Z1755 114),Z2871,Z3876⟩,⟨(R u21 Z1077 21),Z2025,(R (R Z3184 u58 58) u64 64),Z4046⟩⟩,⟨⟨⟨(R u79 Z335 79),(R Z4156 u60 60),(R u79 Z335 79),(R u79 Z335 79)⟩,Z1328,(R u78 Z2365 78),Z3439⟩,⟨(R u79 (R u78 Z645 78) 79),(R u78 Z1542 78),(R u37 (R u21 Z2719 21) 37),Z3713⟩,⟨Z967,Z1811,(R Z2911 u116 116),Z3908⟩,⟨(R u21 Z1133 21),(R u100 Z2056 100),(R (R (R (R Z3234 u31 31) u47 47) u59 59) u64 64),Z4064⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
