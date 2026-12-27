import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2613987 : Store4 := (node (node (node (node (node (lf 57349) (lf 12819226791) (lf 6376087639) (lf 3309933)) (node (lf 112711552966797) (lf 33538661785629) (lf 7315529777) (lf 1884262)) (node (lf 10268893319) (lf 4765294601) (lf 1711436586065559612) (lf 10268893319)) (node (lf 12148088997) (lf 117112149942421) (lf 3408169) (lf 12148088997))) (node (node (lf 11074117765) (lf 97318390276241) (lf 15906414757) (lf 3449251)) (node (lf 14161191059) (lf 139100905971885) (lf 2023603) (lf 14161191059)) (node (lf 119307817394327) (lf 7315497029) (lf 9445881521099734106334) (lf 119307817394327)) (node (lf 15503515783) (lf 122609976631447) (lf 3178813) (lf 15503515783))) (node (node (lf 13355786375) (lf 33538661720085) (lf 9076870068535266394278) (lf 3408255)) (node (lf 46732801187861) (lf 17248542881) (lf 2023639) (lf 46732801187861)) (node (lf 121506572181645) (lf 5302181903) (lf 3293443) (lf 121506572181645)) (node (lf 1433773) (lf 8255152219) (lf 3162443) (lf 1433773))) (node (node (lf 84122371432583) (lf 135252682260630) (lf 138554371571884) (lf 1277980)) (node (lf 117108525670533) (lf 116561924366468) (lf 8389615675) (lf 117108525670533)) (node (lf 2214830097) (lf 5839167571) (lf 3522841) (lf 2214830097)) (node (lf 15906218149) (lf 68725718556701) (lf 3473751) (lf 15906218149)))) (node (node (node (lf 1204359) (lf 16040452239) (lf 8523604055) (lf 3375473)) (node (lf 113261375774854) (lf 11658900734477227884572) (lf 202317522141232) (lf 136354877866086)) (node (lf 14429642887) (lf 180325276237832) (lf 1153060609606910140) (lf 14429642887)) (node (lf 12148056197) (lf 990909030104334484) (lf 3162411) (lf 12148056197))) (node (node (lf 13221798021) (lf 1466419) (lf 129757540286628) (lf 3187075)) (node (lf 29138736029715) (lf 8523341883) (lf 1859763) (lf 29138736029715)) (node (lf 972865490711134356) (lf 14832738501) (lf 9445881518900173848766) (lf 972865490711134356)) (node (lf 1333088032240467976) (lf 9076770979996205891734) (lf 3547567) (lf 1333088032240467976))) (node (node (lf 13355901063) (lf 11363464594523139899412) (lf 15638257833) (lf 3539327)) (node (lf 99516071190675) (lf 140750240579760) (lf 3080313) (lf 99516071190675)) (node (lf 8117414155484147122316) (lf 16040730831) (lf 3449251) (lf 8117414155484147122316)) (node (lf 1417261) (lf 104576584825608357357961242) (lf 3342667) (lf 1417261))) (node (node (lf 92918464454789) (lf 8254873627) (lf 7449927727) (lf 139648446742556)) (node (lf 7822122132367603810436) (lf 5302181895) (lf 13946306041455445753914) (lf 7822122132367603810436)) (node (lf 10805813401) (lf 5839151123) (lf 3522847) (lf 10805813401)) (node (lf 1433647) (lf 139103053766869) (lf 3277149) (lf 1433647)))) (node (node (node (lf 4630585349) (lf 3288719377) (lf 122610177982670) (lf 3482023)) (node (lf 7674566190327676371080) (lf 139100906021045) (lf 1007667) (lf 7674566190327676371080)) (node (lf 18143619751945) (lf 1794253) (lf 2089087) (lf 18143619751945)) (node (lf 56628003282983) (lf 52232641372183) (lf 3309867) (lf 56628003282983))) (node (node (lf 2617319431) (lf 12550840499) (lf 1612349146651181126) (lf 3391869)) (node (lf 46732801122323) (lf 17114325179) (lf 16712130791) (lf 46732801122323)) (node (lf 3959660571) (lf 14832738445) (lf 17249067257) (lf 3959660571)) (node (lf 1044931881915957412) (lf 119311441764505) (lf 3342661) (lf 1044931881915957412))) (node (node (lf 1677795335) (lf 99517749035156) (lf 1941613) (lf 98966247473176)) (node (lf 117110136283283) (lf 1613893) (lf 1153058410315186392) (lf 117110136283283)) (node (lf 4228128791) (lf 13893165199) (lf 3244301) (lf 4228128791)) (node (lf 7315234853) (lf 16846151899) (lf 3391829) (lf 7315234853))) (node (node (lf 42333143965709) (lf 16845889723) (lf 13503584176538181550126) (lf 117661971955796)) (node (lf 47830433718291) (lf 56630687948871) (lf 17114816731) (lf 47830433718291)) (node (lf 29140078370853) (lf 14430134419) (lf 3227941) (lf 29140078370853)) (node (lf 7449485359) (lf 121510330736797) (lf 3162467) (lf 7449485359)))) (node (node (node (lf 10000343173) (lf 11215841098488869093392) (lf 1892579) (lf 3252619)) (node (lf 1543675923) (lf 16980091061) (lf 1666398938913718322) (lf 1543675923)) (node (lf 1261025489527685128) (lf 5436448837) (lf 1720444884026638398) (lf 1261025489527685128)) (node (lf 11745435815) (lf 1540282755446259734) (lf 3391797) (lf 11745435815))) (node (node (lf 4764917767) (lf 1482805) (lf 131407277777063) (lf 3506557)) (node (lf 46730922074117) (lf 17114325167) (lf 17114783959) (lf 46730922074117)) (node (lf 119859250946194) (lf 6376005711) (lf 3187075) (lf 119859250946194)) (node (lf 1044931881915941000) (lf 119311374647448) (lf 3424585) (lf 1044931881915941000))) (node (node (lf 2751537157) (lf 104465551376534) (lf 1639378441399271468) (lf 138548666662936)) (node (lf 99516071190661) (lf 14295867589) (lf 140754200363224) (lf 99516071190661)) (node (lf 10551816850932691550222) (lf 663629) (lf 3375385) (lf 10551816850932691550222)) (node (lf 11879686285) (lf 51133398294557) (lf 3539285) (lf 11879686285))) (node (node (lf 95118293082253) (lf 1548349) (lf 131407076245678) (lf 139652204838996)) (node (lf 5838659603) (lf 127008023044231) (lf 68727731888189) (lf 5838659603)) (node (lf 99517413531813) (lf 1531274456545771588) (lf 3227943) (lf 99517413531813)) (node (lf 7449600047) (lf 995415378645057692) (lf 3359079) (lf 7449600047))))) (node (node (node (node (lf 141838207991812) (lf 11745419407) (lf 8523604059) (lf 3342701)) (node (lf 918828892453732493) (lf 68723570810925) (lf 202317522370640) (lf 2031736)) (node (lf 118207768879239) (lf 5436399625) (lf 14020088513050138345532) (lf 118207768879239)) (node (lf 11342749829) (lf 990910679573217476) (lf 3424553) (lf 11342749829))) (node (node (lf 13221601413) (lf 11879686289) (lf 129757943185604) (lf 3473785)) (node (lf 10403111059) (lf 139100905971869) (lf 2056419) (lf 10403111059)) (node (lf 119307280507017) (lf 14027432133) (lf 9445881521099734106302) (lf 119307280507017)) (node (lf 1035923583082487942) (lf 9076798002144061571270) (lf 3277117) (lf 1035923583082487942))) (node (node (lf 11208351879) (lf 1387141674136125476) (lf 9076843046387410583718) (lf 3441023)) (node (lf 46732801122309) (lf 17248526513) (lf 2039929) (lf 46732801122309)) (node (lf 6936696433977169445004) (lf 7449862223) (lf 3326211) (lf 6936696433977169445004)) (node (lf 1532077) (lf 6241869851) (lf 3244363) (lf 1532077))) (node (node (lf 92918464454791) (lf 1107989973884518550) (lf 1957999) (lf 126454307012636)) (node (lf 117110136348821) (lf 1630279) (lf 8523833435) (lf 117110136348821)) (node (lf 2214797329) (lf 6107603027) (lf 3244315) (lf 2214797329)) (node (lf 15906349229) (lf 68725718491165) (lf 3490135) (lf 15906349229)))) (node (node (node (lf 9798992004) (lf 1450033) (lf 8523604047) (lf 3408241)) (node (lf 26939175854089) (lf 12685107381) (lf 202317387923504) (lf 138555109113976)) (node (lf 963853893275631750) (lf 180325276221448) (lf 1153060609606779068) (lf 963853893275631750)) (node (lf 810742502202318980) (lf 990910679573102740) (lf 3195179) (lf 810742502202318980))) (node (node (lf 7231862348606289805445) (lf 3959857203) (lf 129757942939812) (lf 3219847)) (node (lf 46730922074131) (lf 8523341871) (lf 1728691) (lf 46730922074131)) (node (lf 972861642219094152) (lf 15906480325) (lf 9408965512754617893054) (lf 972861642219094152)) (node (lf 1333091880732508168) (lf 9076798002144061472918) (lf 3178821) (lf 1333091880732508168))) (node (node (lf 13356032135) (lf 1387141674136010772) (lf 136904835915945) (lf 85771570872336)) (node (lf 117108257235091) (lf 140750240579744) (lf 3080313) (lf 117108257235091)) (node (lf 8117414157133615890572) (lf 14027448463) (lf 3514795) (lf 8117414157133615890572)) (node (lf 3288703013) (lf 14967087323) (lf 3359055) (lf 3288703013))) (node (node (lf 92919001325701) (lf 12819341499) (lf 8523735119) (lf 98967321215016)) (node (lf 7822230220957683957892) (lf 6912925767) (lf 17114833147) (lf 7822230220957683957892)) (node (lf 10805813393) (lf 14430150867) (lf 3244321) (lf 10805813393)) (node (lf 3288719399) (lf 121510733455517) (lf 3342685) (lf 3288719399)))) (node (node (node (lf 2483200005) (lf 26941055115281) (lf 139652943790286) (lf 3539313)) (node (lf 7674638256168252850316) (lf 139100906021021) (lf 811091) (lf 7674638256168252850316)) (node (lf 10330320810210796666888) (lf 1794255) (lf 1720444884832075870) (lf 10330320810210796666888)) (node (lf 56627600613383) (lf 1540282755446358086) (lf 3326251) (lf 56627600613383))) (node (node (lf 4764803079) (lf 12148170899) (lf 1612349146651181094) (lf 3416479)) (node (lf 29139004497941) (lf 1564847) (lf 16712130775) (lf 29139004497941)) (node (lf 6107144219) (lf 15906480269) (lf 17249050873) (lf 6107144219)) (node (lf 8560081976655523119240) (lf 136903762043033) (lf 3211591) (lf 8560081976655523119240))) (node (node (lf 2751537159) (lf 846776247694688404) (lf 8389501005) (lf 1245208)) (node (lf 86321931657349) (lf 5704884293) (lf 140754200477928) (lf 86321931657349)) (node (lf 6375612439) (lf 16040845519) (lf 3244303) (lf 6375612439)) (node (lf 7315365933) (lf 14967070875) (lf 3424597) (lf 7315365933))) (node (node (lf 9887797121271134789636) (lf 12550824091) (lf 140203773452495) (lf 1736788)) (node (lf 1677910023) (lf 56630687883271) (lf 17114816699) (lf 1677910023)) (node (lf 29139809902597) (lf 1744981) (lf 3309861) (lf 29139809902597)) (node (lf 4228243495) (lf 139103053717661) (lf 3228003) (lf 4228243495)))) (node (node (node (lf 11074084997) (lf 11879702697) (lf 15906709701) (lf 3375481)) (node (lf 3422740499) (lf 12684992669) (lf 2056439) (lf 3422740499)) (node (lf 1261025489527668744) (lf 6241787981) (lf 14093884496544365527102) (lf 1261025489527668744)) (node (lf 11342766215) (lf 12617996332616565440534) (lf 3424565) (lf 11342766215))) (node (node (lf 4765048839) (lf 33538661834789) (lf 128108608413863) (lf 3539325)) (node (lf 46732801155093) (lf 12819341489) (lf 2089207) (lf 46732801155093)) (node (lf 1286173) (lf 7449747535) (lf 3195139) (lf 1286173)) (node (lf 385069) (lf 136354006220952) (lf 3457353) (lf 385069))) (node (node (lf 1677860873) (lf 135252682358950) (lf 16980484301) (lf 139648178307096)) (node (lf 117108257235077) (lf 117111747289221) (lf 2056315) (lf 117108257235077)) (node (lf 10551960982613844508686) (lf 663569) (lf 3408153) (lf 10551960982613844508686)) (node (lf 15906250925) (lf 68725718605853) (lf 3359063) (lf 15906250925))) (node (node (lf 112710479126669) (lf 33539064504349) (lf 139654017433774) (lf 1753174)) (node (lf 5838659591) (lf 117661570228358) (lf 68726792364093) (lf 5838659591)) (node (lf 95119098552453) (lf 1531274456545771540) (lf 3309863) (lf 95119098552453)) (node (lf 11879702695) (lf 1135028616763637916) (lf 3424615) (lf 11879702695))))) (node (node (node (node (lf 1106053) (lf 16040452263) (lf 69825364418639) (lf 3285391)) (node (lf 918828892453707908) (lf 68723570810909) (lf 202317522370608) (lf 2064508)) (node (lf 14429659287) (lf 180325276237892) (lf 1711436585126035516) (lf 14429659287)) (node (lf 12148121765) (lf 990910679573217428) (lf 3457321) (lf 12148121765))) (node (node (lf 11074183301) (lf 11879653521) (lf 129757943185572) (lf 3506553)) (node (lf 14161207443) (lf 139100905906333) (lf 2056403) (lf 14161207443)) (node (lf 119307817394325) (lf 14832771277) (lf 9445881521099733975230) (lf 119307817394325)) (node (lf 1384489) (lf 8191327264458147414166) (lf 3244351) (lf 1384489))) (node (node (lf 13355835527) (lf 1387141674136125460) (lf 9076870067985174806694) (lf 3473791)) (node (lf 83417800140907063963435012) (lf 17248526497) (lf 3080313) (lf 83417800140907063963435012)) (node (lf 8117414157133615939732) (lf 7449731087) (lf 3350935) (lf 8117414157133615939732)) (node (lf 1532079) (lf 6376087635) (lf 3260747) (lf 1532079))) (node (node (lf 92919001325703) (lf 4228358203) (lf 8523735143) (lf 136349911810076)) (node (lf 117110136283269) (lf 5839118407) (lf 8523833403) (lf 117110136283269)) (node (lf 1297054836503805968) (lf 5704933395) (lf 3326235) (lf 1297054836503805968)) (node (lf 15906218125) (lf 12839352759550854397980) (lf 3391835) (lf 15906218125)))) (node (node (node (lf 1089541) (lf 26941189333009) (lf 140202699612375) (lf 3441009)) (node (lf 82209907429028706310520840) (lf 12685107357) (lf 1007715) (lf 139654620758136)) (node (lf 1253401) (lf 181425459019852) (lf 1139548160517701820) (lf 1253401)) (node (lf 1368103) (lf 1761367) (lf 3244331) (lf 1368103))) (node (node (lf 1105927) (lf 3557187603) (lf 1892455) (lf 3342715)) (node (lf 29139004465171) (lf 1432213954964701230) (lf 1126035161941164210) (lf 29139004465171)) (node (lf 972865490711134344) (lf 13758931085) (lf 141304359002361) (lf 972865490711134344)) (node (lf 1333091880732491784) (lf 9076798001593970114710) (lf 3227973) (lf 1333091880732491784))) (node (node (lf 1122313) (lf 103366241173668) (lf 16712016041) (lf 1179664)) (node (lf 99516339626131) (lf 140750240481440) (lf 3080313) (lf 99516339626131)) (node (lf 2214813719) (lf 14966972615) (lf 3547567) (lf 2214813719)) (node (lf 4094042157) (lf 14832853147) (lf 3457359) (lf 4094042157))) (node (node (lf 92919001391241) (lf 12685107379) (lf 8523735087) (lf 1376296)) (node (lf 1237015) (lf 5839052807) (lf 16980599003) (lf 1237015)) (node (lf 10805780625) (lf 14295916691) (lf 3326241) (lf 10805780625)) (node (lf 4228259887) (lf 139103053766813) (lf 3318163) (lf 4228259887)))) (node (node (node (lf 4630683653) (lf 3288703017) (lf 1859683) (lf 3359091)) (node (lf 7674638256168252850312) (lf 12685058221) (lf 811059) (lf 7674638256168252850312)) (node (lf 1261025489527685140) (lf 14631420108) (lf 1720444884832075838) (lf 1261025489527685140)) (node (lf 1324083581899038726) (lf 1540282755446358038) (lf 3178801) (lf 1324083581899038726))) (node (node (lf 4764852231) (lf 1532083) (lf 1612345298024710182) (lf 3441021)) (node (lf 46731190542357) (lf 2089151) (lf 2040055) (lf 46731190542357)) (node (lf 10404369013426366930962) (lf 1695823) (lf 141304291885304) (lf 10404369013426366930962)) (node (lf 1044928033423917192) (lf 136903762026649) (lf 3375433) (lf 1044928033423917192))) (node (node (lf 22541666164741) (lf 103366241058964) (lf 8389500973) (lf 126454038577176)) (node (lf 99516339658901) (lf 5704818693) (lf 140754200477912) (lf 99516339658901)) (node (lf 6375858209) (lf 16040714383) (lf 3522833) (lf 6375858209)) (node (lf 11879686309) (lf 1810525) (lf 3473749) (lf 11879686309))) (node (node (lf 86321394720901) (lf 16845856923) (lf 140203773452463) (lf 126458065109076)) (node (lf 5838675991) (lf 12027736550504854511622) (lf 1144052860663316666) (lf 5838675991)) (node (lf 1315075283132653572) (lf 51132995624981) (lf 3326245) (lf 1315075283132653572)) (node (lf 3154436111) (lf 139103053652125) (lf 3309923) (lf 3154436111)))) (node (node (node (lf 13221568645) (lf 11879702673) (lf 15906709669) (lf 3408249)) (node (lf 10134659219) (lf 16980091053) (lf 2023651) (lf 10134659219)) (node (lf 88520954929301) (lf 7315529805) (lf 141304358887615) (lf 88520954929301)) (node (lf 15503532199) (lf 122610110881943) (lf 3506485) (lf 15503532199))) (node (node (lf 10134560903) (lf 33538661834773) (lf 131407143297191) (lf 3359103)) (node (lf 29139004465157) (lf 12819243169) (lf 16577781975) (lf 29139004465157)) (node (lf 85837127663781805736280084) (lf 6375989319) (lf 3227907) (lf 85837127663781805736280084)) (node (lf 483375) (lf 136354006204568) (lf 3490121) (lf 483375))) (node (node (lf 2751602697) (lf 135252682358934) (lf 16980484269) (lf 92369446043676)) (node (lf 117110136316053) (lf 13758931077) (lf 8523849851) (lf 117110136316053)) (node (lf 1318945) (lf 14027440332) (lf 3473689) (lf 1318945)) (node (lf 12684992677) (lf 68725718556749) (lf 3408215) (lf 12684992677))) (node (node (lf 112711552868493) (lf 68723570860085) (lf 7449976913) (lf 126458199326806)) (node (lf 10268893331) (lf 126457663250566) (lf 1711436586065690716) (lf 10268893331)) (node (lf 11611218085) (lf 1531270608053633044) (lf 3326247) (lf 11611218085)) (node (lf 12819243183) (lf 1826911) (lf 3457383) (lf 12819243183))))) (node (node (node (node (lf 1204357) (lf 16040583343) (lf 6376054863) (lf 3342703)) (node (lf 9961593105863934074886) (lf 68723570745373) (lf 1657385143260282928) (lf 2080894)) (node (lf 14429642899) (lf 180324605132808) (lf 1153060609606910172) (lf 14429642899)) (node (lf 11611185285) (lf 972894631594852500) (lf 3522857) (lf 11611185285))) (node (node (lf 13221666949) (lf 797232803100295312) (lf 127558517031076) (lf 3539321)) (node (lf 1220629) (lf 1564735) (lf 2056371) (lf 1220629)) (node (lf 720660063086346376) (lf 15906513101) (lf 9445881521099197104318) (lf 720660063086346376)) (node (lf 1333091880732508196) (lf 9076798002144061571222) (lf 3350935) (lf 1333091880732508196))) (node (node (lf 11208417415) (lf 1387137825643986964) (lf 16712016103) (lf 3506559)) (node (lf 86321931657363) (lf 104466222547104) (lf 3080313) (lf 86321931657363)) (node (lf 8117414157133615939724) (lf 100949364644900102929432590) (lf 3416479) (lf 8117414157133615939724)) (node (lf 12483674284) (lf 8255135771) (lf 3293515) (lf 12483674284))) (node (node (lf 84122371432581) (lf 8254906427) (lf 7449927759) (lf 138548935098396)) (node (lf 6641530511650192507012) (lf 6912860231) (lf 8255135803) (lf 6641530511650192507012)) (node (lf 88521223381137) (lf 6107619411) (lf 3522845) (lf 88521223381137)) (node (lf 8707709976289488437388) (lf 12839492372788972978204) (lf 3178845) (lf 8707709976289488437388)))) (node (node (node (lf 1409359877) (lf 3288719401) (lf 140202699579599) (lf 3457393)) (node (lf 6493974569610265067656) (lf 16980091067) (lf 1007699) (lf 6493974569610265067656)) (node (lf 18143619768341) (lf 1695949) (lf 1153060608667254972) (lf 18143619768341)) (node (lf 25841275035655) (lf 52232641470535) (lf 3260715) (lf 25841275035655))) (node (node (lf 1543577607) (lf 1482931) (lf 61029808136231) (lf 3375485)) (node (lf 46731190509587) (lf 1564859) (lf 17114800375) (lf 46731190509587)) (node (lf 972865490711117960) (lf 15906611405) (lf 17249067261) (lf 972865490711117960)) (node (lf 792726454291169416) (lf 136903762043093) (lf 3293509) (lf 792726454291169416))) (node (node (lf 22541666164743) (lf 103366241173652) (lf 136355080093864) (lf 92369177608216)) (node (lf 117108525670547) (lf 140750106263712) (lf 3080313) (lf 117108525670547)) (node (lf 2214780943) (lf 16040714439) (lf 3383707) (lf 2214780943)) (node (lf 7315267629) (lf 14967070931) (lf 3375445) (lf 7315267629))) (node (node (lf 24740957921293) (lf 16845873339) (lf 69826438291503) (lf 1474612)) (node (lf 1677910035) (lf 6912794631) (lf 16980598971) (lf 1677910035)) (node (lf 1351717) (lf 14698602707) (lf 3178789) (lf 1351717)) (node (lf 3288719375) (lf 139103053717709) (lf 3514795) (lf 3288719375)))) (node (node (node (lf 4630814725) (lf 3288670225) (lf 23757373539) (lf 3391859)) (node (lf 7674638256168252833928) (lf 12685058205) (lf 679987) (lf 7674638256168252833928)) (node (lf 1261021641035644936) (lf 1679437) (lf 1720444884831944766) (lf 1261021641035644936)) (node (lf 1324114368627269638) (lf 1540278906820018198) (lf 3375413) (lf 1324114368627269638))) (node (node (lf 2617434119) (lf 1466515) (lf 1612349146650951718) (lf 3473789)) (node (lf 29138736029701) (lf 17114325167) (lf 17114783975) (lf 29138736029701)) (node (lf 102814874558611) (lf 5436465223) (lf 3162371) (lf 102814874558611)) (node (lf 1044931881915957384) (lf 136354006221012) (lf 3408201) (lf 1044931881915957384))) (node (node (lf 1677795333) (lf 12013854871) (lf 7315497005) (lf 136349643374616)) (node (lf 117108525703317) (lf 1459212463857246212) (lf 136905708339416) (lf 117108525703317)) (node (lf 6375858199) (lf 663631) (lf 3178773) (lf 6375858199)) (node (lf 12685025453) (lf 68725718605909) (lf 3490133) (lf 12685025453))) (node (node (lf 95117487743109) (lf 9224227824150620029082) (lf 131407143362735) (lf 136353669906516)) (node (lf 47830433718279) (lf 127008023109831) (lf 2072701) (lf 47830433718279)) (node (lf 1315079681447600132) (lf 51132995510293) (lf 3211559) (lf 1315079681447600132)) (node (lf 7449468967) (lf 1135028616763703500) (lf 3342691) (lf 7449468967)))) (node (node (node (lf 10000375941) (lf 11879686313) (lf 15637979301) (lf 3424633)) (node (lf 10403094675) (lf 16980091037) (lf 2023635) (lf 10403094675)) (node (lf 119307280507029) (lf 6241755205) (lf 140204578824383) (lf 119307280507029)) (node (lf 15503581351) (lf 119311441649815) (lf 3522869) (lf 15503581351))) (node (node (lf 11208302727) (lf 29140480991253) (lf 9076870068535266394310) (lf 3383707)) (node (lf 46731190509573) (lf 17248542897) (lf 2023655) (lf 46731190509573)) (node (lf 85837127663781805736230924) (lf 7449731143) (lf 3252619) (lf 85837127663781805736230924)) (node (lf 163831125229612) (lf 6376104027) (lf 3539273) (lf 163831125229612))) (node (node (lf 2751668233) (lf 135251876954262) (lf 15906480301) (lf 116558702215196)) (node (lf 99516339626117) (lf 14295801989) (lf 8389615707) (lf 99516339626117)) (node (lf 2214830105) (lf 1728595) (lf 3490073) (lf 2214830105)) (node (lf 11611185293) (lf 51132995575837) (lf 3424599) (lf 11611185293))) (node (node (lf 112711552835717) (lf 68723570860061) (lf 7449747505) (lf 139652339056726)) (node (lf 118207768879251) (lf 5436399685) (lf 1711436586065690684) (lf 118207768879251)) (node (lf 99517145063557) (lf 1531274456545656852) (lf 3375401) (lf 99517145063557)) (node (lf 16040468655) (lf 69825364451415) (lf 3506535) (lf 16040468655))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x982347c2eb0725 0x104212cc2590942 0x12ac1e782630742 0xe86117825c84c3) (w 0xe521e7c4dd0a2d 0x123c1bc441186c2 0xadc0e3469189fa 0x123c28b42b18562)) (q (w 0x153c2ed83988d27 0x93a34ac1190ab2 0x103c1d14697852e 0x18fc2ed46998972) (w 0x18c234dc5b50bb7 0x12a422046318c66 0x119428a469d8942 0x127c25285208d3f))) (q (q (w 0x1a8e24b83948d43 0xdea352c4eb0a0d 0x18fc31e46a786c2 0xe9424f83aa8d53) (w 0x13f4318860a874b 0x2cc12243ab8906 0x1aae29986848c17 0x132431e863f0c35)) (q (w 0x13ac297850a8d5b 0x1262358c2990d5f 0x166a30ac54f0c2a 0x18442f046b38c42) (w 0x18cc2e846b58bfa 0x153e2a785968d6f 0x144a2cbc6210ba5 0x1aee1c986b9891e)))) (q (q (q (w 0x71a35ec4eb0a11 0x18fc30446bf843e 0x1b0e25a84d68d83 0xc342c885ed0b8d) (w 0x12d426a46c5837e 0xd041a286ba8d8f 0xd16153825c8683 0x164e0df85450b25)) (q (w 0x1aee2cc86330c39 0x962364c4bb04b9 0x8dc12e46cb8336 0x1b3e0ea81c68d9b) (w 0x962368c6330b31 0x17bc2eb46d38332 0x1b5e35b861c8dab 0x97a36cc63f0bf1))) (q (q (w 0xdf236dc49f0956 0x16440df46dd892e 0x1b7e25784d48b23 0x1224360c6c10c79) (w 0x1b8e36b84c48dc3 0xb3a372c4c104bd 0x18d2373c169053e 0x188431a46b38d66)) (q (w 0xc8c19384228dd3 0x7ec163432386ba 0x18cc2c046eb8402 0x34c09745818b32) (w 0x1bbe24b82448ddb 0x190c2efc6210bbd 0x18842dc46f18726 0x1bce30c853c8b73))))) (q (q (q (q (w 0xb5a37ac0030b1a 0xc342e085390b56 0x109c0f084608def 0xa840e346f98846) (w 0x183431085828df7 0x18361ea83888b07 0x170a148c2910df5 0x1bce18680030de6)) (q (w 0x94237dc2df0df1 0x18cc2db46fd845e 0x116c21246ff8ba2 0x1c0e0c2824c8e03) (w 0xa4e14982a5038d 0x150a101c2030111 0x8d425645438a8a 0x1c162ed862e8a8b))) (q (q (w 0x71a2f1c5ef0bc5 0x124c1be4707846a 0x1c2e27684ac8e13 0x134a386c16f048d) (w 0x1c4621d870f8962 0x174c2a4863509f9 0xebc268471386f6 0x13ce27981c689a3)) (q (w 0x15822dec5ef0b79 0x165c31a45618a9a 0x1404247837a8e2b 0x152c31a85d70e2f) (w 0x152e2cd859d0a92 0x14f629f853d0005 0x125c2a485d306f5 0x152c28082450c6a)))) (q (q (q (w 0x8040fd82c88a7f 0x91c24b837a8a93 0x174e0c681a88b37 0x9722ebc32109f9) (w 0x93238cc19f0e0e 0x15342c3471b845e 0x1c7602f83068b0f 0x6fa2a6c54d0b3d)) (q (w 0x61438d459f8dea 0x152e2a582448deb 0x16340df471f8922 0x170e2e1830c8b1b) (w 0x183a390c28b038d 0x18cc2ad460f8c22 0x1b7412347238b32 0x151e2a385990ba2))) (q (q (w 0x93a2ccc025049d 0x18442dd45d183ba 0x134a392c55d0b77 0x145a393c4b10a66) (w 0x1adc2ad47298922 0x14e429b80028e57 0x14e630885848a6f 0x16161bd872b0229)) (q (w 0xe12396c4eb0a45 0xb7c213472f87aa 0x1cce05b811a8e63 0x140239ac0790125) (w 0x46239bc2450922 0x29c1c447398e4a 0x8dc256473b848a 0xed426b473d86da)))))) (q (q (q (q (q (w 0x1d0631f857e8e7f 0x152e14280c10a95 0x12b23a1c36b074d 0x13fa139c27504e6) (w 0x1c8213ac4550506 0x6241284721852a 0x144c36084848e8b 0x1d1e236820f0d83)) (q (w 0x1a1a2c1c5830355 0x1c4638887498a62 0x152a3a5c36b070d 0x1c54280454b87c2) (w 0x3041f086a70e9b 0xebc26b474f850a 0x1d4e02f81aa8ea3 0x146e218848d0a35))) (q (q (w 0xe5c3aac4930861 0xb2c10e87208eaf 0xf843534759859a 0x142420e824c8d4f) (w 0xb3c11182b08eb7 0x754126475d8596 0x7560ed8509094e 0xdea0edc35b0611)) (q (w 0x1d3626e83e10e9a 0xdea3afc4650a25 0x4cc362476187c2 0x1b8428941318262) (w 0x111c20c84428267 0x11d40e346e18962 0x7fc0eb82268ec7 0xc2a3b2c2cd0596)))) (q (q (q (w 0x166438d47678dfe 0x2a3b4c22f0b33 0x111c269476b820e 0xa3414d81c68edb) (w 0x1dbe1688428851b 0x1dc621b86b5072d 0x1db23b9c0b50e99 0x1c94089476d8962)) (q (w 0x12c12f47258612 0x9400547758092 0x8bc127871b013a 0x1de61a7847a8eef) (w 0x10d20efc1df0295 0x1a6c183477b8926 0x1df620c84408d37 0x1b6c12e82010345))) (q (q (w 0xacc146477f8956 0x14023c0c2cd059e 0x153c31e478387c2 0x4ce26e81328a9f) (w 0x17e22fec6110bf9 0x107c1c345f98e82 0x1d0617184448c7b 0xad4291843904b5)) (q (w 0x1e16076825e8873 0x1e1e09680190251 0x1e26258844709ad 0x96a0fdc1fb0599) (w 0x1ba430f478b833e 0x137430fc4c50a02 0x1e362ed861a8dd3 0x1e3e17584c50732))))) (q (q (q (q (w 0xe523c8c3e10dd1 0xd843c9c4c50f1a 0x1e5e15781c68f2b 0x1e6625d82b504b5) (w 0xdea3cdc6ad079d 0x10a236bc4c50dae 0x7f4367479d88a2 0x1e7e02084428d9f)) (q (w 0xe1a371c6e30ec1 0x7421347a181ba 0x1e8e168830a803b 0xa3d2c35b0615) (w 0x1bc09845438a86 0x1be0b0813d027e 0x96a098c05d0615 0x97a09ec2b303f6))) (q (q (w 0xbac21b41fb8342 0x1ea6102825a8f4f 0x12ec27582b90a46 0xe84100825e8f57) (w 0x12fc3c547ad845e 0x1ebe25f83a08f17 0x1b8a3d8c61b0989 0x174412846e386c2)) (q (w 0x63415382588ba3 0x1ed623284848f67 0xe823dbc0d90e89 0xe823dcc4bb0562) (w 0xa423ddc2b50976 0x23a3d5c22f0f56 0x1d323dec03f0086 0x96a3dfc0b506c2)))) (q (q (q (w 0x18842fd47c1808e 0x18860ff84f28bf7 0x1f0e14e828f038d 0x1cb23e2c0c10ec1) (w 0x148a3e3c7c303fe 0x1740ed47c9894e 0x15a62d485688f97 0x10a23e6c4dd0a29)) (q (w 0x126c29447cf8946 0x10241e745278a4e 0x10e02182028a53 0x1342101c4b50741) (w 0x12d426944d18966 0x1d4625987508fa3 0x75234bc0d50d2d 0x127c13041d58542))) (q (q (w 0x1c6625f871884c3 0xd023bfc49f0efd 0xb0c3e34341880a 0x10e625d84388587) (w 0xa2a0c5410005 0x16240df40038a76 0x16262c581be8a77 0xc320dfc58f037d)) (q (w 0x1714186458b8b82 0x17062e3830c8b1f 0xd1a186c5c90619 0x17341a345c58b96) (w 0xf262f283c8868f 0x105a2e3c5f3082d 0x17d420b45c98bee 0x105e2f884168b97))))))) (q (q (q (q (q (q (w 0x13a224cc6170931 0x18fc2e244e98c5a 0xf2631983c88b8b 0xd1a24cc6330931) (w 0x17bc2af43478c22 0x159e2d485668abf 0x14ea2aac5a90aa9 0x18a42c5453b8c52)) (q (w 0x105e31484168b17 0x1622001c62b0005 0x18642b845898c56 0x15e630c85788ae3) (w 0x171a2d4c6190b59 0x18140df45ad8c32 0x163e302858e837f 0x15022d7c5ed0b5d))) (q (q (w 0x17b42e045418bda 0x15d62d385748b83 0x15f22b2c5a70ac9 0x169c2b6457d8b4e) (w 0x169e38c82588adb 0x167a161c2bb0585 0x5cc2e3c22d0456 0x2a2e6c24b048a)) (q (w 0x17b608085e581fa 0x6742f7c4bf0885 0x131c35d82448be3 0x17d615886c88be7) (w 0xe641b482ed0a79 0x10042e045f7872a 0x75c3104605880e 0xb0c15b82cc8c23)))) (q (q (q (w 0x88c3cb42b78f86 0xb0e16782cb043a 0xb2a30bc2b30599 0xd8c37942b7856e) (w 0x1cac1bf461986ca 0xff41d646218236 0x1adc36e82448c53 0x1c7c29f462b8da2)) (q (w 0x6440c9859e8a7f 0x18b627585248b3f 0x18ce111821d038d 0x116231fc2a7058d) (w 0xdfa300c5c10c02 0xd8c1bd46bb8642 0x14e629c86228dbb 0xcbc28544cf899e))) (q (q (w 0x1c7e297862c8e33 0x1832395c2a90a2d 0x4e40a3460d814e 0xb1c15a85348f2f) (w 0x13842804535859e 0x14aa3e9c27f0f8f 0x4243b547d58972 0x7b40f885148ed7)) (q (w 0x7b40f885188faf 0x1f6629786bc83e3 0x14123edc22f049d 0x2e408d47dd839a) (w 0xa5c33347df80aa 0xa643ed46678532 0x1f8e2b086268fc3 0x1c6a3f2c4cb0232))))) (q (q (q (q (w 0x129c28547e78532 0x1f8c26647e984a6 0x1fb61b583888fd7 0x1f723f7c05f0611) (w 0x13041d047dd839e 0x1fce2de86248fe3 0x14523fac2a70a2d 0xca41fd47f789ca)) (q (w 0xc7434847f9870e 0x128c29547fb8632 0x1ffe1b583ac8ffb 0x200614b80e30fb5) (w 0xe12401c2e30749 0x1af2402c36b075e 0xd3c29548078a5a 0x202e10384789013))) (q (q (w 0x2a38cc719100d 0x1374289480d86e2 0x204603d814a901f 0x96a409c34908f5) (w 0x10341d148158332 0x2066247861e902f 0x144421f87110881 0xecc26a4711895e)) (q (w 0x3b412c481b8966 0xeaa40fc18d103b 0x1b021d5c46509ba 0x212360c46509ba) (w 0x76400f83310282 0x1b5a00fc091012a 0x12ec15b408586c2 0x12fc0fd4095856a)))) (q (q (q (w 0x76602082fc8283 0x1b7a0fdc03f0f3d 0xfc09542b78a62 0x4141d3433184be) (w 0x25629780948dbf 0x13523cfc52f0e59 0x176c34748218a66 0x41436d83a89047)) (q (w 0x209e1a682fc904b 0xdc41d48829874e 0xb9c218482b8966 0x119428c482d88ce) (w 0x4a401e812e905f 0x20ce3bd868e9063 0x1422210c4210711 0x19c0934835883a))) (q (q (w 0x108a41cc0d3106f 0x1ea241dc4470832 0x3943a247a9840e 0x20fe1b583a8907b) (w 0x80a420c1a10dc1 0x1f0611784b50f82 0x67c23a87c90f31 0xa7c1f986ae8f93)) (q (w 0x211623585129087 0x11ac17283410b89 0x10c21a0c6a90bb6 0x15c42e145c58d6a) (w 0x14943d484f28d6b 0x1d12423c2b10a4e 0xa54381484981be 0x212e29885248e07)))))) (q (q (q (q (q (w 0x1d5a3d2c05b0f49 0x1b3a3abc5db0db2 0x76a426c71b055e 0x42441f41db80b6) (w 0x13743568514909f 0xefc1e2837a90a3 0x214e20c84ac878b 0x21561c180270709)) (q (w 0x452376c06b0dd9 0x1fcc18348578166 0x216625e83a88fe7 0x95242dc29f0a1d) (w 0xa74284485d8302 0xea242fc45d09d6 0xe9a430c3a7069a 0xe1a431c4b3075e))) (q (q (w 0xe12194c3850652 0x1241d347f98ff2 0xdac1d788658746 0x11c1d448678966) (w 0x21ae22f818a90d3 0x1486290880b0a49 0x2142405c29910b9 0xa5c42e486d88ca)) (q (w 0x21c60f2846090df 0x11823f9c7f30989 0xdbc432487383c6 0xe8e17e83a290eb) (w 0xcc243bc36f074d 0xb0412c43318202 0x10241c94879825a 0x21f6260826290f7)))) (q (q (q (w 0x97a43fc2b504b1 0x3741284881833a 0xfc02088249107 0xc4420940418982) (w 0x1cfe25a873e8623 0x20823a1c4c10e85 0x1bf2412c4b5076a 0x36400548858302)) (q (w 0xbe440648878192 0x203625e83a5074e 0x932444c1ff08f5 0x1afa126c1810462) (w 0x12fc12d46bf8436 0x151625f85449117 0x17c2014c0290315 0x30c2a1488d8832))) (q (q (w 0x9ac0e3488f8162 0x2246285850703c6 0x91242bc15f10ad 0xdbc40b45c78b8e) (w 0x3d43c948178972 0xedc094479386c2 0x2236224888c9127 0x2256251829f0a11)) (q (w 0x826104835508f1 0x45244bc4a70279 0xacc40a47eb8fd6 0x220c20f87a0902b) (w 0x13243f1811a883f 0x66c051810a8f43 0x1df60cf877c8147 0x4b235cc6b90729))))) (q (q (q (q (w 0x113426947e38082 0x226e22684d69133 0x932195c32b05c1 0xd3c17d424d8516) (w 0x227e2f8889d8882 0x2262450c23504b5 0x12fc3be48a3896a 0x12ec15a879e8efb)) (q (w 0x229e2598820914b 0xb3a26bc4b309ad 0xacc23d48a982da 0xcce19988709157) (w 0x217a431c36b10c5 0x12bc425485f8a5e 0x213e260884e9097 0x1c62415c0091055))) (q (q (w 0x12fc3e4471989d6 0xd0620283408f93 0x1c62423c4bb108d 0xae43e447198a5a) (w 0x1fee1ee87fa8f93 0x1f9a1a0c3570681 0x1294210487182f2 0xfcc285850f0fd2)) (q (w 0x107a151c0e30546 0xed426a849f0942 0x140438a8760883f 0x10c2210c491092e) (w 0x124c36b471585d6 0x40c07f800a8fd3 0x2400280ea915b 0x22be175839681d7)))) (q (q (q (w 0x31629b85570189 0xaa2abc1cb02ed 0xcce16f84290666 0x1112458c12104b1) (w 0x18623b1c4b70ec6 0x114c1bd837f05aa 0x7dc244461989f6 0x123c42248b383d6)) (q (w 0x12240e78600908b 0xffc28948b58906 0x102435c451389c6 0x10041ca48b781ea) (w 0x101436248b981ea 0x1134361440587fe 0x22f61e584129177 0x56a45fc2ef0869))) (q (q (w 0x1a7412f4087810e 0x52609c81489183 0x1634461c5790329 0xf2c1a98314918b) (w 0xcbc297879f0c5a 0x12ec14c87d90d62 0x232642f82b0918f 0x12a43ce48c7918e)) (q (w 0x232e25385068f3b 0x7960f281e30295 0x12ac24f810504b9 0x1d0e0828742919b) (w 0x233e2c585e707c9 0x19c3198077011d 0xbb444785c891a3 0x3cc29e48d385d6)))))))) (q (q (q (q (q (q (q (w 0x31604c80c491ab 0x9642fa81990e0d 0xf8406087368beb 0x14aa39bc6310da2) (w 0xb4c37948d78562 0x220625f888091b3 0x166a46dc18d0e81 0x189c30e854d0d6e)) (q (w 0x23762d685c28b37 0x6aa46fc10504bd 0x1a7a29cc4cb0a72 0x133c0d648e189ba) (w 0x238e05d8116899f 0x12cc433836b0745 0x200e40184368747 0x1d4a472c4550d89))) (q (q (w 0x148a2fcc4370bf2 0xc12473c531095e 0x17c3d148e985d6 0x23b601382e091d7) (w 0xa621280290845 0x1e7a477c0d3024d 0x32c095479f896e 0x1b6c1d340ff81fe)) (q (w 0x23c617587568db7 0x20ca479c22f04b5 0x41412c483385d6 0x23de02f81ac91eb) (w 0x21a240ec2a71039 0x164c30348698096 0x23e623486c48c0f 0x1c5247dc4dd09fd)))) (q (q (q (w 0x1dfa47ec68f0926 0x4a2025c3a50096 0x1bc43af477f81ae 0x124c2fd87148de3) (w 0x11943af86f10c86 0x23fe20486f185d6 0x1bca022c04505f9 0x8ac12149018152)) (q (w 0x241602f81169207 0x6aa483c05f0615 0xefc27e490983e6 0x3dc2a1490b89be) (w 0x9f427f40f181e2 0x243e362890d89c2 0x1d7a488c46d0b19 0x29c442491389ba))) (q (q (w 0x13f418d8482910b 0x183c30e863108a6 0x123421949158c46 0x2466232875f122f) (w 0x122a386c2290e19 0x5a43bf491b83a6 0x2476061853c8eff 0x31248fc03b0355)) (q (w 0xd843ca83930072 0x2486265861b0bb6 0x1fee3fd84530915 0x248e2c785e907cd) (w 0x150c1cb804f123d 0x1eec334491f81e2 0x6b40f58196924b 0x9407449278352))))) (q (q (q (q (w 0x6a2012c7e10fce 0x13c1cb89298076 0x6ec0cb492b81ee 0x249c2ab81770356) (w 0xc342be89268377 0x2412217c42f067e 0x189c2b0890581ea 0x155c495492d8996)) (q (w 0x15d62ba891f0a86 0x15042bb85730375 0x199c3ed491f8006 0x15d418683dd0ccf) (w 0x22e411c86270b0e 0xd84265861b0bb6 0x2ac05c80b5014e 0x6a42ab81aa9257))) (q (q (w 0x24be14b87da8aaf 0x24ac1bc82d30619 0xcf430e86b71172 0x2e40558575072e) (w 0x189c2c3861b0bb6 0x3d41b082390996 0x45a055c793125a 0xd841be83970602)) (q (w 0x189c2b080f50aeb 0x176c30e86b71257 0x1972496c4cb0c36 0x24b405380b5125e) (w 0x6fc2d140ab8156 0xce418641bf8512 0x15d41c880f10fde 0xdf418f83c50bb6)))) (q (q (q (w 0x189c2b0836106f6 0x16f430d861d0d6e 0xe463c984cb0c4a 0xe442bac0bb0cdd) (w 0x10c449343918156 0x1b142c483430aee 0x16260d481ad03d6 0x1543ef8153022d)) (q (w 0x15843c983910172 0x24aa05cc4cb0c4e 0x19ac05d861b0bb6 0x132c30e86b70172) (w 0x1eec32d40ab8156 0x15e40dd43918ca2 0x168e2c585c30ade 0x17242b7857d0375))) (q (q (w 0xf042d14417882e 0x247c04d84170c2a 0xb5417286f28137 0x132c411861a882f) (w 0xb9404d45a386c2 0x161c30d836105aa 0xe418f84cb0c4e 0x176c1c985a30602)) (q (w 0x1e541b084cb0c36 0x249406a892e8137 0x26c1be45a38cde 0x132c30e86b706f6) (w 0x644362409b86c2 0x231c32d42f185e2 0x97232cc6510cb2 0x1ecc417465d856a)))))) (q (q (q (q (q (w 0x684221466b9232 0x136c3fa825c8f27 0xacc0e347df8936 0x208e12e87f5855e) (w 0x2fc1ec83df0de5 0x249a48cc2e5118f 0x10bc40749258aee 0x29c33383dd07ae)) (q (w 0x3c00981a90072 0xe4c11c809b1242 0x186c35483610bb6 0x1e5426586270b0e) (w 0xe4c01c89190156 0x1e5430d80990bb6 0x8e404d83610996 0xa1c0fc858c801f))) (q (q (w 0x1e44407879b0fa6 0x10be106858c8027 0x8e404d80a70fc1 0x1e4617589268ccf) (w 0xe429e80130d09 0x1e541b085db0726 0x1874318861b0d52 0xe406286670996)) (q (w 0x176c1bc8393002a 0x187430d80990d6e 0x2ac1b084cb0f2a 0x3e00782390136) (w 0x4e0b881cd0495 0x1632062c4e50e55 0xc320f8c01303e2 0x146428b833f09c6)))) (q (q (q (w 0x5c418081ac867f 0x7c419f82ab0b1a 0x189c2a68587018a 0xdec1be831f0d52) (w 0x150c29e861d0d6e 0x186c2ed83930072 0x7c63ca83610996 0x19ba19fc015123d)) (q (w 0xc043c8400f801e 0x5cc07c81f089cb 0x1ecc39441f18f2a 0x7c412383010352) (w 0x189c2a6858701da 0x186c2ed83930d52 0x1adc1b0837d0f2a 0x224a0f8c4cb0c3a))) (q (q (w 0x3b41c683730986 0x19840b480a70f2a 0x3c32981f10182 0x15e4493400f8156) (w 0x7c60d4858d05e2 0x83c0d581f7090d 0xc2bb84e485e3 0x197625d865c890f)) (q (w 0x116411582f10b19 0x172c1e083d70c2a 0x180c175841705fe 0x150c29e85410602) (w 0xc7c1b0817302e2 0xdf42c3848685e3 0xe4c01c861d0d6e 0x1e541b0861b0bb6))))) (q (q (q (q (w 0xa22243c4cb0c4e 0x7c42d083d907ae 0x6b400981eb0a76 0x8ac24380110352) (w 0x161c17882470496 0x188c30786270a9a 0x1adc1bd837d063e 0x176c1c980390c3a)) (q (w 0x1e541b084cb0c36 0x179c172858a8027 0x2372144c31f07ce 0x13e430a82e505d6) (w 0x4a144c31f0512 0x4e04d879501f2 0x1cb204dc4bb04c5 0x1632178c4bb056a))) (q (q (w 0x170a243c215041e 0x10ba2d0c3dd07ae 0x59404342138426 0x172e13e8902885f) (w 0xcfe1758301067d 0x140a1c8c5a30721 0x10ba2d1c4e104fe 0x99c18d830b00ba)) (q (w 0x13a413483e7037a 0x56a0dec5eb0782 0x56a0fac1f303ea 0x7d40d381ef03da) (w 0x21a133c5690b0e 0x21e2b48267055a 0x59404383c30269 0x8ac11f892700ba)))) (q (q (q (w 0x234c2d081bd0c2a 0x15a42c382e505d6 0x223c1b085db0726 0x15ac2b185530b4a) (w 0x30c00185770a7a 0x56a043c3770182 0x84c0f781ed02ca 0x5940a7808c82b7)) (q (w 0x21c313408d83ea 0xe404c86250b7a 0x131430d85db0726 0x6aa043c79506c2) (w 0x139c2c6815b011a 0x8fc0398615078e 0xb4c272841702e2 0xd8418082ff11a6))) (q (q (w 0x14f42b585510182 0xe406180030aee 0x161c04383790132 0x1adc31385550ad2) (w 0x186c2ed83930c3a 0x2ac3ca8361098a 0xde2039c013001e 0xd84172833f118e)) (q (w 0x189c2c380991242 0xe4c01c861d0d6e 0xd84262861b0bb6 0x15f40cb40878f2a) (w 0x23617282eb061a 0x2ac04380bf0721 0x1e540768013001e 0x1ac4342400f80e6))))))) (q (q (q (q (q (q (w 0x105a009c6870cde 0x223a039c2d305da 0x1cc186839701f6 0x1ce058836105a6) (w 0x24a2043c4070802 0x53e07d83970066 0x101c200830d111e 0xad438f415b86c2)) (q (w 0x8ec30a41bd8976 0x12ec15a862c83df 0x84e297868683eb 0x1a1410981f50d0d) (w 0x92a0fac00f07fa 0x7d211dc1710502 0xc320fac00f0812 0x8b42a18267880e))) (q (q (w 0xc3407c854284d3 0x9141448397080e 0xdec1ee87c504d2 0x176c35b837d078a) (w 0x189c2a6861d0c36 0x6aa134c3610996 0x1b14029818f041e 0xe5c0178308831f)) (q (w 0xa0619e802f8672 0x53c0b8822b031e 0xa24017818e855b 0x5c4156824504fa) (w 0x18942de8269029e 0xf141bd83dd0f8a 0x186c2ed86b706fa 0x189c2c3854d0c3a)))) (q (q (q (w 0x1622017c3610996 0x8ac14181eb03e2 0x92c0d481ad092a 0x40b98011048e) (w 0xdf41e283dd005e 0x189c2a6858706f6 0x187435b861b0db2 0x56a017c3610996)) (q (w 0x12441bb85030642 0x56a0c7c23f047a 0x63c1bc815b87ba 0x18c43138587047e) (w 0x187435b861b0bb6 0x63e01783610996 0x1492043c5db010d 0x186a0f5c4bb056a))) (q (q (w 0x7d401784cb010e 0x223c1334087801e 0xbb4029830683e3 0x7b40b2815884cf) (w 0x13843628135041a 0xd40d585ad0c2a 0xe5c019803b05e6 0x15b42b285db01f6)) (q (w 0x15a42c385a1061a 0xd84265861b0c4e 0x7c420383dd077e 0xefc1ee815b02e2) (w 0x2c40c7808706f2 0x161c00780ab005e 0x1f1430d85db0c4e 0x132c30e86b703ea))))) (q (q (q (q (w 0xc040dd402f86c2 0x19ba019c397115e 0x21e34280358fce 0x14c2ab8037072d) (w 0xa042e0857305da 0x101c37980378002 0x15ec01941358802 0x181401b80990ae6)) (q (w 0x562008015026a 0x15c429e8177029d 0xd843fd87dd090e 0x189c2c381a5005e) (w 0x176c30e86310d6e 0x132c311860f0c36 0xbc00a83210b46 0x189c2c381a5001e))) (q (q (w 0x16f430d85db0c62 0xde405f80af0c4a 0x132c30e86b707c2 0x5a4330400f86c2) (w 0x19bc4978660802b 0x694017800f0067 0x3e0d281f5014e 0x8bc37186970cc1)) (q (w 0xbc05c86530cde 0x6940fa800f034a 0xbe3d488d6801f 0x198411780d504a1) (w 0x193a01bc6530cde 0x19b204cc00f0156 0xa5415840ab801e 0x2e615882ca815f)))) (q (q (q (w 0x9e4128879d0a09 0x198205fc85d0302 0xb4405f413590de 0x187435b863106f2) (w 0x87c15840bf898a 0x1a120a7c2cb059e 0x2fe0538361017e 0x19bc0acc0c10029)) (q (w 0x59615a82c682b7 0x1adc2ed807306f1 0xd84262861d0c36 0x2fc3378401080e) (w 0x15d2039c0850156 0x1b5c05386531016 0x21604c807306c2 0xa3c15886bf0599))) (q (q (w 0x266297814f053a 0xb2205fc3210905 0x93442f86bf0562 0x2620a7c52f0532) (w 0x2ac0a786d702b6 0x1ce042807306c2 0xb3c16582af0d7d 0x1f0c35f8616810b)) (q (w 0x1a1a042c085051e 0x28c12d407380e6 0x17d40e3823504ee 0x124412140998976) (w 0x2ae2ba86528147 0xba051c0a30a01 0xbe14884eb0976 0x1faa0a7c1810e35)))))) (q (q (q (q (q (w 0x27409a417782be 0x1eec3cc819b0216 0x1cc1c683e1045e 0xf54009800f0cda) (w 0x17b43dc401380e6 0xba09ac17902fe 0xf84342871b0542 0x4c0868135006e)) (q (w 0x1cc1fe800f0cda 0x24b2009c66f045e 0x4c11c86530156 0xbe08086ca8027) (w 0xedc37685e50251 0xde330866d071a 0x31e06380d30015 0xdcc15a802f006e))) (q (q (w 0x19b400981690986 0x1cc1f08661001e 0xbe44686808027 0x4c34283fd0379) (w 0xde07a81768027 0x1a1a039c297029d 0x87c04c40138026 0x26615a82c90436)) (q (w 0x1942069c0ed0f75 0xf22069c0d301ea 0xbac017413589be 0xb8c007866d005f) (w 0x132c30d85db0726 0x20a009c01306c2 0xae015845b08ba 0x4a041c4690911)))) (q (q (q (w 0x1f8434240138812 0x63e16a88d882ff 0x12120ddc46d0a29 0x1a6c1c941ed88da) (w 0xb8c01741f185d6 0x131430d85db0726 0x3c336801306c2 0x4e18d8304801f)) (q (w 0xbe225889d0885 0x7d622187790881 0x83633280b50cad 0x93633080b50ca5) (w 0x208a134c2070ef1 0x19ba140c22f0ba2 0x20543904289910a 0x228a148c24f051f))) (q (q (w 0xc7c49142a18a62 0x1408080e8855b 0x1e6434640e9813a 0x1c84280819909ba) (w 0x2174179c22f04f2 0xf843b086d50c72 0x53a19ec7e10d16 0x1d8436a863905e6)) (q (w 0x364012868b07c2 0xdcc04e80e90016 0xd840078665067a 0x1c843fa86d2804b) (w 0x27c00542f3852a 0x9640e3819b04ee 0x208c3fa849b0da6 0xbcc2cc871b02f2))))) (q (q (q (q (w 0xd84332833d004a 0xa42012c22f001e 0xa3a13bc4b5045e 0x1da4005428f845e) (w 0x9dc04e80e9051e 0x3a601284b506e6 0xa3c41181790e35 0x1cc01284b501d2)) (q (w 0x17c2012c289045e 0x964225869d04d2 0x1ce25a825f0952 0x1c3a012c0250cdd) (w 0x11740e340e98896 0x9a60b582c682f3 0x109c21280270655 0xa2622988e484ef))) (q (q (w 0x1982147c2e10df1 0xee415b429187c2 0xbce0ce8072858f 0x912195c47305f5) (w 0x674017433d8d46 0xcfe00b862a805f 0x220412c851d0d39 0x1dd40054377833a)) (q (w 0xdde225837686f3 0x222a1c8c00f0d05 0x118c225819d0d3a 0x14a44078681054e) (w 0x10442f186470ebe 0x14c434384dd0812 0x23fc34043b781da 0x14c434382f309ba)))) (q (q (q (w 0x1b12179c391076e 0x1a2a1dbc3dd07ae 0xbce00782f30d56 0xbac347848d0b89) (w 0xafc45043c18de2 0x57c2c242bf8d7e 0xba1e1c66507c2 0x3f412f402f896a)) (q (w 0xe4417988a2878b 0x1b64354866a85e7 0xdf4156837a878f 0x2662758098855b) (w 0xbce17985330721 0x228a1e0c4650781 0x1db434042f385e6 0xe341b983b88793))) (q (q (w 0x19aa1f3c4b51042 0x1b64354839501da 0x1dbc0f844018bb6 0x117402e8409112a) (w 0xabc3fa864d0d9e 0xa7c37382cb0586 0x56c33681f18cc2 0xf9c11c83610182)) (q (w 0x7c20adc3c905e6 0x107401541f1802a 0x232c00582cd0c66 0x3f4090811f046a) (w 0x96412d81230202 0xf54168818d054e 0xdec1be84370a36 0x178c35b85fd0c8e))))))))) (q (q (q (q (q (q (q (q (w 0xd841c985dd0bc2 0x11940f8813b0812 0x12d4336882109a6 0xf9c1e4815b05d6) (w 0x1492015c2f306c2 0xb1c32d411f9192 0x48e015838d06e6 0x18b205cc1690171)) (q (w 0x2e41fc82b10796 0x2e638c86af10be 0x8140ff88b10599 0x13ac3e182b10a46) (w 0xdcc05c8821053a 0xac09184b50d0e 0x148c1a9862c8057 0x129c41a40b989d6))) (q (q (w 0x134c3378255049e 0x56e14c866e8247 0x23ca091c4b50246 0x10dc28d818d054e) (w 0x17842f185fd0c8e 0x119417584090726 0x12d426984470caa 0x7c627b86590ca2)) (q (w 0x71c27782310eb5 0xb3c0fe866f03aa 0x4940ad84d30596 0x48c0f884b51042) (w 0x121a015c02b06c2 0x14cc01541238a7a 0xdcc1dc84d48057 0x14cc015810d071a)))) (q (q (q (w 0x7560c287f48057 0x962015c4b50055 0x8ec2e641f1840a 0xabe10284788463) (w 0xe42163c723022d 0x11d43cf402b8056 0x11e2167c8c90f86 0x1c403742f383fe)) (q (w 0x7fc3be406f827e 0x21c43fa888a80e3 0x1af209fc22f033a 0x1c8c12541ff88b6) (w 0xf9e25f88c08793 0x104627683ed0a19 0x1cb220bc2eb10f5 0x13bc0bc442f88f2))) (q (q (w 0x141c251802882f3 0x13e0278118891b 0xa4c28581790a1d 0xa4e05c842e82f3) (w 0x90a217c46711f1 0xf4c09c424382e2 0x126e1d8874287a7 0x3fa272c22f0f6d)) (q (w 0xaec42640ff8762 0x139e1b388b88577 0xe8a274c4bb11ad 0x130436d43a3875e) (w 0x10861f0842089db 0xda281c4a70fbd 0x14bc04c45078166 0x236176808c8133))))) (q (q (q (q (w 0x1cda28dc16d11a1 0xee43c4451d850a 0x74e0e984848a4b 0x91a238c60708e1) (w 0x11cc388452982e6 0x1f2a2a8c419088e 0x245c34f45538b76 0x155e0e4858c8aab)) (q (w 0x158e24e84a904b9 0x2e2018c031032d 0x111c39340b9856a 0x15961f9885a832f) (w 0x1a0a2b4c2cf0d5d 0x17c3d0456b832e 0x24e31980928adb 0x67c2b9c22904c5))) (q (q (w 0xa743e182450fea 0x71a2bac4bf04f2 0xfbc18a4577833e 0x5cc49343e987d2) (w 0x1d4070814a87df 0x1584482866c8af7 0x194c2b584c90c4e 0x6741bb80728ad7)) (q (w 0xbc02485f080e7 0x22240d9402f8896 0x7f60fe81c68afb 0x16160ce84bf113d) (w 0x6c2074c53301d1 0xaf43fa850903c2 0x6744408259094e 0x3a43414509810a)))) (q (q (q (w 0xd3c2be45898ad6 0x1a7412385f102de 0x15f60ce82290952 0x12a42be81fb0b09) (w 0x15d428441fb897e 0x15842a6811501da 0x2140ae84c90c4e 0x7ec3c28116810b)) (q (w 0x6dc2b0854d009a 0x132429782bf0c4e 0x2160ce84bf010a 0x19ba04cc2cf0131) (w 0x15ac224838d010a 0x8ac12240858b12 0x1114254888a83f7 0x1a4c1718463054e))) (q (q (w 0x1aa41ca83990d72 0x1ec415fc4bf0bb6 0x26432d819d0812 0x1d041c94509871a) (w 0xe4e28c869308c6 0x131430d85db0d52 0x97c15384a90812 0x196c28480ed04b2)) (q (w 0x67425f838d0132 0x195a04cc56b010a 0x15ac042809901d2 0x26616c8314810b) (w 0xafa074c04904b1 0x14260ce80f50812 0x170c1c4835911d5 0xe542fb835f06ce)))))) (q (q (q (q (q (w 0x15ae00189248713 0x102445b846b0711 0xfcc284866d01ea 0x29c01586730cc2) (w 0x176c04280b70166 0x18942de861b0d52 0x13a1c4c6830992 0xe24337404f81ee)) (q (w 0x112c03987d08713 0x65e0cb838880e7 0x65c33088430d0d 0xac33980850166) (w 0xd9c1ca40858cde 0x115c488419787fe 0x121c1ac848b0912 0x3ec2fb43898b86))) (q (q (w 0x21432940fb8a7a 0xa9c2048392810b 0x12fc12f82590952 0x32c06d800a88af) (w 0x102428188528197 0x1aa425f836d046e 0x6ac10b864c8a13 0x6aa2bac04d00ce)) (q (w 0x5b4326821700ba 0x14240058575024e 0x32c0ce866d031a 0x176c35484570342) (w 0x132430d86270b0e 0xd9c2fb838888af 0x674422866d072a 0x31400682bf072a)))) (q (q (q (w 0x40407e800b0812 0x1aa4307845701da 0x132430d86230bb6 0x115e04286830d0e) (w 0x1cfa284c7f50b4d 0x2160428457088e 0x136222bc4bb0171 0x176c19e441f883e)) (q (w 0xcf62ad85590da2 0x136607a80b310ae 0x4522bac81f0731 0x12ac12d433d867a) (w 0x754164449f893e 0xf261e4811a83ab 0x107a2bec7390611 0x102426c441f876a))) (q (q (w 0x141e283865289b3 0xbc41fe846311f9 0x176c2b48681037a 0xfa4265861b0db2) (w 0xbc634384570d0e 0x1b1a2c2c09d01cd 0xc40d34589876a 0x8740b682cc8063)) (q (w 0x1d7c24784008b47 0x1bc424783c08803 0x1144227848c8783 0x1236261842d0f6a) (w 0x20bc32982a70b45 0x85c326840909b2 0x214340848d09b3 0x1aa4311860f0a22))))) (q (q (q (q (w 0xa6433784c70c36 0xa743e1829f0cc2 0x1236336827905e2 0x2b405e81930a85) (w 0x18040b8823b034e 0x144c244831d061a 0x15342c384650f6a 0x183c30d86a90c4e)) (q (w 0x1364056c4c70c46 0xfa419a80850d02 0x131c30d86a9091a 0xa643e186610cde) (w 0x9e433684f7053e 0x1d7a05ec2f10a22 0x136c04286810812 0xbc428880bd0a16))) (q (q (w 0xbc428880848533 0x19344548506863b 0x1a04056820b042e 0xa641f48335063a) (w 0x8e4263861b0d52 0xbc405e866d09ee 0x13dc06e817e815b 0x1fd440f8114863b)) (q (w 0x614053815f034e 0x13dc043817f02de 0x133431385870ac2 0xc76337831d0ca6) (w 0xc7410581d5010d 0x19b427b80ad0cde 0x1aa414c4087817a 0xfcc15184c70c36)))) (q (q (q (w 0x1b22043c0870cc2 0x3ea056c22901da 0x3c205ec5f701f2 0x15439940f980aa) (w 0x10ac20c844e80ab 0xb44228816f0852 0x174098848b035a 0x14dc2d5405d842e)) (q (w 0xc1400882d681f7 0x2a42a140118612 0x1aa42004131816e 0x756175871c835b) (w 0xbc214cc4090781 0x10240d642a38426 0xa8c0d6c4c50c36 0x57c08c42f18d02))) (q (q (w 0x14bc042430581ea 0x1f84043c08705e2 0xcd60af856c863b 0x37407186530cc2) (w 0x21c336831d014e 0x21428882a2810f 0x21604382f1027e 0x1652043c2df0851)) (q (w 0xd3c23c413f8a76 0x112c1bb87d08547 0x1c6c20e880685e3 0x146218ec7d10f56) (w 0x96427682a707fa 0x10061d988a686ef 0x10760aa81570229 0xbf41d6444b8176))))))) (q (q (q (q (q (q (w 0x1366356880e891b 0x1e82283c6ef06f5 0x152412d453780b6 0x10642bb84448b47) (w 0x169615581ba8aef 0x1452121c2830485 0xd6c02e454f8a9e 0x164c301845880bb)) (q (w 0x16ae223842688b3 0x71c279826d0871 0x1f2416682cb03ae 0xa340a5426d856a) (w 0x169c10383e68873 0xa222e2c1c1033e 0xaba270c4e109be 0x129c42588e706a6))) (q (q (w 0xd4e15a865d04b2 0x42a2eec2350c65 0xd6c32645e1813a 0xac04286728bc7) (w 0x4e18f80128bcf 0xea22f5c2d908c1 0x1304082849b104e 0x10a22f6c3b106d6)) (q (w 0x2c448e45f188b6 0x238440e87568163 0xe622fac6a908ca 0x1e8c3f645f785ca) (w 0x8622fec0a70222 0x114c348413f827e 0x13e42f9460385a6 0xf5c28044f98922)))) (q (q (q (w 0x180e1ee86028c0b 0x110c21f820508f5 0xe1e1d783868c0f 0x1d4a30ac05f11c5) (w 0x129c12e46178416 0x18ae25782b503d6 0x149c16686110595 0x15de3d485768c23)) (q (w 0x79421481dd03bd 0x17cc248861e83bb 0xe5a0efc2850166 0xa1c27f41e5891e) (w 0x1e62316c5930512 0x11e11787bb008e 0x28a001c0a90005 0x23a051c6d10c62))) (q (q (w 0x5ac047c0970696 0x87610e828c8c67 0xe1a31cc44d0e7d 0x1c1c411438786d6) (w 0x2cc142824a8c8f 0x4e61e681388c9f 0xc6416b43cd8296 0x16ae20c85aa8633)) (q (w 0x72e0e681cb0495 0x1946187831307f5 0xeda32bc7650a45 0x138c3af465988d6) (w 0x17143bc83e68ccb 0x1407343e7873e 0x134420d856481cf 0x10dc0c685f48837))))) (q (q (q (q (w 0x1aa4204891289a3 0xa241f284fc8acb 0x17a415582a90c5a 0x100c26e830d0b1e) (w 0xbcc16443e58816 0x85424542c98a46 0x1e0410e82c285e7 0x21440ab880e843b)) (q (w 0x205c43a82fc8587 0x15c028853c8b1f 0x17a626086de8b8b 0x17d617782e7031d) (w 0x2e2316c6a10d31 0x12e408f40b98972 0x14bc05c411f8a5e 0x12ac12b83ac8173))) (q (q (w 0xc46187831084af 0x2162333c17d035d 0x41c12f468b85f2 0x2a347c4c1046e) (w 0x1a464338863013a 0xb5a073c00901cd 0xc6418346938b52 0x13c429043198612)) (q (w 0x1a5e16f87ec8a43 0xebc42a86911009 0xcb4170469986d6 0x2dc00140238046) (w 0x6401e800a8007 0x129c12d4019813a 0x1a6e25d852b065b 0x7f613581d703f9)))) (q (q (q (w 0x76643081d90751 0xd3617d834d1011 0x98a34fc0ef11a9 0x12fc0cf877d040e) (w 0x9ae13587da8d43 0x28413580a50f5d 0x1f6c04e87ae814b 0x294256826f04e2)) (q (w 0x2961178419097e 0x78c12980d104ed 0x67c0e38185084a 0x9ae052822f0832) (w 0x98c256851f1155 0xd3c117809d0142 0x106413584410bde 0x78c12940a1897e))) (q (q (w 0xbea0f1c185084a 0x78c0e386a1020e 0x17bc220834f0142 0x12fc00480a504d6) (w 0x1d12050c22f0832 0x2a052c18904ee 0x2941bc84430342 0x2841178419097e)) (q (w 0x624398800a814b 0x11040d082538016 0x12fc05280a10832 0x78c1c0842684d7) (w 0x147c15884ad030a 0x12435082630ef2 0x106412981a10bde 0x12fc05280a1045e)))))) (q (q (q (q (q (w 0x17c3f940a184d6 0x12fc17c8792814b 0x94e1b7870a83c7 0x62418a82dd0be1) (w 0x9ae347800a84c7 0x106425f825304c6 0xbe4050843b045e 0x8bc445426385ee)) (q (w 0x79a137c0a10876 0x1c840c2845f00fe 0x1fd415d868f06f2 0x12fc137822f0566) (w 0x10a203fc0a10876 0x1d142cc802710e6 0x12fc34783790312 0x28421d822f0832))) (q (q (w 0x97a03fc26300fe 0x8bc25f87750216 0x13941e283788217 0x17443fa4185845e) (w 0x2740854263845e 0x8bc445825f04c6 0x12fc050843b030a 0x15dc390407f80fe)) (q (w 0x12fc3ed85d10516 0x11ea050c07f045e 0x1bd2085c4f50626 0x81c0c2c7f50e42) (w 0x106425f81a1088a 0x684117825b00fe 0x4040a04263897e 0x1ebc3d681848283)))) (q (q (q (w 0xa542bb426f897e 0x2c2cc828b0e42 0x284131826f013a 0x1fe03f822f097e) (w 0x27606680df0015 0x2862a580c10841 0x16aa066c0990845 0x106404c80cd10d6)) (q (w 0xf5c09a40cd888e 0x8d436740df86c6 0x93c119800a826b 0x115a12ac2550312) (w 0x12d441042638a5e 0x9c60e1851a84df 0x612145c5310c55 0x14b418e41858566))) (q (q (w 0xaee08087e28563 0x28216ec40f0c59 0x58403740a1850a 0x1760d2805c80df) (w 0x5862e081bb0b21 0x140218ec8dd0931 0x12321a7c4df077e 0xdbe2608009020e)) (q (w 0x19ca1c0c7f504b5 0xebc0b5811b049a 0x1d4c10b87890c9a 0x161c2b0865300be) (w 0xa14305424d82ba 0x108622c8482878b 0xce619d8339101d 0x10da19dc10910f9))))) (q (q (q (q (w 0x1e620fcc1f303f2 0x404136813d0346 0x3ee07d8318827b 0x89a136c2fb0c0d) (w 0xb2c0eb8657112e 0x150a0ebc2b5059a 0xd940c7422782e6 0x10ee1bf837b06c6)) (q (w 0x4f222bc22f0dc9 0x48416681d70bba 0x1db415b84d306a6 0x14c415a84bb1132) (w 0x45407c811a8243 0x11a40c8843281f3 0x4f61ad857c822b 0x75e187831307ed))) (q (q (w 0xade178839f1119 0x1512166c20f076d 0x1972178c1c709e6 0x10f42954353846e) (w 0x1e34457443d875a 0x60c2274459898a 0xbca22fc4230852 0x15c18542f388aa)) (q (w 0x16c0b187e4891b 0x13ce1898520895b 0x120c24481cf027d 0x1161a88044827f) (w 0x175a0e7c7210cdd 0xd0c0b0431f863e 0x19ba0b0c3cf0a2a 0x40c345434380fe)))) (q (q (q (w 0xf3e117888286a3 0xb14127811d0741 0x12d4363822f0582 0x93e20684f2823b) (w 0x13ce07080cf0015 0x146e25c840d10ed 0x166a28fc2370015 0xf412c45218176)) (q (w 0xf340a1403d807e 0x21a443f403f8536 0x1516400866e879b 0x152e15482ab0d89) (w 0x6a22bbc5e70cf5 0x14c423d457d82e2 0x16ac2f584248b83 0x17460c584470832))) (q (q (w 0x204c23d83550e69 0x2dc48043558382 0x175e37f837e88f7 0x3a60d080e91081) (w 0xc52017c02f00e5 0x42c2788551019a 0x70420c84b10e7a 0x1ce03f85d10386)) (q (w 0xf9a014c4610051 0x22ec446802f056e 0xbe2238419033a 0x210437d80730015) (w 0x10642e08779061e 0x1db42988533088e 0x33607482fa80e7 0x67c23b82070dc2)))))))) (q (q (q (q (q (q (q (w 0x1ce3c483af00e6 0x9b2074c10d0a49 0x7840c5830f000a 0x12c441d85ab0df2) (w 0x10e2085c4470832 0xc4c23b88ed07ee 0x181a103c023061e 0x12c410388ab019a)) (q (w 0x14c429984470832 0x75c0a540cd8eda 0xa340d080c705f6 0x3343be8441087e) (w 0x8c3a78661002a 0xecc339810b0cf6 0x106425886530e7e 0x1e2403f866f088e))) (q (q (w 0x14c434384dd0a66 0x3a4066c76d0d56 0x70c27a873c81d3 0xbec014800b0626) (w 0x10fc16c82df0342 0x3a4039810b0882 0x1fc22384190962 0x1ce3b685310a66)) (q (w 0x5bc1ea82770295 0x93435b81a906fe 0x16fc2db828d0b0e 0xf9c183818d033e) (w 0x1984298841905c6 0x1aac3c486730142 0xb443b6807f0cde 0x3a622387510046)))) (q (q (q (w 0xfdc0e180070291 0xa34014828f11da 0x181c0cf830f0626 0x12c401180e90886) (w 0x43429885330832 0x198405d866d00be 0x1cc3a886730142 0x19bc06686ab088e)) (q (w 0x181a003c76d00fe 0x7841878509073e 0x1c41d85ab0df2 0x1db4299853100e6) (w 0x111c20c84b10f12 0xbdc16e4007805e 0xacc3c5402988e6 0x1ce09c8142805f))) (q (q (w 0x1fe1b583af0705 0x1d62066c275121d 0xc52057c75d015e 0x15a2074c3ed07ea) (w 0xf12014c02907d2 0x10ba085c0b3058e 0x4e6242848b0636 0x1a120a4c3630d89)) (q (w 0x19ba0ebc02b0d4e 0x107c3374207852e 0x124c416843a849b 0x9de070869684db) (w 0x45a147c5990cdd 0x19ba14bc057016e 0x12c27640e381c6 0x19ba025c1050bd2))))) (q (q (q (q (w 0x80c33740d581aa 0xc4c206858e8407 0x8ce119866e856f 0x122216cc7690cdd) (w 0x1ed216ec46d0fae 0xd6418541d183a2 0x18ec38b431b863e 0x944337431f8bb2)) (q (w 0xe7e1d0866e84a3 0x19ba14ac2950cdd 0x32433740dd81ba 0x346068866e8193) (w 0x19ba06cc0d90cdd 0x8bc33740e581ca 0x6060c0866e845f 0x62a0c4c1890cdd))) (q (q (w 0x1bf4337418b8472 0xf163dd866e8743 0x19ba1f3c7770cdd 0x1fc433743ed8e8a) (w 0x107e3ed866e87ef 0x19ba21cc6b10cdd 0x2124337443f8f82 0x122e443866e888f)) (q (w 0x19ba075c23901d5 0xa0433744b189ca 0x5fe0bf866e8503 0x19ba055c2390155) (w 0xac4337414f829e 0x139611c85848563 0x19ba023c0470cdd 0x2743374185830a)))) (q (q (q (w 0x39e11c80e6813b 0x19ba11cc2550cdd 0x115c3374255907a 0xf3e1e7866e88af) (w 0x19ba08ec11d0cdd 0x1c0c33740af815e 0x102c201854a89db 0x30c19f824a89e3)) (q (w 0x30e313854d0c3a 0x189c2c384c300b9 0x188c30786250b7a 0x236c184433f898a) (w 0x5c412541ab8356 0x2d605a817689eb 0xfae1f583f10629 0x1ffa05bc0b70a51))) (q (q (w 0xac34245258972 0x14a614287828057 0x141a01fc1c3007d 0xfea0e1c6d10d6e) (w 0x125408a4325864a 0x1b6411d82450b9a 0xa14313861b0a9a 0x19b434086610996)) (q (w 0x125408a85c68477 0x92c122817102e6 0x20e1078082822b 0x1ff211dc23b0d09) (w 0x61412c449d893a 0x152e3b583f68a0f 0x4c22a8c0d10015 0x204207cc0f9009e)))))) (q (q (q (q (q (w 0x5ac2bd456987e2 0x23122bdc3f3053e 0xd5c24145858076 0x18408181268b1f) (w 0xb7445989168b33 0x186c35486d908ca 0xc322d5c6230c1e 0xeb22dbc4030816)) (q (w 0x17062608371020e 0x5d41b182d30d69 0x14841bd837f002e 0x148630e86b70176) (w 0x1476263851d0c39 0x1daa2e3c45b0629 0x53c33645d185be 0x137e26f8604829f))) (q (q (w 0x5cc08a859f117d 0x92c24a822b045a 0xcac2214115848a 0x604336432b8882) (w 0xc3c18983f88303 0x6e60dc866c861f 0x1f62189c1850a95 0xcbe0ad8439065e)) (q (w 0x19ec082818507ed 0xfe6082812687ef 0x2a21cc89b0cd9 0x4be418812f0036) (w 0x206427084070729 0x2a2cfc5010a0a 0x80c21f80fd0962 0x19cc3fa800f0d06)))) (q (q (q (w 0x177620f829507ee 0x179602385e50789 0x1794343846509a1 0x186c36c84b105d6) (w 0xbc34083f7098a 0x56c342822f039e 0x3f4097402f883e 0x93410183b5058a)) (q (w 0xa542ee87f5079e 0xbe0178683083e 0x4be01780dd0ce5 0x19b42ea85530c99) (w 0x1a1c01281d7015e 0x35405382eb0cc2 0x9601783f7025e 0xb2c35482a702c1))) (q (q (w 0x9fc2e783ff08a6 0xf043898279050e 0x19841f0874d03ae 0x354053802509ba) (w 0x4bc0158361005e 0x7e40b0402587ee 0x114c20286d90d52 0xa1c13f85cf07fe)) (q (w 0x75c17583c10e26 0x137433083e10e9a 0x14c4343802b06c2 0x94092811c815f) (w 0xbc06a80a7015e 0x4bc1c883f7025e 0x194336402587ee 0x2be117814080cb))))) (q (q (q (q (w 0xfdc007800b0d12 0x9401780c901b2 0x9405786748193 0xbc06e80c90916) (w 0x2be0038680805f 0x212a012c025005e 0x19b2017c5310c22 0xa6434040c98542)) (q (w 0x48434380d5800e 0x47626e852881b3 0xaec41587870015 0x19ec1d98007020a) (w 0xd2c044412181b2 0x7041118271012e 0x206a033c06702da 0x22606c867b0e92))) (q (q (w 0x18c4090811d0029 0x22401289130c82 0xb7403740d9815e 0x18dc2b386a90c1e) (w 0x4741ad863b0c5e 0x564326828507c2 0x102c090816d002a 0x22426e802501b2)) (q (w 0x19ec200868480df 0x21e2037c06f0056 0xdac08285ed10d2 0x486412868481b3) (w 0x484037c06f0ce5 0x49631c806e8243 0x1bc1da80070095 0x12c204867a8097)))) (q (q (q (w 0x494090891307fa 0x4a405382308097 0x96433082c1050a 0x64c1cd80ed0efe) (w 0x10dc249818d0322 0x4842c482eb0e2a 0x102403783b5004a 0x177c324854d08ca)) (q (w 0x49433686430bf6 0x76406c404b8096 0x12cc40d836b020a 0xed4003804b0cf6) (w 0x19b2025c0af00de 0x12c044406f889a 0x40c25c83cc8097 0x199c11d40898016))) (q (q (w 0x1fd415982bd1122 0xb4012887904b2 0x4ac053812d0efe 0x104c45e83d10d06) (w 0x12c432886910c2 0x3fc00581030112 0x3fc00583510982 0x2260da866c805b)) (q (w 0x133a06cc2650fed 0x6c04840318062 0x2461a186808037 0xe8a07fc7cf0a19) (w 0x128412b4103800e 0x4960b388388243 0xada094c4b9049d 0x1d3c015412b8972))))))) (q (q (q (q (q (q (w 0x4be3df802a825b 0x47a0a0c16b0439 0x8bc1c0411f89d6 0x56e1b8836e82b3) (w 0x19a0dac4b50661 0x12dc1954067800a 0x76625b843c83af 0x19b20fcc21f0cd9)) (q (w 0x5ec33642038442 0x86e10d866c82f7 0x19b210ec2250cd9 0x1b4336421f8892) (w 0x1ae035866c80db 0x19b2034c0690cd9 0x664336406380c6 0x6760ce866c8333))) (q (q (w 0x19b20bec17d0cd9 0x66c33641838306 0x6c60d8866c8337 0x19b20d7c1af0cd9) (w 0x6cc33641b7836e 0x68e0d281a28367 0x113a0c5c1a50315 0x243cb41a5834a)) (q (w 0x8960c2839e8443 0x109c21181e10315 0x8c60ce844283c3 0x28e051860d0495) (w 0x13fc1ea84910e75 0x5bc21484510a0a 0x8c2051c6310146 0x1ac1354231897e)))) (q (q (q (w 0x93626088de8477 0x21fc32e84a703b1 0x6743cc41d9919a 0xbec02485a6849f) (w 0x163a12bc2310fea 0xd5c008426588ce 0x17142a185c30b62 0x62a008c05700a2)) (q (w 0x7cc2c240218042 0x119447084330862 0x9f414186a90db2 0xd641ab85c280af) (w 0xb44133830b0a7a 0x45c05380a90716 0x11620c5c29700be 0x2a0f9c2eb0ef6))) (q (q (w 0x67c0d081c7026e 0x67e1b38498826f 0x97c15384a90725 0x67415f80ed04b2) (w 0x1ec435485db097e 0x1641f7426b8812 0x1662bc80bd0002 0x3b4284846d0aad)) (q (w 0x1641c48513032e 0x161c1358409018a 0xd0435485db0c4e 0x1314311860f0c36) (w 0x6ba02cc2990d02 0x24541f240bd82f6 0x18c4232886d1226 0x131c30d86a90c3a))))) (q (q (q (q (w 0x42412c419789ba 0x384348426b8336 0x9fe2e8874a84e3 0x146a014c52f0051) (w 0x1d2c3fc82df115a 0xdac1a880cb0052 0xdb40da800a8053 0x66c43f41b58956)) (q (w 0x20a441f42878202 0x10640c187308543 0xad42a542b7843e 0x2184070876a8577) (w 0x1fc1e588bd07f6 0x3861b584b3070e 0xddc1fe818d1005 0x119436c86a90cd6))) (q (q (w 0xb215fc7b1057b 0x161b580050082 0x18f2016c8bd0709 0x1b0c06e83cf036a) (w 0xde4427800a8083 0xa861b582a0836b 0x68a11dc19d0475 0x41c347825d0402)) (q (w 0x12c40204201846e 0x97c09a81b68083 0x1bc269413584b2 0xb062498416836f) (w 0x6b602581ad0d05 0x242162c1810741 0x12c3418059035a 0xbc40c3800a8123)))) (q (q (q (w 0x21fc24f810101fa 0x7a40b781a7031a 0x2a0c3c419041e 0x40407e8451010e) (w 0x6340fb887f090a 0x19e03b8066810f 0x40407e82f10016 0x2a03bc87f093e)) (q (w 0x32c09380fd0666 0x14e402680770342 0x106410781e9010e 0x61c19f864d02da) (w 0x189c2c386230c1e 0x3c33982b50992 0x244343838d0aee 0x1e9a03bc04b0d06))) (q (q (w 0x132c30d86d908d2 0x1a0c03b86810322 0x3b447840778096 0x11a43d3818d10fe) (w 0x1a0c265861b0db2 0x1a0404886870096 0x7e403580bc810f 0x12ac11b82f10016)) (q (w 0x93c143819d0952 0x7a403b8087017b 0x7ba03bc0910d0e 0x121401885c909c2) (w 0xa1400a81650416 0xc62bc802504f2 0x2452043c27d03f5 0x101c2fb410188e2)))))) (q (q (q (q (q (w 0x1a0c264861b0bb6 0x89c18641278096 0x59614484530b96 0x59448681010199) (w 0xda41b3824305da 0xe543518399091e 0x187431886270a9a 0x120a080c61b0bb6)) (q (w 0x15f20c3c2f308e2 0xd6418186c5011a 0x236486890b030e 0x16342388031069d) (w 0x186c34382890b26 0x187431886270b0e 0x115426486230c1e 0x8ac1a7831c8063))) (q (q (w 0x1384229803104fa 0x10b403b838f011a 0x187431886270b0e 0x24426486230c1e) (w 0xe342bb8685004a 0x99a018c04b0d06 0x5942e180010d26 0x4c066408d88a6)) (q (w 0xda41b3808d09fa 0x404018839703ca 0x18c42ed85bd024e 0x187430d86250a9a) (w 0x1dc00784c90c4e 0x15dc342842d004a 0x2440258683071a 0x12a41a687628027)))) (q (q (q (w 0x6740e081c5094e 0x12dc05e824f050e 0x32c41b4031856a 0x8dc0d0816d0016) (w 0xcfc32e887f0c9a 0x3c009867301da 0xe3402586830062 0x20ca009c0910d0e)) (q (w 0x1e9c231852b07fa 0x197443f84a7031a 0x24434384bb056a 0x132c30d86d90bb6) (w 0x12c34180130d02 0x1b640f9407781da 0x4c34084cb0c36 0x23603b804b0d06))) (q (q (w 0x1d5c1fe84630d35 0x2340c682eb0732 0x186c2ed8077056a 0x1a1c02586830996) (w 0x4e00986810122 0x1a1a03bc0fd06a5 0x4d4044408d8532 0x105403784248113)) (q (w 0x2f6163824a8123 0x15dc19780b90629 0x17cc076857281fb 0xa7c33080b310ae) (w 0x132c313856104f2 0x2294149820503fe 0x4a407e84b9056a 0x58c32640fd8aee))))) (q (q (q (q (w 0x73c0cc81588203 0xef41d24127852a 0x9aa09ac2fd0a4a 0xfc43f64159856a) (w 0x171c35241658132 0x2e408f83e9081a 0x47e093814e8173 0x79a093c2550ed5)) (q (w 0x61e0be80790406 0x196032806b0015 0x1ae0cd8063035d 0x69e0cd810908ad) (w 0x246a009c0130cf5 0x20b42c541ad839a 0x125413a81750ade 0x137c122824b0922))) (q (q (w 0x1b64313854d0186 0x18c435b86030c36 0x13ec3f440c38c3a 0x10ca0f7c82d04ca) (w 0x7bc21d41f38e12 0x11e410288f483ef 0x1a1413188a5056a 0x2c03288ee83f7)) (q (w 0x56403b8203820a 0x9428e866102d2 0x3f418a41fb83f6 0x1a14329852f04c6) (w 0x81625c811e81fb 0x7ec1de812b01f9 0x5ac326412b8986 0x4e410582110a6a)))) (q (q (q (w 0x14841eb84fb076e 0x30c13c828303de 0x194c0558661010e 0x189c2a684f70986) (w 0x188c307861b0db2 0x814340851d098a 0x30e339812b03f6 0x30c095c00f0cf5)) (q (w 0x12ec08f40c38ce6 0x61e22e8186823f 0x4e61eb84fb0271 0x9a20dcc04d0371) (w 0x2b43f541fb843a 0xc9c1ae40ad848a 0x1e404b808f03ce 0x89e0098652812f))) (q (q (w 0x674082823b0111 0x22610f841903c6 0xbc40fc817b0361 0x2c10f869d08ea) (w 0x564347849f0952 0x30c15a819d049e 0x93c254823082f7 0x6c402481d68363)) (q (w 0x12a40ce82b504b2 0x30c024c21f049e 0x23d401840c382f6 0x13a2018c2b5033a) (w 0x5ee0e082b903e2 0x1b243ea82a30241 0x21fa090c17b04b2 0x10820bdc8a5055e)))))))))) (q (q (q (q (w 0x129c09041b1885e 0x193403d809283af 0x540d28323067e 0x10c34280a10cc2) (w 0x103c206817b062a 0x158c25382350242 0x130c08288f50cba 0x10e15a80c30256)) (q (w 0x13dc109812901f9 0xb3409c40938a22 0x13e413a811503de 0x186c36c861d0c62) (w 0x153404386230c1e 0x14fa07ec4cb0c4e 0x185407980fd03ee 0x187435b86270ac2))) (q (q (w 0x188c307861b0db2 0x1a1405586530996 0x1a0409580430126 0x59c40840438186) (w 0x84c16781fe8127 0x103c20683150a22 0x76207ec043037a 0x1a12090c105056a)) (q (w 0xba4184412981fa 0x50a029c35700a6 0xa6c04080c707a6 0x197428481a1046a) (w 0x198400a807710fe 0x484207840d062a 0x10c08281290142 0xdec1ab85a0802b)))) (q (q (q (w 0xb8c1af869f0fde 0x20341d283a7001a 0x194c1de861501da 0x63a03bc4b70156) (w 0x2063f780a506ae 0xb543a9869f090d 0xd7c130837d031a 0x37c04082e30752)) (q (w 0x3b407780f3029a 0x130c1de86150ada 0x18942de85870ac2 0x21c329861d0d6e) (w 0x1334313854d0156 0xad403b840f07fa 0x158402184b70986 0x187435b86250b7a))) (w 0x3f434284cd0c4e 0xac0c3002a 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1769943792292634630),(2,972895731307454599),(3,2040039),(7,8120885333),(8,812115869701546105929726050313),(9,1753241),(10,9408807868068109393973),(12,10134659209),(13,62870230766160705739653253),(14,1044959369370869893),(15,66800826099900788803485832),(16,774709855079800873),(17,14228693133),(18,1253428),(20,77077544369090395007844505),(21,8322211925),(22,76775017766280458648797332),(23,1148554809076859040),(24,140203235942440),(25,9932537884),(26,16979886132),(27,544983385614000148),(30,12751806599),(31,6383294111765480226956),(32,1121515068766494772),(34,15436669071),(35,17113866292),(36,140203236442152),(37,2039961),(39,10330568516987066195975),(41,180325208891399),(42,10330415394599735599109),(43,1022576860456646814612144431144),(44,69827109249077),(46,13578280981672371757073),(49,79723788034088),(50,84122438541352),(51,95118024646789),(52,79723788017704),(53,792723704102576168),(54,84122371432488),(55,16712015912),(56,127558852419759),(57,547226323740569426758552666252),(63,1121517267924459716),(65,1657381293090267177),(66,139102516093015),(67,1387177408666705940),(68,1108012516355809320),(70,17046495319),(71,7637744768020833730696),(72,1121526060593995816),(73,66498484090637877402304657),(74,17114833056),(75,465518653890678154859618902152),(76,119861063303365),(77,1148522370530853014),(78,86321663098932),(81,8458527444099114428100972563103797),(82,544974042382540825),(85,83568588398613),(86,6247613564773190848521792307535892),(87,2039910),(88,1787975784867209222),(90,544982286102372374),(91,11363433067675876794373),(92,1153061709319692501),(94,18135842811234582790307848),(95,1657385141381210181),(97,140201960611880),(98,210015244501051),(99,86321931657350),(100,17114800168),(101,117108257235078),(102,7707625171273678506501643878965294),(104,117107988783156),(105,1148501473702084631),(106,16711147607),(108,1720444884026368059),(110,117108257234996),(112,5152356036371184611104422878609604),(113,117108525670452),(114,117107988668468),(115,702645114753835061),(116,139103053660317),(117,954848892909838389),(120,1842020078028251140),(124,123622995624119417853706265),(125,99135016576665845588082692),(127,9335115471768526487716),(128,9663946777),(129,1121518367436087502),(133,37780887443024900887068680),(138,886458159216742127576046444564),(142,14020097521897116704797),(143,17113186344),(145,2140043011473245519876),(146,707149264204210309),(147,968391029819629620),(150,549486988999696413),(151,4685864854623078293529),(152,1842001386330562566),(153,4686036005155095838768),(154,5172628536712087457319983414165638),(155,8523170473009478852740),(156,7464236250286907393395231803441196),(158,2582688299252784963592),(159,111225234048561959288504336),(160,17181155473),(164,25692736177649662017519660),(167,12616892456),(172,140202162053160),(173,1035949974515990675),(176,7748194943148349862414573275398188),(178,65894390228328969214861460),(187,544951499508334612),(188,1153060607593136285),(190,11611185192),(191,9933127732),(192,11073388584),(193,11074052136),(194,1564724),(195,9334899273145271853096),(196,11074052148),(197,446496992842788703398458595999320073510934),(203,572025880273805396),(204,11745419304),(205,11208286248),(206,15503515688),(207,15385134050510482628658),(209,1035923583015108649),(210,136355080093737),(211,118206560108584),(213,54504352029562670621589363097424175112),(214,202315508719661),(215,792724804889280552),(216,7464233774406718119660487948222508),(217,8560081975006121230376),(218,74356907868130566590316676),(219,140754200477736),(220,1044931881579380745),(221,1720444884831682607),(222,17114833118),(223,4575067281746162974748),(225,15384998935372755279892),(229,1387137825576951828),(231,12685000756),(232,13577375652030976466981),(233,1657385140105904173),(234,12101528030948404568089),(235,77077507502623843809648790),(237,180324604780561),(238,68312426258419626032734356),(239,4612231004563391619097),(240,8560307171478016008233),(241,1044962122311327879),(242,1540298698364862486),(245,140754603163870),(246,1657394489108856879),(249,886467830881747134019151380500),(250,76775866388575340004229286),(252,11879686184),(253,855787293830684712),(254,12819341489),(256,9076834030386760695849),(257,64985666469539169132658728),(258,140202161373224),(259,12684861492),(260,16040902799),(262,9150287705672744869909),(269,11879702568),(270,11879456808),(271,15638257704),(272,544759510679549847462585925767),(274,16510009396),(275,1753112),(279,1466420),(281,12013690932),(284,103364026220596),(294,118209446723737),(296,97867541938228),(297,9335160511064878801074),(298,117109934825524),(299,70126220951341723301543976),(300,12752044182),(305,17114833103),(306,202317388111951),(307,1477228511097069575),(309,118210251776040),(310,886467830623443177392323067910),(311,16980582616),(312,9187478466036428415125),(313,1108009767241474203),(314,1711436586065240109),(315,990910129816969349),(319,972895731307438228),(320,135249997758516),(324,4612176960270029504558),(325,140204444467350),(326,12685000861),(327,103366039478324),(328,85770296336469),(331,1261037034399776773),(336,74357424381469331945603206),(342,841836706735263424757077606420),(343,131407076245671),(344,140204713123892),(347,127007888285736),(349,140202162028596),(350,15237983500611169017959),(351,7969961796234306855015),(352,1540300898462097495),(353,14093884498194371297303),(354,9932537896),(356,633902378359595182179011248316),(364,12617556020),(376,9408879933364702134444),(386,1261055726365909000),(390,224306412503116),(391,121510263644316),(392,17047478477),(393,14429487156),(396,12102523324816919953412),(397,14021002745424701399048),(398,1032478868765046555544121868338),(399,15938549880221713530900),(402,1135028616763678876),(404,972894631594926228),(406,138005219623078),(410,544958096846561300),(412,1720444885033164879),(413,968378385436033159),(414,232759023736076107084845989908),(415,8120508433),(416,227057674674255),(417,1892404),(418,135251876823103),(419,128452427041132916653998094),(423,1711436584253612092),(426,76775607881924838671229073),(452,119697233517493174460170281),(463,135252682129460),(469,4686036004056188289104),(480,69825901346903),(481,5030423856781230768170588828778516),(482,17113989172),(483,1860069117999767646),(484,18135842811238431282331656),(489,122608030015634),(499,103364227547188),(501,121510330744989),(502,97866468073524),(508,968361891083747464),(520,1139540462795194525),(525,77380587629352083225354397),(526,1261060126694121492),(527,12617678900),(540,136905708208168),(541,12544200348022692020230),(543,136901949448244),(547,97867072053300),(549,10330604569975421575193),(556,544992185599803414),(559,9150648036531002441861),(573,27203708975707365537128454),(582,1477224662806241285),(588,1878068121400131634),(589,122060220833945),(590,1148548762098712766),(591,14161526950),(598,66522131382289),(619,136904768684247),(620,572025880273862750),(623,1711436583985127484),(626,5756068781163868618805),(627,188022595969049),(630,11946795060),(632,572009384579162156),(633,117108525670534),(634,11363464594522804396052),(641,1720513056432185438),(643,11141300276),(644,15503556758),(654,563016479579480093),(655,12013584516),(659,1153061708313116862),(666,1135043458157117600),(667,544953148775759889),(669,213858904293420),(670,218254266122244),(671,4612100396326377136148),(672,222652312633348),(673,224851335888900),(674,14295474228),(675,15384967400829044949012),(676,140750106255527),(678,3547445),(679,1391682112034029630),(680,959348643239854132),(682,115465624213971494951698470),(687,3514649),(688,3547417),(690,1860056473481830487),(692,64382863906313925882445969),(693,732891332378140449311146688516),(694,544958097047887892),(696,3252517),(698,12618428682029419249703),(699,16980295801),(700,3252519),(701,1139527814250373253),(704,2531625),(705,1661854653530554376),(707,3547433),(710,217707194990636),(712,222105241501740),(713,224854020571180),(715,3449173),(716,7932820611758059298951),(717,13909259409475521249300),(719,7708162438157902350609984411516950),(720,1783494178157273166),(721,9445840955713846132911),(722,210015244730415),(724,3252549),(725,1697926885419909167),(726,26643054691),(727,3318085),(731,224308895670348),(732,3449161),(733,3481929),(734,3514697),(736,122060220711059),(737,217709342736460),(738,218254735982601),(740,27381252195),(742,762589200042650530363560067078),(745,1333157301674344456),(747,1481734860644581396),(749,3383639),(752,963853893275656326),(753,1179729),(755,16979533911),(758,1035946126090641542),(762,3800434649884640452626),(764,33249260383959851418828825),(765,3449191),(766,812155164624347527336851349525),(768,4575283472122610548780),(769,1711554783766814797),(775,3481969),(778,10330559516385485201430),(779,1333162799232499737),(780,841837009667694601015170072582),(783,563017031751532604),(784,27808430103891370167140360),(788,9076766473646993752159),(792,3416445),(793,7637744766371566289032),(799,103365905481791),(803,135251608567958),(807,11363757328497979400217),(808,138553297854620),(812,314474553005945612848089907244),(818,1720444883556876379),(839,14429765779),(842,28412966809682178847457288),(843,990910129816895621),(844,1121518367771648213),(847,218254736023556),(852,3383679),(857,3121461),(859,3416405),(861,12544276913065118244884),(864,4686036004056188305456),(866,3320765255823988736044),(867,17181909208),(868,140200484683926),(870,135252682129555),(872,3416373),(876,3383655),(878,1531274456948449300),(884,572025880273715260),(885,103365838430368),(891,3320792278522472734724),(893,9298203972522273767557),(896,1139538264241840292),(898,3121495),(902,1387207102594195476),(914,24181099080591836279111688),(916,1720444882952634419),(919,972894631594459229),(931,4686022493256701829161),(932,17249017982),(937,1333091880732508185),(938,1612349146651058246),(939,15237506057473788264470),(943,1720444884832018526),(947,187472101801992),(949,14429642884),(952,33249260460539738727956502),(953,38388006841633956014825497),(967,544992186069606422),(972,17114218662),(973,572025880273731646),(978,180324470562833),(979,1612349146651090982),(980,135255970693295),(990,6494006103054195196039),(993,16980091054),(995,1711436584052031547),(998,1720444885033402430),(1010,544953148775776264),(1013,544953148775776276),(1014,990910129817288852),(1015,1477224662940590105),(1018,1564844),(1019,1720444884026376251),(1026,1121517267924459668),(1041,135251877003414),(1046,196819494387791),(1059,1153061707239014572),(1063,972895731307823239),(1066,990910679573217413),(1067,1261037034668236822),(1072,9076770979996205965462),(1073,1121518367436087446),(1078,572025880273805374),(1086,968378385436033174),(1110,118207768879236),(1111,1540287703248683030),(1114,111225750692521606445121612),(1118,139652943814862),(1121,1787954343518199814),(1127,3431499767861163425820),(1136,1720444885033345086),(1140,1477237308465479748),(1146,118210252030105),(1147,1333091880732491801),(1149,1711437685778645052),(1155,1477224662806372377),(1156,10920756244804012417032),(1158,1711436585125765173),(1161,1720444885033345118),(1162,1697925787183595597),(1163,1612356293946564646),(1171,89471357796387604540751878)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613987,get4 s2613987 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613987 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x19ea021c0ed0c29 0xd0c00ac00f002a 0x1fac053803280ef 0x194c1e280ed016a) (w 0x81c3304081804a 0x3b40d180b50dd6 0x57402383c50f32 0x94329822f0102)) (q (w 0x5603b80c3002a 0x68a03bc09d0471 0x81c03b40818382 0x5600a867280ef) (w 0x2a04ec27d0f8d 0x194a031c06300d2 0x1a12034c0150936 0xfac13b40a1837a))) (q (q (w 0x189c2b088570cc2 0x4d400580ed099a 0x43400a84c302b6 0x18ca05ac15900d2) (w 0x30e10e806300ea 0x37e25c81d704b9 0x12b433080c30c99 0x189c2b080b510ae)) (q (w 0x1dac0768069099a 0x81415a80df020e 0x26c17c851e80d3 0x67425c876b075a) (w 0x1a41b582b5056e 0x10640514069802a 0x9e40e280728137 0x1a5c16f80a305e2)))) (q (q (q (w 0x153430e836b0832 0x1ce03a803f0c4e 0x6a051c2b501bd 0x127421582090692) (w 0xfc401f86fb08c2 0x215c330807507d6 0x57405387ed05be 0x41c3f2811705be)) (q (w 0xad405180ed0ed6 0x130c0d2833f0c9a 0x189c2b080a109ee 0x194c034805f099a) (w 0x3ea00dc0150936 0x15408c80a901e6 0x16f431385610ada 0xfe02f84cd0c4a))) (q (q (w 0x1d627983eb0fd9 0xdac1d682f705f2 0xa1404d40a38972 0x29416880a30cc2) (w 0xdac25c83ad05c6 0x5424d86530142 0x1334313854d0c3a 0x198204dc01b00d2)) (q (w 0x29c059864d00e6 0x46408b815d02c6 0x26c076876b020e 0x194c050805f0036) (w 0x189c2b080150936 0xaea00dc069099a 0x5400d822f04aa 0x1a629780b88037))))) (q (q (q (q (w 0x2643f64073802a 0x1ce03986848137 0xec400280310bd9 0x2a050c0150ca6) (w 0x2b2051c76b0d9a 0x198414280b302be 0x153405182db00ea 0x13143138159056a)) (q (w 0xc5425c80150142 0x1cc00d840f081a 0x81c2b44073840a 0x1141d4407581c6) (w 0x22b40148061003e 0x35c065832502da 0xca41c1864d01b6 0x130c034809900ba))) (q (q (w 0x161c1d8836b0972 0x183c31285bd0c4e 0x103418a84cd0c46 0x6c0398015081e) (w 0x594330401f8ca6 0x542b680a70166 0x7c207840d062a 0x1ef2014c01b00e6)) (q (w 0x51a022c18d0c2e 0x8d412283d304f2 0xad4022833b0452 0xfc405384f3019e) (w 0x103c206831500f6 0x198432683f10136 0xa40ae815f02c6 0x103c2068315002a)))) (q (q (q (w 0x1334313854d0b0e 0xa600d8073003e 0x17c08c80ed0789 0x7c26686270ac2) (w 0x1932022c02900e6 0x57c0b1866100ea 0x7c014804502ba 0x103c2068315002a)) (q (w 0x12f4044401b8036 0xc2417185c0803f 0x79a014c04d00ca 0x8dc101404582fa) (w 0x176260826b04ba 0x24c0b780a70a8d 0xb4417083f50e02 0x3640df406183c2))) (q (q (w 0x13602685d280cb 0x8c0ee802101fd 0x86286814b0946 0xe17a80030b65) (w 0x215427280e70541 0x1c1b583af100a 0x1bc26b40238966 0x1ce152818680d3)) (q (w 0x12cc00380090401 0x4cc1ab82888013 0x6ca03ac4650d82 0x2c0388183003a) (w 0x87c20c81e303ea 0x106a00ec19d0982 0xf5403f80230a66 0x142c2a4832c80e3)))))) (q (q (q (q (q (w 0x24e14f81790566 0x24a04cc2b30b45 0x2640e340938a66 0x143c25384ef08ba) (w 0x45204cc5330a16 0x156c2ac86d10db2 0x57c1e4811b02e2 0x24c330809904f2)) (q (w 0x1c34084b300be 0x6dc32986730156 0x12cc1ea80710a66 0xc1c171884e80e3) (w 0x190c2dc805f0127 0x194c34086851226 0xff41d78071000e 0x13cc03f82d10d32))) (q (q (w 0x10e41ea8023100a 0x33203fc4b3075e 0x45427d82650e8e 0x18c42fd860f04ea) (w 0x190432186450a9a 0x1a0426e89130c92 0xa0c27a4099800e 0x28620586c48137)) (q (w 0x1b6430981390229 0x6443a9857f0b0e 0x21c04d80a1041e 0x46a04dc3dd07ae) (w 0x16742af861502a6 0x1c340805f0136 0x2661eb83dd0132 0xd1c10c808b0611)))) (q (q (q (w 0x1b142ca835705ce 0x191423280750a76 0x1d648986430b72 0x18c0a3809f0295) (w 0x1fd40be809700f2 0x18e0b5821d03f6 0x19341ad82110265 0x22e0f4828d00c6)) (q (w 0x10cc2d082ef1185 0x5bc048882d0862 0x9f4486824908a2 0xf5404580750456) (w 0x19841ee83d708ca 0x17ec324854d07c2 0x190431882750c86 0x137400386811226))) (q (q (w 0x17ec0ca81f280eb 0x190c00082d50d6e 0x92428a81750c82 0x15e4115827d0552) (w 0x13742d086c50ae2 0x153a000c3dd07ae 0x137436280010552 0x44a000c3dd07ae)) (q (w 0x1a7c0aa820b0372 0x340c187cd090a 0x28c2b086a90c1e 0x18ec317863704d6) (w 0x72422a82750fea 0x844244400d89ba 0x1914326860f06b6 0xaac146851500c6))))) (q (q (q (q (w 0x1684006800103d2 0x12cc1ea806f0816 0x1374003868108ca 0x26403a83e10cc2) (w 0x194c33986850156 0x1e62000c07100fe 0x42425387a90346 0x1c06f81eb0a4e)) (q (w 0x3615a85310966 0x96425382af0a45 0xe7426a40638d92 0xad4006840f00c6) (w 0x3629884b3000e 0x1be17382ef08f5 0x6da038c531036d 0x43438749001a))) (q (q (w 0x67434740018966 0x5c16b401d803a 0x60008682802f 0x196203ac2d50919) (w 0x1acc043407f88da 0x85424086c5019a 0x1a0a045c4dd041e 0x17d2000c0010096)) (q (w 0x1632048c36506c6 0x10ea04bc27d0506 0x165c218882d05de 0x175c03a40998db2) (w 0x124c02b407585aa 0x156c2ac86b706f6 0x10c202bc561063e 0x55424981130602)))) (q (q (q (w 0x1d7c1bd837f02ae 0x1b6435485970a2a 0x26e232862f0c6a 0xdea022c0790089) (w 0x190c35b85fb04da 0x1ca204fc9130c82 0x6da051c229068a 0x2ae34184b30a66)) (q (w 0x8740fd80450fe9 0x18d42498098808b 0xa1408e87730c5e 0x238204cc4650176) (w 0x173c14486a90556 0x2d604f86190806 0xbbc07980510e49 0x27c20580b480a3))) (q (q (w 0x26c04e850100a2 0xeac05d805709ba 0x137404d850080a3 0x193202bc0bb00ae) (w 0x11440288163008a 0x9e404c86610756 0xbfc3aa404580ae 0x1adc2fd837f06f6)) (q (w 0xa9c47086410c86 0x1141ad864d03f6 0x264330805704f2 0x1a0434280bb08ca) (w 0x1c00086530ce6 0x1a1c0558683075e 0x83c0c88582808b 0xd8c0d840518106))))))) (q (q (q (q (q (q (w 0x183c1bd80d9035a 0x157435b81c30d52 0x46c169855b0ab2 0x15e23280bb0c42) (w 0x15a041c76706fd 0x26602f805102be 0x26433081410201 0x13dc02880570a66)) (q (w 0x19cc003868100be 0x1d541bd4057875e 0x156c2ac86b70db2 0x266310811b05fe) (w 0x26404dc15f0cc1 0x1a0405d805f08ca 0xebc29981410ce6 0x194c02b835b0c9a))) (q (q (w 0x2443f74057800e 0x157435b85bb06f6 0x20e02f80830ab6 0x10ec17f81930bf1) (w 0x1852048c35706fe 0x14404180970d3e 0x14fc340805f00ea 0xd8c04540518176)) (q (w 0x119405d837b0122 0x244a03ac35706b2 0x1584354861502a6 0x26403a85d90b9e) (w 0x119402b868500a2 0x19cc34080bb00be 0x1a1c00383af0ca6 0x1163418001008a)))) (q (q (q (w 0x11434184b300e1 0x1163418045001a 0x8c32888bd0205 0x11403486828047) (w 0x218c138827e80af 0x2c2dc809280d3 0x244c16882df0c86 0x1a41fe831101c2)) (q (w 0x1a0434280090046 0x17c1378687000e 0x194c02b8683008a 0x158402182bc8047) (w 0x14403a85d90b9e 0x1a1c339826f0d0a 0x11400080070d02 0x194c011868300ae))) (q (q (w 0x12c3418057001a 0x20412f40018d06 0x11dc12b400d9046 0x6740fa84410382) (w 0x8e20c821f097e 0x5c29e85bb04cd 0x2f4116855d02e6 0x2cc02f810b022e)) (q (w 0x249a00bc5a9050a 0x3c40b9864f0b02 0xc342bc801701ee 0x17c1ed83e30b86) (w 0x182405f88e8802f 0xd642ff86d90b7a 0x45c12088f68087 0x11602f85610b0e))))) (q (q (q (q (w 0xd9c1a78705115d 0x57c142833c8097 0x8a028c0f50166 0x35433d40318062) (w 0x4034c68700af 0x3b419e40718d06 0xff4164806304f2 0x1c0f582b504c6)) (q (w 0x1a0c296867b095e 0x18e000822709d6 0x2cc031815d0129 0x1c400082270cc2) (w 0xda4021801080c7 0x16d43b887a70226 0x4b43ab818d0ab2 0x136c231804b0f32))) (q (q (w 0x7ac29380ed094e 0x2cc29882b50516 0x1a041fe828505d6 0x19840318685000e) (w 0x1c400082270cf6 0x18c34280510d06 0x4113867b0cc2 0x4113866102be)) (q (w 0x180410781ec8023 0x1a0c06480688087 0x57409e404b8002 0x50401780ed0c9a) (w 0x1a1c3a482b50516 0x1a0402f82eb0812 0x1d4a017c3fd000e 0x16d42c385db0aea)))) (q (q (q (w 0xd6c10b87ef0b7e 0x1d2415a81410c9a 0x1a1c003868105d6 0x1c340802f0782) (w 0x4402580010cf6 0x411340078d06 0xec18c4001800e 0x460e681d2800f)) (q (w 0x8a017c3f30bf9 0xf1a00ec681003a 0x3b4190806f0806 0x12b429b84830612) (w 0x186c1ad805b0f4a 0x188c30786250b7a 0x8e2328001098a 0x1fdc1ac85ab027d))) (q (q (w 0x100c205841d0b86 0x3b407783c70b8a 0x158405988570236 0x183c30d86a90c4e) (w 0x119400084c50c46 0x1cc3fa403b8046 0x1984025c29f03f6 0x8e011864d0076)) (q (w 0x21b4489844b032d 0x186c35486270ac2 0x193201dc001098a 0x57c0b186610096) (w 0x7401d86850046 0xa00ec6530d0e 0x29448383370072 0x19841f987ed05a2)))))) (q (q (q (q (q (w 0x29c05d80b30ce6 0x18942de856d0fca 0x15dc2f3805f0996 0xe604d80238002) (w 0x138c05b869f0711 0x145c39480c508d6 0xee0a881530a32 0xb8c11b83d30759)) (q (w 0x4dc3fa80a510fa 0x51403c82d104e6 0x45c053814b0fda 0x15ec3b584190076) (w 0x15342b083f306d6 0x183c30d86a90c4e 0x193402f84cb0c46 0x1a042bb84bd067e))) (q (q (w 0xa7c000802302ba 0x14601d86148097 0xe4025805b8ce6 0x1aa4313854d0ac2) (w 0x132c311860f0c36 0x7400086850046 0x2cc19a40238d0e 0xff433240398002)) (q (w 0xd641d68131061a 0x241c17182ef05ce 0xdac3f682d1014a 0x2ec076867307e6) (w 0x1aa42b687e5014e 0x132c31285bd0c36 0xe433084c100be 0x1992025c0010aee)))) (q (q (q (w 0xb44052806f0806 0x29c01787ed06b2 0x15841f9803b022e 0x186c35486270a9a) (w 0x188c30786250b7a 0xe4330805f0996 0x8c000804b0aee 0x16c00e86870d0a)) (q (w 0x158434280230096 0x186c35486270a9a 0x7426586230c1e 0xa011c0010d0e) (w 0xb0c01f80f308d6 0x2ec30d86a9071a 0x132c02f87e50ada 0x8fc0cf40038002))) (q (q (w 0x3e42b585c9061a 0xc33d8341009e 0x186c02a856d0152 0xc6c31385870ac2) (w 0x17c30e863109ba 0x426586250b7a 0x11fc02288fa8007 0xeb41fe84d908fa)) (q (w 0x17f416880a505c6 0x16f430e86310fda 0x45c053836b0c4a 0x17c26586270ac2) (w 0x1c0d4402f8002 0x164412085af0a82 0x189c2c3809d0c3e 0x18942de861d0c62))))) (q (q (q (q (w 0xba003c0010996 0x1c1ea82770ed6 0x169414b81170152 0x15342b083730076) (w 0x183c30d86a90c4e 0x137413a805f0c46 0x1984265861d0c62 0x1a0425f80030072)) (q (w 0x24240dd402f8002 0x1584028403b841e 0x1aa4311860f0a9a 0x426586270c36) (w 0xbc02c867a807f 0x4001803f0ce6 0x233c19c87ee8007 0x2a400383bf00de))) (q (q (w 0x158402a856d0176 0x16f430d86a90c4e 0x402f84cb0c4a 0x21b4489815509ba) (w 0xc6c01c803b0006 0x1a1c01184dd04ea 0x18c4313858700be 0x16f430d86a90c3a)) (q (w 0x400e84cb0c4a 0x6c02440038ca6 0x1e00186810002 0x7617283570fdd) (w 0x5e000801703bd 0x1fbc0d582ed0245 0x99c2a1402380be 0x8c1ac830d0dee)))) (q (q (q (w 0xfac054809d08e6 0x62c14b811707aa 0x5c33084e701ea 0x189c2c3856106e6) (w 0x17c30d85db0c62 0x1a0425b861d0832 0x130c1dd85770d0a 0x16f4003801d002a)) (q (w 0x6c33d84c50c4a 0x2b2003c0010006 0x5e00080b3050a 0x29c2cf849f0e5d) (w 0x2b40f4819901ea 0x19840fd8279051a 0x19ec00a82b5002e 0x400d85770d0a))) (q (q (w 0x187431886270a9a 0x76c326861b0bb6 0x16f400d867b05d6 0x5e00084c50c4a) (w 0x424b80f508b1 0xc2423e84fe8047 0x43c088875703ca 0x14d413c8023048a)) (q (w 0x189c2a684c3043a 0x186c2ed861d0c62 0x16f417581db0c9a 0x15dc34284c50c4a) (w 0x574000801b0cf6 0x1c26183bb002e 0x5e00080030036 0xa5c22c83670ded)))))))) (q (q (q (q (q (q (w 0x1fbc1ac80f50002 0xbac00b81d5003a 0x18942b085bd000e 0xdcc33d84c50c4e) (w 0x4001801b002a 0x10c36240038ca6 0x72c0e8824a800f 0x64c21b40118022)) (q (w 0x1942e6401785de 0x186c35486270a9a 0x462328010803b 0x1b12011c48f0559) (w 0x1364235807f0dba 0x404385930b6e 0x102c115831c805f 0x4354879b02c2))) (q (q (w 0x1fc26c403989ba 0xdd401c82a909e2 0x137413a86e909be 0x126201cc0010c62) (w 0x2c42d680530292 0xe413e8097047a 0x189c2a685a5005e 0x18942de861b0d52)) (q (w 0x18c430184dd04ea 0x4265861d0d6e 0x400a8686805f 0x19ec00d86868073) (w 0x41c11b88228077 0x9ec122403f8982 0xaac2aa40438456 0x72022c46f0322)))) (q (q (q (w 0x183c313854d0022 0x19e200ec4650c46 0x13c43af4049802a 0x245431886a904ea) (w 0x21b4263861d0c36 0x12e26e800108ca 0xc009801f0d01 0x12fc0448030803f)) (q (w 0x4c00140318006 0x415f801e809f 0x1a1c0278003020a 0x7e000804f0036) (w 0x29c3e680230a29 0x5a402e83f9054e 0x187435b86730276 0x100c20584650d52))) (q (q (w 0x1a0401c8105078e 0xec401884c50c36 0xc027801f0002 0x1174013845e8047) (w 0x1a3c25487f50016 0xc4261824d11ea 0x19cc330851d0d0a 0x7c1d880eb0002)) (q (w 0x9e0118003009e 0x1f0c28a81f90c7d 0x6340cc89170c8e 0x41426083f9004e) (w 0x131430d86a90db2 0xc4340803908ca 0x8c330851d0d0a 0x13c00f83b10ce6))))) (q (q (q (q (w 0x1aea013c0010006 0xd6c24188b507be 0x1474013816d0c9a 0x19cc01186610182) (w 0x188c307861d0d6e 0xf1c201840b08ca 0x186c3408039020a 0x41d88031098a)) (q (w 0x8e001804f003e 0x8c03685e30051 0x18942de83c707fa 0x131434080390c36) (w 0x4018801f0762 0x7e0278003020a 0x31a011c0cb0059 0x84277807b0442))) (q (q (w 0xcfc22d850d0c9a 0xa7c0018001003e 0x8a010c0e9062a 0xdac24d800510c2) (w 0x1608284c10762 0x29c25485990019 0xa7c092801d00c2 0x187408284c10276)) (q (w 0x130c00f81a5098e 0x36001816d0002 0x10c21d83df000d 0x3433080c10022) (w 0x100c00b833f0c9a 0xf1c02284650816 0x153400181050d02 0x1b6430e86b70c4e)))) (q (q (q (w 0x188c307861b0d52 0x1a14339801f098e 0x1e1c680010076 0x23c0b7804d0889) (w 0xd5401081e705ee 0x1934208822300f2 0x6c20c833f08ba 0x131c31385870982)) (q (w 0x142414e8001003e 0x1a140018169020a 0x10a43868252801b 0x282008c2e1062a) (w 0x124405183d90b4a 0x79c0b782470b36 0x186c354831700fa 0x153406080430392))) (q (q (w 0x18a428140178c4e 0xbdc187850d094a 0x88c03380170022 0x106419f845d0c9a) (w 0xa7400686610182 0x1433980070a12 0x414260801b0d0a 0x1aa4313854d0006)) (q (w 0xe3401d84c70c36 0xba003c001003e 0x1434386730096 0x400d801f0006) (w 0x60018013000e 0x102001c1050501 0x92002c001076a 0x49c11240078002)))))) (q (q (q (q (q (w 0x1542006c4c1045e 0x8bc0d382c504aa 0x39418940118002 0x21433d800102fe) (w 0x240da40138d0a 0x36000800c8013 0x401a81890625 0x4e0098682802f)) (q (w 0x6e009800d00ad 0x1a1400d82b10d0d 0x942009c0010026 0x6e000823301a2) (w 0x426080dd0005 0x1512001c67b0ca6 0xb0421a401d8002 0xf14283865b031a))) (q (q (w 0x132430d86d90bb6 0x41a1865505d6 0x1e64204865a803f 0x11642498435031a) (w 0xbac00f80ed0f1e 0x186c36c80070caa 0xc1a1822f0992 0x47c33f40038002)) (q (w 0xd0c1b9867d032e 0x4600080130022 0x12ec03581fd04b5 0x15940ed86690c96) (w 0x66c117866305d6 0x29c00880370002 0x16f430d82c501c6 0x4c1a184c90c4a)))) (q (q (q (w 0x8bc12a801b0016 0x460008181029e 0x1982006c00d0cf5 0x158402f801d060a) (w 0x4400684c70c4e 0x86c0d740038006 0x6040c281cf007a 0x2c000819b029e)) (q (w 0x8bc0c0801b04aa 0xc34140118002 0x12d41d780088007 0x32004c001045e) (w 0x4e00180af011a 0x211c0af83fd0d29 0x14c4175805f0cc2 0x4c069854509da))) (q (q (w 0x2400680af044e 0x8bc00282550022 0x8ba001c0010006 0x416c40058002) (w 0x3600081ce8013 0xfb2008c00107cd 0x41cf40138002 0x76000841e8037)) (q (w 0xa3a00fc001087d 0x422340218002 0x9600080328047 0x612013c001008d) (w 0x427640298002 0xbe0008206805b 0x602018c0010a0d 0x411240338002))))) (q (q (q (q (w 0xde000814e806b 0xc4a01cc0010589 0x403b403d8002 0x10602486768003) (w 0x1ba201dc03b0d05 0x6401840438522 0x3410d8199035e 0x3601c80370066)) (q (w 0xc020800f0d19 0xc600386528033 0x4c32f80a702ed 0x3b4084800b0046) (w 0xb401f84c10036 0xc33886770052 0x10a005c031000a 0x8c010868504f2))) (q (q (w 0x1433d8017007a 0x19ca005c00b0d06 0x1a0c007801b8006 0x3e01d800b8016) (w 0x44017820d0785 0x12ec01a802701ea 0x640158361002a 0xc0058041001e)) (q (w 0x1a12005c031021a 0xc7a007c67b002e 0xf8402f81130ac2 0x9e4053866102be) (w 0x1401e80090026 0x12d401a80ed001a 0x7c000867b0016 0x6c018800b0052)))) (q (q (w 0x4bc0124001801e 0x7413c801b0062 0x41c680070bc2 0x12d401a8029003e) (w 0xee436340058016 0xe34003800b0006 0x1400587490002 0x0)) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h15 h28 h36 h44 h48 h52 h56 h58 h59 h64 h91 h92 h96 h112 h114 h120 h122
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u53 := (R (R Z4135 u48 48) u112 112)
  have u117 := (R (R Z4136 u48 48) u112 112)
  have good : Claims4 f s2613987 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1166 85),(R u15 Z2395 15),Z3816⟩,⟨Z293,Z1517,(R u56 Z2875 56),(R (R Z4134 u48 48) u112 112)⟩,⟨(R u91 Z546 91),(R u36 Z1822 36),(R (R Z3181 u58 58) u64 64),(R u91 Z546 91)⟩,⟨(R u114 Z924 114),Z2152,Z3509,(R u114 Z924 114)⟩⟩,⟨⟨(R u65 Z67 65),Z1220,(R u114 Z2586 114),Z3861⟩,⟨(R u65 Z441 65),Z1544,(R u121 Z2938 121),(R u65 Z441 65)⟩,⟨Z598,(R u37 Z1911 37),Z3258,Z598⟩,⟨(R u91 Z982 91),Z2209,Z3598,(R u91 Z982 91)⟩⟩,⟨⟨(R u65 Z118 65),Z1305,Z2642,Z3882⟩,⟨Z478,(R u96 Z1642 96),(R u121 (R u91 Z3041 91) 121),Z478⟩,⟨Z715,(R u37 Z1971 37),Z3325,Z715⟩,⟨(R u85 Z1060 85),(R u37 Z2284 37),Z3661,(R u85 Z1060 85)⟩⟩,⟨⟨Z172,(R (R u91 Z1392 91) u92 92),(R (R Z2803 u117 117) u120 120),(R (R Z3952 u48 48) u112 112)⟩,⟨Z503,(R (R Z1760 u97 97) u100 100),(R u57 Z3112 57),Z503⟩,⟨(R u15 Z779 15),(R u57 Z2067 57),Z3439,(R u15 Z779 15)⟩,⟨(R u85 Z1109 85),Z2348,Z3721,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1171 85),(R u15 Z2401 15),Z3826⟩,⟨(R (R Z352 u69 69) u79 79),(R Z1524 u32 32),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z4151⟩,⟨(R u91 Z558 91),(R (R (R u36 Z1843 36) u44 44) u52 52),(R Z3206 u122 122),(R u91 Z558 91)⟩,⟨(R u114 Z929 114),(R Z2168 u122 122),Z3517,(R u114 Z929 114)⟩⟩,⟨⟨(R u65 Z71 65),Z1235,(R (R u114 Z2592 114) u122 122),Z3866⟩,⟨Z462,(R u15 Z1569 15),(R u121 Z2943 121),Z462⟩,⟨(R Z614 u92 92),(R u101 Z1936 101),Z3262,(R Z614 u92 92)⟩,⟨(R (R Z1013 u28 28) u52 52),Z2220,Z3620,(R (R Z1013 u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1313 u58 58),(R u114 Z2677 114),Z3886⟩,⟨Z488,(R u96 (R Z1654 u92 92) 96),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z488⟩,⟨Z722,(R u101 Z1987 101),Z3333,Z722⟩,⟨Z1076,Z2299,Z3670,Z1076⟩⟩,⟨⟨Z179,(R u21 Z1467 21),(R u56 Z2813 56),Z3960⟩,⟨Z507,(R u36 Z1772 36),(R Z3129 u53 53),Z507⟩,⟨(R u96 Z815 96),(R u57 Z2080 57),Z3467,(R u96 Z815 96)⟩,⟨Z1129,Z2361,Z3746,Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u56 Z1192 56),(R (R Z2430 u79 79) u112 112),Z3830⟩,⟨Z401,Z1533,(R u57 Z2925 57),Z401⟩,⟨Z576,(R u101 Z1891 101),Z3211,Z576⟩,⟨Z943,Z2188,Z3524,Z943⟩⟩,⟨⟨(R u1 Z91 1),(R u121 Z1268 121),(R (R Z2615 u52 52) u59 59),Z3874⟩,⟨Z469,(R u96 Z1583 96),(R u121 Z3027 121),Z469⟩,⟨(R u15 Z621 15),(R u101 Z1940 101),(R u96 Z3297 96),(R u15 Z621 15)⟩,⟨(R Z1037 u92 92),Z2253,Z3641,(R Z1037 u92 92)⟩⟩,⟨⟨(R u36 Z150 36),(R (R Z1338 u92 92) u122 122),Z2753,Z3923⟩,⟨Z495,Z1712,(R Z3099 u122 122),Z495⟩,⟨(R u15 Z730 15),(R u101 Z1997 101),Z3375,(R u15 Z730 15)⟩,⟨(R u21 Z1083 21),(R u101 Z2316 101),Z3708,(R u21 Z1083 21)⟩⟩,⟨⟨Z262,(R u85 Z1488 85),(R Z2832 u53 53),Z4114⟩,⟨Z516,Z1782,(R u121 Z3143 121),Z516⟩,⟨Z894,(R u121 Z2106 121),Z3491,Z894⟩,⟨(R u21 Z1133 21),Z2373,Z3765,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1203 u32 32),(R u121 (R u114 Z2516 114) 121),Z3854⟩,⟨(R u1 Z408 1),(R u96 Z1539 96),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u1 Z408 1)⟩,⟨(R (R Z590 u28 28) u44 44),(R u37 Z1906 37),(R (R Z3236 u59 59) u64 64),(R (R Z590 u28 28) u44 44)⟩,⟨(R u91 Z967 91),(R (R Z2195 u44 44) u59 59),Z3564,(R u91 Z967 91)⟩⟩,⟨⟨(R u1 Z103 1),Z1288,Z2627,Z3878⟩,⟨Z474,(R u91 Z1597 91),(R u121 Z3037 121),Z474⟩,⟨(R (R Z670 u69 69) u79 79),(R u37 Z1960 37),Z3318,(R (R Z670 u69 69) u79 79)⟩,⟨(R Z1041 u92 92),(R (R Z2271 u100 100) u112 112),Z3654,(R Z1041 u92 92)⟩⟩,⟨⟨(R u36 Z157 36),(R (R u91 Z1388 91) u92 92),(R (R Z2778 u50 50) u53 53),Z3938⟩,⟨Z499,(R u114 Z1755 114),(R (R Z3104 u92 92) u122 122),Z499⟩,⟨(R u15 Z745 15),(R u56 (R u36 Z2023 36) 56),Z3432,(R u15 Z745 15)⟩,⟨(R u85 Z1105 85),Z2336,Z3715,(R u85 Z1105 85)⟩⟩,⟨⟨Z287,Z1500,(R (R Z2855 u117 117) u120 120),Z4123⟩,⟨(R u15 Z525 15),Z1811,Z3168,(R u15 Z525 15)⟩,⟨Z920,(R (R Z2138 u44 44) u58 58),Z3501,Z920⟩,⟨(R u21 Z1144 21),(R Z2377 u112 112),Z3784,(R u21 Z1144 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1167 85),(R u15 Z2398 15),Z3817⟩,⟨(R Z297 u69 69),Z1518,(R (R u56 (R Z2880 u52 52) 56) u64 64),(R (R Z4138 u48 48) u112 112)⟩,⟨Z547,(R u36 Z1825 36),(R Z3183 u58 58),Z547⟩,⟨(R u114 Z925 114),(R Z2164 u122 122),Z3510,(R u114 Z925 114)⟩⟩,⟨⟨(R u65 Z68 65),(R u96 Z1222 96),(R (R u114 Z2588 114) u122 122),Z3862⟩,⟨(R u65 Z443 65),Z1545,(R u121 Z2939 121),(R u65 Z443 65)⟩,⟨Z600,(R u101 Z1932 101),Z3259,Z600⟩,⟨(R Z985 u81 81),Z2217,Z3602,(R Z985 u81 81)⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1310 u28 28) u58 58),Z2644,Z3883⟩,⟨Z479,(R u96 Z1647 96),Z3052,Z479⟩,⟨Z718,(R u37 Z1972 37),Z3327,Z718⟩,⟨(R u85 Z1062 85),(R u37 Z2285 37),Z3665,(R u85 Z1062 85)⟩⟩,⟨⟨Z173,(R u91 Z1393 91),Z2806,Z3954⟩,⟨Z504,Z1765,(R u57 Z3117 57),Z504⟩,⟨(R u15 Z782 15),(R u57 Z2070 57),Z3445,(R u15 Z782 15)⟩,⟨(R u85 Z1111 85),Z2349,Z3722,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1182,(R u15 Z2402 15),Z3827⟩,⟨Z359,(R u96 Z1527 96),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z4165⟩,⟨(R Z560 u79 79),(R (R (R u36 Z1844 36) u44 44) u52 52),(R Z3207 u122 122),(R Z560 u79 79)⟩,⟨(R Z930 u81 81),(R Z2169 u122 122),Z3519,(R Z930 u81 81)⟩⟩,⟨⟨Z87,(R u57 Z1242 57),(R (R u114 Z2593 114) u122 122),Z3868⟩,⟨Z463,(R u15 Z1573 15),(R u121 Z2944 121),Z463⟩,⟨(R Z615 u92 92),(R u101 Z1937 101),Z3263,(R Z615 u92 92)⟩,⟨(R (R Z1014 u28 28) u52 52),Z2221,Z3632,(R (R Z1014 u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1314 u28 28) u58 58),Z2682,Z3896⟩,⟨Z489,(R u96 (R Z1655 u92 92) 96),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z489⟩,⟨Z723,(R u101 Z1988 101),Z3337,Z723⟩,⟨(R u21 Z1077 21),(R u101 Z2304 101),Z3680,(R u21 Z1077 21)⟩⟩,⟨⟨Z181,(R u85 Z1475 85),(R u56 Z2814 56),Z4017⟩,⟨Z510,(R u36 Z1773 36),(R u121 Z3132 121),Z510⟩,⟨(R u96 Z817 96),(R u121 Z2093 121),Z3471,(R u96 Z817 96)⟩,⟨(R u21 Z1130 21),Z2362,Z3749,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1194,(R (R Z2432 u79 79) u112 112),Z3832⟩,⟨Z403,Z1536,(R u57 Z2926 57),Z403⟩,⟨(R Z587 u44 44),(R u101 Z1895 101),(R (R Z3232 u59 59) u64 64),(R Z587 u44 44)⟩,⟨Z946,(R (R Z2191 u44 44) u59 59),Z3525,Z946⟩⟩,⟨⟨(R u1 Z92 1),(R u121 Z1271 121),(R (R Z2616 u52 52) u59 59),Z3875⟩,⟨Z471,(R u96 (R u91 Z1584 91) 96),(R u121 Z3028 121),Z471⟩,⟨(R u15 Z622 15),(R u101 Z1941 101),(R u96 Z3303 96),(R u15 Z622 15)⟩,⟨Z1038,Z2259,Z3644,Z1038⟩⟩,⟨⟨(R u36 Z151 36),(R Z1339 u122 122),(R u56 Z2767 56),(R (R Z3931 u48 48) u112 112)⟩,⟨Z496,(R u36 Z1723 36),(R (R Z3100 u92 92) u122 122),Z496⟩,⟨(R u15 Z731 15),(R u101 Z1998 101),Z3385,(R u15 Z731 15)⟩,⟨(R u21 Z1085 21),(R u101 Z2317 101),Z3710,(R u21 Z1085 21)⟩⟩,⟨⟨(R Z272 u5 5),(R u85 Z1490 85),Z2849,(R (R Z4115 u48 48) u112 112)⟩,⟨(R u15 Z517 15),Z1785,(R u121 Z3144 121),(R u15 Z517 15)⟩,⟨Z897,Z2117,Z3495,Z897⟩,⟨(R u21 Z1140 21),Z2374,Z3769,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u96 Z1213 96),(R u114 Z2579 114),Z3858⟩,⟨(R u1 Z420 1),(R u96 Z1540 96),(R u121 Z2935 121),(R u1 Z420 1)⟩,⟨(R (R Z591 u28 28) u44 44),(R u37 Z1907 37),(R Z3237 u59 59),(R (R Z591 u28 28) u44 44)⟩,⟨(R u91 Z970 91),(R Z2196 u59 59),Z3566,(R u91 Z970 91)⟩⟩,⟨⟨(R u1 Z104 1),Z1293,Z2630,Z3879⟩,⟨Z475,(R u96 Z1634 96),(R u121 (R u91 Z3038 91) 121),Z475⟩,⟨Z671,(R u37 Z1961 37),Z3319,Z671⟩,⟨(R u21 Z1044 21),(R (R Z2274 u100 100) u112 112),Z3656,(R u21 Z1044 21)⟩⟩,⟨⟨(R u36 Z159 36),(R (R u91 Z1389 91) u92 92),(R u114 Z2796 114),Z3939⟩,⟨Z500,Z1756,Z3105,Z500⟩,⟨(R u15 Z748 15),(R u56 (R u36 Z2030 36) 56),Z3433,(R u15 Z748 15)⟩,⟨(R u85 Z1106 85),Z2339,Z3716,(R u85 Z1106 85)⟩⟩,⟨⟨Z288,Z1506,(R (R Z2856 u117 117) u120 120),(R (R Z4124 u48 48) u112 112)⟩,⟨(R u15 Z530 15),(R (R Z1813 u97 97) u100 100),Z3178,(R u15 Z530 15)⟩,⟨Z921,(R (R Z2140 u44 44) u58 58),Z3505,Z921⟩,⟨(R u85 Z1156 85),(R Z2379 u112 112),Z3787,(R u85 Z1156 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1168 85),Z2399,Z3823⟩,⟨(R Z298 u69 69),Z1519,(R (R u56 (R Z2881 u52 52) 56) u64 64),(R (R Z4139 u48 48) u112 112)⟩,⟨(R u91 Z548 91),(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R Z3184 u58 58) u64 64),(R u91 Z548 91)⟩,⟨(R u114 Z927 114),(R Z2166 u122 122),Z3512,(R u114 Z927 114)⟩⟩,⟨⟨(R u65 Z69 65),(R u96 Z1225 96),(R (R u114 Z2589 114) u122 122),Z3863⟩,⟨(R u65 Z447 65),Z1546,(R u121 Z2940 121),(R u65 Z447 65)⟩,⟨Z604,(R u101 Z1933 101),Z3260,Z604⟩,⟨Z989,Z2218,Z3609,Z989⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1311 u28 28) u58 58),Z2646,Z3884⟩,⟨Z480,(R u96 Z1648 96),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z480⟩,⟨Z720,(R u37 Z1974 37),Z3328,Z720⟩,⟨(R u85 Z1066 85),(R u37 Z2287 37),Z3666,(R u85 Z1066 85)⟩⟩,⟨⟨Z175,(R u21 Z1449 21),(R u56 Z2811 56),Z3958⟩,⟨Z505,(R u36 Z1770 36),(R u57 Z3118 57),Z505⟩,⟨(R (R Z803 u32 32) u48 48),(R u57 Z2074 57),Z3449,(R (R Z803 u32 32) u48 48)⟩,⟨(R u85 Z1112 85),(R Z2351 u48 48),Z3735,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨Z35,Z1188,Z2420,Z3828⟩,⟨Z376,(R u96 Z1529 96),(R u57 Z2923 57),Z4166⟩,⟨Z565,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z3209 u122 122),Z565⟩,⟨Z936,Z2170,Z3521,Z936⟩⟩,⟨⟨Z88,(R u57 Z1245 57),Z2594,Z3872⟩,⟨Z465,(R (R Z1575 u27 27) u32 32),(R (R u121 Z2945 121) u122 122),Z465⟩,⟨(R Z616 u92 92),(R u101 Z1938 101),Z3291,(R Z616 u92 92)⟩,⟨(R (R Z1015 u28 28) u52 52),Z2222,Z3635,(R (R Z1015 u28 28) u52 52)⟩⟩,⟨⟨Z141,(R (R Z1336 u92 92) u122 122),(R u114 Z2688 114),(R (R Z3909 u48 48) u112 112)⟩,⟨Z491,(R u96 (R Z1657 u92 92) 96),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z491⟩,⟨(R u15 Z725 15),(R u101 Z1995 101),Z3339,(R u15 Z725 15)⟩,⟨(R u21 Z1078 21),(R u101 Z2311 101),Z3684,(R u21 Z1078 21)⟩⟩,⟨⟨Z184,(R u85 Z1478 85),(R u56 Z2815 56),(R (R Z4025 u48 48) u112 112)⟩,⟨Z512,(R u36 Z1774 36),(R u121 Z3137 121),Z512⟩,⟨(R u96 Z820 96),(R u121 Z2100 121),Z3475,(R u96 Z820 96)⟩,⟨(R u21 Z1131 21),Z2365,Z3756,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u56 Z1195 56),Z2488,Z3833⟩,⟨Z404,(R u96 Z1537 96),(R u57 Z2927 57),Z404⟩,⟨(R (R Z588 u28 28) u44 44),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R Z3233 u59 59) u64 64),(R (R Z588 u28 28) u44 44)⟩,⟨(R (R Z957 u17 17) u27 27),(R (R Z2193 u44 44) u59 59),Z3545,(R (R Z957 u17 17) u27 27)⟩⟩,⟨⟨(R u1 Z101 1),(R u121 (R u91 Z1274 91) 121),(R (R Z2618 u52 52) u59 59),Z3876⟩,⟨Z472,(R u96 (R u91 Z1586 91) 96),(R u121 (R u91 Z3029 91) 121),Z472⟩,⟨(R Z643 u5 5),Z1958,(R (R Z3311 u112 112) u120 120),(R Z643 u5 5)⟩,⟨(R Z1039 u92 92),Z2265,Z3652,(R Z1039 u92 92)⟩⟩,⟨⟨Z155,(R (R Z1340 u92 92) u122 122),(R u56 Z2768 56),Z3933⟩,⟨Z497,(R u36 Z1727 36),(R (R Z3101 u92 92) u122 122),Z497⟩,⟨(R u15 Z734 15),(R u101 Z2000 101),Z3399,(R u15 Z734 15)⟩,⟨(R u85 Z1103 85),Z2329,Z3712,(R u85 Z1103 85)⟩⟩,⟨⟨Z284,(R u85 Z1493 85),Z2850,Z4117⟩,⟨(R u15 Z519 15),(R Z1791 u33 33),(R Z3155 u117 117),(R u15 Z519 15)⟩,⟨(R (R Z906 u17 17) u50 50),Z2124,Z3496,(R (R Z906 u17 17) u50 50)⟩,⟨(R u21 Z1141 21),Z2375,Z3773,(R u21 Z1141 21)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u96 Z1216 96),(R u114 Z2580 114),Z3859⟩,⟨(R u65 Z434 65),(R u96 Z1541 96),(R u121 Z2936 121),(R u65 Z434 65)⟩,⟨Z592,(R u37 Z1908 37),Z3246,Z592⟩,⟨(R u91 Z971 91),Z2203,Z3569,(R u91 Z971 91)⟩⟩,⟨⟨(R u65 Z116 65),Z1294,Z2639,Z3880⟩,⟨Z476,(R u96 Z1640 96),(R u121 Z3039 121),Z476⟩,⟨Z694,(R u37 Z1969 37),Z3321,Z694⟩,⟨(R u21 Z1050 21),(R (R Z2275 u100 100) u112 112),Z3658,(R u21 Z1050 21)⟩⟩,⟨⟨(R u36 Z160 36),(R (R u91 Z1390 91) u92 92),(R u114 Z2797 114),Z3943⟩,⟨Z501,(R u114 Z1757 114),(R u57 Z3106 57),Z501⟩,⟨Z777,(R (R (R Z2058 u100 100) u112 112) u120 120),Z3436,Z777⟩,⟨(R u85 Z1107 85),Z2346,Z3718,(R u85 Z1107 85)⟩⟩,⟨⟨Z289,Z1507,(R u56 Z2862 56),Z4126⟩,⟨(R u91 Z541 91),(R (R Z1814 u97 97) u100 100),(R (R Z3179 u58 58) u64 64),(R u91 Z541 91)⟩,⟨(R u114 Z922 114),(R (R Z2141 u44 44) u58 58),Z3506,(R u114 Z922 114)⟩,⟨(R u85 Z1157 85),Z2382,Z3789,(R u85 Z1157 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1170 85),(R u15 Z2400 15),Z3825⟩,⟨(R Z323 u5 5),Z1520,(R u56 (R Z2882 u52 52) 56),(R (R Z4140 u48 48) u112 112)⟩,⟨(R u91 Z554 91),(R (R (R u36 Z1842 36) u44 44) u52 52),(R Z3205 u122 122),(R u91 Z554 91)⟩,⟨(R u114 Z928 114),(R Z2167 u122 122),Z3515,(R u114 Z928 114)⟩⟩,⟨⟨(R u65 Z70 65),(R Z1231 u120 120),(R (R u114 Z2591 114) u122 122),Z3864⟩,⟨Z459,Z1553,(R u121 Z2941 121),Z459⟩,⟨(R Z612 u92 92),(R u101 Z1934 101),Z3261,(R Z612 u92 92)⟩,⟨(R (R Z1011 u28 28) u52 52),Z2219,Z3613,(R (R Z1011 u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1312 u28 28) u58 58),(R u114 Z2675 114),Z3885⟩,⟨Z486,(R u96 (R Z1653 u92 92) 96),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z486⟩,⟨Z721,Z1983,Z3331,Z721⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z2296 37),Z3668,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z178,(R u21 Z1462 21),(R u56 Z2812 56),Z3959⟩,⟨Z506,(R u36 Z1771 36),(R u57 Z3124 57),Z506⟩,⟨Z814,(R u57 Z2076 57),Z3458,Z814⟩,⟨Z1128,(R Z2353 u48 48),Z3742,Z1128⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u56 Z1189 56),Z2425,Z3829⟩,⟨Z400,(R u96 Z1530 96),(R u57 Z2924 57),Z400⟩,⟨Z566,(R u101 Z1889 101),(R Z3210 u122 122),Z566⟩,⟨Z942,Z2181,Z3522,Z942⟩⟩,⟨⟨(R u1 Z90 1),(R u121 (R u91 Z1265 91) 121),Z2613,Z3873⟩,⟨Z466,(R u96 (R u91 Z1580 91) 96),(R u121 Z3026 121),Z466⟩,⟨(R Z617 u92 92),(R u101 Z1939 101),(R u96 Z3294 96),(R Z617 u92 92)⟩,⟨(R Z1036 u92 92),Z2252,Z3639,(R Z1036 u92 92)⟩⟩,⟨⟨Z149,(R (R Z1337 u92 92) u122 122),(R (R Z2698 u100 100) u120 120),Z3922⟩,⟨Z492,(R u96 (R Z1658 u92 92) 96),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z492⟩,⟨(R u15 Z729 15),(R u101 Z1996 101),Z3341,(R u15 Z729 15)⟩,⟨(R u21 Z1080 21),(R u101 Z2313 101),Z3707,(R u21 Z1080 21)⟩⟩,⟨⟨Z261,(R u85 Z1482 85),Z2824,(R (R Z4041 u48 48) u112 112)⟩,⟨(R u15 Z513 15),(R u36 Z1775 36),(R u121 Z3138 121),(R u15 Z513 15)⟩,⟨Z883,(R u121 Z2102 121),Z3488,Z883⟩,⟨(R u21 Z1132 21),Z2372,Z3763,(R u21 Z1132 21)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u56 Z1201 56),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3835⟩,⟨Z405,(R u96 Z1538 96),(R u57 Z2928 57),Z405⟩,⟨(R (R Z589 u28 28) u44 44),Z1905,(R (R Z3234 u59 59) u64 64),(R (R Z589 u28 28) u44 44)⟩,⟨(R (R Z962 u17 17) u27 27),(R (R Z2194 u44 44) u59 59),Z3563,(R (R Z962 u17 17) u27 27)⟩⟩,⟨⟨(R u1 Z102 1),(R u121 (R u91 Z1277 91) 121),(R (R Z2619 u52 52) u59 59),Z3877⟩,⟨Z473,(R u96 Z1588 96),(R u121 Z3036 121),Z473⟩,⟨Z650,(R u37 Z1959 37),Z3317,Z650⟩,⟨(R Z1040 u92 92),(R (R Z2270 u100 100) u112 112),Z3653,(R Z1040 u92 92)⟩⟩,⟨⟨(R u36 Z156 36),(R u91 Z1381 91),(R u56 Z2769 56),Z3937⟩,⟨Z498,(R (R Z1737 u33 33) u50 50),(R (R Z3102 u92 92) u122 122),Z498⟩,⟨(R u15 Z743 15),(R u56 (R u36 Z2017 36) 56),Z3412,(R u15 Z743 15)⟩,⟨(R u85 Z1104 85),Z2335,Z3713,(R u85 Z1104 85)⟩⟩,⟨⟨Z285,Z1496,Z2851,Z4121⟩,⟨Z521,Z1808,Z3158,Z521⟩,⟨(R (R Z908 u17 17) u50 50),Z2135,Z3500,(R (R Z908 u17 17) u50 50)⟩,⟨(R u21 Z1142 21),(R Z2376 u112 112),Z3774,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u96 Z1219 96),(R u114 Z2583 114),Z3860⟩,⟨(R u65 Z437 65),(R u96 Z1542 96),(R u121 Z2937 121),(R u65 Z437 65)⟩,⟨Z595,(R u37 Z1910 37),Z3252,Z595⟩,⟨(R u91 Z980 91),Z2205,Z3570,(R u91 Z980 91)⟩⟩,⟨⟨(R u65 Z117 65),Z1296,Z2641,Z3881⟩,⟨Z477,(R u96 Z1641 96),(R u121 (R u91 Z3040 91) 121),Z477⟩,⟨Z697,(R u37 Z1970 37),Z3322,Z697⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z2278 37),Z3660,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u36 Z161 36),(R (R u91 Z1391 91) u92 92),(R u114 Z2798 114),Z3950⟩,⟨Z502,(R u114 Z1758 114),(R u57 Z3111 57),Z502⟩,⟨(R u15 Z778 15),Z2064,Z3437,(R u15 Z778 15)⟩,⟨(R u85 Z1108 85),Z2347,Z3719,(R u85 Z1108 85)⟩⟩,⟨⟨Z292,Z1510,(R u56 Z2869 56),Z4132⟩,⟨Z542,(R u36 Z1819 36),(R (R Z3180 u58 58) u64 64),Z542⟩,⟨Z923,(R (R Z2143 u44 44) u58 58),Z3508,Z923⟩,⟨(R u85 Z1159 85),Z2394,Z3791,(R u85 Z1159 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
