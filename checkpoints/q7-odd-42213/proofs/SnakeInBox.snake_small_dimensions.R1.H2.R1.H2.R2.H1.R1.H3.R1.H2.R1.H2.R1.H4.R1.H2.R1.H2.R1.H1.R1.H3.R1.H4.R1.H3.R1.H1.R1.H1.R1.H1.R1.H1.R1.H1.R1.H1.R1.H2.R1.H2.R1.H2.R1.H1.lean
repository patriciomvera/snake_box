import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2710839 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 7315267629) (lf 122610110881943) (lf 17249067233)) (node (lf 86321394720901) (lf 11437260579116744491030) (lf 139103053717661) (lf 3424565)) (node (lf 117110136348821) (lf 680003) (lf 15369543845) (lf 3408231)) (node (lf 1279072873654419468) (lf 6376005711) (lf 2023603) (lf 15435874334))) (node (node (lf 2483134469) (lf 12819243183) (lf 136903762026649) (lf 3449251)) (node (lf 26939175854089) (lf 136901614297241) (lf 52232909938719) (lf 3522881)) (node (lf 47832446984211) (lf 1026932878448541828) (lf 136354878750888) (lf 3449251)) (node (lf 123705863905425) (lf 14966972559) (lf 17249018041) (lf 1376323))) (node (node (lf 2617319431) (lf 3691421747) (lf 68725987057755) (lf 3408153)) (node (lf 29138736029715) (lf 103916399665309) (lf 1008928926708973774) (lf 3375445)) (node (lf 963853893275631750) (lf 180325276237892) (lf 16980484269) (lf 11275468816)) (node (lf 99517413531813) (lf 6107603027) (lf 68727732019293) (lf 13087719478))) (node (node (lf 13356032135) (lf 169328347856916) (lf 105181121531399715726917660) (lf 3309861)) (node (lf 83418980732527781374738436) (lf 4228243487) (lf 9445746397716005191888) (lf 3318163)) (node (lf 7969822190145161576596) (lf 5436448781) (lf 1958125) (lf 100066027552796)) (node (lf 11342766245) (lf 1531274456545656852) (lf 1720444884831944766) (lf 126458870415456)))) (node (node (node (lf 1597573) (lf 12684992677) (lf 9076798002144061571222) (lf 17249018081)) (node (lf 112711552868493) (lf 105015642742935) (lf 9298154428528259072156) (lf 3359031)) (node (lf 1237015) (lf 1859779) (lf 1612349146651181126) (lf 3539303)) (node (lf 8117288054694580748428) (lf 7449731143) (lf 1728691) (lf 1376419))) (node (node (lf 4630814725) (lf 16040583343) (lf 1117012018962530456) (lf 3383707)) (node (lf 7674638256168252850316) (lf 136901614182553) (lf 69825364418591) (lf 3424585)) (node (lf 47832446984199) (lf 6912925767) (lf 1007723) (lf 3375485)) (node (lf 303139) (lf 6510223437) (lf 8523849851) (lf 15033761888))) (node (node (lf 4764917767) (lf 3691405331) (lf 68725718605853) (lf 3522841)) (node (lf 46732801122323) (lf 139100905971885) (lf 1585320401457348688) (lf 3490133)) (node (lf 1253401) (lf 647245) (lf 1957999) (lf 11275534360)) (node (lf 125906229469349) (lf 14430150867) (lf 1711436586065690716) (lf 12214689846))) (node (node (lf 1677795333) (lf 103916265447573) (lf 123709890977949) (lf 3326247)) (node (lf 117108257235091) (lf 69823216672799) (lf 9445746397715736690848) (lf 3440993)) (node (lf 1269787) (lf 7315496973) (lf 1941713) (lf 123155772080156)) (node (lf 11342749833) (lf 972894631594852500) (lf 140203773386943) (lf 16644866148)))) (node (node (node (lf 1335443) (lf 15906218125) (lf 123709622509781) (lf 3195139)) (node (lf 17043571204103) (lf 9076626847213796245654) (lf 53332690034719) (lf 3522871)) (node (lf 17044108140551) (lf 6778691653) (lf 9076870067985174806694) (lf 3211631)) (node (lf 52231030431767) (lf 14027448519) (lf 16712130743) (lf 15033720928))) (node (node (lf 11074117765) (lf 1369121227842879504) (lf 6241869851) (lf 3211535)) (node (lf 1812111379) (lf 8254906427) (lf 105785658223678075989245982) (lf 3162443)) (node (lf 100615582834835) (lf 56630687883271) (lf 2056427) (lf 3506557)) (node (lf 1368227) (lf 123709085573265) (lf 8523833403) (lf 1925288))) (node (node (lf 10134560903) (lf 12148170899) (lf 68725987057741) (lf 3490077)) (node (lf 29138736029701) (lf 1135011022429847708) (lf 193520556818512) (lf 3424599)) (node (lf 153933305790484) (lf 1794253) (lf 13503516619794991923246) (lf 116558433779736)) (node (lf 1368103) (lf 14430134419) (lf 1153060609606910172) (lf 2031683))) (node (node (lf 92919001325703) (lf 828761849185206420) (lf 123709890928845) (lf 3326251)) (node (lf 86321931657349) (lf 139650796044462) (lf 1876069) (lf 3539297)) (node (lf 10404369013426366930962) (lf 15906513101) (lf 1007699) (lf 139648446742556)) (node (lf 1433773) (lf 52232641470487) (lf 9445881521099197104318) (lf 138553901154406)))) (node (node (node (lf 872488965) (lf 3288719375) (lf 123709622509721) (lf 3293443)) (node (lf 9961593105863934074886) (lf 101717107974297) (lf 69825498701903) (lf 3375425)) (node (lf 47830433718279) (lf 55531042021381) (lf 2040037) (lf 3482023)) (node (lf 10551960982613777367054) (lf 14966972615) (lf 16577781975) (lf 2031779))) (node (node (lf 13221798021) (lf 11879686289) (lf 14967070931) (lf 3326229)) (node (lf 14161207443) (lf 12685107355) (lf 140202833862871) (lf 3293515)) (node (lf 118209782161559) (lf 1035941177349128326) (lf 13429720636300764741676) (lf 3408255)) (node (lf 55528894341157) (lf 14027432081) (lf 16980598971) (lf 100067638165556))) (node (node (lf 11208351879) (lf 6863008549520194945170) (lf 51132995575837) (lf 3490079)) (node (lf 46731190509573) (lf 8523341883) (lf 123710025113761) (lf 3178845)) (node (lf 119307280507029) (lf 1679437) (lf 17114718383) (lf 139648178307096)) (node (lf 100617059377319) (lf 1531274456545771588) (lf 1153060608667254972) (lf 16644735060))) (node (node (lf 756688309476966532) (lf 1396149973036711974) (lf 123709890863261) (lf 3227955)) (node (lf 117108257235077) (lf 21475344432) (lf 1603340847750594596) (lf 3457381)) (node (lf 119859250946194) (lf 15906611405) (lf 679987) (lf 1597470)) (node (lf 1053944579064430754) (lf 1540278906820018198) (lf 17249067261) (lf 16912449643))))) (node (node (node (node (lf 1106053) (lf 7315234853) (lf 119311441649815) (lf 17249050873)) (node (lf 95117487743109) (lf 101717107957911) (lf 139103053652125) (lf 3473717)) (node (lf 117110136283269) (lf 1614019) (lf 130307497435301) (lf 3424615)) (node (lf 88521223348365) (lf 7449747535) (lf 2056403) (lf 2031646))) (node (node (lf 4630618117) (lf 11879702671) (lf 136904298930329) (lf 3514795)) (node (lf 6493974569610265067656) (lf 101716973658265) (lf 69825364451359) (lf 3547567)) (node (lf 30238650327047) (lf 1630279) (lf 893035) (lf 3187075)) (node (lf 88521156264080) (lf 1712209) (lf 16711884985) (lf 1597608))) (node (node (lf 4764803079) (lf 3959857203) (lf 53332555816989) (lf 3424537)) (node (lf 46730922074131) (lf 139100906021045) (lf 1144037465621479630) (lf 3391829)) (node (lf 963870386017198226) (lf 180324605132808) (lf 15906480301) (lf 16644177936)) (node (lf 95119098552453) (lf 5704933395) (lf 1711436586065690716) (lf 123157516910646))) (node (node (lf 1122313) (lf 1387137825643986964) (lf 105181121517887267174711324) (lf 3326245)) (node (lf 83418980840616371454885892) (lf 8523341871) (lf 8302034753247350751392) (lf 3342687)) (node (lf 7969822186296669536392) (lf 6241755205) (lf 2105583) (lf 13087506460)) (node (lf 12416524455) (lf 119311307415701) (lf 1720444884026638398) (lf 16644833376)))) (node (node (node (lf 1204359) (lf 11611185293) (lf 9076770979996205891734) (lf 1157564759124410592)) (node (lf 112710479093893) (lf 7010591510958326464662) (lf 1826911) (lf 3408183)) (node (lf 17044108140563) (lf 1613893) (lf 1612349146651181094) (lf 3178861)) (node (lf 8117414155484147122316) (lf 7449862223) (lf 1126035161941164210) (lf 12080930868))) (node (node (lf 10000343173) (lf 1450033) (lf 1117015867454570648) (lf 3178761)) (node (lf 7674638256168252850312) (lf 833265998702641304) (lf 69825364353055) (lf 3457353)) (node (lf 84022336846697872777953286) (lf 5839052807) (lf 1941739) (lf 3391869)) (node (lf 319523) (lf 5436448785) (lf 8389615707) (lf 15302197348))) (node (node (lf 4765048839) (lf 92484965266054652776169490) (lf 53332555767885) (lf 3326235)) (node (lf 15944596496389) (lf 139100905971869) (lf 1585320401457348688) (lf 3539285)) (node (lf 13745439023113) (lf 745551) (lf 69826438291535) (lf 98966247473176)) (node (lf 125906229436549) (lf 14698586323) (lf 208915598770268) (lf 16644489270))) (node (node (lf 1677860873) (lf 103915996881045) (lf 139103053766869) (lf 3162411)) (node (lf 99516339626131) (lf 140200551866551) (lf 9445746396616225063072) (lf 3473761)) (node (lf 17044376608787) (lf 100344827939109294114897932) (lf 1941681) (lf 125354795368476)) (node (lf 6789194545579406164104) (lf 990909030104334484) (lf 9445881521099734106334) (lf 139653278580836)))) (node (node (node (lf 1597587) (lf 1433647) (lf 136903762043093) (lf 3227907)) (node (lf 25840603766799) (lf 9076653869361651826838) (lf 53332690001999) (lf 3359035)) (node (lf 30238650343447) (lf 5704818693) (lf 1892581) (lf 3285391)) (node (lf 10551960965571011592206) (lf 14966989007) (lf 17114783975) (lf 15436374118))) (node (node (lf 13221601413) (lf 11879702697) (lf 6376087635) (lf 3326223)) (node (lf 5570207763) (lf 11585104751532957909018) (lf 123710025195735) (lf 3195211)) (node (lf 118207768879251) (lf 127008023109831) (lf 1941613) (lf 3539325)) (node (lf 1466531) (lf 14027448465) (lf 114248139091603012690067514) (lf 2031784))) (node (node (lf 11208302727) (lf 12550856883) (lf 53332555702301) (lf 3522845)) (node (lf 46730922074117) (lf 1564735) (lf 193520556802128) (lf 3473751)) (node (lf 153933305790472) (lf 1794255) (lf 13503584176538449985582) (lf 117657945423896)) (node (lf 56628540203047) (lf 8043744303020015894674) (lf 1153060609606910140) (lf 2031811))) (node (node (lf 92918464454789) (lf 846776247694688404) (lf 139103322218709) (lf 3178801)) (node (lf 99516339658901) (lf 21475344432) (lf 59930162520101) (lf 3375461)) (node (lf 102814874558611) (lf 14832738501) (lf 1007667) (lf 1335326)) (node (lf 1532077) (lf 52232641372183) (lf 9445881518900173848766) (lf 139653412798566)))) (node (node (node (lf 1409359877) (lf 7449485359) (lf 136903762043033) (lf 3326211)) (node (lf 96216999387271) (lf 136901614297269) (lf 53332689936415) (lf 3408193)) (node (lf 47832447000599) (lf 125908377247941) (lf 1876137) (lf 3359091)) (node (lf 88521223381137) (lf 16040714439) (lf 16577781943) (lf 17046986878))) (node (node (lf 1105927) (lf 11879653521) (lf 9224371956933029675162) (lf 3211543)) (node (lf 7748434236364146507923) (lf 12819325107) (lf 140202833862863) (lf 3342667)) (node (lf 118209782145171) (lf 5436399685) (lf 13429788191944845393964) (lf 3441023)) (node (lf 55528894275589) (lf 15101206673) (lf 17114816731) (lf 123157382692916))) (node (node (lf 13355835527) (lf 1482805) (lf 68725718556701) (lf 3522847)) (node (lf 46732801187861) (lf 4228309039) (lf 123709890961569) (lf 3277149)) (node (lf 101715631349911) (lf 5436448837) (lf 16040714415) (lf 10940022812)) (node (lf 100616656707719) (lf 1531274456545771540) (lf 2089087) (lf 16644751446))) (node (node (lf 24740957921293) (lf 1396149973036711958) (lf 139103322218653) (lf 3277107)) (node (lf 117110136316053) (lf 21475344432) (lf 1603336999258325028) (lf 3506533)) (node (lf 1286173) (lf 8707854109071898083468) (lf 1666398938913718322) (lf 14362001438)) (node (lf 1417261) (lf 1540282755446259734) (lf 141304359002337) (lf 16913465468))))) (node (node (node (node (lf 1204357) (lf 7315234829) (lf 9076798002144061571270) (lf 141304224751841)) (node (lf 95118293082253) (lf 105015777091735) (lf 9298167940976811344076) (lf 3506485)) (node (lf 6641530511650192507012) (lf 1630403) (lf 1892455) (lf 3457383)) (node (lf 103914654638229) (lf 5436465167) (lf 2056371) (lf 17046683678))) (node (node (lf 2483200005) (lf 12819226791) (lf 1117015867454570708) (lf 3547567)) (node (lf 7674566190327676371080) (lf 136901614280873) (lf 69825364418639) (lf 3375433)) (node (lf 47830836371463) (lf 5839118407) (lf 909419) (lf 3219847)) (node (lf 123156108116120) (lf 6510223439) (lf 1153058410315055288) (lf 14228455508))) (node (node (lf 1543626759) (lf 3557187603) (lf 68725718605909) (lf 3473689)) (node (lf 29139004465171) (lf 139100906021021) (lf 1843297) (lf 3424597)) (node (lf 963870386017198214) (lf 180325276237832) (lf 139104127590573) (lf 85772107743256)) (node (lf 125905692598437) (lf 6107619411) (lf 208915598884972) (lf 125356540198966))) (node (node (lf 1140924423) (lf 1387137825643986964) (lf 123709890978005) (lf 3227943)) (node (lf 86321931657363) (lf 8523341855) (lf 9445746397716005191840) (lf 3375457)) (node (lf 7969822190145161576584) (lf 7315497029) (lf 17248936113) (lf 116558702215196)) (node (lf 11342766217) (lf 990910679573217476) (lf 141304358756543) (lf 139653010145376)))) (node (node (node (lf 1335431) (lf 15906218149) (lf 9076798002144061472918) (lf 3162371)) (node (lf 112711552966797) (lf 9076653869361651925158) (lf 53332690034775) (lf 3424567)) (node (lf 30238247673875) (lf 5704884293) (lf 1612345298024710182) (lf 3309933)) (node (lf 8117414157133615890572) (lf 7449731087) (lf 17114800375) (lf 12215148598))) (node (node (lf 11074084997) (lf 3288719377) (lf 1117015867454554264) (lf 3178765)) (node (lf 7674638256168252833928) (lf 4228341811) (lf 105784551419033653416149022) (lf 3490121)) (node (lf 84023517438318590189256710) (lf 6912794631) (lf 1958123) (lf 3416479)) (node (lf 417827) (lf 6510223377) (lf 8389615675) (lf 15436415078))) (node (node (lf 79187223900077411688054791) (lf 12282405043) (lf 68725987057749) (lf 3391773)) (node (lf 29139004497941) (lf 139100905906333) (lf 193520556818524) (lf 3359063)) (node (lf 1261021641035644936) (lf 12175328519692063703106) (lf 69826438291503) (lf 100065759117336)) (node (lf 8412490009117514285188) (lf 14295916691) (lf 141304224522429) (lf 139650191573046))) (node (node (lf 9739988966106397196292) (lf 846777897163571364) (lf 121510733455517) (lf 3244331)) (node (lf 117108525670547) (lf 140200551833775) (lf 6913040483) (lf 3490145)) (node (lf 32437673631771) (lf 14027432133) (lf 1153052362329948336) (lf 126454307012636)) (node (lf 876603) (lf 990910679573102740) (lf 9445881521099734106302) (lf 15435915366)))) (node (node (node (lf 873787397950718084) (lf 3288719399) (lf 119311441764505) (lf 3252619)) (node (lf 43432789811215) (lf 9076653868811560468630) (lf 69825498701911) (lf 3391803)) (node (lf 47830836387863) (lf 6778560517) (lf 2040039) (lf 3309935)) (node (lf 10551960982613777399830) (lf 16040730831) (lf 17114783959) (lf 1925283))) (node (node (lf 11074183301) (lf 11879702673) (lf 6376087579) (lf 3178773)) (node (lf 1812127763) (lf 12819341499) (lf 140202833862875) (lf 3244363)) (node (lf 100615582834823) (lf 118211393151111) (lf 68726792429645) (lf 3359103)) (node (lf 1859747) (lf 15101206733) (lf 17114833147) (lf 16912810108))) (node (node (lf 13355786375) (lf 12282388627) (lf 68725987057693) (lf 3359007)) (node (lf 46732801155093) (lf 4228341815) (lf 123710025179345) (lf 3490135)) (node (lf 153933305774088) (lf 1794243) (lf 17114718439) (lf 15771828248)) (node (lf 56628540137479) (lf 1744981) (lf 1153060609606779068) (lf 17047249022))) (node (node (lf 92919001325701) (lf 846777897163456660) (lf 123709890928797) (lf 3211569)) (node (lf 117108525703317) (lf 21475344432) (lf 59930162274341) (lf 3391845)) (node (lf 120409073885339) (lf 15906480325) (lf 811091) (lf 1376286)) (node (lf 1532079) (lf 1540282755446358086) (lf 9408965512754617893054) (lf 2031723)))) (node (node (node (lf 2483101701) (lf 7449468967) (lf 136904298930389) (lf 3350935)) (node (lf 113261375774854) (lf 101717107875993) (lf 69825498701855) (lf 3440961)) (node (lf 30238650327059) (lf 117111747289221) (lf 16711983273) (lf 3391859)) (node (lf 123705863938201) (lf 13893165199) (lf 16577650871) (lf 12080971828))) (node (node (lf 1006706695) (lf 797232803100295312) (lf 1810525) (lf 3277079)) (node (lf 1220629) (lf 12819325083) (lf 140202699612375) (lf 3391821)) (node (lf 118209782145159) (lf 5436399625) (lf 16980484325) (lf 3506559)) (node (lf 10773132750418740527108) (lf 1728595) (lf 17114816699) (lf 16644472884))) (node (node (lf 11208417415) (lf 29140480991253) (lf 68725718491165) (lf 3178789)) (node (lf 46732801122309) (lf 4228309023) (lf 141302345474209) (lf 3342685)) (node (lf 101715631349909) (lf 6241787981) (lf 140203773452463) (lf 11275567132)) (node (lf 127005875314855) (lf 1531270608053633044) (lf 1720444884832075870) (lf 139652339056726))) (node (node (lf 42333143965709) (lf 1396146124410372118) (lf 139103053717709) (lf 3375413)) (node (lf 99516339626117) (lf 2621488) (lf 1603340847750348836) (lf 3539301)) (node (lf 51129237069845) (lf 1695823) (lf 2056439) (lf 15033171998)) (node (lf 3288703013) (lf 12617996332616565440534) (lf 17249067257) (lf 17047683198))))) (node (node (node (node (lf 1335429) (lf 12685025453) (lf 8191327264458147414166) (lf 17249050849)) (node (lf 112710479126669) (lf 100617327796375) (lf 9298167940976811278492) (lf 3522869)) (node (lf 7822122132367603810436) (lf 1728707) (lf 61029808136231) (lf 3506535)) (node (lf 121508719763613) (lf 6375989319) (lf 1859763) (lf 1376291))) (node (node (lf 4630683653) (lf 16040452263) (lf 1008925627905638552) (lf 3358983)) (node (lf 7674638247921714299016) (lf 136901614280857) (lf 52232641437727) (lf 3408201)) (node (lf 47832447049751) (lf 6912860231) (lf 876643) (lf 3277179)) (node (lf 123156108116112) (lf 5436465169) (lf 2056315) (lf 14362673238))) (node (node (lf 2617434119) (lf 3959873587) (lf 51133398294557) (lf 3490073)) (node (lf 46731190509587) (lf 103915996946589) (lf 53332690051153) (lf 3473749)) (node (lf 963870385950048390) (lf 180325276221448) (lf 9298226494919463764140) (lf 10939990040)) (node (lf 99517145063557) (lf 5839151123) (lf 208915598884956) (lf 126456051843126))) (node (node (lf 1677795335) (lf 169328347742228) (lf 139103322218715) (lf 3309863)) (node (lf 99516071190675) (lf 69823216705567) (lf 9445746397716005126304) (lf 3408225)) (node (lf 7969822190145161560200) (lf 7315628109) (lf 2105581) (lf 117658213859356)) (node (lf 12416524453) (lf 990910679573217428) (lf 140204578693311) (lf 15301697636)))) (node (node (node (lf 1597575) (lf 15906349229) (lf 9076798001593970114710) (lf 3187075)) (node (lf 918828892453707908) (lf 9076653869361651925142) (lf 69825498701915) (lf 3506487)) (node (lf 47830433718291) (lf 6778626117) (lf 16040911047) (lf 3342701)) (node (lf 52228882915351) (lf 100949364644900102929432590) (lf 16712130775) (lf 1597603))) (node (node (lf 13221568645) (lf 3288702993) (lf 6376104027) (lf 3244301)) (node (lf 1543675923) (lf 4228341787) (lf 105785658228184424664121374) (lf 3539273)) (node (lf 84023517546408279781031942) (lf 56630687948871) (lf 1925347) (lf 3441021)) (node (lf 1351843) (lf 15101206735) (lf 8523833435) (lf 1376363))) (node (node (lf 9597689991) (lf 12550840499) (lf 53332555767837) (lf 3440925)) (node (lf 46731190542357) (lf 851282596235411612) (lf 1585320401457348688) (lf 3408215)) (node (lf 1261021641035644936) (lf 1695949) (lf 61029808201775) (lf 13087473688)) (node (lf 8412526040113556504708) (lf 14698602707) (lf 139104127525053) (lf 15033983072))) (node (node (lf 92918464454791) (lf 846777897163571348) (lf 139103053766813) (lf 3309867)) (node (lf 117110136283283) (lf 105015844192430) (lf 8634112179769926238370) (lf 3514795)) (node (lf 50029859676187) (lf 14832771277) (lf 1007715) (lf 16644276252)) (node (lf 10994736881380318609442) (lf 1761367) (lf 9445881521099733975230) (lf 16644882534)))) (node (node (node (lf 1089541) (lf 4228259887) (lf 136904298930391) (lf 3260675)) (node (lf 43433863667727) (lf 101717107974313) (lf 53332690001951) (lf 3350935)) (node (lf 30238247673863) (lf 55531042086981) (lf 1892521) (lf 3342703)) (node (lf 10551960982613777399822) (lf 14027448463) (lf 17114783927) (lf 2031651))) (node (node (lf 13221666949) (lf 11879686313) (lf 14832853147) (lf 3277077)) (node (lf 10134659219) (lf 12685107379) (lf 123710025162959) (lf 3260747)) (node (lf 118207768879239) (lf 127008023044231) (lf 68726792429613) (lf 3383707)) (node (lf 1351717) (lf 123709085556881) (lf 16980599003) (lf 17047027838))) (node (node (lf 10134610055) (lf 12550824083) (lf 68725718556749) (lf 3440927)) (node (lf 29139004465157) (lf 4228341791) (lf 123710025179297) (lf 3539287)) (node (lf 88520954929301) (lf 1053962173398220994) (lf 17114718415) (lf 16644243480)) (node (lf 10846928735012479320070) (lf 51132995510293) (lf 1139548160517701820) (lf 126458065109076))) (node (node (lf 92919001391241) (lf 1499191) (lf 139103322218701) (lf 3309873)) (node (lf 99516071190661) (lf 2621502) (lf 1603340847750594628) (lf 3424613)) (node (lf 119859250954395) (lf 13758931085) (lf 811059) (lf 12080021534)) (node (lf 1532067) (lf 1540282755446358038) (lf 141304359002361) (lf 2031851)))) (node (node (node (lf 4630585349) (lf 4228243471) (lf 123709622493337) (lf 3416479)) (node (lf 1187857) (lf 136901614297257) (lf 69825364451415) (lf 3506497)) (node (lf 47830836371475) (lf 125908377182341) (lf 2039977) (lf 3252619)) (node (lf 123705863938193) (lf 16040845519) (lf 136905775325369) (lf 12215189558))) (node (node (lf 1543577607) (lf 1466419) (lf 53332555817045) (lf 3375385)) (node (lf 15944596496403) (lf 16845889723) (lf 140202699579599) (lf 3359055)) (node (lf 819738705199775878) (lf 5436383241) (lf 16980484301) (lf 3539327)) (node (lf 10773348923200854310916) (lf 5839167571) (lf 2072701) (lf 139650057355316))) (node (node (lf 13355901063) (lf 169328347856932) (lf 105180088500219139439820828) (lf 3227941)) (node (lf 83417800140907063963435012) (lf 8523341879) (lf 141302345441441) (lf 3211615)) (node (lf 6789122479188201341064) (lf 7315529805) (lf 9372022478413690945710) (lf 98966515908636)) (node (lf 8486285992611741450374) (lf 12544200348022960848916) (lf 1720444884832075838) (lf 125359358771296))) (node (node (lf 9887797121270329483268) (lf 1396149973036613654) (lf 121510330736797) (lf 3391797)) (node (lf 117108525670533) (lf 581699) (lf 15906676933) (lf 3359079)) (node (lf 1279072873654468628) (lf 5436465223) (lf 2023635) (lf 15301640222)) (node (lf 3288702989) (lf 122610110882003) (lf 141304358969569) (lf 3288702989))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xbda2d9c5290b65 0xca41fa47ff85ba 0xcbc24983f49003 0xa2c2c082929007) (w 0x190c39086e88517 0x2016126828e8527 0xba4403c5a90bc1 0x202e1df83f69013)) (q (w 0x1bd2406c5710bc1 0x1b341fd480f8e5a 0x54c408c63f0c52 0xfea40ac4971027) (w 0x12fc2024817892e 0x1cdc36648198b2a 0x1a2240ec6a51037 0x207e31f86898e6e))) (q (q (w 0x354120815104f6 0x208e24e88089043 0x1b9c412c72d0e55 0x20a626685c3104f) (w 0x17aa415c11b02a1 0xc82416c57f0b06 0xf941f3853d006e 0x20be1e585b70ba2)) (q (w 0x6240c682b902f1 0x20c640d863e8313 0x1ac0a9883387ee 0x17842b9827a906b) (w 0x188c39d868f106f 0x20e636886d50c42 0xf9a41dc57907ed 0x9ea41ec5d10b06)))) (q (q (q (w 0x174241fc1270482 0xefc1ed48418b6a 0x211639b87349087 0x12a42e385e10e52) (w 0x49c1fc48478b52 0x20e41fb4849877e 0x212e1df81270952 0x101e203857f0819)) (q (w 0x10362bc80cd04c1 0x210240bc115102d 0x15f42e8484d8bee 0x21462768508909f) (w 0xf9a326c72d0c99 0x1cdc360485381f6 0x1c8432748558d9a 0x1cb434d48578d02))) (q (q (w 0x216e39286b290b3 0x21763d2841f0f51 0x1b9242fc5b50ba9 0x218e39a88618e6e) (w 0x21541ee486589a2 0x18a438d857a90cf 0xa8c15387b28e37 0x21ae390868090d3)) (q (w 0x21b638287190da5 0x13ea437c6890cf9 0x1cb436148718aea 0x1b3243ac6e710e7) (w 0x1bbc376486190c2 0x19fa43bc69f0ddb 0x21ee179887990b2 0x177243ec7210d89))))) (q (q (q (q (w 0x1cc42e3487f8ae2 0x1e7415487bc9103 0x16d42e9486990d2 0x221616f85e09107) (w 0x217a443c7370d31 0x18ec09548898bf6 0x18ee34486988257 0x222e3d280fb0f39)) (q (w 0x1942446c53d0bb1 0x1b8435c46518c46 0x223e0f7834d0cde 0x2246296855903f1) (w 0x1692449c58f0b49 0x94413748958b22 0x19c244cc0ef112f 0xf9a338c1ef0c3a))) (q (q (w 0x165c147489b8792 0x227e0ed828a913b 0xf9a450c2cb0ba9 0x1cb433f48a38902) (w 0x1e643e98014914b 0xa7415487ca8fa7 0x229e29f85d88553 0x1bbc34248a98906)) (q (w 0x1b1a456c6c91157 0xf74457c6f90e32 0x21d426948b189f6 0x22d6165826e9167) (w 0x1cd245bc2eb03f1 0x221e17d8735910e 0x1b2245cc8b307c1 0x1cdc37f48bb8dde)))) (q (q (q (w 0x178245ec6f30dff 0x162414848bf8b5e 0x22f428648c18afe 0x10ee2db843a917b) (w 0xa42461c47709c1 0x15e41ee48c58b2e 0x19be33781ee918f 0x2222464c58d0b49)) (q (w 0x11ec45048cb88e6 0x233e40683f6919b 0x1dce3b987790029 0xa423bcc4550301) (w 0x93445a48d18b3a 0x4d40988014916b 0xbda3eac7d50f9a 0x21ac39748d38c76))) (q (q (w 0x2356390872e90d7 0x1d32435c86b0b8d 0x1ee23a6c74b0536 0x1d363a682a1054e) (w 0x9e23dcc69905ed 0x236616f88d791a6 0xbdc42cc8590e55 0x2376078816691b7)) (q (w 0x1a441fe86250dad 0x237e2bc826087fb 0x1cec470c7210da1 0x1aa639086a891c7) (w 0x13441a288e58dd2 0x23a62da85ea91cf 0x1cec346c7210d19 0x23b62f0827911d7)))))) (q (q (q (q (q (w 0x19b4477c71f0c25 0xb240fc48f18002 0x23bc35a48f38586 0x171a477c34d0002) (w 0x171a47ac61f0e56 0x23e626988f7904e 0x9c247dc24104bd 0x90413c48fd849a)) (q (w 0xb1416681f891ff 0x240e43185e09203 0x2416172849d09a2 0x2ea30dc61d0c35) (w 0x2f445c461d84a2 0xf642ba84f6920f 0x1bd630f86c30dea 0x1b52484c2530b15))) (q (q (w 0x2436347890b8dde 0x225a487c6e50999 0x94c0fc489781d6 0x244e07e88b49223) (w 0x243e3668629121d 0xb7c47f491587ea 0x24662db858a922f 0x246e22780db07b5)) (q (w 0xbda413c82709a5 0x2476266887790ee 0x171a48fc3bf07e9 0x21e417b492191b6) (w 0x904491c26110f3 0x23de47b84cc924b 0x162a493c90d07f5 0x16f40fc42bb8576)))) (q (q (q (w 0x216642c85c49253 0x2052495c90d04f9 0x1bbc3564815822a 0x19263128648925b) (w 0x1d7a497c31107b1 0x21f4397475f819e 0x171c2b883da90fb 0x188c39786c91263)) (q (w 0x188e34086850c42 0x184e30a86130001 0x15e431086c507b5 0x188c2e382610e5e) (w 0xbea310c0d50c2b 0x93413646818456 0x1a4631286908d93 0x7ba312c6250d0d))) (q (q (w 0xa6c47e468791e2 0x24ce47284d291e3 0x15cc49ac62304c1 0x188631080d5126f) (w 0x113431049398f3a 0x19b633681ee9277 0xd3249ec87d07b5 0xb040fc46b58d6a)) (q (w 0x15c42e342c1858e 0x187c361872b07b2 0x134c4728340927f 0x250e0f982ee9283) (w 0x19024a2c06302a9 0x1a9a4a3c67f0e5a 0xd41374949901e 0x253624e87749297))))) (q (q (q (q (w 0x9ba03cc02d00f1 0xba4410494f8412 0x1c6435549518226 0x1d7a4a9c6450d57) (w 0xa6c364475f81aa 0x255e035874092ab 0x5544acc29309a5 0x257614d880492b7)) (q (w 0x17824afc11304fd 0x207c0a949618ae6 0x21cc320481f84fe 0x259622583d892c7) (w 0x1836307860d0001 0xf6a307c2e912bd 0x257e320861f0d86 0x1b34314863f02a5))) (q (q (w 0x20ac41883f88c53 0x13324b3c3bf0236 0x24ac1fc4969889e 0x25ae24b87769257) (w 0x542494c5311251 0x190a4b6c3db12c6 0x25be34e86438e42 0xb7413f497182a2)) (q (w 0x25ce2da85ec84ff 0x54a4bac57907f1 0xb7c490496f92de 0x1cac2e149778b52) (w 0x3440aa49798c3e 0x23fe46988fe92f7 0x171a4bec0850151 0x1cac4bfc2610ae6)))) (q (q (q (w 0x1b9c30fc61f0cfe 0x1cae34d82f68cff 0x54432388ab04c1 0xfec43084d09157) (w 0x254e4a981529303 0x260e3d384950f6d 0x26161e682550b15 0x25fe398868512fd)) (q (w 0x24d24c3c2e91095 0x21e412f493581b6 0x243e48783fa90f3 0xb942f04989892e) (w 0x26361e484089317 0x235e12082dd11ad 0x1b7a4c7c8e107e9 0x12c442dc34d10b6))) (q (q (w 0xa0448683f88963 0x82610482d08503 0x12544c8c5a91109 0x21be43782609327) (w 0x24d24b8c97105f9 0x1cdc379493588b6 0x262e254898a932b 0x265e008800d0281)) (q (w 0xf6a449c4171125 0x5bc447499988b6 0x258c0a7499b82da 0x267e20e85a4933b) (w 0x26860f881f305e1 0x268e00280030281 0x171446ac8d50ded 0x269e25b8404934b))))))) (q (q (q (q (q (q (w 0x252e126894b12a9 0x26a61e784b30809 0x167409d83d10815 0x26b609d87d29357) (w 0x26be405885507b5 0x171a4afc95f029d 0x16a422d893d927a 0x93c0e6826c9363)) (q (w 0x1cb438049b383e6 0x17c0308290936b 0x25264a48342936f 0x26e62a5854d111d) (w 0xd0a4ddc5750a19 0x21541fc49bd903a 0x26fe1df83291086 0x1432404c4a91011))) (q (q (w 0x1b542bb86ef0e0e 0x1722140c3f90502 0x1bda36ac3df10fa 0x1bbc37d46f78e42) (w 0x270e45784f69383 0x174a4e2c16f02fd 0x1c6438249c78a66 0x26d64da86c28e0b)) (q (w 0x27261d784b709d1 0x272e1da847909d5 0x2736259846909c9 0x1a1a4e7c0931335) (w 0x5b40b580910126 0x1442048c1950332 0xa424e8c5490646 0x1be24e9c1d10212)))) (q (q (q (w 0xac0b046f98e32 0xad4104402b82ca 0x9d2104c27104de 0x1614137471981e6) (w 0xf7421e80bd0baa 0x271c27e49d587b2 0x9d413781b70b0a 0x275e471880a938f)) (q (w 0x174a4ecc4111319 0x265436649db8a7a 0xca418883f909f6 0x275c404499589da) (w 0xd12404c1270952 0xfa2356c6ef0d5a 0x186c00049dd81f6 0x60403d899a8c37))) (q (q (w 0x12e4203499b82fe 0x278615a82f093bf 0x193c1fa818f02fd 0x1b1439687210d9e) (w 0xb94423418f8d86 0x1b0e17688b68c9f 0x9c2362c1f505a1 0x5f40ca41cb8396)) (q (w 0x1b0432b83dd07b2 0x1b3436887370e42 0x195e1df831107ee 0x17b4366c2270519) (w 0x1b462cb85b505da 0x93440282250521 0x15f42dc81f9044b 0x142e276850a908f))))) (q (q (q (q (w 0x22de402822513c1 0x51a4a7c94f04e1 0x193a0a3c0050006 0x1a8c35049e388b6) (w 0x279636188048d43 0x14324f3c3bb0159 0xfda4f4c32909da 0x16a4254898b11c6)) (q (w 0x93445b826e91c7 0x27962cb89e4916f 0x23ca4f5c5a90b8d 0x191a4f6c24d0da2) (w 0x26741f049c19382 0x5140058142933b 0x2c00181068287 0x27be02e828c828b))) (q (q (w 0xf9a381c7210e05 0x36c4cc472188e6 0x26be1df89ae93e3 0xfa24f9c5490a21) (w 0x12a44c749f5805e 0x221c4c5498f8e76 0x196a443c2e50b52 0x16a44c5465b8d46)) (q (w 0x17bc2ac892893ef 0xb4c2f749f98be6 0x27ee2b985a704f6 0x17c62f8857d0be5) (w 0x6bc018820b0399 0x82e0d982588063 0xce212cc52d0abd 0xc242774339860a)))) (q (q (q (w 0xf4e18383d28613 0x77a190c3030641 0x14ac2a341df8362 0x7360d781cc89df) (w 0x25720e7c1af039d 0x148c29d45478b22 0x14e629185388a77 0x92a0d5c1ab03ad)) (q (w 0x6a40de41ad835a 0x75e2928552837b 0x6fa125c5250aa1 0x1e6c3ea41a98352) (w 0x154614d894a837f 0x26ca2a9c12704fd 0xd5441741f783ee 0x157e29289b886ab))) (q (q (w 0x22f9c6190001 0x185c00046118c22 0x136313804c8003 0x6b20f7c66b03dd) (w 0x19ec0d646178cf2 0x186634982b2835b 0xd32159c6950565 0x1acc1a646278d62)) (q (w 0x19e635b834c8cd7 0xd3233dc6b90699 0x1af41b5434d8d76 0xe3e35f838e86d7) (w 0x16ca2bdc71d0af5 0x1cdc32a45b38e4e 0x13639b804c8cab 0xe3a30cc7370c31)))))) (q (q (q (q (q (w 0x1cb4159438f8e6e 0xdae396836a8567 0x191a2bdc72d0af5 0x1bbc32c46478dde) (w 0x194e35186528cb3 0x189a0f7c72303dd 0x1c9430846278e46 0x19ae392866a8c23)) (q (w 0x199232fc71f0cbd 0x1c7c30b46658e3e 0x638980008c2f 0x17ca33cc7130cf1) (w 0x1b8433d45f38dc2 0x18ce34b86328cf7 0x192a331c6970cc5 0x1a5c334464b8d2e))) (q (q (w 0x18e634b86388cd3 0x52183c3070029 0xc1400a43038606 0x1a4e3d18014860b) (w 0x5234ac7c10029 0x1f3c00a46978e9e 0x563b180148d47 0xd5a009c01306ad)) (q (w 0x241ab46b18f1e 0x3e00783568013 0xc221abc7950d61 0x1e243494309836a) (w 0x1a563c686948d27 0x1a8a34bc7470d2d 0x1d6c00a46a38f22 0xd561a88354802b)))) (q (q (q (w 0x1ac60078009060d 0x1ace1e6882d0aae 0xb7441f863b05e5 0x1acc25d86b08d6f) (w 0xf341e5852b0a7e 0x14ae23983e7107a 0x1a1e12282430d0d 0x9c44a7802d0399)) (q (w 0x3c00987d28d63 0x1f4a359c7f70012 0x9ea35cc1350262 0x9ea35dc2dd024e) (w 0x1afe39f86bd8d22 0x26fa370c2090519 0xefc06d89f1031e 0x20fa0c7c45b0652))) (q (q (w 0xb4413746ef85d2 0x1c4e2c285bd129e 0x1a4a38ec6c31139 0x223a38fc0e901f2) (w 0x13ec291820106ca 0x8a4177472389f2 0xbbe2da88e90bde 0xc3c03e83ab06d5)) (q (w 0x1f321b5c53508ba 0x1aea392c2e505ba 0x71c13847278482 0x138239bc24d0e5b) (w 0x1d3e25d8747875e 0x2540ca89cf0331 0x21bc41f475b8332 0x22123b1c2dd0482))))) (q (q (q (q (w 0xe8c056478f8b62 0x1e5601a826c8f23 0x23ba0fbc1f7049e 0xf823cdc3c30782) (w 0x258c1f047a3819e 0x33c3e7c1550f83 0x20be49983468fab 0x15d413a81b709f5)) (q (w 0x203c1f083d9017a 0x231c130486f90e6 0x1852442c8a510e6 0x16d42f74615926e) (w 0x93c0fb826e913b 0x24ce086861283ef 0x133245fc48f117d 0x431e49378922))) (q (q (w 0x218c266412f825e 0x10fc24788bf1297 0x26ce124827a92bb 0x10fc1ec49b9821a) (w 0x27f624784cc939f 0x165444e49ff887e 0x280e21f89369403 0x2816061810b02a1)) (q (w 0x21cc422880d07b5 0x281e26686e70dca 0x9ea504c4bd0d65 0x1a241ed8a0b8af2) (w 0x544320863f10e6 0xb743c14a0d8226 0x28461728782941f 0x18da509c49d0f05)))) (q (q (q (w 0x110c4fe46378002 0x23e1bb808e93fb 0xf9a50ac6a105f9 0x2fc2f94a178206) (w 0xb9e17385e0817f 0x20da499c1171265 0x1b943488837908a 0x11342694a198de2)) (q (w 0x287629485c29437 0x17d250fc5ad0b8d 0x4f44d64a218b2a 0x288e05e8154935b) (w 0x148c313870b0a75 0x23a2513c201144b 0x17e45004a298bf2 0xab430b866c9403))) (q (q (w 0x14b411388f2855b 0x148c50e42278362 0x185e29b85ca8a5b 0x287629a83170de9) (w 0x1432071c63701c5 0x85428546378092 0xe2c28442158436 0x18da515c3870a17)) (q (w 0x13b427b4637808e 0x9cc2c285d4945b 0x14a429285dc945f 0xb642d885e09463) (w 0x28d62bb84f69467 0x86610b82190331 0x18da51bc36709ed 0xf241f54a3989da)))))))) (q (q (q (q (q (q (q (w 0x28f629985d09477 0x172a51fc0390605 0x17e42ea4a418402 0xb4c2f04a438b6a) (w 0x28fe0d78a3e948b 0x13da523c1b709f9 0x121a524c5230a4e 0x23a2525c3e906e6)) (q (w 0x15044414a4d8aae 0x19ec3868538949f 0x133450a86f094a3 0x13444728346942b) (w 0x1a6442285e091cb 0x16a450988f694a7 0x16744d6840894ab 0x296635082f694af))) (q (q (w 0xbda52dc3c9081d 0x1a7417b4a5394a6 0x19245118a3a94bb 0x134447286f10616) (w 0x288e519888e91cb 0x2972519c3c107b1 0x11bc3594a5d8c86 0x16e42eb4a5f8906)) (q (w 0x297652e815094c3 0x1a2441b4a638226 0x19143558346906f 0x299e0a983ad14cb) (w 0x262534c3150685 0xc82535c1990c66 0x29b61f383e906e6 0x27aa537c00501de)))) (q (q (q (w 0x252c40348db91b6 0xbdc49f869a9297 0x1b242a881cc94e3 0x4244b745518536) (w 0x101402f813e92df 0x16a447b4a738812 0x162a53bc49d14eb 0x100418485470bce)) (q (w 0x17f42d2851507fe 0x179e14d824d0b1e 0x14c429783ff0b15 0x163c2fe85e70b4a) (w 0x23da1ffc29b049a 0x24190453188aa 0xf9c1f483730bcf 0x1f5e28a87d694f3))) (q (q (w 0x2482384c6910e11 0x216417b492188aa 0x1264247867a90b3 0x113c0678a06891f) (w 0x273e1e089ce94f7 0x1fca3c0c5150f01 0x104c1f34a7d8a2a 0x1cfc2f14a7f8792)) (q (w 0x180c16588a89503 0x2a162fb88829507 0x13320a6c6430299 0x11345034a87889a) (w 0x2a2e22a84cc9513 0x2a3634c868904f5 0x44c49082f70ae6 0xb7c41b4a8f85ba))))) (q (q (q (q (w 0xc262978308906f 0x14be266887507b5 0x17723cac79504dd 0x2102431c4cd10c6) (w 0x154243ac53f08fa 0x9ba548c29b13da 0x2552549c1010582 0x27b454885d3041a)) (q (w 0x2a4614d85f70b6a 0xe941a0838709a1 0xcf619e8152952b 0x2a5e187853509ed) (w 0x9ea54cca0f05ed 0x15e454dc11305ba 0x2a7e1ba8320953b 0x662550ca2b09a1))) (q (q (w 0x9e2551c11305ba 0x9f2552c2db03a6 0x17cc4998aa783aa 0x1422554c66f0cda) (w 0x2a84555c38306fe 0x1c4638881d69543 0xbf2556c1b704e1 0x126c2684aaf845e)) (q (w 0x2ace0ec828c9563 0x6f255ac4bd0809 0x44c13f41bd8406 0xc6406983e084ff) (w 0x2ae61cd8338956f 0x2e41e9450f8a1e 0x163c20d85a487a7 0x2af61d684d09577)))) (q (q (q (w 0x9ba55fc2df05ed 0x18142d24ac181e6 0x23262ff88c89587 0x1742562c59712e5) (w 0x16445614ac78c0e 0x11cc1f64ac98846 0x2b3635881669597 0x1b562b785750da9)) (q (w 0x15c437d88bb07bd 0x172636a85c909ee 0xce236ac50f0bd5 0x108c4644acf80aa) (w 0x2b4e1d6874095a3 0x58a4f9c9f30bc5 0xfda56ac29100a6 0x21841fb4ad78ae2))) (q (q (w 0xca448a4861899a 0x2b6e09c840895b3 0x27c456ec57111ed 0x113426686e710e6) (w 0x2b8640d880095bf 0x102a571c6030b49 0x2182572c1391182 0xe6419c4ae7892e)) (q (w 0x102c575c40915d3 0x732576c58f07a2 0x172a577c0390a02 0x253c0e64827904e) (w 0x26ec4004af184e2 0x2bce24b84d09377 0x2bd64008855125d 0x1b3257bc81b07ed)))))) (q (q (q (q (q (w 0xf2420546cd8452 0x2bee075869295f3 0x1a4a57ec1d113d1 0x151a57fc10301de) (w 0x27be126859113de 0x2414372857115ed 0xc443d1490589a2 0x2bde19483fa8f47)) (q (w 0x133202ec05d03bd 0x80c51249039206 0xfec43685089603 0x2c1632f86b49607) (w 0x24a2583c86d0a19 0x1b0c2f885ef0d9a 0x2c2e4a78aee9613 0x2c3627683111161))) (q (q (w 0x1762587c4111135 0x270c1ee4b1188e6 0x2c4e09e8af89387 0x13e258ac31107c1) (w 0x3f457d4b1789da 0x2c661e2886095f7 0xbf258dc441091a 0x46c1fc4a419482)) (q (w 0x2c7e1208260963b 0xde1f2803707cd 0x25da590c7c102a1 0x1d446e4b2388b6) (w 0x9bc1288a3e91bb 0x3340a84a3f84ea 0x28fe51f83ea964b 0x20e2593c60909c1)))) (q (q (q (w 0x25a2594c49505be 0x49c5734969892a 0x2cb620f88529657 0x181c597c3bb09cd) (w 0x164c2aa85ea9663 0x22e04581889667 0x17c259ac0630685 0x98259bc5570976)) (q (w 0x16642054b3981b6 0x2cf628183ea9677 0x233259fc6bd0dad 0xec42744b418c0a) (w 0x10241cc840a8763 0x163c20984089687 0x44c50c84cc968b 0x215c0bf4b4785ba))) (q (q (w 0x1074390485784c2 0xf9c1b983e89693 0x292e52583e686e7 0x1a0e34186f909f5) (w 0xbda5a5c4bf1689 0x2d3616e8a8d951a 0x1aac1a14b4f8482 0x2d4e16f85de96a3)) (q (w 0x2d56202805f0811 0x2d5219ac335080d 0x2d5e2c783c90826 0x1a3a5acc2dd11a5) (w 0xb740ca8b5b8cb2 0x9ea5aec1131536 0xc825afc24105be 0x54a5b0c53d0a7e))))) (q (q (q (q (w 0x2f41304b6380d6 0x228e07a88a296cb 0x2d9e2be858316a9 0x39c12883d10175) (w 0x12e42704b698266 0x2db61e683e696d7 0xcd25b7c2210ad9 0x2dc625b8335826e)) (q (w 0xff609383fd0ddd 0xdc41f285830ba1 0xf3c5aa437186da 0x2dce2b485d08ddf) (w 0x2dd63d0851f0fa1 0x178a540c6911501 0x21c056486590ca 0xb2c4464b778772))) (q (q (w 0x2dee24b84cc96f3 0x226a5bec3390809 0x102244dc0fb082a 0x9541484b7f879e) (w 0x2b5609a8ad49703 0xa52446c6071119 0x17e42e84b838b3a 0x169229ec5b50a7a)) (q (w 0x10842d24b858bee 0x13dc21e8a3c970f 0x2e2e12e857a9713 0x16925c6c0610671) (w 0x2e3e21185910c12 0x21025c8c47307c9 0xa425c9c4730bf6 0x3ec1384b9583ba)))) (q (q (q (w 0x14c02a8ae4972f 0xd442614ae58b3a 0x26362ce898c9733 0x9ba526c4bb1499) (w 0x72447e4b9b852e 0x166c14648fd852e 0xd9c217834c973b 0x11342d48828973f)) (q (w 0x143410e81aa9053 0x16a44314ba18a12 0x24045304863889a 0x37430d4a6183f2) (w 0x113449f4ba38192 0x3c0098696974b 0x187234bc7550012 0x2b1230ec3cd01de))) (q (q (w 0x20ec13d47558d86 0x2b1640d86890236 0x174410782b503f1 0x1a1c1304ba78baa) (w 0x16541e78ab48d0f 0x4e420c8406956b 0x97c10185ca9753 0x202a5d5c825114a)) (q (w 0x49c5d6c68f1216 0x296439f4baf907e 0x2ece17289f71763 0x2652449c6091125) (w 0x21b41fd4995877e 0x29a5dac32913d2 0x13320c1c0ab0306 0xa6c5c74bb7893a))))))) (q (q (q (q (q (q (w 0x2ee625c8ba8971f 0x1cda5ddc31109f5 0xfda5dec29701ee 0x14fc441487f90fe) (w 0x2f062c48270977f 0x2f0e2aa859312e5 0x2aea5e2c3a309a1 0x147c3c34bc7854e)) (q (w 0x16a424a85dc8f0f 0x210e22688429793 0x57a5e5c3ad09a5 0x97a5e6c13500e2) (w 0x10940b04bcf8c4a 0x2b261508ac897a3 0xbda5e9c39309d5 0x16bc2bd4bd585ca))) (q (q (w 0x2f661ae846297af 0x13a25edc5410bb1 0x1c825eec1a10776 0x239a5efc3c90822) (w 0x1e1c3cb4be180c6 0x1e5e14d89ee8f0f 0x2f0a4f7c3c91689 0x16345c24b458bf2)) (q (w 0x1cde14b8736970b 0x2d2a3a7c6010e9d 0xdbc1b84b4b8792 0x2c4e2ce8b1286e3) (w 0x2f325cfc523173d 0x11ac1aa4bc3853a 0x1c4e2da871286ab 0x2bb250ec4571439)))) (q (q (q (w 0x18042954aed8016 0x2c262cb8b088a57 0x29ba482c4951209 0x112c1a64a6f879a) (w 0x32c05f4bcd887e 0x11ec5bc40bf8f0e 0x28bc2c18b3c8197 0xb2c24085d50bb2)) (q (w 0x79c0e64b3d8202 0x8341f5826f0072 0x28bc2ec85830b0a 0x120408082cb1142) (w 0x2de65c583dc83cf 0x98a5e7c241179d 0x17ec4744be38376 0x2cbe3008b2e97cb))) (q (q (w 0x7340c5800502f1 0x11bc45040318062 0xc242c541798b6e 0x225614d88948317) (w 0x16044ee8b0b172d 0xa9c07d85a50afe 0x43c1fc49dd8842 0x2f9e1948b0b878e)) (q (w 0x202a131c68304c5 0x2662341c1511062 0x15cc2bc85c710fa 0xe428083209063) (w 0x1426194850897d3 0x165c2c54beb89da 0xb242ec4bed8b6a 0xa8c5604bef8a82))))) (q (q (q (q (w 0x2b0608783f68547 0xfd4087832f11dd 0x12ba477c7871016 0xfe236fc66b0dbe) (w 0x1c2413e4bf18652 0xf3c2074bf393d2 0x18d406f4bf58b2a 0x58206fc7870c1a)) (q (w 0x1f725fbc13301ce 0x1e123eec49d092e 0x1dee3ee877b092a 0x23a23c2cbd309c9) (w 0x4a406f47dd8bee 0x103a5e9c11b0242 0x139a5fcc5950972 0x2e425fdc3b508f2))) (q (q (w 0x9345cd4bfd8822 0x9e4023812c9737 0x4540a9412d84f6 0x13441ae84cc97ff) (w 0x2463c3809086bb 0x157a4cdc7871335 0x1e1c391455f8f0e 0x18363c3860c8e47)) (q (w 0x1842000c7870001 0x1e1c3cd46118f0e 0x186e3c3861a8f37 0x17ca309c7870c25) (w 0x1e1c33745f38f0e 0x1d6e3c3875a8cdf 0x19b2338c7870ce1 0x1e1c0f7466d8f0e)))) (q (q (q (w 0x4be3c3812e83df 0x223a511c7871445 0x1e1c156488f8f0e 0x38e3c380e2855b) (w 0x2aa2499c7871265 0x1e1c3434aa98f0e 0x1e1e3c38ba28d0f 0x2b8a5d1c0ed0d25)) (q (w 0x10543ed4c018b1e 0x10843a94c038eae 0x1f4a601cc030826 0x248a602c0e501e2) (w 0x301e172849d12c2 0x186a604c6790db5 0x3140ca8197008a 0x65a605c0d702fa))) (q (q (w 0x5c4022c195008a 0x302c5ec80c90f0e 0xd34313864b0db2 0x1334268835d0706) (w 0x1bb434c86550a4a 0x17cc33743838d3e 0x2bc058819497b3 0xbdc5ba83829817)) (q (w 0x22fc2f085b1180e 0x127417285e3100e 0xa421c1c2e51762 0x29842be858503b2) (w 0x19940d54a618bae 0x16343ee41ab8cda 0x301e20b8ac28fbb 0x592503c495140d)))))) (q (q (q (q (q (w 0x237435c87d300e2 0x303608d868291bb 0xd02607c61b0699 0x1022608c3a5064a) (w 0x304e1e8859d0276 0x63260ac5850ba1 0x13da0c6c211041e 0xa64112420f9292)) (q (w 0x263609c898c9293 0x117e31386d908bd 0x1a0a095c6110255 0x7d41674683822a) (w 0xa5c36441f583e2 0x305e05780de8db3 0x3066249848d0d69 0x244210dc21b0495))) (q (q (w 0x2446145871d03b2 0x72e07b82990395 0x303a2fac6c30be9 0x166c5ca4c1b861a) (w 0x2b8e2c88ae2972b 0x3076120811b04f5 0x307e0b280b702cd 0x30860908129181d)) (q (w 0x177c40384a30abd 0x2d5c1e48b7c9847 0x1741474c258b1e 0x191c592405d851a) (w 0x30a607c8166984f 0x30ae13e85791639 0x57a616c3c70af5 0x4841fb40f181e2)))) (q (q (q (w 0x1af608486bc985f 0xfea618c13902c9 0x1ad2619c4951652 0x184c06f844708b2) (w 0x30d623a84e681bf 0xda5fec3c917f9 0x102261bc4730792 0x3543414c399182)) (q (w 0x211440688009877 0x1e1c5cf4c3d9036 0x26ee19489ba973f 0x1ec63d8851f0fed) (w 0x1fde40d86ff1375 0x9ba4ddc8d31839 0x1afc2f14c3f81f6 0x46c16f8b291076))) (q (q (w 0x206c5f84c41892a 0x2e842f986669887 0x20ec28388ec988b 0x310424a8b291866) (w 0x1422620c11b05be 0x238438188010aea 0x2f2624a8bc90e76 0x1afa623c0d51109)) (q (w 0x264441c86bf9076 0x24ba624c2df0236 0x170e2e1887d90fa 0x312e245887709a1) (w 0xf72626c05b0671 0x3045544c4f8622 0x43608681509553 0x6f627d81bd09ed))))) (q (q (q (q (w 0x314624c854b0bb9 0x221606a83111109 0xc44519c4451465 0x31560f7870a98a7) (w 0x1a403386110ce9 0xf1c30946758462 0x43c08c861a98af 0xace12182b298b3)) (q (w 0x30aa62dc44b09a5 0x30ae08d80430082 0x19ba025c04b0c35 0x317624782e305b2) (w 0x1aea078c07501e1 0x317e24b81271076 0x58a630c2d50cd9 0x431e4c6381f2))) (q (q (w 0x6dc0f5412d825a 0xc44438463d83a2 0x2ce42bc891a90e3 0x184a632c62510e6) (w 0x17ec44e4c6781ba 0x186c19883f898d3 0x181c4664c6b98b2 0xc5c51b83d8919b)) (q (w 0x7b40d6871a862f 0xcbc28541ad8a52 0x184c0d686b511de 0x1bfc40d83bf0002) (w 0x19e436d84608003 0x7b61a58460835b 0x17121a5c1150ee9 0x181c06544618a6e)))) (q (q (q (w 0x142e0dc82668197 0x14a607982991169 0x303a2e2c2991189 0x211a36dc313064a) (w 0x2914147471b8f62 0x291a423c57d0b4e 0x23be2ec8a2f0a66 0xb9a51bc24d0b89)) (q (w 0x16bc1a642e78b62 0xe262f185e10712 0x1ad22d7c5970529 0x19b22d8c457088a) (w 0x7b2522c2d705c2 0xcac36d41ed8692 0x4943c34349861a 0xc341a4834d07f2))) (q (q (w 0x186a36dc0c9077e 0x15745f24a47848a 0x4844d9455d8b26 0x164c2aa8be49367) (w 0x7e63d881f88aab 0xb022c9c7b11201 0x1ec436142c18f62 0x23ce3d888f28d87)) (q (w 0x2792480c7b113d9 0x1ec438e49e58f62 0x263d880088e3b 0x4a007c7b1001d) (w 0x1ec453c40138f62 0x179e3d885e693db 0x2a4253cc7b11525 0x1ec45844a918f62))))))))) (q (q (q (q (q (q (q (q (w 0x2c263d88ba69527 0x29823aac7b10ea9 0x1ec42fa4a618f62 0x1ec63d889108beb) (w 0x4ae5ba80af0255 0x24465ba8125182d 0xd025d3c6cd0be9 0x2fc21c3c3870702)) (q (w 0x18c4af485590aa 0x6cc0d7827097cb 0x240098692982f 0x31be4808b9a98db) (w 0x93e2c0824f05dd 0x2e82637cc6f04de 0x15cc12f4c718c6e 0x26cc02583f898e7))) (q (q (w 0xd3416e81270aa6 0x31cc2e3404b8dbe 0x31ce19583f89367 0x12e25384a10095) (w 0x3c00480130ee5 0x31de27684fa98eb 0x2e9e2da8597174d 0x1d7c3a280db0e95)) (q (w 0x1d2e0948c728e8b 0x23ca3afc59310bd 0x2e6c60b894f174e 0x1b0c559485f849a) (w 0xb1e5cd82c70582 0x265e0d889970521 0x1eea2e2c1db0b89 0x17ec3af47bb92d6)))) (q (q (q (w 0x25ae1768b088ebf 0x17ec2da8ab38bde 0x4540a84ba78b2e 0x227e09a889e98f3) (w 0xf7263dc1151649 0x12bc1b186e30f0e 0x31ca257c42f0dbe 0x72436c46df824a)) (q (w 0x1b8e34081ea8393 0x1302639c39b0bd5 0x31f644e8973073e 0x21023d8c6c30f61) (w 0x32062fc8c7f8a82 0x24009800f0029 0x320e0938774802b 0x6cc0d888c50f19))) (q (q (w 0x1e360dc825e8363 0xbf2462c55d0ebd 0x6344204c8583fa 0x23120c6c5fb08f6) (w 0x3c63648c588f6 0x33c45a877098db 0x9345ca4c87817a 0x31641bf834c9913)) (q (w 0x34c26889ff06ba 0x13f21bfc2ff092a 0x166c4a444fd8a66 0xc4e1898c1a9917) (w 0x306e06180d30c35 0x1db63f888b50ed9 0x1fc6479822103d5 0x203c43984ed062d))))) (q (q (q (q (w 0x177c10d82f4991b 0x37430985b08437 0xbd61ee83d90192 0x323e19489bd07e9) (w 0x2e9a648c20d03f1 0x6343d84c9388f6 0x27ac43e87e8831b 0x1dbc3de845b11fa)) (q (w 0x9343704c958846 0x7862c888f103c2 0x6bc3c588f10f31 0x2fc443689e8835f) (w 0x4244ca87808dc3 0x23f445b81b70efe 0x1e0c3bb859111e2 0x33c3ab47778bb6))) (q (q (w 0x12a43bb477f8ede 0x165c1634781817a 0x29f2163c24d0ffa 0x42417687eb132a) (w 0xb040ec8225051a 0x1644478826f036e 0x1e2e12688fd058e 0x1e2c53ec51f0f79)) (q (w 0x81c3614c97835e 0x32662cb828d03d6 0x1cb6126872d0d71 0x27a4188893f0e01) (w 0x322414887ef03a2 0x217c3fd845b0e5a 0x1dbc3f4877f0b2e 0x2f447e824d0ffa)))) (q (q (q (w 0x217c64387588e5b 0x2f439681e11592 0x1cb624b878283c3 0x33c3ac4c878fc6) (w 0x9dc45b81bf0ee2 0x17f454941bf817a 0x23c44a781c7037e 0x9340f08c870b22)) (q (w 0x1ef20f0c48b017a 0x1efc3dd874515a2 0x6bc3c08c9703c2 0x31dc3f741e1817a) (w 0x322418c8025101e 0x42408a89110e72 0x1fa41df88e31316 0x1fec2d4817b11fa))) (q (q (w 0xc663c180bd116a 0x1fea3a2cbbd0d71 0x136c27b8847147a 0x203c39e8c9509be) (w 0x1b3c485815f02c6 0xc4464783f500c6 0x1fbc276824d0652 0x1fa41df87451912)) (q (w 0xb941c444db91fa 0x3234422812b0c36 0x1b9c37289150092 0x1f8c4b4844f10c2) (w 0x1d1464487ef09b6 0x1dfc06780d9018e 0x1f443f483190ede 0x23f40f08277077e)))))) (q (q (q (q (q (w 0x12653e851f017a 0x1bb4405837f07e9 0x1ec20f0c3bf1216 0x1ae44f24319929e) (w 0x253c39b87fd0efe 0xc1a1bfc0bd049a 0x774184858b0172 0x27943618797051a)) (q (w 0x253c0e381bf0e26 0x1e2c1bf859111e2 0x29f405e824d11fa 0x12605e81af0092) (w 0x12a40318311191d 0xefc0ce877702be 0x32243f788fd0fd2 0x11345088a068173))) (q (q (w 0x1fec3a280b90fc6 0x45447140b9916a 0x2e43ab8783037f 0x1241df88b50ff6) (w 0xdfe25487828173 0x10c40d6c3630359 0x6541ee85e3071a 0x196c439873d0332)) (q (w 0x1b3c48588e305ca 0x26bc40587830dae 0xd8e3e883bf0212 0x1e0c0df88cd0ff5) (w 0xdfc1b182910afa 0x5ec12683bf098a 0xcfc1ee41bf83b6 0x24143248873029e)))) (q (q (q (w 0x202c3c186d70d9e 0xcfe24a83bf0212 0x1fa40db880f162d 0x72436c85330d9e) (w 0x4541658a611016 0x1e0c4d087fb087a 0x1fbc1698a89140e 0x125419f8c890516)) (q (w 0x1f4c0ed81bf0fc6 0x3cc07580fd0eae 0x176c3cc80490172 0x9345568b0c8173) (w 0x32243f788fd0fd2 0x1c8a0dfc3bf0e8a 0xb9c2f1838d0ade 0x1cf417c81991316))) (q (q (w 0x84c350865b101e 0x1b5c367890b036e 0x9bc13888f3088e 0x4543fd89af1016) (w 0x1e0c25482e513c6 0x23f43f481bf0eae 0x1dbc3cc87d1049a 0xcfe13587f0837f)) (q (w 0xd8e3f481b71619 0x1fec19f81c90db2 0x227c0ed878313c6 0x32243e987ef00e2) (w 0xefc3a280f701ce 0xf460741c98f32 0x178c00f816b071a 0x53c0ca819907ba))))) (q (q (q (q (w 0x192432d88730e7a 0x111c36b86cf1216 0x4544d7880b08b2 0x1d5c3c184a905ca) (w 0x2e43b781bf0392 0x2e63e88049077e 0x1b0c16081c104d9 0x1f4c0ed828d05da)) (q (w 0x93416380eb01fa 0x2e43fe85970f32 0x9343a28318829f 0x17143e941bf8f32) (w 0x6fc07b80e70d72 0xcc400041bf849a 0x172c0b583690032 0x1cc40bf818107f2))) (q (q (w 0x22ec25086531036 0x257c4d786cb0d82 0x61df845b1332 0x162c42f843907a5) (w 0x13b43c180010ff6 0xfbc1ea87ef0612 0x165c3e8824d04ee 0x72608488fd0fd2)) (q (w 0x1fec64c845b17c9 0xbb436188f30382 0x4240e481dd173a 0xc643cc824d077e) (w 0x1c4c5cd8799049a 0x268c08341c98ede 0x41e1f783d5016e 0x445d856f1101)))) (q (q (q (w 0x23cc3fd845b1332 0x4543cc87d1077e 0x7043f7878304da 0x41c3d88c89044a) (w 0x1dbc0df87570392 0x2e43fe8597029e 0x93402482770f32 0x275c4c540018a3e)) (q (w 0x23cc10440498952 0x453e40b984de 0x41e4c789f68003 0x1ef20a7c1fb111d) (w 0x40dfc29f052e 0x72643e89ea8003 0x43e588090f05 0xebc23486b2852f))) (q (q (w 0x180427484e517f6 0x7ac3558b34858f 0x2fc40db81d10da6 0x1fbc19489950dc2) (w 0xc441df82330a2e 0x1fba18cc7990582 0x6dc4ca833f8a2e 0x3cc18c82750212)) (q (w 0x408483ef0286 0x94418c82a28287 0x1c43c187d3024e 0x3cc0ce815f00ea) (w 0xf74069804a8547 0x21cc50e86891036 0x20d45ff86410c7e 0x46c18883bf00d6))))))) (q (q (q (q (q (q (w 0x12d423c86b28097 0xeec16384eb0976 0x20aa18cc19f0c02 0xefc1ee838992c6) (w 0x12c18c874287a7 0x1d5c025c4290f06 0x13141f783d50546 0x1f2c5ba81430ffa)) (q (w 0x134a0a1c2970002 0xa5e08d8b1d067a 0x1e0a151cb071639 0x2cac3c1433d95ce) (w 0x1f8c22687cb077e 0x26620a1c0010286 0xefc3bf87570712 0x2fc419f43898ede))) (q (q (w 0xc4449f86cf067f 0x116c3c18127077e 0x50c00087cb0ede 0x265431e86e08287) (w 0x8cc1df85170fde 0x39c0f482708873 0x1d403887d304a2 0x10e63cc88f30872)) (q (w 0x8cc234c55b0ad9 0x25b226dc8f30b9e 0x22ca26fc7570efe 0x202a2e2c92f075a) (w 0x12231ec4951652 0x22242ea87fd0b4e 0x1fba024c6070872 0x31bc2aa80bd137e)))) (q (q (q (w 0x195c24584a90ffa 0x1dbc35983af09b6 0x10f423d846708ee 0x12630387990092) (w 0x1d5c165877f14b9 0x233421e84de8873 0x212c3fe85b51112 0x49c1df80490872)) (q (w 0x2154497404985ba 0x1243f144db877e 0x1263e587830ff6 0xb9c0b88c0b189d) (w 0xb2c16e8a430ffa 0xe145e6864b0ede 0x1cf40cc819515e6 0x10fc32d88730dca))) (q (q (w 0x206c485843d089e 0x202c43086d70d9e 0x49c16e8049092e 0x1f2c5ba83bf0f06) (w 0x12600081430ff6 0x1e0a0a1c51b0fd1 0xefc19e4171824e 0x1240a142e7889a)) (q (w 0xe165f887ee8093 0x137a2aac2cb0e31 0xc4a325c76f089e 0x21f42e346d98242) (w 0x12628f80488dc3 0x9d238cc5150f8d 0x1b62391c0f30582 0x200c5f88341091a))))) (q (q (q (q (w 0xefc3a583291002 0x271c45789d48db3 0xe1c00d80de8e6f 0x22ec48f8343125e) (w 0x1bcc37d881b125a 0x265427d81210252 0xefc2768329161a 0x28d413d40df8622)) (q (w 0xe1e4368bea8243 0xf4a3a2c68b04f5 0x75414043d3819e 0x212c3be42818662) (w 0x30ac0a9477785be 0x1e2e226896c8f03 0xa5a024c04914f9 0x21cc324881b0dce))) (q (q (w 0x2f3214bc6cb0d82 0x21cc355892f1822 0x7436786d30c36 0xefc06f8801191e) (w 0x1eee5c483d881bf 0x1f2c16f884b0f05 0x1efe02482a50002 0x1f8c1f783d50095)) (q (w 0x1fa43ab83890ffa 0xc441e9404b854a 0x1fec2da88cd0ede 0x1f8c3f487570096) (w 0x2dd43df82a50ffa 0xa9400087cb10d2 0x46c173404b8092 0xa9443487570f96)))) (q (q (q (w 0xb9e02580010092 0xf4e3a580670c51 0x1bcc1eb86910241 0x202c5628c0d0dae) (w 0x10f42eb85330e5a 0x1ff43fd85b50596 0xb9c507811b0c7a 0x1f2c08d804b0c96)) (q (w 0x1fa443487570002 0xcf41df8049054a 0x1d5c08d83bf0096 0x12415287cb10d2) (w 0x238c3c1404b8002 0x1d0a090c11b077e 0xfbc2148319106a 0x296436b42e78eae))) (q (q (w 0xe1218cc11b1016 0x2ffc31f881b0a26 0x67c3a1878300d6 0x1ff219ec11b077e) (w 0xe2419e82c70242 0xf541f784290eae 0x1f2c15287e30916 0xb9c3fe4121854a)) (q (w 0xefc1ea81211892 0x1f2c3ab83890236 0xc4a090c2a50fc6 0x124c14b83d907a6) (w 0x30c08d83bf10c2 0x4842268b1b0f16 0x1d5c08d8b75077e 0x2232090c2a50f96)))))) (q (q (q (q (q (w 0x1f8c3ab811b0872 0x137a14bc43d0ff6 0x46c1df82970196 0x283c3f187fb0eae) (w 0x32c39683188197 0x12c0908a0f0eae 0x21a400082a50f96 0xcac4de40018092)) (q (w 0x29940a940498e96 0x32e0cf8b308097 0x1e0a000c00114f9 0x1bfc4284121822a) (w 0x12d425d86b2852f 0x1b3c4398b78858f 0xc441df8bf1132a 0x97427d42e789da))) (q (q (w 0x21cc407857b07ba 0xc4e41d826084bb 0x7440ee89e90fdd 0x1e0c24b8a868633) (w 0xcf61888ba50dce 0xc121c2c3871001 0xefc57a4387936e 0x124020892a8713)) (q (w 0x207440540498656 0x184c5e68c191822 0x112c06480dd0f0e 0x10e64568b3887a7) (w 0xefc18888671001 0x2bcc3fb86e48a27 0x125c3414629892e 0x125c16e8bae8c97)))) (q (q (q (w 0x206c35586d88f7f 0x223a36cc6c10d8e 0x1f4a3e3c457088a 0x315429c47f184aa) (w 0xc941a482f48a73 0x111443988e107ea 0x47c09287390e76 0x238c4fb84a90c9e)) (q (w 0x1fec3e883bf0f06 0x170427b43498002 0x13b418882e709b6 0xefc5f886cf101e) (w 0x42428b87ef0286 0xd8a3fbc7fb0002 0x1f4c0ed81eb0a36 0x3c40af80bd01ca))) (q (q (w 0x1fbc0c7876f033a 0x1ec411b83bf0a2e 0xa42404c29d0f32 0x1c43e9825503ca) (w 0x1e0c2cb880900ea 0x1ff43fd8001053a 0x1d5c3fb87e30692 0x1b6c36f82f48693)) (q (w 0x129c25088731216 0x20fc5d7868b0d1e 0x1e0c1df876305ba 0x1f2c3fd87d10002) (w 0x10e621c89f085eb 0x50a17ac34905e9 0x184c522433d867a 0x1fec19e82f48693))))) (q (q (q (q (w 0x1904442814285eb 0x409080d502a2 0xed4275412185ea 0x48628f812085eb) (w 0x1aea19ec8a51671 0x208236dc849121a 0x199460c46df85ba 0xcc41978c0e8fef)) (q (w 0x3c43f88b94865f 0x48430387e281e3 0x288c2b9878c8fe3 0x152c312825d0e7a) (w 0x1b5c367890b0a9a 0x20041c2844b087e 0xefc3f784ed0712 0x145c18887d10002))) (q (q (w 0xe163f88783092e 0x4841c285f90ff9 0xe263df8782870b 0x50a00ec01d0685) (w 0x1041a24385870a 0xcf619e868a887f 0xb54140878704c1 0x15ec1a686790b66)) (q (w 0x16fc1df88a5191a 0x13b400082410242 0x16ce5d686ba8503 0x412082810e89) (w 0xe261c487ca8503 0x1b4c49586ab087d 0x1ce221fc74b0656 0x2cfc405467997ae)))) (q (q (q (w 0x1d2e4528b1e8e8b 0x1e0a1bfc37f0ff9 0x2e9c1bf464b8c96 0xdfe23d848b0f32) (w 0x7b425782dd0501 0x41df892f085e 0x1fbc42a81210b7e 0x4841df87fd118a)) (q (w 0x1f8c24587990fa2 0x15bc10d41ed8ede 0x323434c873f062e 0x1a243488873101e) (w 0xb7c1a6827b0d16 0x1c5c0f684a5093e 0x90421f87870dba 0x139c1d1837f0f96))) (q (q (w 0x36c3b7847b033a 0x1f440908001077e 0x1f8c2458757070a 0x1b0440d833e83db) (w 0x86e1df831107ba 0xa06458857704c9 0x1aca0f6c1ed0435 0x1f2a10dc46708ee)) (q (w 0x1dbc1bf831782e2 0x6dc371433f81b6 0xa2c03182d30502 0x1bfc35583190686) (w 0x1b0436386a10c4a 0xefc18883dd0d96 0xa7419f83f30212 0x7b418b87570fc6)))))))) (q (q (q (q (q (q (q (w 0x7b639681210002 0xb940cc80a105e5 0x1834315806d0f06 0x1aac1a083470656) (w 0x1b5c36986a10cb6 0x7b43e887fd1016 0x139c1d180dd0192 0x674090847b0622)) (q (w 0x1d5c00080db0ede 0x3182036c3850fc6 0x26543a286130372 0x84c3f782410092) (w 0x324c3af88c50f96 0x1f441df831100da 0x37406481ed0f32 0x36c3b7812108f6))) (q (q (w 0x1fba024c7e30002 0x1b603180f1191e 0x262c2d3856f0f75 0xefc18883850242) (w 0x21cc407873d0f06 0x1ff440586cf1216 0x4c404586b88143 0x11ec3cc829d031a)) (q (w 0x9042d9408b833a 0x1e0c359808b0f96 0x12405084bb096a 0x405e80db0ede) (w 0x1f8c0f687570242 0x1b3c4398c4e8093 0x124045c3bf1016 0x1b40af404983da)))) (q (q (q (w 0xefc18b829d1786 0x1dbc0ce80bd03da 0x124084831101b6 0x1b600087570fc6) (w 0x166c5ca858713e5 0xca414587ef05a6 0x21141fa83190646 0xf74360881b0dfe)) (q (w 0xa743fe83bf0622 0x7b43ab83170212 0x1aca050c06d0092 0x2c242338477149a) (w 0x1b0437f83190516 0x1b41df831107ba 0x1ec40f885970b6a 0x1240848799053a))) (q (q (w 0x28409083850eae 0x12602483170fc6 0x2f44098842511b9 0xa7426283ef07aa) (w 0x406d876f017a 0xd1c021834080db 0xc4449783ad07a6 0x1b4c43986ab077e)) (q (w 0x1d0c3e8880b0d9e 0x406d876f0336 0x41c4808b00da 0x10e02481ed0eae) (w 0x1ff4036c3830f05 0xaa2050c0010117 0x2f40848bd102e2 0x3c61ea83ef098a))))) (q (q (q (q (w 0x1ec4640843d0b89 0x1e0c09387cb0552 0x1dbc078819b0e86 0x48400083bf01b6) (w 0x28605081090f32 0x28428b85130fdd 0x1d5c0f680490086 0x12a434140438286)) (q (w 0x128425381ac8093 0x190443983dd0d06 0x1e0c08a815112da 0x4842df83bf02f6) (w 0x402180d50fa2 0x20ec2458ab28143 0x165c452881b1672 0x190431f843d0b6a))) (q (q (w 0x12459284df0ffa 0x2843b78783022a 0xe143cc8121077e 0x402180d50292) (w 0x402180d50c96 0x1b7c3c140a18f96 0x402180a10236 0x2861d683448087)) (q (w 0x1eea078c51f0085 0x1b3c2d38873101e 0xc441df8bf105ce 0x169c3dd412189da) (w 0xc44439880f04ba 0xea43fb414389da 0x1c041a0880118e2 0x50e0a186a70d9e)))) (q (q (q (w 0x16d42f6839f1139 0x636188873682e3 0x1f9c0ccc3111385 0x60403e899a835b) (w 0x9764a3826683db 0x164c16685590ea9 0xaa639a89608503 0x1dd2166c5610ea9)) (q (w 0x150416640498092 0x177416c855e859b 0x13b40a142e78bc2 0x14543d683290242) (w 0x1e843d78603077e 0x1dd2090c2770622 0xc5e324814398f2 0xc4406a83dd0d96))) (q (q (w 0x1ea45648749077e 0x1b6c3ba41218242 0x90428a87ad0652 0x1e74090879f0633) (w 0xcfe28c87aa8243 0x1692090c7b30242 0x1dd21a3c5910542 0xefc297437f892e)) (q (w 0xe26121888e870b 0x2ce21e9c2b5059d 0x1243a443f38482 0x1096562863e8093) (w 0x982154c2a91245 0xcc047443f90f6 0x12be25e8bf4811f 0x263226fc58f180d)))))) (q (q (q (q (q (w 0x9340e544e7882a 0x14be2088c368397 0x1e6a2afc5fb1499 0x165c2fa45618602) (w 0x16ce2098c248adf 0x265a2e2c59d1871 0x17e414045dd8366 0xb362b382cc8503)) (q (w 0x93a2b3c45b1061 0xbfc197424f849a 0xcbe08986de85ff 0x225a05ccc170171) (w 0xc54f45e18596 0x16241f58503147e 0x120413785850bae 0x140e165810104ea))) (q (q (w 0xdd427f80370641 0x174420e857f07ca 0x18144cf857d08e6 0x79e59e81e68beb) (w 0x25b22fdc11515cd 0xa9c568462b8236 0x6c40ac85dc8c97 0x2a120acc277035e)) (q (w 0x2a4448086c30a8a 0x2e14368805d02b2 0x164414d825b0bee 0xfbc3db8159849a) (w 0x28920d7c5150242 0x80c249848d0752 0x2c3428986d90332 0x6661df8c4f09da)))) (q (q (q (w 0xcfa0d8cb2b0ee9 0xa9c56887a90332 0x1e7c19489670e92 0x2dd43db87af0f5a) (w 0x4842df8515035e 0xa6c21385a48333 0x261c3ba41af8b22 0x151614d8ae28a27)) (q (w 0x21cc28c8c4f0f55 0xefc24a88010d9e 0x1ea456480488bbb 0x1e7c28a87ad0bba) (w 0x6b2024c1990a26 0x66607885230a4e 0x6620d6c06b02a9 0x12602483bf0a3a))) (q (q (w 0x6662be85850529 0x14ea289c7090a19 0x10c3d9451d8e1e 0x3242024c0490fea) (w 0x2404136888303ee 0x7de12682990da2 0x18f2136c2a905ed 0x2f4c3cf42a997a6)) (q (w 0x149e06780d316ea 0x1bec21e83d711dd 0x1f1424a81e110c2 0x2f41df87cd0f92) (w 0x1d84154877083c3 0xaa606780d316ea 0x46c15185771255 0x1f943bb87c28547))))) (q (q (q (q (w 0x78431e87b687af 0xb2c30185190a4e 0x15143a4825b0552 0xf5c1f783d5084e) (w 0xfbc09084270a8a 0x1faa0f0c04907aa 0x1daa154c7f3132a 0x1b944b4876d132a)) (q (w 0x146415483f71036 0x6dc1df85bf0a2a 0x164445b810911e2 0x2f429483ef0ef6) (w 0x195c3ef42a98542 0x1df40e584a905ca 0xaa43f287690d46 0x22dc0848131026a))) (q (q (w 0x12405e81210a52 0x72e0f082a10b22 0x1eac094831101bd 0x2bc3d787ad0f3e) (w 0x125412d814916ea 0x1e7a06fc5190a2a 0xf5c3db80df0c7a 0x1240f081210396)) (q (w 0x155c63a40df8f66 0x4a62fb858d11d2 0x6c20d7c5f7035d 0x33c3ae88a1087a) (w 0xfbc0d787490f3e 0x16d402483bf07aa 0x6be06f85f70242 0x1a4440d8c5f0ee9)))) (q (q (q (w 0x113c49786cb0d82 0x1e7c0c682cb0eba 0x1e241df81f70f56 0x17dc0d782a70a32) (w 0x37c0908049017a 0x6361df8ae681bf 0x37e3d480df0f65 0x28bc2dc820d0061)) (q (w 0x2d0416581790bb2 0x732018c60508f6 0x9c44a78163028e 0x2b2456185810d62) (w 0x1d720a3c2a70846 0x51c0d7c749019e 0x12405e83ef0062 0x1ecc28c812101be))) (q (q (w 0x206c32187808063 0x12634c869d0d12 0xb7c2a68a811549 0x48628f803081bf) (w 0x4843fa80430061 0x10e508826c8063 0x48663c81151065 0x1eca0a3c25d02a9)) (q (w 0x20440a841b18a2a 0x73609087748397 0x142c13381bb0d0d 0x11ac23e8c6c83c3) (w 0x836149815083ef 0x2b5a01ac03507d9 0x6c212ec98b0952 0x11f435942938a2e))))))) (q (q (q (q (q (q (w 0x8840fc42a988d6 0x109e5ea87fc87af 0x52293c2e504d9 0xc8200ac46b08fa) (w 0x7c27d452986da 0xbee11682fa803f 0xb4c28885871739 0x21fc40683230a92)) (q (w 0x206c42283f707f6 0x321413345118b36 0x177616e89ba8a8b 0xd5c00780130605) (w 0xfaa2fbc31f0636 0x242f38013060e 0x1eca2f3c357001e 0xcac40945178a2e))) (q (q (w 0x181608c832b80ce 0x233a12ec25d0f05 0xb7c5af8b2911d6 0xa04454463d892a) (w 0x183431a80e08caf 0xf1c617463596ea 0x4ac1e383f68d07 0x27441fa412b8c6a)) (q (w 0x2e42343c80d0bc6 0x4c1ab83070606 0xd541da800f0012 0x107c23984eb0f0a) (w 0xc845c846a38c0e 0x1904452840c8d63 0x4860668c7b0242 0x90408d80cd1155)))) (q (q (q (w 0x229440d83128da3 0xc4e0a886410c7e 0x49c60e8c270d1d 0xb3c15b8bec8db3) (w 0xf2c29e8c7f0612 0x249c35d46db88d6 0x317a36ec241024e 0x1d0a36fc6891036)) (q (w 0xf2c2c546e380d6 0x6cc0da83570e13 0xbbc18382ba8367 0x13040098009001e) (w 0x6d663e85b50366 0x1eb43ba83290db9 0x147c3cf82bb8a3e 0x155c3ee848b0f3a))) (q (q (w 0x14641aa8309036a 0x108428a83470a3e 0x21d42c684c507de 0x3b454f83ea8dbb) (w 0xadc10582cf000a 0xf2c63f88410b16 0x146418481b508d6 0x21d42c685b50a2a)) (q (w 0x2d1436d8c7c836b 0x45424b83128417 0x3c34b8773019a 0x11ac00a80130012) (w 0xa040fa820b1612 0x1b7426283ef036a 0x16d42c688750366 0x4a436c8694836b))))) (q (q (q (q (w 0x3c34b82d30d86 0x31f426080130012 0x1504240846b002a 0x6cc0da8a850baa) (w 0x16342da84c507de 0x15b2009c6dd10ea 0xaea00ac541040e 0x4a628f879f0a2a)) (q (w 0x4a428f87890501 0x5c415a8015059e 0x1f741c9848b0b1a 0x52094c0130aae) (w 0x2c45ae40158726 0x1b443a441b38492 0x7c44a141b58eba 0xdc54f83e48417))) (q (q (w 0x4245da42498ba2 0xade146828f03a2 0x5443c682d51551 0x1a443248625183a) (w 0xfec40986d700d2 0xaee194811b0482 0x15f42bf859f0491 0xd164a983448493)) (q (w 0x24ac13e85750a25 0x1d244348b8684fb 0x27743ac858d04b6 0x8fc3848c6c8983) (w 0xb4c0eb827b06fa 0x2fc34889730e2a 0x2ed436b8549043a 0xcac1fd8b030396)))) (q (q (q (w 0xca45ba811b0b6a 0x1eac27685050612 0x16343ae837f0a32 0xcae26081e710ea) (w 0x1e4a260c5150f59 0xcac26045138a2a 0x14140ac879e8657 0x2a4438c415987de)) (q (w 0x146419581590a26 0xa8c2bc827c82b3 0xa8e1da8c6c84fb 0x11cc275878506aa) (w 0x1d5400a88e88657 0x2cca00ac5570b2e 0x274c4f444c1896a 0xca440d86ff07f6))) (q (q (w 0x20f429f85e68a27 0xdc358459f86aa 0x91c5ec45e788e6 0x9f608d827c8d2b) (w 0xd1a34bc0b70209 0x160c5c846b18842 0x40c58885d5153e 0xff43ba46d184d2)) (q (w 0x1eb4194879d0f6e 0xebc2af84e10916 0x5745a4859f077a 0x92413b82ab0d46) (w 0x107428a85f508e6 0xff6358879e8493 0x1d02166c2cd1725 0xcc1d0806b014e)))))) (q (q (q (q (q (w 0x2a7c270820f005e 0xebc299856b0616 0x11cc2cf883d1596 0xef424581cc8067) (w 0x14fc2b485e709c2 0x9642b641cd88e6 0xb3c1a78371040e 0x160c2dc81f50bce)) (q (w 0x7345888ac7030a 0xb341948033017a 0x13b423987890656 0x14542fa81490556) (w 0xce28a87ad083a 0x68c01783a1014d 0x15ac54f808f09c2 0x20f456583af0f0a))) (q (q (w 0x1b420e6c4730b3e 0x2fbc0e6420f88e6 0xc1a0e6c9dd041e 0x109463c420f86ae) (w 0x15e45f842cd85ba 0x134a167c1270d76 0x233a183c3a908a6 0xba409388390d7e)) (q (w 0x8d611a81f88657 0x18d21abcb7b0ee9 0x302423143718d06 0x15d463883fa8743) (w 0x1ad2212c8010652 0x15c41e2866518a2 0x1bfc40d8801084a 0x1fb2212c8451462)))) (q (q (q (w 0x1c42231c52517d6 0x2fac4f4866b043a 0x30430d452588c6 0x6ec00f456981a2) (w 0x1bb45e2401f92f6 0x206c42288ce8ad7 0x12a42b888008b3f 0x1df4422881b1316)) (q (w 0x19ae5058bf08ccb 0x1a0e2548127106d 0x2b02351c06914d1 0x2f9c62243c7878e) (w 0x8ac4b846bf8652 0x1edc16f891c8da3 0x1eca36cc7a91306 0x1b743d446db8c06))) (q (q (w 0x22fa36ec5210c06 0x308233cc3c50cf2 0x31b40dd830f06fa 0x14cc29f84f9145a) (w 0x1b62187c4ed0f5e 0x20f236cc3ef087a 0x19e418786d916ca 0x18f461e867d0de6)) (q (w 0x1eac3db84ed05be 0xfbc3d487ad1306 0xd543ce8b750482 0x1b7429086030842) (w 0x180c21083470f3e 0x12040da430f8a42 0x1ecc3d481291486 0x37c15d41b5861e))))) (q (q (q (q (w 0x1eac3a489830f6e 0x2dd41f787ad0f5e 0xc3c0da87a90482 0x1afa0dac79d0db6) (w 0x1a4372881b0dfe 0xca447384d100ce 0x10f4245891c8577 0x155c52182d311d2)) (q (w 0x1634009812902e2 0x19ca009c7a90f66 0xb8c094c23103de 0xbdc17e81b905b2) (w 0xb662e8853309f2 0x5442858c590a39 0xf9c18580bd145a 0x7e276801f07ca))) (q (q (w 0x168c15b82d305ed 0xb642c18585003e 0x1b9437984cd087a 0x109434c863f0cfa) (w 0x164415d83a9075a 0x1e7c4c187b709da 0x1ebc3d587a10e92 0xfbc2df87b30f5a)) (q (w 0xb6661e87b8803f 0xc3c009801f0f51 0x4e3ce86db036a 0x181c3d9824907f9) (w 0x1eaa00fc0130e92 0x4c30387b30066 0x27743a44013803e 0xb4c3dc401f8f66)))) (q (q (q (w 0x4a019c2b70a26 0x5643db401f803e 0x6d608d8c3282b3 0xa6c12685910065) (w 0x56424a81b50f3e 0x1ecc19487a90f56 0x1eb436d8013003e 0x31045948ad6803f)) (q (w 0x17d2019c4950236 0x79c3d9841d039a 0x181c00f84730026 0x145428b8013803e) (w 0xb7c3cf40138026 0x12a4195401f8f6e 0x1fd428f87ae82b3 0xf242088404836b))) (q (q (w 0x79e366856c839b 0x2162124c3111491 0x237c1ed42b785ca 0xc3e24d84ce85c7) (w 0x1ad42d884490c69 0x1fa195cb750c26 0x119c5b943fd86d2 0x109623384e10b6e)) (q (w 0x1f2c120833d16bd 0xa560308294867b 0x104429781050e41 0xc4451644cf8792) (w 0x144e1cd856c8a17 0x145e1c8800f0671 0x10921d8c4b70761 0x4ec181451d8966)))))))))) (q (q (q (q (q (w 0x6c0a84303827a 0xcc413e452182a6 0x2d6c2a945a383aa 0x38c01e80411546) (w 0x6cc2908153150e 0x1b7c166863f0dca 0x31a201ec11b092e 0xdca020c5950972)) (q (w 0xdc409541b38b12 0xb36220834c8257 0x239a1b8c101161d 0x147c3d24553875a) (w 0x108c30483468b6f 0x2fc421985248c7b 0x203c40d86ff152e 0xd14320863f0702))) (q (q (w 0x13b4282881302a6 0x24b435144338652 0x2fc2339cc710e0e 0x18fc452881b081a) (w 0x103606681510c82 0x1c008851f0d25 0x12b2003c799001a 0x2ba4205400d90b6)) (q (w 0xf242ce813909ce 0xc9c1a04011882a 0x4b233ccaab095b 0x1afe12080c901ba) (w 0x319a366c2d505ed 0x1ab438346d98192 0x1b6e19c840e8d5b 0x276236ec3910671)))) (q (q (q (w 0x119427247078972 0x11d41b847098966 0x163c20b840486e3 0x1c461208a8c8e1f) (w 0x1a5219dc33b09ed 0x14844dc827b00ce 0x13de321868d02a6 0x1a3606180d30be5)) (q (w 0x1c3a34ac41307d1 0x108c1a3470f8972 0xfc408d82ba8e2f 0x12cc5aa42bb8aea) (w 0x1c662b883f887e3 0xfa2308c0c10c21 0x26ca396c37317d2 0x1b9c3128737904a))) (q (q (w 0x15e449e473d8de2 0x188e31182650ae6 0xf6239bc8a50e6d 0x1d16439880f10e2) (w 0x1d661d4845109a5 0x28a01ac0390069 0x1ac21cbc0ad072e 0xe944c0475f8c12)) (q (w 0xf2434a47618926 0x119423885168d2b 0x101a28bc4e509d2 0x221cfc39b073e) (w 0x269a236c47f08da 0xbd2199c5990666 0xebc593459988e2 0x1bc463286e68ed3))))) (q (q (q (q (w 0x90406689228ed7 0x26441c585de8edb 0x31402388450656 0x2a3422e8699004a) (w 0x25dc17b88791246 0x1db42d4824111b2 0xb7c492477185be 0x1dde28f87b48ee7)) (q (w 0x121a0c6c1150319 0x29d23bdc34f06a6 0xb9446d4781892a 0x1e723c6c45b0f0b) (w 0x1bb437d47938a3e 0x4e28c80128f37 0x1e761d689590359 0x29b2082c0030209))) (q (q (w 0x143c38747b18d2e 0xd0a3ddc58316ce 0xcec428432d865a 0x1ca439786ff0dee) (w 0xcdc589433b89da 0xe1622683848def 0xce212bc2570175 0x184a377cab50dde)) (q (w 0x1012397c06900ce 0x2b6a3dfc3c9082a 0x20b440c47c38b3a 0x1ef63c987bc8f8b) (w 0xe561ca83910f89 0x163c20983c90809 0x1f26401888e8f8b 0xd4c1c887c50909)))) (q (q (q (w 0x18dc553448586de 0x1624143840e8c6f 0x1f361a78b98850f 0x155c25f85951451) (w 0x1f7e18689648fbb 0xa4219bc3371675 0x1f962ce82550276 0x1ad20c6c44d0319)) (q (w 0x12542a5880118ae 0xba441b87b88fd7 0x1fc607c89f48fdb 0x13ba3f9ca9f158d) (w 0x2dc18242118422 0xc163e28b5713de 0x28ea082c00b0209 0x2f452e431f863e))) (q (q (w 0x20262fc88748fef 0x17bc584822911d1 0xc1453f42298b6a 0x20361e48413006e) (w 0x8a2408c3a51561 0x22442b742298bf2 0x208639786b4903b 0x1842418cc0307cd)) (q (w 0x81c1eb461181a2 0x2b3c2054207856a 0x141429242b59686 0xf1451c87ea87af) (w 0x13ec40083fb062a 0x203c4708703152e 0x13b424a87390e76 0x292cbc90652)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,761166616981053492),(3,163),(4,119860593524869),(6,2150173131189928875084353894891550),(7,119860593524871),(8,8486470664936548933766),(9,1139547609217957975),(10,77380661434338376915804322),(14,1477219165248200709),(15,139650191917119),(21,7969822190145161576581),(24,16979255381),(25,4685936918815998140441),(26,990910679572848773),(27,990910679573217413),(30,2535541387120651961329219939827737),(32,1148557008301646014),(33,1116962532884914196),(34,10551960982613777399815),(36,11843201538727361036295),(37,360325355262885896),(38,124824173590529663033212935),(46,609136019573626447386241253544),(54,136347965464629),(60,756695457309204614),(69,139654620520501),(71,108313439338637),(72,389300641935207681905832873525591345864708),(80,1477234008789229576),(92,57732997103667068974366868),(95,14942159953224739758086),(101,9335065933273747398801),(111,4685936917164583174191),(113,207993875794555023565875363844),(120,92915846799445),(130,810733705035423879),(131,4686035992509906731039),(134,1261038133911388179),(144,3468379728164115685401),(148,3910970979345934680080),(149,56826403581734852208456436321410400260),(150,421964425521710937570674693505602948218884),(151,212945636025492529259076435972),(161,1261100260479148052),(162,954848893111279751),(163,238710573137821704),(166,1896029188494884872),(167,428359293447726618612752400430),(172,69824827285535),(184,9445881522749001294014),(188,1153060607526084765),(193,62870636581021727692275848),(196,66498963579883003948712076),(197,9224480048822248685746),(198,4612122915425703157785),(199,37782732284096246259638301),(204,1130507972356915350),(212,1315106069726666756),(213,32038674285319895036256262),(214,153933305774097),(215,756690509506453525),(216,1892520),(217,972894631259168916),(218,107),(222,107605171299158485925003268),(223,101717107875892),(228,4686036000207159337042),(229,3468379737509561810964),(230,9076811516241478590662),(231,1026919682631049348),(235,1648386740299874350),(239,1035923583082487942),(240,762603104460553606615871422470),(243,5192905996368454067186479876407471),(246,47189744013587044282319945255830585361),(247,1751958533056086060),(250,103915929854108),(251,1139532216055480488),(252,102266259734690),(259,105016045478050),(260,76169374120719644240347284),(261,12819284141),(262,194065480204308),(263,65894242622850078675615876),(264,1135037413527748749),(266,1612345298225864751),(268,10551960975468025602070),(269,1139547060267884750),(274,9076626847213997645974),(275,1139542110049312935),(276,9408979023552426246306),(282,837766849014022289),(292,195720251220053),(293,1648378493358686254),(295,9445881522747390468275),(299,7748474768760792842387),(300,1144045712428351662),(302,14094852839734623526934),(305,30528992813381748808515604),(310,572008833883742228),(318,3800421130838347137049),(319,1396146123605008409),(320,9408978992213727133853),(323,74357129229051205103542439),(325,855785096552431766),(329,231),(330,74356280566225577106915463),(331,1860047126156582982),(337,1013429776953229480),(340,1139547059999383758),(342,262462330902642123870004674578),(345,15385134030717125566490),(346,74357424381469331744276617),(347,572025880340955167),(349,255044967754021302966134448151),(352,851279847053607069),(355,1148554259522642124),(358,1010196854899879905402200621122),(359,12618969118932505911327),(364,572013783833829438),(369,12545173129390964776980),(371,7748194942240954539450896461873196),(375,77380661434359819607163062),(378,9445746396616225038496),(381,175926021578769),(383,262474421489161483201370275844),(385,7932987261437885997188),(386,75263823593770421912248452),(387,193520556679197),(388,15436906723),(391,12986944727638283509791),(393,3468379728163712974868),(395,1950151003466833940),(396,9187235201279215460405),(399,8449599695888791535749),(400,125358017388676),(405,20771337599837721755763337266649415684),(406,1477237307189821447),(407,382836208453279769),(409,8523409190731657134287),(410,8191327264457945718919),(411,8523368657784918950023),(412,126457663250566),(413,14056914439506230026321),(414,74960116002953724585811990),(415,16711483492),(418,360326454774513672),(419,1153058408301519001),(420,262463237929012188374643032068),(421,92364815409175),(422,15053020595190753755202),(426,1153060607526371541),(427,1585359434321461335),(430,193520556818509),(433,74961813274555189457207316),(437,15385147562957692182545),(440,1013428127954018461),(441,972894631594926228),(447,92365487071319),(449,69825498357791),(450,4612122919274128515092),(451,609126650177158998776142250116),(452,2150158270771006118239079124811820),(455,124825649582289029129879566),(458,77380661294731738014687439),(459,7637744768020833730696),(463,1076479072627450006),(464,2515281262251981731506388558430236),(472,77379554463065167384281233),(483,1540282755445891091),(489,860291444757594268),(491,7261414630130764430353781572075586),(504,74357239927539943622721671),(505,1387155418165714973),(510,9887945740058032709636),(511,77078208505924642261098677),(515,999917878962077846),(518,3800421121490753363990),(530,9445872500154973249752),(531,175938908127263),(537,2555893126203498307715122164056072),(540,4612068869479248314397),(541,9335052421375286984858),(543,279252317310943252),(559,2150173130585465956269840052797468),(560,1711436586065633325),(561,1612415117617307735),(564,9445795929614452129967),(566,995412629462950021),(578,623997043697243934864904429775),(583,122408425186410819356295234),(598,1477237307995709508),(599,1148538315932745878),(600,2555846082063747991168796903096350),(608,9445881521098727366875),(615,626465669888815059372287918226),(621,3800484193329906098198),(623,1139547610023649464),(627,999917329071923353),(631,1135037413527748780),(635,8539156906375245416729863998611478),(638,1603411766250340388),(641,1139527816062607517),(644,1612349146651181143),(645,1603340847884836949),(647,16040648838),(648,8377207150223629689048501349703702),(649,9445795929614452318384),(651,633894821650777292974023303328),(654,9445872500154771898583),(656,153933305790469),(658,63639366473739561333462656788430602276),(659,572008833279582228),(660,125358352932996),(661,77078356066362584630313108),(662,208915598762076),(663,1139534415213011077),(664,563017030140936221),(668,32947139744644019507281964),(669,1639378441399271468),(670,140204712960220),(674,1441321209106374676),(675,1121500773102297238),(680,75264044833085625088704680),(681,436900845599203336),(682,9334881263145278742681),(686,9408979015306290380975),(687,1148557009711014095),(688,32039670540121858879045636),(691,562996686088282132),(692,15089733919008555704326),(693,235859270705246),(695,77078245444448234050519202),(701,1878068121400131634),(713,1139514621251829917),(716,9445746394417000456352),(719,15237582613719651172374),(721,463918594066161671),(727,9408695262138332397718),(728,119688268305299409180672066),(729,9187514498681872752846),(731,16711843924),(737,37783433354955438108090450),(738,67103352950426848959185046),(740,940872212773703600151911235604),(750,391843407708020761),(752,1139511872942481555),(755,76472970819351584565772492),(760,1153061708313116862),(761,1823994134176776196),(762,1139547610023633080),(763,1031444175731146949),(765,3579082729299630088217),(770,51682885181447),(774,1751936540138848260),(775,11437553313091718209561),(776,14499438108649850052614),(777,1787965337157812228),(778,563000536660877332),(779,1711436584656273453),(780,15237560078127449128986),(781,1842008532686258180),(782,959366236768223379),(783,1878069770264682516),(784,563000536660877337),(785,4612100396325907234836),(786,3547445),(787,14352044320389790793794),(788,3800466176182147399711),(789,27808503967456348474646548),(793,3350799),(794,25388475337673277540712452),(795,108210298300759652438523911),(796,3350805),(797,2629943),(798,136904298651801),(801,3449113),(803,3514649),(804,3547417),(805,1148554809278111897),(806,3416349),(807,572025878327517215),(808,3514653),(809,3547421),(810,3383583),(811,77380661434337277001351325),(812,3514655),(813,3547423),(815,3252517),(817,3350821),(818,15238019481026521989207),(820,3350823),(821,103374595022295088895549462),(822,1783483730447679532),(823,1819512527466643500),(824,1842030525603495980),(825,5963283469650676715366617238921221),(826,163422896224259102404061036553),(828,13209345994085242626116),(829,14942340130748496445506),(831,1589839394112970772),(832,21476286526),(833,1860056470931300383),(835,63477573991950504935607605853692813374),(836,3383607),(838,14942245541958624911366),(840,3547447),(841,92368775725188),(842,1121514519011033236),(843,6641530511650326749316),(848,3547457),(849,1477236207812550661),(852,3449161),(853,3481929),(854,197367706468360),(856,1153058408100192409),(857,136354073264332),(858,14610298737421724516418),(859,391843407708160031),(860,1116993323170717828),(861,1396163716932059167),(862,1950141655940522034),(863,421964425907086625676175469955228434079750),(865,1148522920622260386),(866,1135011021691650204),(868,846777897297813668),(870,21475319863),(872,97308456960020),(874,77380661420849020725158022),(876,14647097636781151133702),(877,609136020754357694537386868870),(878,126457864577158),(879,1860039978256883743),(880,4612235513113439019090),(881,136349105725449),(886,3514721),(887,631423777459952433327488295118),(890,15385071001765033975876),(891,8523368657785120546951),(892,3481957),(895,3383655),(897,3449191),(898,3481959),(899,9408947486809692741782),(900,77379554476576516559511712),(903,9408960997608574828742),(904,34088551882774),(905,9408969982265559056532),(907,1153058408905498777),(908,1540298698364862486),(909,626473526762809314453939830934),(910,77075810226508334890238102),(911,959359089875525766),(912,9335065929974743187604),(913,55617266207344130883035289),(914,139650191056927),(915,1396163716932083743),(917,3407934),(918,972894631594598548),(919,1787965337627672585),(922,3137857),(923,1878069770264682532),(926,1589839394112970788),(930,15385039471619370156068),(931,9445746397716005191887),(933,229251865813012),(934,1121498015665127448),(935,1148541614803321039),(938,77380661434355418943291554),(940,193522435891277),(941,389300641935232441916208542080267184160785),(943,1121520016569065625),(944,436896997912920086),(945,391843407708020756),(948,9187491980684071469263),(949,1589824000480419869),(950,279253417023741977),(952,4686036002953455116317),(953,69822679785492),(955,16913473660),(956,10478313637148706897932),(957,1135030266232430748),(959,1116978479696093205),(960,572025878663102551),(962,69827377725471),(963,15089819494550180372486),(965,37782510914158511343714324),(966,572025877857296413),(967,1720444882952609847),(968,6493974569610130817105),(969,16711581748),(970,846777897163571333),(971,1121500773102297223),(973,2924897),(974,436899743067701265),(977,12544240884268098887705),(984,4624924244112600478662396315099268),(988,3375166),(989,631425289318279790907522482391),(990,1474612),(991,9076798001594171441305),(992,1265562078530797588),(993,8191327264458147291289),(994,1121518367436087494),(995,2535563671855448907461402672087084),(996,3813571725788089097428966604677465285943738412),(998,139653010940109),(999,3394583752915957219336),(1001,136349240836228),(1002,3394583752916225695752),(1003,136903425572948),(1006,140204712845519),(1007,1531277205324841037),(1010,968375087236694163),(1013,3813600310836321025920709897248486133677998084),(1014,572008833413799958),(1016,7969952822022145908869),(1017,76473782489606574940135556),(1019,81917777223702),(1023,21475287071),(1024,1540287703718486098),(1025,12618036870511105556559),(1026,9076653869361651949718),(1027,1720444885033271358),(1028,140204712829133),(1029,1540282755446382614),(1030,9187478468785342161058),(1031,3416421),(1032,193520556695583),(1033,3468379737509561810952),(1034,3579060201952221798408),(1035,12618009843414641926169),(1036,9408812373322977894598),(1037,3383639),(1038,77078245372370848803291298),(1039,2287643984011888607240),(1040,262470492037476332790977019913),(1041,14093884498192760234015),(1042,3416445),(1043,563009333559525456),(1044,4686036004055785652309),(1045,1261055728110739476),(1046,1153061708313116883),(1047,436899746759081992),(1048,8117526774611486359576),(1051,1860056471401062422),(1054,77380587570808037050065044),(1055,11437373172956055117855),(1057,12544348973408069525524),(1058,3383679),(1062,1148557009912430812),(1063,1153060609405583580),(1065,8117540287063797440665),(1067,3394439627832545198100),(1068,68727664902206),(1070,977373488384573524),(1072,3579091739247999860758),(1073,4686036005155297280085),(1074,4685968444013859700798),(1075,1544781406935744532),(1076,12416393268),(1077,169882936098908),(1079,1032498819066746063026261762116),(1081,3416405),(1083,2891838),(1084,34088417640484),(1090,1878056575655387161),(1091,572025877991653407),(1092,1148557008301686972),(1093,756688860037677108),(1095,262470492037476332793191841836),(1097,136904298913976),(1098,1153058408301519029),(1100,959370087072440467),(1101,990910129817165977),(1105,9335025395928627650713),(1106,3416373),(1107,1153060607593390268),(1108,1153060606586618013),(1109,238718269719232532),(1115,76775866172376166591283348),(1116,3579082728199984545812),(1117,3514709),(1118,1607841698397339686),(1120,950360688727212182),(1121,77380587521269540660576461),(1123,1531270607113969684),(1124,1148554809278398648),(1125,1148557008301629628),(1128,7932928714643804045462),(1129,2547774),(1130,3121509),(1131,30240126844959),(1132,69822679760934),(1136,3449175),(1138,544758604907121483520294461448),(1142,38387896201690914952200230),(1144,1121496924677243028),(1145,1139514621721690274),(1146,229256563998812),(1147,563017030140936284),(1148,563017030140919888),(1149,169328482099236),(1151,34088551882790),(1153,4686022487209388245054),(1154,4685909891720205819926),(1155,5497566633712541106244),(1156,9224480046622017282231),(1159,3579091739247999762454),(1161,9334881264245931221125),(1162,3579091739247999860806),(1163,1396185707164639270),(1164,9335160511064878760114),(1165,12544222866021097578525),(1166,53332622934078),(1168,563017030140674077),(1169,34088417640468),(1170,34088551882772),(1172,1148555905367113890),(1174,3514697),(1175,1531279404817883218),(1176,14021056788618216644628),(1177,14647012062339038109700),(1178,562996686222671901),(1179,1585320401323122719),(1180,6641584539998488272921),(1181,563003285439946777),(1184,436899746759098436),(1186,153940822007828),(1187,2531609),(1188,9076622342514455814294),(1189,4686035998008270356542),(1190,92367500353631),(1191,828761849185280148),(1192,4685855830930679390233),(1194,1121499673590669476),(1195,92368640614409),(1197,3579082725447514095624),(1198,572010485097603134),(1205,633902378470293655521213210786),(1206,3394583760612538630164),(1207,176481749901320),(1209,9445881522749001547966),(1210,1540278906014556182),(1211,69827377725495),(1212,1878069772278399068),(1213,1261037034399662085),(1214,62870636653085369849487502),(1215,1927609366165757972),(1216,3579091736498750930966),(1218,9224480046622218576019),(1220,3579082729298824781846),(1225,14093884498192760496183),(1230,27808430103887521675116552),(1232,17047216301),(1233,117657945956485),(1234,196271215165548),(1236,9076811514592278274246),(1237,972895730301067411),(1238,1117010917370028164),(1240,4686035991410394767380),(1242,2941269),(1243,9076694401758298259591),(1244,1396149973036507155),(1248,2924825),(1250,10478165015062603079700),(1252,9445746394417134690464),(1253,9445746394416463216797),(1254,77379554476576516559077533),(1255,1531277205727518788),(1261,1153060609606852796),(1262,9445854479156642119833),(1263,9408852906269715513494),(1264,139650796069038),(1267,8301827554674377588872),(1268,1612345298226176038),(1269,208915733127260),(1270,68916815471344631917691028),(1275,1720444885033213983),(1276,77380661402821425928437922),(1277,767600205018338591858888204310),(1278,1585336894333083677),(1279,1585336894333083733),(1280,1148557008100319422),(1281,1585320401255964703),(1282,1261054626988498963),(1284,9408956492909435797708),(1286,27808430076882417189330964),(1288,16644038719),(1289,136347965464671),(1290,53332622934064),(1291,8117540287063797440645),(1292,13023973324872827199510),(1293,1585335794821406800),(1294,1878069770868924493),(1295,208915598639163),(1296,9408965508355497582782),(1298,37480722203628425615786028),(1299,37480722203628425615786033),(1301,1612345298024915023),(1302,1603340847884836932),(1303,77380587498732848476881044),(1305,1531292598890307652),(1307,9408663735840623763606),(1309,990910129817288852),(1312,1711543788650594349),(1313,140204712886460),(1314,1783483730783207455),(1315,15089733919010300411908),(1317,623989487689483388551901184148),(1319,1153061709319471277),(1320,269902968788186869195566759980),(1321,69827176415294),(1322,1116962534965649500),(1323,74961592143371466979074180),(1324,3547198),(1325,9076798001594171441302),(1326,34086538362900),(1327,1139547059999326365),(1329,279253415547314196),(1331,3578974608819686088712),(1333,67962582286406772106685809587392741382),(1334,8412688192243149996164),(1335,1026939476591943827),(1336,563000536661000254),(1337,609133602681357536392912240786),(1339,572025878663102495),(1340,64382089111547529435299997),(1341,38386973864499874327928857),(1343,1121517267924459668),(1345,1139547608681193629),(1347,1585335794821480533),(1349,1585335794821480477),(1350,34088551858198),(1351,4612122897829893218329),(1353,633902377326298265033976938658),(1354,1585447395251576900),(1355,1603350193599430733),(1356,21476868151),(1357,1396146124410314777),(1358,1396161517908647961),(1359,130307430326404),(1360,13209454080476299665487),(1362,1396172513025081391),(1367,21475205137),(1371,12544240884268098854917),(1372,131407076188294),(1373,1153058408234418329),(1374,193520556818449),(1375,21475876919),(1379,1139548160517742812),(1380,1139547610023387289),(1381,9335065929974743072916),(1382,4624924235346818366299457996398740),(1384,1148554809278136473),(1385,92368641204305),(1386,609131788111892360949530787975),(1388,3800466180031243804754),(1390,563003286044246099),(1391,4612122919273994035229),(1392,1860043277261791314),(1394,65289927187904617560219783),(1395,3579082729299630088214),(1397,609136020532996765652402487430),(1398,9187514495383337353363),(1399,108313439436965),(1400,68915560935102388437680260),(1403,1540287703718486038),(1404,9076770979996407218326),(1405,815243902068105350),(1406,1612380482732597335),(1407,959366237707739270),(1408,37480722203628425615786021),(1409,33249260510085932839911446),(1410,10810269458237556883522),(1413,1540278906014343187),(1416,9445872506202488479932),(1417,7969961830873688367239),(1418,1531279404817883156),(1420,3579091739248268337174),(1421,563003285842878486),(1422,12617964804669589348377),(1423,169328482099220),(1424,3394583752915957235732),(1425,572025877857493021),(1429,3579082729299630284831),(1430,8302025742199402438809),(1431,9408852909568585629841),(1433,1153061709118496990),(1435,1153061707440578750),(1436,1387155418031472669),(1441,9076770979996205965462),(1442,140204712976574),(1443,38386973864503722148880409),(1444,9335174021313602404500),(1445,9408960992110882447510),(1446,30239925461014),(1447,30240126787606),(1448,233650919079944),(1449,1720444884832075831),(1450,9076798002144061571207),(1452,20871307295),(1456,139104127328388),(1457,153933305790481),(1459,1130525566757953671),(1460,968373436022988947),(1461,77380661308244735987212496),(1462,990910679572709523),(1463,9445804952206936891567),(1464,8302007728900203028615),(1466,67),(1467,7563957791726800871560),(1469,1585320401323089951),(1470,609136020754362200886062203014),(1471,9076798003793396162710),(1472,9076626847212990808211),(1473,7932955736241568268438),(1477,126035018141776923609833493),(1478,126457663250599),(1479,1121520014555783321),(1480,9335065929974743187652),(1483,7859141737249454194841),(1487,2211017883516157902312198535028742),(1488,108209708004949294739537926),(1489,7859069666459330330756),(1490,1878069770600489028),(1492,8302034750497363517593),(1493,15385147558008279416877),(1496,3137598),(1497,69827377684511),(1498,3800484194429417340950),(1499,1585336894333091871),(1500,9408852905718818726041),(1501,1603336999258464292),(1503,1153061709319610556),(1504,950360688592978068),(1507,1153058408234393753),(1509,193520556802065),(1511,238047958835236),(1514,21475876895),(1516,262463237744553761983627837444),(1517,1153060607593250989),(1518,9445746397715736240273),(1519,1139534415213011092),(1520,617046481572593734),(1521,11363649242107861958661),(1523,1540287703248216083),(1525,1612349146651205719),(1528,1540287703248683030),(1529,31133566489222998084861974),(1531,65289927187903518518485139),(1532,9408852905719624155286),(1534,1139534415213011140),(1536,1139547609419669688),(1537,119311306506264),(1538,1116979029519540358),(1545,999917878961954963),(1546,1153060608667254963),(1547,101167217795220),(1548,119687567288493311217205314),(1549,15089819494548301324294),(1551,7969822190145161552008),(1553,519972560685230346670207241320874834755615),(1556,65289853400915678338285701),(1558,15385134050510213890067),(1560,65289927187904618030112904),(1562,77379554490085665703985309),(1565,3468379745757778141209),(1566,15237582618667923464254),(1567,7859159753297432559769),(1569,1860043276791988246),(1571,1878047778421514265),(1572,4686035996358532849689),(1573,122602056712254),(1574,126457663250575),(1575,1531279404348096532),(1577,1531292599561445461),(1580,15089828501747556081668),(1581,1585320400853270605),(1582,314468810091802611547632033836),(1583,12618969115633971027999),(1585,65289853400911829846261893),(1589,8296352310013454361379438493581316),(1590,119860593524904),(1593,77380661420849020725223623),(1595,1603338098971279396),(1596,1261055726500126740),(1599,1153061709319733421),(1600,140204712886445),(1601,92364815654935),(1605,8523220020303169265814)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2710839,get4 s2710839 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2710839 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf143f583150039 0x2fac1fd8a97008e 0xca429289e91002 0x238439c880f092a) (w 0x13b439d87030d52 0x2dd42828463003b 0xd22231c73b0e06 0x184a292c10b0222)) (q (w 0x98a381c10b0222 0x98e1ee85790aea 0x22da2bac3cf1231 0x1fae126894f0e3a) (w 0x1d463a880310ea5 0x1d4e3d280310f4d 0x159e49a80db0acd 0x20063ec80310fb5))) (q (q (w 0x6cc1f2847f0209 0x17fc44a41058b12 0x11942388c6c9067 0x85c1af888e88cb) (w 0x287c17e82f70b96 0x67c597435f9482 0x1c1e2ca8706906b 0x32a1fec20507f9)) (q (w 0x17e452740cb88f6 0xfc61e783f09073 0x521cac4bf0729 0xe4c24240158bf2) (w 0xc9619287608727 0x1faa242c3110e89 0x2dd435f4745982e 0xaee18082ba8d7f)))) (q (q (q (w 0x272180c52d06bd 0x27605680a50446 0x29630085bb0981 0x88e2cb86c313f1) (w 0x171a0f8c1f10d89 0x2f521afc5ab085e 0x45c60d442f8e6a 0x316a08bc15502a6)) (q (w 0x306c08644c18752 0x45c03480670c36 0x2342a1837a821b 0x45e0fe84f8811b) (w 0x1674005813b0db5 0x165425c8b5486f7 0x150e3038b108a5b 0x1b1616f8bb116a5))) (q (q (w 0x1d1a36dc0ed16d9 0x311c3204747896e 0x1fae09e8b828ec3 0x1e4c2d2c2a70b49) (w 0x13941b784e88f27 0x1584397832c9077 0xf041e186790d6a 0xefc4338bf0865b)) (q (w 0x3c63fc80f08787 0x1cfa3fcc3bf189d 0xef45a9840b0d7a 0x102e16f85790ae2) (w 0x15ea35ec29b0e89 0x91c05989b90562 0x6f432e81ef0c1a 0x31dc51680250406))))) (q (q (q (q (w 0x1fea059c80f09da 0x200c1eb42b18eee 0x1ed2420c81b0dfe 0x88411e40f181e2) (w 0x15b427f84ee8443 0x20b410583e90442 0x12ec2ab8bdd0be2 0x8861d7841f0c02)) (q (w 0x3ec3f8802d1781 0x3dc0738386805b 0x934468423d849a 0x14d422b85c2870f) (w 0x91e1238a8c87d3 0x9ea024c11b0091 0x13fe344881b12ea 0x8d22e1c31d07d9))) (q (q (w 0x1a3433742358472 0x16862d086d48473 0xc161e4830514d9 0x2454373857111e9) (w 0x1302337c49716f6 0x4341a6468d8dce 0x1a3650e868c8dab 0x1fc61d283271281)) (q (w 0xf1624683c51229 0x28b2263c4c70689 0xb9c29b846111aa 0x762d48495003a) (w 0x1a4441289fb0b8d 0x306a423c6f10dce 0x1cbc0aa81530222 0x2126502834d0d6a)))) (q (q (q (w 0x2122425c3a509a1 0x212650184c11022 0x214622a830109a5 0x2c604c80b10325) (w 0x21561fd852105fd 0x313242dc11507f5 0x90421f485f873a 0x1044384443f81b6)) (q (w 0x219e30388c28e13 0x21b62bf82990e89 0x9408e81230c69 0x90443c8923151a) (w 0xb74492487185ba 0x21e625f8a0890eb 0xcda238c4710b85 0x1c4c3de4337826e))) (q (q (w 0x93414c8b968e27 0x246c2b888f890f7 0x113426986e710e6 0x21fe231880690fb) (w 0xe121edc44d07b5 0x15c44814385892a 0x4aa440c49510c2 0x12f45bf412b804a)) (q (w 0x116c43548838b2a 0x22361228c2c90d7 0xd321bcc37909dd 0x1cf426644ef8922) (w 0xade2d482b68e7b 0xaaa1dbc3b709d5 0x3cc56642ab84b6 0xc43b34891833a)))))) (q (q (q (q (q (w 0x116c3ea47658eca 0x15c429880e28ecf 0x218429081511016 0x206c1e386f10c92) (w 0x1ad23eac4cd0dca 0x3040a5872f064a 0x202e12d89388297 0x1dd244bcbb30ee9)) (q (w 0xe0c3ba489d94ee 0xbdc39a8806913f 0xc442180f08e6b 0x22861af88509087) (w 0xf9a157c2af111d 0x22b621082a71782 0x22be1e4841307c9 0x11b6004846d0b85))) (q (q (w 0x191c412869f1481 0xb5412345c38c82 0x9e402386be9163 0x132213cc24104f6) (w 0x113453b44c990ee 0x120e241884c8d7f 0x1a62426c3110f49 0x2410748b389fe)) (q (w 0x40c01a8bc08013 0x1cb41394035942e 0x83e2f5882d0b0a 0x1dd21dbc19f076d) (w 0x22de0a888b58226 0x2245fc03d0ee9 0x110c58c4009801e 0x251c5f1400f891a)))) (q (q (q (w 0x230e068806912f6 0x1cba106c20d1435 0x1c42462c1530182 0x19040d6471185be) (w 0x1cbc0a948cd81aa 0xde61058378919f 0x16342f787bb0be1 0x1eee25c84170bfe)) (q (w 0x1222152c2a50f79 0xd3c27084e9033a 0x24943de448986a6 0x236e2c789a891a3) (w 0x182418c87170f3d 0x160428c88908633 0x1ef443486090b4a 0x1e7a18cc4230632))) (q (q (w 0x1ef421c82410c7a 0x108c18c85a50eba 0x10e60188777077e 0xd2c1fc83170dad) (w 0x14543d68329077e 0x2740438c6c862f 0x135426b874100f2 0x2d8c3cb84bb096a)) (q (w 0x9344a786c31526 0x1ef414d889511e2 0x192418b80bd01aa 0x17fc1a583f90dae) (w 0x1eb419483bf0f12 0xeda03cc7490a2a 0xec44e68c6d08f2 0x255c0504087882e))))) (q (q (q (q (w 0x192445b409d8e82 0x1eac18883e10d96 0x255c53340a18a32 0x12f463643178e82) (w 0x145428b87c48763 0x27743de43e1882e 0x222c415874888f3 0x1e543de44d5817a)) (q (w 0x13ac25d846489af 0x12d4272451789d2 0x145c1d7846518da 0x75411c463d8b32) (w 0x15436e423983a6 0x217c042897d0146 0x54410c80b08147 0x1a4033872f0e06))) (q (q (w 0x86642487748163 0x2e8a180c35f0601 0xb4c500471781fe 0x8a440483b08eef) (w 0xec62ca87890fba 0x30406881fd0691 0x1ef411f826104be 0xec3cb80610fd6)) (q (w 0x1464108434985a6 0x84611a856d014e 0x1eda11acb230eb9 0x10f423289770442) (w 0xfbc13b883106e6 0x16fc1e484190292 0x1d743b887b68443 0x222c38f80f50a5a)))) (q (q (q (w 0xf5420c87af0442 0x298c3a442218792 0x1dcc3de823501e6 0x298a3cac2e9017a) (w 0xba617487c5817a 0xba43a487731115 0xdc43de42e9817a 0xba63ca82e886e3)) (q (w 0x2f623cac0f311a1 0xf7c2e582050046 0x209408e8aa50ef2 0x2d34344864d10e6) (w 0x15c42d686990d36 0xec49082f70ae6 0x3dc56886930f52 0x1e843de886901ce))) (q (q (w 0xb743db80bd0f5e 0xba43d985150f5a 0x2f4492875d08b6 0xb7405e879505ba) (w 0x8162268a0c8047 0x1ef457d83f10545 0x17fc2708395065e 0xa8e25c8595082e)) (q (w 0xa8c3d6866b0f4d 0x1a2440d87b30a2a 0x544506863f087a 0x8143d481130f6e) (w 0xba416e80230e92 0x116c5064205817a 0x8c3a482050eba 0x1ef2011c2dd017a))))))) (q (q (q (q (q (q (w 0xb743e242058202 0x1a6c3a5888a8547 0x8c15182f70e92 0x31b2011c0bd05ba) (w 0x424151c8831686 0x10542ca837304f6 0x8c35d87a70792 0x317c3d342e985ba)) (q (w 0x15cc2e3843d1136 0x1edc40d868905d2 0x1d243de88451046 0x1e94226893085d3) (w 0x2c7c412887305d2 0x17fc2d2432f914a 0x16542d2c7b3072b 0x1a6c4528b1f0f7a))) (q (q (w 0x1eca3a5c41905ee 0x67424584e50c12 0x25dc11a8807087a 0x211420c874b0f6e) (w 0x1eda11ac2f70d32 0x1e9c34187b30c96 0x2c7c3de8699046a 0xb7417b869b114a)) (q (w 0x2cb42bf85a4846b 0x1edc2b985c7087a 0x1a6434486830d76 0xb7417b869b104a) (w 0x169411087a68b4b 0x1ef411a87a510ba 0xbdc34d88a5163e 0x1a6c19787a905ba)))) (q (q (q (w 0xb743a482f70d32 0x21e0cf80868443 0x2724636847705e9 0x8c429b8116846b) (w 0xbcc63c80bf0cee 0x13fc34c863f0de6 0x67c3ae877505ba 0x10cc0e9806b12ae)) (q (w 0x1e8408d85a304fa 0x1eb427687b50652 0x129c1a6427d8a2a 0x7543ad861b0942) (w 0x2fcc117836b0cb2 0x35c062868b0d1e 0x1c9c16e81270d6e 0x1dd43a0875d0ec6))) (q (q (w 0x14640d0819d0f56 0x1eb43d787a10c7a 0x1e7c43482410a2a 0x1862179cad10542) (w 0xed443342f582da 0x12e43ee8c6d065f 0x15645b785ec86d7 0xd342d586e08943)) (q (w 0x19e430d8561094f 0x1a2c35387010c6e 0x1eac42684ed174a 0x3243cf85190482) (w 0x185420d834701ba 0x1ebc3d0893b0e92 0x1e9422685150f5a 0x43419684a689ff))))) (q (q (q (q (w 0x2e9432086a70e02 0x34c22687f109da 0x1e7c3d580a1109a 0x1ebc3d088950a32) (w 0x1d2422685150f5a 0x1e9427f87bd178e 0x2c140de40a18bfa 0x21cc4078c53156e)) (q (w 0x19043738218894f 0x213427687f1094e 0x14543d687af0f42 0x1ef45e38749089a) (w 0x17f41ac87a509fe 0x19fc2664219867e 0xbdc1a482fc894f 0x1b421a4c6a10c4a))) (q (q (w 0x27435a81830e06 0x1abc3788a950d46 0x1a4c191885f0692 0xc2c36d8af9056a) (w 0x22bc3ae85290606 0x10f42208455006e 0xd1c3de8749094e 0x1dd4011879f07fe)) (q (w 0xdcc24587ab017a 0x104c1e485b30a32 0x1ebc3d085fd0432 0xd641a785150f12) (w 0x227c3db409d8b1e 0x127421788068433 0xc0e3ba82b585ca 0x2763da809d0f6e)))) (q (q (q (w 0xb74506823904fd 0x1e7c3ff87748693 0x1a74321814287ff 0x124c54541438f4e) (w 0x19242e1888f0de2 0x46c16a84d5001e 0xb4c10b87970f3e 0x11540a182f705fa)) (q (w 0x40457f87490eba 0x1ebc3d080bd1116 0x50e3de83d50f4e 0x2bc216ac7a1117d) (w 0x9343a289a30a32 0xb543cf85910536 0xd640a187bd1516 0x1af216ac7a70292))) (q (q (w 0x42408d879f0b22 0x206c1e38854885f 0xb5437886e50c92 0x50c2178b1b0f5e) (w 0x14543d687bd06b2 0x1e9c3da837f0f4e 0x1741ff42d5813a 0xfb423f820903e2)) (q (w 0x2e5c4a7857f15de 0x21a40d98373187e 0x145416a87490842 0xd6404e81430f7a) (w 0xba43ba42d58f6a 0x8240f8805d0f3e 0x15fc57783ed08fe 0xdcc61f8b97129e)))))) (q (q (q (q (q (w 0x1d2421088690366 0x2740a187bd0a2a 0x209434c87b506b2 0x208202ec2d50d36) (w 0x2c6c0a9832517ce 0x206c321805d085e 0x50c16a86990d3a 0x1ed43d787a10f7a)) (q (w 0x1eb404e87a706b2 0x1cbc263405d8a2a 0xfec38c86b50b8e 0xd643d787a1064a) (w 0x2d420f8cbe70652 0x25ec0a386450052 0x1ad462c872f01a2 0xd643d787a1069a))) (q (q (w 0x200c1d282ba8053 0x2f9c19481f10052 0xf120a3c5150f5a 0x1cbc4bd41f18882) (w 0xd3435a8c590577 0xba6249884a85ab 0xba435a82d5119d 0x1ccc39886490dda)) (q (w 0x1ebc3d08be7028e 0x1eb419481f106b2 0x52c0a941478a2a 0x43c01442d582a2) (w 0x192437282e905aa 0x7c40a386d71036 0xd643d787a10652 0x184a014c5150f5a)))) (q (q (q (w 0x4640878c190032 0x5440aa8a8b0ef2 0x25fc32086e70ca2 0x6622a80cd0c3e) (w 0x15e412182170f91 0x151422082f705fa 0x187c40d869f04c2 0x190431f8647114a)) (q (w 0x124c0ff82ae821f 0x1de40bf8217091a 0x194417b82fd1516 0x187c4bf869b0dce) (w 0x17f4358411988aa 0x8843db81478f3e 0x1eac3ba81f1003a 0xfb4185831b0652))) (q (q (w 0x4643ae80f508fe 0x1eb41ac87af0f42 0xa43a484210a2a 0x66c569898083ff) (w 0x1dd40c480af092e 0xddc01d83290c6a 0x11fc23683ed0d26 0xd3c28a87ad02f6)) (q (w 0xdcc1e683d506a2 0x6263a48421017a 0x8863098c1915b1 0x1a8441286e510a1) (w 0x124c36b86cf1036 0xfc0f8891507f2 0x115406282210662 0xdcc1de81890eba))))) (q (q (q (q (w 0x1e840ff80bd0036 0x14543d683590f5e 0x6e01487490842 0x14c20c4c66f0ee9) (w 0x62417f85ab091a 0x1ebc22a80c501ae 0x1a920c4c5150f5a 0x7c400e83431082)) (q (w 0xc2c18d83290f56 0x6243ae847f07da 0x1e8405e8373077a 0x14543d683590f5e) (w 0x6c01487490842 0x1ed402e87a703fe 0x16443a2401b813a 0x2b9c59581090f3e))) (q (q (w 0x1ef44348775003b 0x1e943da844d077e 0xa604e87a70036 0x19bc47b85ab05fd) (w 0x32406e8775092e 0xd643d780290c2a 0x1ed422685150f5a 0x2743d3801b0f4a)) (q (w 0x1b5c32488ce8053 0x30c17f8c1907f2 0x25b458d886101a6 0xa43a48939085e) (w 0x1eb41ac87af0f42 0x1ed422683bf0a2a 0x2743d3801b0f4a 0x21cc37383568053)))) (q (q (q (w 0x1763d3844d1086 0x172064c0f30f79 0x6c3d28029017a 0x2a2a00dc7b5013a) (w 0x1ef4079875d1142 0x1b9c39888030c2a 0x21cc45d86a11036 0x113442186cb0d82)) (q (w 0x1eb43da87a1077e 0x602014c0bd0a2a 0x1b9c32884d306c2 0x46404ec61f12fe) (w 0x222c07a875d08aa 0x1ebc3d080290f4a 0x862014c0bd0f6a 0x4dc5a18c6d097a))) (q (q (w 0x222c1e4871f16aa 0x113444e40d38f4a 0x31b425f833481bb 0x4dc06e87b71106) (w 0x1ef407b80e70d26 0x106c069844d0c2a 0x1ed401487a70b1e 0x20b2014c0bd0036)) (q (w 0x12fc1cf8b430bfa 0x34e2c7888318da 0x2c84106835b0141 0x11341ea80d30212) (w 0x34c44e87b681a7 0x2f400d87b5089a 0x16ca069c0290e92 0xdc243877b097a)))))))) (q (q (q (q (q (q (q (w 0x2dc09e869301fe 0x1e7c1e484c50a2a 0xc0c3db87750046 0x1ed406987a50036) (w 0xf2418187b70546 0x1ed42c780d30f4a 0x151c3de40b78036 0x29743cf831305a6)) (q (w 0x1e9c08a8023092e 0x27400c40d3817a 0x34c3ba401988aa 0x134c1b08142813b) (w 0x1e8422a80190302 0x1743d287a70f5e 0x1bc4320864d017a 0x114430f40198c92))) (q (q (w 0x1d72069c641021e 0x34c3de81010032 0x14543d687af0f42 0x2f402e87a50f4e) (w 0x544084809c8033 0x247200cc0bd0032 0x1a040c1405d889a 0x31b436583b30d42)) (q (w 0x103c1de83cf07b6 0x14c02c805d0916 0x8940ef8145136e 0xa6c12682d3070e) (w 0x163c05e85150a8e 0x1e9422689390032 0x1dd2029c1090e92 0x1d04029879f0046)))) (q (q (q (w 0x2f43d2844d0f3a 0x1d2400c80b70826 0x14e3da801b0052 0x19042e18a5112f1) (w 0x15c41e0884d074a 0x1e2c590820d02a2 0x2f43d787a100a6 0x2dc20987a5089a)) (q (w 0x1ed401487490032 0xc341d488b880a7 0x104c3d2844d00a6 0xa43a48019016e) (w 0xcfa00cc7b5017a 0x1ed2014c7b50d1a 0x1edc3d280290142 0x113420d877514ee))) (q (q (w 0x88a029c7a50f6a 0x17f414d824d129e 0x170c344834880b3 0x211c424805d8c7e) (w 0x100402c879f1162 0x1e243d787a10212 0x1edc2fe89390b1e 0x14543d6844d14ee)) (q (w 0xb74123805c813b 0x29041a4405d8226 0x1b9c3508691104a 0x91c02e88490de2) (w 0x17622682dd0226 0x27402e86bd0f3d 0x1e8453b87b70142 0x163c28a87ad0f5e))))) (q (q (q (q (w 0x1dd43d2844d1272 0xa43da80530e92 0x1bba014c7a50032 0xc12029c353097a) (w 0x27620987890a32 0x17f410885bd0bd5 0x13141c98789062e 0xbc1ce839b0212)) (q (w 0x12fc1e48819013a 0x29fc0298c6d1696 0xa420986950616 0x145400d80190b1e) (w 0x1ef42fe89dc813b 0x4e43ba879f10e2 0x2d2c0bd809d0e92 0x14540298c6d1496))) (q (q (w 0xf542c7801b098a 0x6401483c90826 0x10f444e87b4813b 0x1edc00c802914fe) (w 0x9443de4029813a 0x28656e8914813b 0x2de28a87ad0652 0x1e9c3da80d3887a)) (q (w 0x2bc206ec48b0052 0x214c1f685890a02 0x21a421088ad006a 0x2c417e40f38f7a) (w 0x1a84324865b0eea 0x1ad41d686d70c66 0x260440983fb069a 0x2dc194832508a2)))) (q (q (q (w 0x3cc3a4842f1636 0x1eb43d787a10f7a 0xc4a058c48b0a2a 0x2de40a81150296) (w 0x406189814b1025 0x28422880b70ee9 0x10843a4832903e2 0x14543d687af0f42)) (q (w 0xbfc08040a18916 0x30406880b788a2 0xd2c58d831310c2 0x14543d687af0f42) (w 0x13b444641018916 0x7f444781a90b5a 0x198c070824504be 0x2b52087c34d0c72))) (q (q (w 0x23ec3cf81198542 0x43c00b80250d26 0x14543d687af0f42 0xe2413040258e92) (w 0x85c012810f8a8a 0x1a8431282f705fa 0x115422886d70d9e 0x1e8458d886107ee)) (q (w 0x85c08740258f5e 0x19f2087c2f705fa 0x1ebc3d0810f15c2 0x122c3d385150f5a) (w 0x1a62087c3e7077a 0xef428a87ad15c2 0x110447b414387ce 0x50c08741458b56)))))) (q (q (q (q (q (w 0x43e24581450f4e 0x43c228867f06b9 0x114456c410f8916 0x1e7a0a1c5150f5a) (w 0x5c34981191906 0xd340c4863901c2 0x51408780af0286 0x122c3d787a1004a)) (q (w 0xdf42c4857f07aa 0xef41e681010e92 0xf2c63687a707ce 0x37405880a107ce) (w 0x1e9c00c801b0f6a 0x7f4522401b8052 0x1b6448e8a150e7a 0x18541df8ae7024a))) (q (q (w 0x1e843ba8025889a 0x1d32050c48b0f5e 0x760c6801d1656 0x113405087bd0eea) (w 0x1ed400d87a5077e 0x6e01487a70032 0x1ef41df844d0039 0x125c06980f2803b)) (q (w 0x1f5200ec01d0f4a 0x28624b890f0662 0x1e7c5d980590f6d 0x10bc0508455007a) (w 0x1e843de801d0e92 0x7628a87ad0f12 0x1eb43d787a1016d 0x34406081450a2a)))) (q (q (q (w 0x2b742fd403d8626 0xf624b8115007a 0x14543d683290cdd 0x21c40a340598eea) (w 0xf43a4805908aa 0x941c187a50f6e 0x1e843ba8497003a 0xa43d3801b0f5e)) (q (w 0x11c200cc7b50032 0x151200dc41f01f2 0x1ccc498401d819a 0x194c0c040258d96) (w 0x1ef201ec45b004a 0xa9c3de40598382 0x2c613887bc8143 0x1ef205bc8050f79))) (q (q (w 0xa6c3de40d384de 0x38607d87bc81bb 0x1ef207dc2730f79 0x3f43de410184ea) (w 0x3ae07587bc81fb 0x1ef2073c0e70f79 0x3dc3de40ef81de 0x43e13487bc81ef)) (q (w 0x1ef2081c1030f79 0xa643de4119838e 0x51e12687bc8287 0x73a0a5c2c30f79) (w 0x9ac3de418384b6 0x63616587bc8313 0x1ef20d4c2c90f79 0x25543de41c18d92))))) (q (q (q (q (w 0x73e48987bc838f 0x1ef20efc2c10f79 0x8243de41f1929e 0x7fe47987bc83fb) (w 0x1ef2104c2250f79 0x15443de420d90de 0x85e54187bc8423 0x1ef210cca6f0f79)) (q (w 0x89c3de4221945e 0x89e57f87bc844b 0x1ef2121ca790f79 0x2da43de4247965a) (w 0x9465e387bc849b 0x1ef2134c61d0f79 0x5e43de426b9136 0x9be5fb87bc82f3))) (q (q (w 0x7d2138c9490f79 0x1c6c3de41f584b6 0x9d651b87bc84e7 0x1ef2127c24f0f79) (w 0x2e43de42999916 0xa6e39187bc8173 0x1ef2151c5550f79 0x17843de42a78a06)) (q (w 0xb0612d83d2855f 0x1ef2161c8950f79 0x96c34b42c9971e 0xb5612d84ce8597) (w 0x1ef2174cc3f0f79 0x96c3d842ff9132 0xc1641987bc8607 0x1ef2082c25b0209)))) (q (q (q (w 0xe1c3de425b8e8a 0x8f611e87bc8617 0x1ef2016c02d0f79 0x21b43de431790f6) (w 0xd601a87bc8637 0x1ef2107c20f0f79 0x1f5c3ec4331872a 0xcfe20c8052866b)) (q (w 0x321a4c127169d 0x16a42ef88070716 0x19740b5860c801b 0x5de21b8176869f) (w 0x17221a8c59514b5 0x2da1abca2d11aa 0x15c429840b78286 0x206c084825c86b7))) (q (q (w 0xb743b6425d908a 0x10e02187fc86c3 0x45a1bfc5a91845 0x12f42f541178402) (w 0x2ed2100c5950b76 0x2ff21c3c127092e 0xe262a1852f16c2 0x942078c03101e1)) (q (w 0x4e418d438b8c12 0x1604058431b8f86 0x229443982e28727 0x272410d84ea85c7) (w 0x2a342b986c4872b 0xe4c3c9439d85be 0x147c3d343938142 0x147c3ed439f8fb6))))))) (q (q (q (q (q (q (w 0xf1604e80d28783 0x187a1e3c0c902cd 0xf2c00443d388aa 0x17c14a4009879a) (w 0x16d42f2896a80bf 0xf2e00c87b2852b 0x12ac22f43db8f52 0x180459b43f78946)) (q (w 0xfee4998b6287f3 0x7de1d887dd03ed 0xe0c06e8393027d 0x29b43968b43000a) (w 0x1dd42c783c913da 0x180c1aa85191802 0x89a002c7b30826 0x163ba80050706))) (q (q (w 0x1c7c34982cb15d9 0x2d242978717044e 0x1ecc20983c90a2a 0x4fe0fb87b681bb) (w 0x1606e87a9000a 0x10f43cf8a19176d 0x2d0c1f28109027a 0x13143e684c30642)) (q (w 0x145aa848b0006 0xb942ed83c90b1e 0x180c1aa85190eea 0xb5206ec7b30826) (w 0x8d4087815d030a 0x29b406e87a90712 0x180c600851906aa 0x2c3d984130792)))) (q (q (q (w 0x1609f80050006 0xaac1688023041d 0xafc3cf87750416 0x1684142847502b6) (w 0x1eec40683e10a1e 0x1c3c46485ff0e0e 0x1e243db852d0972 0x1ed42c784130792)) (q (w 0x1ecc00280290f52 0x1ed43c287748017 0x1e24406843d0016 0x1cd2011c0050f66) (w 0x122c3ba802985ca 0x2c00287b50046 0x2e07080f2800b 0xeec19489570689))) (q (q (w 0x45430484e10746 0x143d385150f5a 0x8e3ba87b3083a 0x2c1a4875f0f3d) (w 0x143d380230e92 0x1e7a005c7750f66 0x1e9c19882a10692 0x1074464858d000a)) (q (w 0x107431e40238f66 0x1e9c5d987b70bfe 0x11cc3da87b3000a 0x1e7a06ec7750016) (w 0x1eac206827d060a 0x1d2408a80dd0a32 0x1d745d987b70046 0x2c23984750f6a))))) (q (q (q (q (w 0x14543d6841d0eea 0x2e00287a70f66 0x4e00280130f4d 0x2c3d487b30032) (w 0x4e00987b28017 0x4aa011c5190f65 0x20fc58f825f0ee2 0x754348862511c2)) (q (w 0x201c476873f0e76 0x1ebc3db801f0b52 0x122c00287a707aa 0x1ecc28a87ad0016) (w 0x1e7c12080130f6a 0x524358847905e6 0x10743da80050f4e 0x1ecc00980190f52))) (q (q (w 0x122c62487b681bb 0x143d3879f0016 0x4c3da80dd0e92 0xed413e851681e7) (w 0x176c25d84b518da 0x143d3879f01e6 0x643d4841d0016 0x1d243d587b30026)) (q (w 0xedc4ab40f381ba 0x1e8409084330eba 0x1ed424585150f5a 0x3cc20e82c30f56) (w 0x12d463684650bb6 0x1ea43ba81150976 0x2c3d980130032 0x3743a480050f4e)))) (q (q (q (w 0x2c44b87b68017 0x4c3da80050f4e 0x643d486090046 0x6b2002c7b30026) (w 0x149c3ba400b81aa 0x3760d887ac8027 0x1d22079c4190f85 0x35413c410f916a)) (q (w 0x236c1f883388257 0xd0209fc58f082e 0x4fa0adc30d0752 0x1caa09fc51506a6) (w 0x28343cf82c305c6 0x57600287a5019e 0x9443cf80db0ee5 0x1e940ae8749068e))) (q (q (w 0x5763ba82e5000a 0x6b63da880b0e91 0x1cda0d8c3810601 0x11342e58ba509ea) (w 0x12842c941f7904a 0x156464081f88417 0x12f4100843b02ea 0x31b20bac46f079e)) (q (w 0x83e52188a908de 0x12f4636853f0905 0x83c162828105de 0x1e242fe80190fba) (w 0xcb2107c7b30b2a 0x2adc49782278982 0x9442ec8749087a 0x21343d087af031a)))))) (q (q (q (q (q (w 0xf2c30180050f4a 0x1ecc28a87ad09da 0x1bcc37f80230f56 0x8d637d86ed1176) (w 0x2aec1508bcf0f3d 0x1bf413180d50e92 0x13b427d86fb1176 0x8c3d585150f5a)) (q (w 0x1e7a12fc0050f4a 0x150410884c10daa 0x63412882350e92 0x1bb433c89cf04be) (w 0x1bec32486ff1176 0x1ebc27d86fd0de6 0x143d2884d0f42 0x1eac27683cb0c06))) (q (q (w 0x1ecc28a87ad0046 0x434260834c8423 0x1bf437d86490dda 0xea448380fa821b) (w 0x174c512843d0b0a 0x142c29982030bb2 0x1e7c00f895d021a 0x31b40e3874906fa)) (q (w 0x85c0c6825102f2 0x1e9442687a10f5e 0xf2c30185bf000a 0x14543d680230f56) (w 0x6dc10787b70f66 0x27fc2608a2481f7 0x221437387011542 0x13b400287a50f42)))) (q (q (q (w 0x1e3a086c0230f56 0x123c06f81ef1762 0x90429d870b0e1a 0xea44a684c881bf) (w 0x1e7c00f80df0896 0x4343a48abb0542 0x143d287a10f5e 0x14543d686030b7e)) (q (w 0x141c205410d8f6e 0x56e0ad87df0646 0x56c1a6878703c1 0x90455289170c6e) (w 0x106c55d82a10f3e 0x143d287a10f5e 0x14543d684ed0b1e 0xf720adc0230f56))) (q (q (w 0x56c3a480d5044e 0x22ec3768679139e 0x1bec34886250dfe 0x43428586fd0de6) (w 0x84407d81bb0372 0x1e9442687a10f5e 0x13b41e58603000a 0x14543d680230f56)) (q (w 0x43610787b70f66 0x1e7c00f84c101bd 0x22143a48abb0542 0x142c63b820301f6) (w 0x1a9c355880f0dd6 0x145430187ad021a 0x1edc1e585bf0f66 0x1e943d087af041e))))) (q (q (q (q (w 0x8c3d58005109a 0x10f423d81ac803f 0x12dc4e48769033a 0x182409f841718da) (w 0x7c3d480050f4a 0x12a06fc3590f66 0x255c3cf83ab116a 0x21c3a482c30e82)) (q (w 0x1ecc304838b082e 0x1eac002884d01be 0x37e00f87a90046 0xb0c3cf838b021d) (w 0x7c3d48609082e 0x74c1d3888e81f7 0x3ec458881f0096 0x203c519850b0a6e))) (q (q (w 0x1ed4169872b10e6 0x1e843d7836b0f76 0x1eac002884d0f4a 0x255c09f80df0046) (w 0x21c3a0838b0e92 0x182420b82c30f3e 0x9ea025c01f0f52 0x21cc34480b3118e)) (q (w 0x190431f81d303aa 0x31b2059cb63103e 0x4fc30489c91396 0x37e00f87a9082e) (w 0x143d288851199 0x2ca07dc0230f56 0x12c3cf87250226 0x1d244ab80fb0586)))) (q (q (q (w 0x1d043ba80df033a 0x1ebc3048417010e 0x1442687a50f42 0x7c3d480230f56) (w 0x6342ec401f8f66 0x7c06e404b8c0e 0x30c39785b0803f 0x1fe41ec83430cf2)) (q (w 0x1b4c43986ab0e0a 0x13b41df80f10d9e 0x19cc63540878652 0x12941f4834d0cd2) (w 0x1e43db85a9093e 0xfd45f88b0b0f3e 0xca43a48087163a 0x1e843d7884d0632))) (q (q (w 0x1eb427683bf01e2 0x143d287b30a2a 0x8c3d5801f0f4e 0x1400f875307b6) (w 0xefc067862a803f 0x1eda03cc0f108b6 0x159c4d880a11192 0xf6c3d98423077e)) (q (w 0x143d280f10062 0x1e43a4801f0eba 0x7c3ae80050f4a 0x2b440e487b6810f) (w 0x1d2404380db0142 0xefc01187ab00f2 0x116c01883db0f66 0x1d7400287a501e2))))))))) (q (q (q (q (q (q (q (q (w 0x36c1644079803e 0x1d7400287a5035e 0x182421c4087803e 0x1ecc03c879f0b22) (w 0x143d2803107b6 0x1d241a5896c8143 0x1e43cf80870142 0xefc01883db0f66)) (q (w 0x143d280f108b6 0x4a03cc01f0eba 0x21ac59c40138916 0x22ec1ef85790ae2) (w 0x18bc1fe408792fe 0xf403580691266 0x1d243cf87671642 0xd5c043838b0586))) (q (q (w 0x1d743d287a10f6a 0x213428a87ad003e 0x105c01187ab000a 0x21e30480790f4e) (w 0x21c1b5815d0f6d 0x4fc20b801f0eba 0x21e30480790f4e 0x142c33c8a2705f9)) (q (w 0x203c37f86ab0d3e 0x190431f86450c8e 0x1e7a050c4ed02aa 0x4c17282c314c6) (w 0x255c1dd84e10eea 0x1eac42687a10142 0x1164223843d0046 0x1ed41b587b70c12)))) (q (q (q (w 0x143d2808708b6 0x4fc20b801f0eba 0x14543d680790f4e 0x9443b9879e8027) (w 0x1e43d386091592 0x28400987488143 0x116c3da836b0f6e 0x1d7400287a5010e)) (q (w 0x1e9c09f8417003e 0x36c128401380f2 0x18240098087835e 0x7c3ae80050f4a) (w 0x1e92009c0790f4e 0x7c3ae8005010e 0x1dd203cc0790f4e 0x2eec1018a251406))) (q (q (w 0xea437c86e70a16 0x2c5445c86c710e6 0x16fc30187f100f2 0x4c3d48019089e) (w 0x143d287a1109a 0x1eb4276801f0eba 0x1ecc01187ab0a2a 0x4e23b88a6800b)) (q (w 0x1aca00ccaf70fb5 0x9243f3401f8966 0x1e628f88008047 0x17542c182470ead) (w 0x21e28f807908e6 0x13e40db87f70441 0x234a050c27b0aee 0x296437e40b385be))))) (q (q (q (q (w 0xb7c05980a105be 0x1f6c08d87e90ffa 0x11cc58888cb0a66 0x147c40080870a3e) (w 0x1ff40ac8782810f 0x21e30380868143 0x1e0c059c2a50be9 0x3763ff80c380f2)) (q (w 0x37e3a880b30ead 0x15743c182cf0fdd 0x206c3448809058e 0x19ac252824a81f7) (w 0x1ff416f8837073a 0x1e640ff821301f6 0x206c344811b0166 0x20ac05f871500f2))) (q (q (w 0x1a6434e80490c86 0x1d92024cb7501ba 0x1ffa05fc76f0166 0x37a06ec2dd1166) (w 0x21c0c680bf0092 0x1a422c832c8093 0x22ec0aa87a3189e 0x1bec32486ff125a)) (q (w 0xc4427686fd0de6 0x1241e04087819e 0x38429587fc8093 0xb3c19a80b3083e) (w 0x1ffc34c86891036 0x12400380c302b2 0x1aca018c3c10062 0x28423988090e9e)))) (q (q (q (w 0x1e0a024c60706aa 0x12420f87570bba 0x1e401883c10a3e 0x12627e85d68063) (w 0x12018c0310009 0x2540cb40798a3e 0x27405840958956 0x39c1e2409d81ce)) (q (w 0x2ce09c82708143 0x2fe18883ad1171 0x30e09981370fa5 0x242067c58501a5) (w 0x125c56c40918cb6 0x37e2db87d881a7 0x4a038c0710009 0x18045b540138c0e))) (q (q (w 0x4361af814481f7 0x1aca087c0790fa5 0x1604143411b80f2 0x4de1c280f08267) (w 0x14a09fc0ff08d9 0x11ec02540538b2a 0x51654380f08097 0x8f20acc3d106f5)) (q (w 0x165419f415b8286 0x5e6291853882bb 0x29420c7c18f01e1 0x17045c541ad8a46) (w 0x427684db0a16 0xf0c2788023000a 0x2fc4367880f18ee 0x618880f1077e)))))) (q (q (q (q (q (w 0x12011c2370009 0x16400241af8386 0x6ee28d800480b3 0x120e1c29f0009) (w 0x8cc00241c78476 0x1de03b80048393 0x1203ac0750009 0x1bc002407380e6)) (q (w 0x46608c800480df 0x120f0c29d0009 0x79400241bf837e 0x78e0f1800483cb) (w 0x120ecc1d90009 0x71400241dd83ba 0x7a60f48004838b 0x120edc1db0009))) (q (q (w 0x7ac00241ef854a 0x7ae2208936800b 0x50e0a3814305d1 0x2040e3819f13cd) (w 0x8460ed810e841f 0x84e3b7877f1389 0x7e210bc49d168d 0x172a110c0230392)) (q (w 0x2e040874227889a 0x78403a807103ca 0x116c188835683cb 0x1f6c194885a8467) (w 0x7e25b801e846b 0xfaa11bc5f90cad 0x8ee1e4831d01fe 0x13e056804f0151)))) (q (q (q (w 0x307c0b28135021d 0xb4c2c386868153 0x1444084828b0522 0x211440d859b03ba) (w 0x8f6038810e815b 0x592072c0e5021d 0x2b94072424780ee 0x39609c816502c2)) (q (w 0xc5a0b9c17304ad 0x1d463142498232 0x9461dc80a68497 0x2a212bcaeb15f1) (w 0xe645c640a99852 0x3dc08c810084bf 0x95e1e4825684c7 0x156028805515f1))) (q (q (w 0x7e2138c07502cd 0x1b0c129828b03b2 0x4c408742798e3a 0x2740874135826a) (w 0x276038807503d2 0x269429b81b909f1 0xe4428941b98a6e 0x7fc1b784a083d3)) (q (w 0x16d429f8bbf0ba2 0xd44216840684f7 0x19e4580427d8672 0xa16276850b18ee) (w 0x97e4d5825f1825 0xa1e23b84670235 0x88a0adc15b0635 0x8842b6429d97b6))))) (q (q (q (q (w 0xa861d78488853f 0x165425c852d16f9 0x7342f8839b054b 0xaae25c83c90822) (w 0x272438485990235 0x1d408742bf8822 0x1640e0407180e2 0x76c09e830a8587)) (q (w 0x6a4161413d837e 0x2ae420241a9837e 0x17bc2f8858316ce 0x273c14242c38b2a) (w 0xb2e1d2830e8593 0x46a167c1e11861 0x20ec08d42d1865e 0x10640ae82a1033a))) (q (q (w 0x1e4216ac4b90c02 0x11bc14e40818102 0x8dc140811b097a 0x2ee211bc5f90fba) (w 0x1c25c859502b6 0xa760ce83c682b7 0x81e14482070009 0x1712171c4bd0235)) (q (w 0xba620c813903c2 0x17e413d82010235 0x12e417442018fba 0x16ec199811a85e7) (w 0x10640ad43018b06 0x1304408867a82b7 0x4e405b43059406 0x1f7413d82e2816f)))) (q (q (q (w 0xb8e2ca85f91402 0xb420bcc36502f1 0x1654300855f084a 0x287c0bc42d18972) (w 0x20942268227174a 0x89e1be888e82f3 0x46a186c06b0ce9 0x1f74114830f88d6)) (q (w 0x2e0a18bc5951012 0x20742ab8253171a 0x24a218cc0070ade 0x1c18c819903b2) (w 0x7a40dd83788633 0x1d3c2f585bd0442 0xf2415282ab0aae 0x16540e68411062e))) (q (q (w 0x29a18dc0070c02 0x68c181808300e6 0x1b0c27382210376 0xafc383831b05d6) (w 0x1b7442f86010556 0x11d42ca81cd0a5a 0xf2414982a50e9e 0x43a041c0070822)) (q (w 0x17dc51d40f981f2 0x10540708372839b 0x6ec0c142ab8792 0x70c0f087568307) (w 0x1a8431285448387 0xbdc31d812a8637 0x4ae3b982df0706 0x1fba18ec9510f05))))))) (q (q (q (q (q (q (w 0xfbc095432d8526 0xe8c16e8c4a8257 0xb14250878305de 0x1acc29f88a90b26) (w 0x16d42fc87dd02ea 0x1f2c09587fd0b2a 0x1fa2095c00700f2 0xcce44283318376)) (q (w 0x22a19ac2f70d36 0x1c03c812b046e 0xe942a588648257 0x202443c43398932) (w 0xcfe00385950452 0x1d0c37183ad11c9 0x1f6419f808a8683 0x1e421e812b0687))) (q (q (w 0x3a419b810e8257 0x113c1a143378792 0x1e4095843d0ede 0x444db8b128257) (w 0x1d5c43887cb0386 0xd0e1f787d91806 0x1d5c1a2c0f51061 0x1f641e4876f07de)) (q (w 0x1e0c0898b4c868f 0x11541a387cb0482 0x10f409587fb089a 0x2342b5869e8697) (w 0x1c16986c305ee 0x17942f4829e811b 0x2e0a175c00705d6 0x9540f1c28f03c6)))) (q (q (q (w 0x149445543538b2a 0x21dc40843579246 0x30430986b5148a 0x7e446181fb06ae) (w 0x16bc04d823f04a6 0xec03781db014e 0x71c1758353021e 0xdb41bb87e90682)) (q (w 0x1fd451d81cd06ea 0x12f443c848b0fa2 0x2082037c007097e 0x191c37681551022) (w 0x98445586850216 0x43c0ed85af047e 0x2f41f180ed011a 0x21e4200823b00de))) (q (q (w 0x1e0c3e887f50916 0x2364628a5c80df 0x23408582bb0e05 0x190c37688110d6a) (w 0x23617b869d0d3e 0x9f418c837d029d 0x159400240ed86a2 0x17bc51082830266)) (q (w 0x1aca099c5950b16 0x169c2dd81b9044e 0x13b407684030266 0x1fa4184802f0072) (w 0x3fc18f823b1476 0xf243e887f50006 0x158c51040038fde 0x3b403081990bde))))) (q (q (q (q (w 0xb5c00189ad06a2 0x1bc04682d305c2 0x1f443fa84c50f06 0x1dbc3ec844108a2) (w 0x11541a381490b2a 0x10f409587fb089a 0x29c1a040038696 0x414110837706da)) (q (w 0x217c02a805f04a6 0x4fc4d68af904ae 0x16542458879097e 0xbe00380530292) (w 0xb4c017803714ad 0xd2c3c18003011a 0x110422887d10fea 0xd1c3ec83c90ede))) (q (q (w 0x1fec22684550ffa 0xe149843d0256 0xa017c59d03c5 0xafa001c07900da) (w 0x2f7c1c48607030a 0x294c1b383f68073 0x1fd43c182e5056e 0xe43fd85a90fa2)) (q (w 0xc3f187d902f6 0xc04599405f80f2 0x3ec30082a5076a 0x17c3fe84b90e9e) (w 0x1f6420883c9087a 0x17e00180790fc6 0x71c00f894516ed 0x2c3a180cb033e)))) (q (q (q (w 0x1d84030c75701aa 0x1d5c0dd87e90622 0x1e402f80030fc6 0x80c44281ac80df) (w 0x12ac34d88a504ce 0x1e0c02182b717aa 0x176c3ab80d50fa2 0x1fec02f8457088a)) (q (w 0x1902037c07900de 0x20d43a1800b0666 0x1bc3fe84b90eae 0xc3f1843d00be) (w 0xf241a2400b80f2 0x7a02fc14907de 0x181c1ca84e5076a 0x12e401487fc80df))) (q (q (w 0x2e7a014c7830916 0x216452980470956 0x9043b988d90e22 0xb941e780f30f96) (w 0xed43fe86b30b52 0x13942718601075e 0x1f6403787fb0052 0x67420c87d100be)) (q (w 0xc3f1800b0f06 0x392005c079087a 0x4e401581490386 0xb02023c1490386) (w 0x12e4021405f9342 0x1dbc3ab80cd0916 0x14743a3811a81cb 0x532076c607065e)))))) (q (q (q (q (q (w 0x2f54204869d0212 0x1dc43e587830b3a 0x3943ab80cd0fea 0x1f641e480030fc6) (w 0x1e4005876f08b6 0x248c523834c81e7 0x1e0c02182e50956 0x1ff4079806900ce)) (q (w 0x112422e87d90106 0x1fd407687fb08b6 0x1dbc3ab80cd0fa2 0xc3f1800b01ca) (w 0x2f52021c43d00f2 0xcd2079c3330d36 0x3cc3fe804105a6 0x1f6422d87fb0f06))) (q (q (w 0x1dbc3ab80430822 0x1e400187e30016 0x16e412c829e8083 0x2f7c2978ac7066e) (w 0x136425b86070fb2 0x3b400f853f00de 0x10fa021c0070832 0x9643e5856d0456)) (q (w 0x14fc60a8293005e 0x42409c833c805f 0x7d402f8043005e 0x13643c1801305ca) (w 0x1bc30384b7003e 0x176c20c876f01da 0x10e0d08246805f 0x104005843d005d)))) (q (q (q (w 0x3ce00180790fc6 0x1142f1838d0655 0x1a6432a8845032e 0xbdc06280d702fa) (w 0x122c3c182e504da 0x117402081490fea 0x2c3b780f30ff6 0x1dc43e5404580f2)) (q (w 0x1043fa804509ce 0x3cc3fd845b0fb2 0x2e03c800b0ede 0xed408d80a500a5) (w 0x1ff4022c0fb0e9e 0x1f8c02084190016 0xe21e800300f2 0x2e3a186e30aa5))) (q (q (w 0x30a020c4ab111d 0xeb44ad407580ea 0x1e0a052c7430dc6 0x3ce3ab876f06c2) (w 0x3ee3ee82a9067d 0xbdc266830718b9 0x229434f86f1003a 0x7632086470c92)) (q (w 0x4bc12280b510ad 0x5440aa803f00d2 0x760668383003a 0x1fec266848b062d) (w 0x190432483d30de2 0x13ba05ac0070006 0x3fe26683070596 0x1a8418d852505ed))))) (q (q (q (q (w 0x42c30d80ff0de2 0x55401f80690f06 0x743fe80b502a2 0x1f443fa800307de) (w 0x122c3bb403f819a 0x7426683350ffa 0x1f443fa800307de 0x1f6449d87fb0ed6)) (q (w 0x1d5c3b780f3007e 0x85c3c1401d8fc6 0x120419f403f8006 0x13340d884d2816b) (w 0x1924412869f0de2 0x232079c6410c8e 0x1d643c182dd0922 0x1f443fa8003099a))) (q (q (w 0x2a6205ac0b50ff6 0x1ff405a86f10d42 0x82a01fc7e3007e 0x1acc29f88a90772) (w 0x17e43ee85b502ea 0x1fec18e87fd0b2a 0x1f6406a893b014a 0x1c3f18003007e)) (q (w 0x29603687e2807f 0xbdc26681910f05 0x187c0a8869b0dce 0x2d600187d101e6) (w 0x23435a8191119d 0x13343ac82cb03d6 0x14940a9408d81e6 0xbf452082e1061a)))) (q (q (q (w 0x1b9c350882505ee 0x3043c1808d0de2 0x1fec07980b501a2 0xc05287fd046e) (w 0x1f2c3f187d10fea 0x1d5c00e8007007e 0xfe00381f8803b 0x77a046c0070b25)) (q (w 0x1c36140a5800e 0x30600381fe816b 0x1d52068c0070485 0x1c13940f3800e) (w 0x416003829a81ff 0x52085c0070501 0x1c1144015800e 0x4be00382228257))) (q (q (w 0x9ea099c0070529 0x1c11b413f800e 0x53e0038206829b 0x5d20a9c007053d) (w 0x1c13c4155800e 0x5f6003820082eb 0x1022003c00705c5 0x1044297830301ca)) (q (w 0x39600e87d90792 0x1e0a0c2c6210fb1 0x65e00181918f0a 0x6663fe84b90105) (w 0x1fca0cbc01d032e 0x14bc5fe84730afa 0x39600e87d901ca 0x18bc3f783fd1459)))))))) (q (q (q (q (q (q (w 0x604122872f0526 0x1be4034806b1672 0x1b1c3e786250ca6 0x1f443d183110d96) (w 0x1fea034c757019a 0x1a43ec80e5032e 0xc3b781bb0fd2 0xc443e0806080d3)) (q (w 0xc01c87d901aa 0x1ff201cc01d0eae 0x11d402280618322 0x61400e80030822) (w 0x6ec3f480390ff6 0x763ab800300d2 0x90406280d70259 0x1a640ea86890ee6))) (q (q (w 0xe0c16f8abf11b2 0x1f441f780fb0ffa 0x1dbc120801d0292 0x16b45d58bd88073) (w 0x4740e9869b01ae 0x1ffc43a89210246 0x1e0c16e8b4d11ae 0x9043e887f50006)) (q (w 0x11401c87fa808b 0x2c5419840398ede 0xc1f986851176 0x1dbc01c87d901b6) (w 0x11cc01787fc8073 0x11600e841905a2 0x1143fd87710331 0x1e0a034c76f0fea)))) (q (q (q (w 0x12dc5ee874303da 0x1ff4017821b06fa 0x1fd4001860705a2 0x7420c876f0fa2) (w 0xf7c1888330818b 0x180415082a5077a 0x1fec3b887fd0972 0x194445d8aa5018a)) (q (w 0xfcc33e86850d12 0xc03487d901b6 0x1064120876f0fea 0x743f780390fc6) (w 0x8c04482508073 0x7841678175034e 0x1b43fe88790272 0x139c57c805500b6))) (q (q (w 0x5241f78c030022 0xe43e581390b3a 0x12b2008c7e3003a 0xda4512805b874a) (w 0x5fc0c08a2d02de 0x1b1c32986ab0df2 0x1fa458a83110d96 0x1f442df87830376)) (q (w 0x7840ba81fb0fc6 0x10d431340698272 0x194c03f817f0c5a 0xea41d283ad0042) (w 0xf43118adf004a 0x7ec03487fb10fa 0x1f443fa81e102ea 0x22c3ec80db0fde))))) (q (q (q (q (w 0x1f2c09c87e30022 0xc00e876f0072 0x13b445e850a8023 0x276c2e987e90a66) (w 0xc8c0e8828f00be 0x2ea417485830b12 0xbc10d84b71686 0xb4402287fd0fb2)) (q (w 0x4e42ce87ef0c0e 0x1f2c0f080110832 0x182010c01d0072 0x7409c80030e0e) (w 0xb940b6837e804b 0x60403d807d0f06 0x1ca4329884502fe 0x1f4400189eb0e66))) (q (q (w 0x1dbc3ec80db0e86 0xbcc1508b8c805f 0x1ff425c86011772 0x843fd8025005e) (w 0x4e43f781e10086 0x4420c80390f96 0x139a008c293003a 0xd0c3e581b310f2)) (q (w 0x5243ec80f510e2 0x1654008817b003a 0x1bfc35482c88043 0x1b943748873101e) (w 0xe8c24584cb0dce 0x23416284a105de 0xd64454853f0622 0x55429e86b30fd2)))) (q (q (q (w 0x1f742fc814d14be 0x16543e887fb0b6a 0x2eac0fb8178804b 0xbdc47f869b03a6) (w 0xe3a017c24105ba 0x24c2a783270936 0x1f7c4978179035a 0x1b942b885ab10e6)) (q (w 0x2f2c47c88270dce 0xe5c3594039875a 0x28c0428b77095e 0xe43a180770336) (w 0x7840ba81fb0046 0x9401787cb0272 0x443e880030f06 0x10543ec808b0fde))) (q (q (w 0x843c1403d803a 0x1d0a010c08b007a 0x5d40cd81fb0072 0x1f2c09c81e1008e) (w 0x1e0c0108025005e 0x4400e87d10006 0x1f8c01e808b0fde 0x9620c8b708043)) (q (w 0x25da017c47b00dd 0x1fec02387cb0006 0x7420c819d005e 0x20c16a40038022) (w 0x1fec01480030ffa 0x840ce8419005e 0x1e4149801d0022 0x465d987828007)))))) (q (q (q (q (w 0xc4a00ec3490f05 0x1814192834d0ad2 0x18fc2bc8c428043 0x1f6c08a8c791156) (w 0x87c04c40298006 0xe842188193032a 0x1f44192898906ba 0x82017c4970fea)) (q (w 0x18c40178b1b06ba 0x1ac308865b0dca 0x30ec0e586d71036 0x48440b88150c0a) (w 0xca43c18115092e 0x1f6c3fa87d10fde 0xa4c3ab87e30006 0x42c01887ca8043))) (q (q (w 0x1ff43b788890a7a 0x1e0c08a84a9081a 0x8440084730eae 0x1f6c3fd82930fde) (w 0xb1c213402f8006 0x32c0cf81c716ee 0x1b5c03186e30d42 0x48411a88130ede)) (q (w 0x843ab8783022a 0x1fec14987ef0652 0xbe01780030fb6 0x3343c180290659) (w 0x10a2014c7570ede 0x10cc1984039986a 0x2ecc08a832d0fa2 0xbc00187db0eae)))) (q (q (q (w 0xe601c84e8807b 0xf437183bb033e 0x1e0c5d987fd0c02 0x1d5c00187db0052) (w 0xf6245802f0042 0xcb2021c5bb0d65 0x1e0c08a88130652 0xf43ab80030fb6)) (q (w 0xc00887da807b 0xb1c01c402f805e 0x1804014819f16ee 0xeec0e3802f0ffa) (w 0x8401e80630dc6 0xf5a010c7570006 0x1b4c4c087050752 0x641928329001e))) (w 0x7c7db0fa2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,463926292795531286),(1,1761333),(2,828759099600830600),(3,1148557007630352436),(4,117112150016204),(5,9150233632238901706777),(6,519972560685190730473846523740230540312606),(7,5030567458127392209953473301815318),(8,136347965694039),(9,139103322087612),(10,1148557007093473463),(12,12618689956779578343446),(13,1013427027905290373),(14,136345280766005),(15,1117016417613045964),(16,16644243509),(17,1450157),(18,1013428127551135879),(21,7969822190145161576581),(22,65289853400911828973822004),(24,1139536065151549495),(25,4685936918815998140441),(26,8117540287062052216884),(27,990910679573217413),(31,12483674284),(32,21103644603739337658778825546034151455),(33,1148555910333448396),(36,881489781753644313157145493540),(37,1139540463197593652),(38,124824173590529663033212935),(39,7674638256168252833927),(41,1148544363515281623),(42,9076770979996406718599),(44,11611185204),(45,1477237309136560196),(46,2535563674878206209880941828235289),(47,1144019321397411893),(55,76473708689116732172460192),(56,10268852361),(57,9731907717),(58,1117010915356762249),(59,10268844169),(60,249),(64,53198639728292135961665617),(67,883921228384465493431310065689),(69,139654620520501),(71,108313439338637),(72,589386673684719498422297142695471054200836),(74,86442881931259165720920081),(78,101165338533940),(80,846777895284269108),(82,103915527053364),(84,65289853400928323191906440),(86,124830114099735461374967895),(88,828760198978109492),(89,9076766458802043297844),(90,140200551833772),(91,9076766462650870865972),(92,57732997090154069860974644),(95,3726679202636423659537),(96,139100905914420),(97,1117010915356762244),(100,86321931657268),(101,1139534415682314385),(103,1130506872912248884),(104,7859141735599918260276),(105,3800466178931396591647),(110,391851654179446806),(111,1736788),(112,117108257234996),(113,207993875794555023565875363844),(115,84122639949876),(117,86321663205428),(118,9335065933273747882199),(119,117107988783156),(120,8322211925),(121,9445881522748464226476),(123,84122639835188),(124,959350843269857414),(126,86321663090740),(127,76473819184913245789143092),(128,846777896022474804),(129,117107988668468),(130,6789185535630768283700),(131,4686035992509906731039),(134,208915598680155),(135,9798992004),(139,1603336999258169389),(140,11074052148),(141,14631420108),(148,3910970979345934680080),(149,1148557009710989532),(151,1153061707239055532),(153,9408979010907908071607),(154,100615582834820),(155,572010484829167636),(158,118209782014004),(159,9445881522749001277492),(161,959370087005102132),(162,1585320401457307733),(163,12282388532),(165,139100906020916),(167,57733181584621353059934344),(169,1153052362329948346),(172,8486502191234995904659),(173,9408852905717811847220),(174,9408875429215923265689),(184,9445881522749001294014),(185,7748474770410060284051),(186,1148519072331563158),(187,121508518396059),(190,9408979023553499947060),(193,94569074032693),(196,103914923008052),(197,9224480048822248685746),(198,139100905775156),(199,3800421139084550070301),(212,139100503253044),(213,32038674285319895036256262),(215,11611185285),(218,107),(221,229),(222,107605171299158485925003268),(223,12416639028),(224,846777897297674292),(226,15369347237),(227,1450129),(228,1450159),(231,9334881264244320411700),(235,1648386740299874350),(236,12282355879),(237,12282290311),(238,15503646887),(240,12416639129),(242,1107986123915968649),(243,5192905996368454067186479876407471),(244,1153051260872089776),(247,16711622708),(248,828760199582089268),(254,76169374120717993496444980),(258,117108525670452),(260,9076626847213594787892),(262,1032498819066385770107799896116),(263,1013396237553041541),(264,100616522317956),(265,703224901470980851875917242399),(266,1612345298225864751),(268,1026939476591665204),(274,1139542110049198132),(281,37782916823603375633571860),(284,17614360242809067532637432951517421589),(286,84122438541444),(292,959367336212602932),(293,7969952807728494854277),(294,968358592548855860),(295,9445881522747390451764),(301,9076626847211917049908),(302,1860122995680338007),(303,8486475169635688046739),(305,846777895284154420),(308,959351393092788276),(309,990910129816936500),(311,65289927187891973176582196),(312,7969822190145161560197),(314,9408663727593414115380),(319,1396146123605008409),(322,487343506729533698696953833369639345225794),(323,139103322218702),(325,855785096552431766),(329,231),(331,1860047126156582982),(332,8523220017003157962804),(334,68010047175511386971242548),(336,633901470742785173434417143961),(337,9334881253798960111668),(338,77077507516135194125549774),(339,1139527816062410804),(340,1139547059999383758),(341,968391031631585332),(342,262462330902642123870004674578),(343,1139511871331786804),(344,2064508),(345,15385134030717125566490),(346,69827377766431),(351,1153045214095122592),(353,77380661330763833635692734),(355,1148554259522642124),(358,1010196854899879905402200621122),(364,572013783833829438),(371,7748194942240954539450896461873196),(378,124826092160020063264694301),(381,175926021578769),(383,959370087072161844),(386,122416726221243987983351839),(387,193520556679197),(388,15436906723),(389,7932928714642998607924),(391,1139532216055480524),(400,125358017388676),(406,2031718),(408,2031716),(412,572013784035090494),(413,14056914439506230026321),(416,614084758338686718541659095065),(420,47832447229983),(422,15053020595190753755202),(423,88556251396616849887117316),(426,1153060607526371541),(429,563003286044172317),(433,74961813274555189457207316),(440,1013428127953821748),(451,31133566534276586880155679),(452,1139534415213011132),(463,1753174),(508,140202833731774),(509,119996218070701036592570372),(560,1711436586065633325),(561,115759333264102050753159255),(564,9445795929614452129967),(578,1878056576125411364),(583,122408425186410819356295234),(600,2555846082063747991168796903096350),(608,193520556744781),(619,846777896961876020),(623,1139547610023649464),(635,8539156906375245416729863998611478),(644,1612349146651181143),(645,1603340847884836949),(654,9445872500154771898583),(656,153933305790469),(660,125358352932996),(663,1139534415213011077),(664,563017030140936221),(670,140204712960220),(698,9335160511064878801074),(701,1878068121400131634),(719,15237582613719651172374),(755,76472970819351584565772492),(761,1823994134176776196),(774,1751936540138848260),(775,11437553313091718209561),(779,1711436584656273453),(786,3547445),(787,14352044320389790793794),(788,3800466176182147399711),(794,25388475337673277540712452),(801,3449113),(804,3547417),(807,572025878327517215),(809,3547421),(813,3547423),(815,3252517),(818,15238019481026521989207),(822,1783483730447679532),(824,1842030525603495980),(828,13209345994085242626116),(829,14942340130748496445506),(836,3383607),(852,3449161),(853,3481929),(854,197367706468360),(860,1116993323170717828),(863,572025878663045151),(866,69827176546359),(870,21475319863),(874,5679337159514763458467752835473433),(879,1860039978256883743),(881,136349105725449),(886,3514721),(890,15385071001765033975876),(891,8523368657785120546951),(892,3481957),(895,3383655),(898,3481959),(905,9408969982263881269300),(912,9335065929974743187604),(917,3407934),(940,193522435891277),(941,389300641935232441916208542080267184160785),(959,1116978479696093205),(960,572025878663102551),(962,69827377725471),(966,572025877857296413),(973,2924897),(974,436899743067701265),(977,12544240884268098887705),(988,3375166),(991,9076798001594171441305),(995,2535563671855448907461402672087084),(1006,140204712845519),(1010,968375087236694163),(1014,572008833413799958),(1023,21475287071),(1024,139104865665236),(1028,140204712829133),(1031,3416421),(1037,3383639),(1042,3416445),(1044,4686036004055785652309),(1046,1153061708313116883),(1047,436899746759081992),(1051,1860056471401062422),(1052,140204712624301),(1054,77380587570808037050065044),(1058,3383679),(1060,871594416375427377095166386201),(1061,193520556818511),(1063,1153060609405583580),(1068,68727664902206),(1072,3579091739247999860758),(1073,4686036005155297280085),(1076,12416393268),(1081,3416405),(1087,314474552710833743065242067006),(1088,4685909894469454905366),(1091,572025877991653407),(1095,262470492037476332793191841836),(1097,136904298913976),(1105,9335025395928627650713),(1108,1153060606586618013),(1112,3959873558),(1120,950360688727212182),(1130,3121509),(1154,4685909891720205819926),(1156,9224480046622017282231),(1162,3579091739247999860806),(1166,53332622934078),(1175,1531279404817883218),(1189,4686035998008270356542),(1206,3394583760612538630164),(1207,176481749901320),(1209,9445881522749001547966),(1211,69827377725495),(1216,3579091736498750930966),(1218,9224480046622218576019),(1225,14093884498192760496183),(1230,27808430103887521675116552),(1232,17047216301),(1238,1117010917370028164),(1242,2941269),(1244,1396149973036507155),(1248,2924825),(1263,9408852906269715513494),(1264,139650796069038),(1268,1612345298226176038),(1275,1720444885033213983),(1277,767600205018338591858888204310),(1278,1585336894333083677),(1279,1585336894333083733),(1288,16644038719),(1289,136347965464671),(1292,13023973324872827199510),(1294,1878069770868924493),(1301,1612345298024915023),(1321,69827176415294),(1322,1116962534965649500),(1323,74961592143371466979074180),(1333,67962582286406772106685809587392741382),(1334,8412688192243149996164),(1336,563000536661000254),(1337,609133602681357536392912240786),(1341,38386973864499874327928857),(1349,1585335794821480477),(1351,4612122897829893218329),(1355,1603350193599430733),(1356,21476868151),(1357,1396146124410314777),(1358,1396161517908647961),(1359,130307430326404),(1360,13209454080476299665487),(1367,21475205137),(1374,193520556818449),(1381,9335065929974743072916),(1406,1612380482732597335),(1409,33249260510085932839911446),(1424,3394583752915957235732),(1425,572025877857493021),(1442,140204712976574),(1452,20871307295),(1457,153933305790481),(1466,67),(1480,9335065929974743187652),(1488,108209708004949294739537926),(1490,1878069770600489028),(1497,69827377684511),(1509,193520556802065),(1514,21475876895),(1519,1139534415213011092),(1520,617046481572593734),(1532,9408852905719624155286),(1534,1139534415213011140),(1537,119311306506264),(1538,1116979029519540358),(1566,15237582618667923464254),(1575,1531279404348096532),(1577,1531292599561445461),(1593,77380661420849020725223623),(1595,1603338098971279396),(1599,1153061709319733421)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2710839 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x2452014c0e901f1 0xaa2017c45506b6 0x16d409585eb0aae 0x42400740398bf2) (w 0x14f463f87e902ea 0x3ca007c5f90bb6 0xaa400a85571072 0xbc3fd85f9001e)) (q (w 0x1fbc194818f0fb2 0x22c01081e10526 0x1e0c1a487cb092e 0xfa007c0030fb6) (w 0x14f463f83091212 0x25cc15480090ab2 0x16d42cb8b4502e2 0x1f6a004c8090bf2))) (q (q (w 0x763e58003003a 0xbe00281d10c51 0x1fa431a831518ed 0x5240db81c504ca) (w 0x2f84017403d8042 0xfd40118579007a 0x1894407881b02ea 0x1b94084811f024a)) (q (w 0x2af44c086f10dce 0xca40f083d5075a 0x125c04582930fde 0x8400e800f0f06) (w 0x2602017c0030fb6 0x57c08486b90102 0x1d0c0cd8077038e 0x1e0c1948497005e)))) (q (q (q (w 0x1f6c14981e10fde 0x1dbc07a801d0006 0x1e0a007c021001e 0xefc14987ef01a6) (w 0x3c3ec80f1089a 0xaa2007c0030fb6 0x2d40998839002a 0x262cb80390012)) (q (w 0x5d40f9817707cd 0x4c19040158ffa 0xa2c5c8805f0376 0x58c01481db1182) (w 0x784054819d0496 0x24436b402f883e 0x42435c8019002e 0x1a6417c822f005e))) (q (q (w 0xb9425487ef187a 0x1f4400487fd0526 0x1e0c00187db0fea 0x6743b781a10e86) (w 0x7420f81e10152 0x26010800f0fc6 0x221c11581830009 0xc3ed87fd1342)) (q (w 0x1e0c010801d03c2 0x6ac2d682f4805f 0x1bfc284850d043a 0x6dc27682650cfa) (w 0x8fc0dd80050fd2 0x5d414881fb0046 0xa2c169802f0b2e 0x1fbc01d81db0652))))) (q (q (q (q (w 0x58c14980bd0052 0xc3ed87f50496 0x6743b7878304ee 0x7420f81e10152) (w 0xa6010800f0fc6 0x1174117865b0eb5 0x12a432788870e7e 0x17ba017c2e513ee)) (q (w 0x1414483f90086 0xb1c0978023035e 0xbc3fe86010b2e 0xa408486b90036) (w 0x1d0c3b780090ff6 0x1f4405481a1033a 0x78400187db0fea 0x1f8c00e8783083e))) (q (q (w 0x223a004c021001e 0x8bc32d80950566 0x1ce4224845d045a 0x193c2d488870e7e) (w 0x1dbc00a82e513ee 0x5843fd8169033a 0x9543a187210176 0x1dc07483cd0262)) (q (w 0x107c3c1800900e2 0xc3ed87f50fa2 0x740f0800f0fc6 0x41c3c140098042) (w 0x243ec80f1077e 0x1f6c14987ef0652 0x6ec1b140158006 0x2f460281db000a)))) (q (q (q (w 0x63c3b7819d02be 0x1ff40ba87830046 0x1f8c14987ef002a 0x8400e81e1001e) (w 0x1f6c00487d9077e 0x4198400f8006 0x3c08482930fde 0xc3ed80090fb2)) (q (w 0x1ff42cb81e48007 0xc0388131002a 0x2002001c021003a 0x1e4001400988e6) (w 0x3e1dc811a8007 0x19ea00ac1d90519 0xc1c4fe848f1096 0x7623e830e8037))) (q (q (w 0xbc2010c4510599 0x1f940b9828f03b2 0xa62ce825507a2 0x1d5a017cb5904fd) (w 0x1b5201cc00310d2 0x18fc424403d93fe 0x10e0898a19106e 0x190c37684c10079)) (q (w 0x2c201ec69d0d3e 0xc08040458006 0x17e0018204808f 0x3ba030c00301cd) (w 0xc07b40638006 0x1b6001810280d3 0x52a038c003028d 0xc0c440778006)))))) (q (q (q (q (q (w 0x1f6001818c80f7 0x73a03fc0030381 0xc05240818006 0x21600181f08107) (w 0x302044c00303f9 0xc104408b8006 0x246001820c811b 0x862049c0030e25)) (q (w 0xc15640958006 0x28e00180e28133 0x342052c0030449 0xc26b40a98006) (w 0x2ee001824c8163 0x9aa060c00304d1 0xc13740c58006 0x34600180fe819b))) (q (q (w 0x93a069c00304e9 0xc14c40d58006 0x2e600180b881af 0xa8a06dc0030209) (w 0xc15740e38006 0x39e001837081cb 0x96a074c00305fd 0xc0de40ef8006)) (q (w 0x3d6001830a81e7 0xa9a016c0030059 0xc07540f78006 0x32600180c881d7) (w 0xd2070c00301c1 0xc07e40358006 0x3ee00181ee81f3 0x28207ec00310d1)))) (q (q (q (w 0xc02540a18006 0x33e00180ce8097 0x6fa07fc0030231 0xc02c41018006) (w 0x2ce00180b280b3 0x4fa04ec0030139 0xc0a141038006 0x41e0018262820b)) (q (w 0x6a2085c0030539 0xc09e41198006 0x47e0018248823b 0x5f2003c003000d) (w 0xc15541218006 0x496001815a8247 0x13da001c003016d 0xb7c089860f03a6))) (q (q (w 0x3e607c810e816f 0x74c11c87c712d9 0x1ce039820e8257 0x582096c0fb09bd) (w 0x3240ce810b00ea 0x3a03ac0fd0832 0x1e02007c0a70766 0xecc0a940a7889a)) (q (w 0x17342e781a70ab6 0x41c0b3808b00ee 0x3841e48a6d005a 0x760dd80c5003a) (w 0xb4083818702cd 0x105407083c914da 0x2952016c1bb018a 0x1de15880c5087a))))) (q (q (q (q (w 0x105403b88a30039 0xe7c01c87570792 0x1fb200ec7d90fc6 0x1f2c3c18113093a) (w 0x43a00ec7e3003a 0x11203bc06300da 0x3ba022c06d01fe 0x1144d6810f00c6)) (q (w 0x16743ec8101023a 0x763ed801d00e2 0x43c031813b01dd 0x1c4080811d008a) (w 0x3f401640638b3a 0x6dc21e8048805b 0x1f40718091019e 0x32024c80f0192))) (q (q (w 0x364398c53143a 0x1caa048c66101e5 0xb7c15a82b10092 0x3f43e587e90622) (w 0x2472024c1bb0eae 0x1274024876f089e 0x743c187cb05be 0x13cc04840498fc6)) (q (w 0x203c24286f50be6 0x1b9c06c80c700ca 0xeb45e580bf105e 0x10a032c311089e) (w 0x10e3fa878305be 0x10c24c803d05ed 0x1f2c5ba82df0fea 0xf600e80490fc6)))) (q (q (q (w 0x11c15e8059007d 0x41c08780610176 0x394040810e8087 0x4744f080428093) (w 0x1d5c059800303c2 0x1fea021c5db0b3a 0x40402487830d7e 0x284c53d4049823a)) (q (w 0x10c024876f1422 0x1f6c00e803d0fc6 0x1b407f8046803b 0x3e201ec0e9021e) (w 0x1e6c3ac404381d6 0x1aac1424049952e 0x1e400e40618dfe 0x211405b800c803b))) (q (q (w 0x1a6c34e85370d12 0xb7c17b88590d32 0x196c535400d8b52 0x2c0c10e81d5069a) (w 0xe1c19c83ad0dae 0x114c48280190652 0x2dd424a83ef0886 0xb7c3b787f509da)) (q (w 0x220400e8783024e 0x3dc1988783024e 0x1f6400e82df0072 0x1b600e82b101e2) (w 0x1b400e84631325 0xcb400e80330662 0x1fbc17282d88067 0x4d404580d70f06))))))) (q (q (q (q (q (q (w 0x1f643e5811f020a 0x125415880f10eae 0x21fa036c033003a 0x12540ec828b05a6) (w 0x304108408181fa 0x2a405c82b90516 0x21409a8081007e 0x3f4070811f020a)) (q (w 0x2642bd403f80e2 0x2bc373854d0a6e 0x218c414894b10c2 0xefc2268137028a) (w 0x1254276803f0fb2 0x1fa43ab87f50b52 0x1b419681bb0f96 0x13a01fc033003a))) (q (q (w 0x43c047800b038e 0x10ac04a83e50652 0x11407b81491182 0x46403883ef1002) (w 0xf2005c1bb0202 0x4040ec81db0116 0xe8c21e800a807b 0xb4c08a89051102)) (q (w 0x12541458783034a 0xf408080f70292 0x2e00e83ef1002 0x199c382803b1741) (w 0xca400d86d30282 0x1b942158019012a 0x13b4005810904ba 0x1fd43e88149092a)))) (q (q (q (w 0x40407b876f0fd2 0x1f2c00e83ef1002 0x71c055400b8376 0x5043a1805700a2) (w 0xe8c2158095157a 0xa4437281a509a2 0x2c3f7859b015a 0x1c408080f7007a)) (q (w 0xfbc3fd87cb1002 0xfc0a48033092a 0x79a005c1bb003a 0xfb42bf8a9f0a52) (w 0x1e0421e842b07ce 0x11402f80a90392 0x404038801d07de 0x29c3ec40198376))) (q (q (w 0x1f2c298876f0032 0x2c2df85a90c16 0x176c019803f0292 0x2e03c801d092a) (w 0x6600586650039 0x6434c8bd50ef9 0x1f8c00585150fc2 0x1e43f4400b8016)) (q (w 0x9408740198376 0x4c08380a10236 0x1064303851d01fa 0x594015823c8027) (w 0x173c1d784688037 0x760458607050e 0x3fc03d80c302c5 0x15b404e80a5000a))))) (q (q (q (q (w 0x3b400f84d90a7e 0x22c0e4801d00de 0x4b407e86070026 0x1600582b10832) (w 0x1f644bb843d0189 0x2c03a876f1646 0x4e00580fd1126 0x1dbc031878d01bd)) (q (w 0x2c03a87830f96 0x2c07e80131126 0x1e43ab4005800a 0x29ca002c39f000a) (w 0x4e0dd83c9012a 0x1f9406881dd0315 0x2c408783d10276 0x1674080811d0232))) (q (q (w 0x3a00ec1bb00e2 0x72404d884f00aa 0x2a7c1bb80770346 0xafc2f383550116) (w 0x14bc5fe8bdf08e6 0xf2420880e70712 0x2d8a007c1bb0c0e 0x1fbc3a1850b1382)) (q (w 0x14cc00f82930196 0x181c03e804b1152 0x313a00fc2b1025a 0x18fc4398689153a) (w 0x7c3bf81510c82 0x524089800f0fb2 0x4b43c182b1025a 0x2c00280190562)))) (q (q (q (w 0x11640438060801f 0x1fbc31f8645088e 0x42414981511642 0x2343b7877f0622) (w 0x18c045807d0fb2 0x1f2c2ce801d0202 0x52400c812d0fa2 0x3c0da800b0562)) (q (w 0x32007c39f000a 0x2dd400c800b098a 0x39c3ec832d000a 0x3600787f50016) (w 0x112429b821d0081 0xbc3628a5308ba 0x343b7897710b2 0x143c181131162))) (q (q (w 0x1fd45ba80190b52 0x3603c82df001e 0x4044d68029021d 0x23200fc11d0086) (w 0x1b8c04182f712de 0x7c07f8073008e 0x40408e8a110086 0x14005859d0bb6)) (q (w 0x1fba002c00d0f96 0x295c37b848b05ce 0x10441f3803700ee 0x1a643ec88450792) (w 0x1174224845b0a6e 0x1e1442c82f7087a 0x1f442d4800b05ca 0x1f2c3c180050ede)))))) (q (q (q (q (q (w 0x1e4006800f0032 0xc444ce4005873e 0x5243ec877f08b6 0xd454f400d8ede) (w 0x181c0048acb107a 0x6ec070841f01fa 0x245d982b08013 0x1d5c1f7800b0f06)) (q (w 0x1400880f08013 0x2600280090fb2 0x454172859f0f71 0x1400487830952) (w 0x1a4138400580f2 0x26066801b0186 0x15d2005c0fb0071 0x40c2f4811b01aa))) (q (q (w 0x48400385f90fba 0x1ff428283090b2a 0x6ec00287db0ff6 0xb7436f87b8800f) (w 0xfbc01887e30f06 0x6ec3e587fb000e 0x3140298486800f 0x3e6018123005a)) (q (w 0x75c29b833b0c2d 0x19dc38a82150462 0x1e0c16e830505f2 0x1c0402d8bcb09a6) (w 0x2e9434d86a70dce 0x3c3ec844d0622 0x16fc5ba8505098a 0x1ff43fa8331000e)))) (q (q (q (w 0x143e587db0eae 0x46c26e8c72801f 0x48c06287bf0126 0x4625c859501c2) (w 0x277c3608323052d 0x152405e815707be 0x16241de882d0112 0x180415082c3054a)) (q (w 0x443ec831108b6 0x10643b7800902ba 0x3c3f180750972 0x2c3fe87570fb6) (w 0xcc400385bf0a0a 0xb6c17d4009800a 0xc9c3568a2a8017 0x1fd421e80210682))) (q (q (w 0x9c32483fa801f 0x2f2c3ce882f0de2 0x2c338866d001e 0x1fd404f83ad155e) (w 0x2a643e5400b8d9a 0x26e40ea80a2801f 0xb7413f81510a42 0x1a2432187830226)) (q (w 0xf5400786990d3a 0x5ec00487cb16ea 0x1f6402e8782801f 0x1f2c3fa8b75001e) (w 0x2a007c009000e 0x235430b400b80d6 0x2c16d8129022e 0x2dd417b82fd0d9a))))) (q (q (q (q (w 0x1f6c3e587f509da 0x1dbc22a80090662 0x12c2005c007001e 0x1bb40868a8b1542) (w 0x1a6c34f86ff104a 0x4a2008c0050d32 0x1f640328087022e 0xbf4366800b05b6)) (q (w 0x1dbc547801105ee 0x13b45ba8049001e 0x1f2c3fa8009000e 0x1044009400b8662) (w 0x12e42ca80090292 0x1ff43ed800b0fc6 0x1ffc3e5400f800a 0x15e4230812a8023))) (q (q (w 0x2a6c13f89fb0cf2 0x1a2437f88250d52 0x4434c869b0d3a 0x13b45ba81131162) (w 0x16543e587f5000e 0xc4400487db0972 0x1804198800f0fb2 0x1400587e30ffa)) (q (w 0x49c06e40078f06 0x1c3e587830652 0x43c0498984800f 0x1c417680148013) (w 0x22005c5970202 0x1fa004c59700ee 0x14405a8059029e 0x240ed8291051a)))) (q (q (q (w 0x40403880450152 0x72004c00b0b2e 0xc44538400f8116 0x49416987e3089a) (w 0x165c3f487570006 0x141418480090fb2 0x1ff4005800f0ff6 0xe0dd8005000e)) (q (w 0x16407f89ad02e9 0x4600287fd0202 0x4e0218083008d 0x180401181e902b1) (w 0x10b429984b917f2 0x5d41e8825f0466 0x1fa44d6810f01ea 0x1dbc00181490efe))) (q (q (w 0x40408e80110026 0x2c3ed800f0ff6 0x1c3fe80090fb2 0x6ec00285050612) (w 0x444033804c802b 0x189c3068097064e 0x5b432e865f0cda 0x84c0bf80f302d6)) (q (w 0x1b1c29a86530df2 0x1e8c11986cb0d82 0x5d40e881fb0622 0x13b43e887f501ea) (w 0x5243bf87830fd2 0x4c3b7845b0006 0x1fec080811d0022 0x1f6400587db001e)))))))) (q (q (q (w 0xc2400387fd0012 0x1400a80170a0a 0xd3c07940198376 0x19c32986f902fe) (w 0x1e8c00686cb0d8e 0x5c00c81090622 0x1dbc3bf845b002a 0xc0a480110026)) (q (w 0x4743c1800f0ff6 0x13b43e881010fb6 0x1ff400487d90016 0x1fa42828309000e) (w 0x24ba001c1bb000a 0x1dbc22d89e9136a 0x5d40e8805901b6 0x1fa408086b901a6))) (q (q (w 0x1f641df80f10016 0x1ff428283090012 0x2bf2006c1bb000a 0x42436080d30dfe) (w 0x1dbc22d8001125e 0x1d5c00681070106 0x3c400587e90202 0x243ec8003077e)) (q (w 0x141418480070ffa 0x2005c1bb000a 0x2c3f48783022a 0x1c3fe80090fb2) (w 0x1400185050612 0x3c832d0376 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h16 h20 h28 h30 h32 h36 h44 h52 h56 h58 h59 h64 h79 h116 h120 h122 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2710839 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1080 21),Z2203,(R u120 Z3298 120)⟩,⟨Z284,(R Z1367 u59 59),Z2374,Z3566⟩,⟨Z504,(R u37 (R u1 Z1677 1) 37),(R u116 Z2583 116),Z3786⟩,⟨(R (R Z697 u16 16) u30 30),(R u37 Z1960 37),(R u121 Z2938 121),(R Z3974 u79 79)⟩⟩,⟨⟨(R u1 Z41 1),(R u85 Z1157 85),Z2265,Z3333⟩,⟨Z359,Z1430,Z2395,Z3619⟩,⟨Z528,(R Z1761 u100 100),(R u116 (R Z2697 u100 100) 116),Z3861⟩,⟨Z821,(R u101 Z1999 101),(R u116 Z3096 116),(R Z4020 u20 20)⟩⟩,⟨⟨(R u1 Z91 1),(R u57 Z1239 57),Z2332,Z3433⟩,⟨Z462,Z1532,(R Z2430 u79 79),Z3707⟩,⟨(R Z560 u79 79),(R (R (R u36 Z1839 36) u44 44) u52 52),(R u120 Z2794 120),(R Z3900 u20 20)⟩,⟨Z920,(R u57 Z2070 57),Z3166,Z4052⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z1311 u28 28) u30 30) u58 58),Z2353,Z3495⟩,⟨Z481,(R u32 Z1561 32),Z2482,Z3756⟩,⟨Z614,(R u37 Z1909 37),(R u120 (R u116 Z2886 116) 120),Z3945⟩,⟨(R u116 Z1019 116),(R (R Z2143 u44 44) u58 58),(R (R Z3234 u59 59) u64 64),Z4134⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1107 85),Z2219,(R u120 Z3307 120)⟩,⟨Z289,Z1384,Z2380,Z3572⟩,⟨Z512,(R u101 (R u65 Z1704 65) 101),(R (R Z2615 u52 52) u59 59),Z3792⟩,⟨Z719,(R u37 Z1970 37),(R u121 Z2944 121),(R Z3982 u20 20)⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1170 85),(R Z2273 u100 100),Z3341⟩,⟨Z403,Z1440,Z2401,Z3654⟩,⟨Z532,(R u36 Z1773 36),(R u37 (R u21 Z2720 21) 37),Z3873⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z2022 36),(R u57 Z3106 57),(R Z4025 u20 20)⟩⟩,⟨⟨(R u1 Z103 1),(R u57 Z1251 57),Z2339,Z3439⟩,⟨Z469,Z1544,(R (R Z2456 u44 44) u64 64),Z3713⟩,⟨Z565,(R u37 Z1873 37),Z2806,(R Z3922 u20 20)⟩,⟨Z924,(R u121 Z2093 121),(R (R Z3183 u30 30) u58 58),Z4059⟩⟩,⟨⟨(R u36 Z156 36),Z1326,Z2359,Z3506⟩,⟨Z489,Z1572,Z2486,Z3760⟩,⟨Z618,(R u37 Z1915 37),(R u120 (R u116 Z2897 116) 120),Z3952⟩,⟨(R u116 Z1031 116),(R Z2167 u122 122),Z3257,(R Z4145 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1112 85),Z2250,Z3319⟩,⟨Z305,Z1391,Z2386,Z3579⟩,⟨Z517,(R u36 Z1726 36),Z2646,Z3820⟩,⟨Z743,(R u101 Z1985 101),(R u121 Z3029 121),Z4000⟩⟩,⟨⟨(R u65 Z67 65),(R (R Z1205 u20 20) u56 56),(R u37 Z2285 37),Z3384⟩,⟨(R u1 Z411 1),(R u21 Z1462 21),Z2408,Z3661⟩,⟨Z541,Z1785,(R u101 (R u85 Z2746 85) 101),Z3878⟩,⟨(R u85 (R u65 Z868 65) 85),Z2046,(R u57 Z3118 57),(R Z4029 u20 20)⟩⟩,⟨⟨(R u65 Z116 65),(R u121 Z1271 121),Z2343,Z3456⟩,⟨Z473,(R Z1550 u96 96),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3719⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u101 Z1891 101),(R Z2829 u56 56),Z3929⟩,⟨Z936,(R u121 Z2106 121),(R Z3205 u122 122),(R Z4097 u60 60)⟩⟩,⟨⟨Z175,(R Z1338 u122 122),Z2366,Z3525⟩,⟨Z496,(R (R Z1603 u79 79) u96 96),Z2541,Z3764⟩,⟨(R Z643 u5 5),(R u101 Z1934 101),(R u57 Z2924 57),Z3960⟩,⟨(R u85 Z1060 85),Z2183,Z3261,Z4152⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u21 Z1132 21),Z2256,Z3325⟩,⟨(R Z323 u5 5),Z1423,Z2390,Z3614⟩,⟨Z521,Z1732,(R u120 (R u116 Z2684 116) 120),Z3830⟩,⟨(R Z749 u16 16),(R u101 Z1995 101),(R u121 Z3039 121),(R Z4012 u60 60)⟩⟩,⟨⟨(R u65 Z71 65),(R u120 Z1224 120),(R u101 Z2313 101),Z3420⟩,⟨(R u65 Z447 65),(R u85 Z1481 85),Z2414,Z3668⟩,⟨Z548,(R Z1814 u100 100),(R Z2776 u56 56),Z3882⟩,⟨Z901,(R u120 Z2053 120),(R u121 Z3138 121),Z4034⟩⟩,⟨⟨(R u65 Z126 65),Z1282,Z2347,Z3465⟩,⟨Z477,(R u32 Z1557 32),Z2470,Z3742⟩,⟨Z595,Z1905,(R u120 Z2841 120),Z3939⟩,⟨Z967,(R (R Z2138 u44 44) u58 58),(R Z3210 u122 122),(R Z4121 u60 60)⟩⟩,⟨⟨(R Z191 u100 100),(R (R Z1363 u28 28) u59 59),Z2370,Z3557⟩,⟨Z500,(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R (R Z2563 u52 52) u58 58),Z3780⟩,⟨(R (R Z670 u69 69) u79 79),(R u101 Z1939 101),(R u57 Z2928 57),(R Z3968 u79 79)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R Z2194 u44 44) u59 59),(R u120 Z3292 120),Z4158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u21 Z1083 21),Z2205,(R u120 Z3301 120)⟩,⟨Z285,Z1370,Z2375,Z3568⟩,⟨Z505,(R u101 (R u65 Z1692 65) 101),Z2586,Z3787⟩,⟨Z708,(R u37 Z1961 37),(R u121 Z2940 121),(R (R Z3978 u60 60) u79 79)⟩⟩,⟨⟨(R u1 Z42 1),(R u85 Z1158 85),Z2268,Z3337⟩,⟨Z400,Z1434,Z2398,Z3620⟩,⟨Z529,Z1765,(R u37 (R u21 Z2710 21) 37),Z3866⟩,⟨(R (R Z824 u79 79) u96 96),Z2011,(R u116 Z3098 116),(R Z4021 u20 20)⟩⟩,⟨⟨(R u1 Z92 1),(R u57 Z1242 57),Z2333,Z3434⟩,⟨Z463,Z1533,(R Z2432 u79 79),Z3708⟩,⟨(R Z561 u79 79),(R (R (R u36 Z1842 36) u44 44) u52 52),(R u120 Z2795 120),(R Z3915 u60 60)⟩,⟨Z921,(R u57 Z2074 57),(R (R Z3179 u58 58) u64 64),Z4056⟩⟩,⟨⟨Z141,(R (R Z1312 u28 28) u58 58),Z2354,Z3496⟩,⟨Z484,(R u32 Z1562 32),Z2483,Z3757⟩,⟨Z615,(R u37 Z1910 37),(R u120 (R u116 Z2890 116) 120),Z3948⟩,⟨(R u116 Z1024 116),Z2158,(R (R Z3236 u59 59) u64 64),(R Z4138 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1108 85),Z2220,(R Z3313 u96 96)⟩,⟨Z291,Z1388,Z2382,Z3574⟩,⟨Z513,Z1712,(R (R Z2616 u52 52) u59 59),Z3810⟩,⟨Z722,(R u37 Z1972 37),(R (R u121 Z2945 121) u122 122),Z3984⟩⟩,⟨⟨(R u65 Z63 65),Z1182,(R Z2274 u100 100),Z3351⟩,⟨Z404,(R Z1441 u96 96),Z2402,Z3656⟩,⟨Z533,(R u36 Z1774 36),(R u101 (R u85 Z2736 85) 101),Z3874⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z2024 36),(R u57 Z3111 57),(R Z4026 u20 20)⟩⟩,⟨⟨(R u1 Z104 1),Z1256,Z2340,Z3449⟩,⟨Z470,Z1545,(R (R Z2457 u16 16) u44 44),Z3715⟩,⟨Z567,(R u37 Z1879 37),Z2823,Z3923⟩,⟨Z929,(R u121 Z2096 121),(R (R (R Z3184 u30 30) u58 58) u64 64),(R Z4062 u60 60)⟩⟩,⟨⟨(R u36 Z159 36),Z1331,Z2361,Z3517⟩,⟨Z491,Z1592,Z2487,Z3761⟩,⟨Z619,Z1931,(R u120 (R u116 Z2898 116) 120),Z3953⟩,⟨Z1036,(R Z2168 u122 122),Z3258,Z4147⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1129,Z2252,Z3321⟩,⟨Z308,Z1392,Z2387,Z3589⟩,⟨Z518,(R u36 Z1727 36),(R u120 (R u116 Z2674 116) 120),Z3823⟩,⟨(R Z746 u16 16),(R u101 Z1986 101),(R u121 Z3036 121),Z4004⟩⟩,⟨⟨(R u65 Z68 65),(R u120 Z1215 120),(R u37 Z2287 37),Z3390⟩,⟨(R u1 Z415 1),(R Z1470 u30 30),Z2409,Z3663⟩,⟨Z542,Z1808,Z2753,Z3879⟩,⟨(R u85 (R u65 Z873 65) 85),(R u120 Z2047 120),Z3129,(R (R Z4031 u20 20) u60 60)⟩⟩,⟨⟨(R u65 Z117 65),(R u121 Z1274 121),Z2344,Z3458⟩,⟨Z474,Z1553,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3721⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u101 Z1895 101),(R Z2830 u56 56),Z3930⟩,⟨Z954,Z2112,(R Z3206 u122 122),(R Z4098 u60 60)⟩⟩,⟨⟨Z179,(R Z1339 u122 122),Z2367,Z3545⟩,⟨Z497,(R u32 (R (R (R Z1627 u16 16) u28 28) u30 30) 32),Z2548,Z3775⟩,⟨Z650,(R u101 Z1936 101),(R u57 Z2925 57),(R Z3962 u79 79)⟩,⟨(R u85 Z1062 85),Z2188,Z3262,Z4153⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1133 21),Z2259,Z3327⟩,⟨Z332,Z1424,Z2391,Z3615⟩,⟨Z522,Z1755,(R u120 (R u116 Z2686 116) 120),Z3833⟩,⟨Z814,(R u101 Z1996 101),(R u121 Z3040 121),Z4016⟩⟩,⟨⟨Z88,(R u120 Z1227 120),Z2325,Z3424⟩,⟨Z455,(R u85 Z1484 85),Z2416,Z3670⟩,⟨Z554,(R u36 Z1819 36),(R Z2777 u56 56),Z3883⟩,⟨Z903,(R u120 Z2057 120),(R u121 Z3143 121),Z4041⟩⟩,⟨⟨(R u65 Z127 65),Z1288,Z2348,Z3467⟩,⟨Z478,(R u32 Z1558 32),Z2474,Z3746⟩,⟨Z597,(R u37 Z1906 37),(R u120 Z2842 120),Z3942⟩,⟨Z970,(R (R Z2140 u44 44) u58 58),Z3211,(R Z4130 u60 60)⟩⟩,⟨⟨Z261,(R (R Z1364 u28 28) u59 59),Z2371,Z3559⟩,⟨Z501,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R (R Z2565 u52 52) u58 58),Z3782⟩,⟨Z671,Z1957,(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3971 u79 79)⟩,⟨Z1076,(R (R Z2195 u44 44) u59 59),Z3293,(R Z4165 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u21 Z1086 21),Z2217,Z3302⟩,⟨Z287,Z1373,Z2376,Z3569⟩,⟨Z506,(R u101 (R u65 Z1698 65) 101),Z2594,Z3789⟩,⟨Z709,(R u37 Z1962 37),(R u121 Z2941 121),(R Z3980 u79 79)⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1166 85),(R Z2270 u100 100),Z3339⟩,⟨Z401,Z1435,Z2399,Z3652⟩,⟨Z530,(R u36 Z1770 36),(R u37 (R u21 Z2716 21) 37),Z3868⟩,⟨(R (R Z826 u79 79) u96 96),(R u36 Z2016 36),(R Z3101 u122 122),(R Z4023 u20 20)⟩⟩,⟨⟨(R u1 Z99 1),(R u57 Z1245 57),Z2335,Z3436⟩,⟨Z465,Z1536,Z2435,Z3710⟩,⟨(R Z563 u79 79),(R (R (R u36 Z1843 36) u44 44) u52 52),Z2797,Z3918⟩,⟨Z922,(R u57 Z2076 57),(R (R (R Z3180 u30 30) u58 58) u64 64),Z4057⟩⟩,⟨⟨(R u36 Z148 36),(R (R Z1313 u30 30) u58 58),Z2356,Z3501⟩,⟨Z486,(R u32 Z1563 32),Z2484,Z3758⟩,⟨Z616,(R u37 Z1911 37),(R u120 Z2894 120),Z3950⟩,⟨(R u116 Z1025 116),(R Z2164 u122 122),Z3247,Z4140⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1109 85),Z2221,Z3317⟩,⟨Z293,Z1389,Z2383,Z3575⟩,⟨Z515,(R u36 Z1723 36),(R (R Z2618 u52 52) u59 59),Z3816⟩,⟨Z723,(R u37 Z1974 37),(R u121 Z3026 121),Z3986⟩⟩,⟨⟨(R u65 Z64 65),(R u32 Z1190 32),(R Z2275 u100 100),Z3372⟩,⟨Z405,(R u21 Z1458 21),Z2404,Z3658⟩,⟨Z534,(R u36 Z1775 36),(R u101 (R u85 Z2742 85) 101),Z3875⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z2029 36),(R u57 Z3112 57),(R Z4027 u20 20)⟩⟩,⟨⟨Z113,(R u121 Z1265 121),Z2341,Z3452⟩,⟨Z471,Z1546,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3716⟩,⟨(R (R Z586 u16 16) u28 28),(R u37 (R Z1888 u5 5) 37),Z2824,Z3924⟩,⟨Z932,(R u121 Z2100 121),Z3200,Z4064⟩⟩,⟨⟨(R Z162 u20 20),(R Z1336 u122 122),Z2362,Z3521⟩,⟨Z492,Z1597,(R u57 Z2490 57),Z3762⟩,⟨Z621,(R u101 Z1932 101),(R u120 Z2909 120),Z3954⟩,⟨(R u21 Z1057 21),(R Z2169 u122 122),Z3259,Z4148⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u21 Z1130 21),Z2253,Z3322⟩,⟨Z309,Z1393,Z2388,Z3591⟩,⟨Z519,(R u36 Z1728 36),(R u120 (R u116 Z2678 116) 120),Z3824⟩,⟨(R Z747 u16 16),(R u101 Z1987 101),(R u121 Z3037 121),Z4008⟩⟩,⟨⟨(R u65 Z69 65),(R u120 Z1218 120),(R u37 Z2291 37),Z3412⟩,⟨(R u1 Z417 1),(R u85 Z1475 85),Z2411,Z3665⟩,⟨Z546,Z1809,Z2770,Z3880⟩,⟨(R u85 (R u65 Z875 65) 85),(R u120 Z2051 120),(R u121 Z3132 121),(R Z4032 u20 20)⟩⟩,⟨⟨(R u65 Z118 65),(R u121 Z1277 121),Z2345,Z3460⟩,⟨Z475,(R u32 Z1554 32),Z2466,Z3722⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u101 Z1898 101),(R u120 Z2837 120),Z3935⟩,⟨Z956,Z2117,(R Z3207 u122 122),Z4102⟩⟩,⟨⟨Z181,(R Z1340 u122 122),Z2368,Z3546⟩,⟨Z498,(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),Z2560,Z3776⟩,⟨Z654,(R u101 Z1937 101),(R u57 Z2926 57),(R (R Z3963 u20 20) u79 79)⟩,⟨(R u85 Z1066 85),(R (R Z2191 u44 44) u59 59),Z3263,(R Z4156 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u21 Z1142 21),Z2261,Z3328⟩,⟨(R (R Z352 u69 69) u79 79),Z1428,Z2392,Z3616⟩,⟨Z524,Z1756,(R u116 Z2688 116),Z3835⟩,⟨Z816,(R u101 Z1997 101),(R u121 Z3041 121),(R Z4017 u20 20)⟩⟩,⟨⟨(R u1 Z89 1),(R Z1229 u96 96),Z2329,Z3427⟩,⟨Z459,(R u85 Z1487 85),Z2420,Z3672⟩,⟨Z558,(R u36 Z1825 36),(R u120 Z2790 120),Z3885⟩,⟨(R Z904 u20 20),Z2064,(R u121 Z3144 121),(R Z4047 u60 60)⟩⟩,⟨⟨(R u65 Z128 65),Z1296,Z2349,Z3488⟩,⟨Z479,(R u32 Z1559 32),Z2477,Z3749⟩,⟨Z603,(R u37 Z1907 37),Z2850,(R Z3943 u20 20)⟩,⟨Z971,(R (R Z2141 u44 44) u58 58),(R (R Z3232 u59 59) u64 64),Z4132⟩⟩,⟨⟨Z262,(R (R Z1365 u28 28) u59 59),Z2372,Z3563⟩,⟨Z502,(R (R u32 (R (R (R Z1632 u16 16) u28 28) u30 30) 32) u64 64),(R (R Z2567 u52 52) u58 58),Z3783⟩,⟨Z678,Z1958,(R u121 Z2935 121),(R Z3972 u79 79)⟩,⟨(R u21 Z1077 21),(R Z2196 u59 59),(R u120 Z3295 120),(R Z4166 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u85 Z1104 85),Z2218,(R u120 Z3304 120)⟩,⟨Z288,Z1381,Z2379,Z3570⟩,⟨Z507,(R u101 (R u65 Z1703 65) 101),Z2613,Z3791⟩,⟨Z713,(R u37 Z1969 37),(R u121 Z2943 121),(R Z3981 u20 20)⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1168 85),(R Z2271 u100 100),Z3340⟩,⟨Z402,Z1436,Z2400,Z3653⟩,⟨Z531,(R u36 Z1771 36),(R u37 (R u21 Z2719 21) 37),Z3870⟩,⟨(R (R Z827 u79 79) u96 96),(R u36 Z2018 36),Z3105,(R Z4024 u20 20)⟩⟩,⟨⟨(R u1 Z102 1),(R u57 Z1248 57),Z2336,Z3437⟩,⟨Z466,Z1543,Z2437,Z3712⟩,⟨(R Z564 u79 79),(R (R (R u36 Z1844 36) u44 44) u52 52),Z2804,Z3921⟩,⟨Z923,(R u57 Z2080 57),(R (R (R Z3181 u30 30) u58 58) u64 64),Z4058⟩⟩,⟨⟨(R u36 Z150 36),(R (R (R Z1314 u28 28) u30 30) u58 58),Z2358,Z3505⟩,⟨Z488,Z1569,Z2485,Z3759⟩,⟨Z617,(R u37 Z1913 37),(R u120 (R u116 Z2896 116) 120),Z3951⟩,⟨(R u116 Z1030 116),(R Z2166 u122 122),Z3253,Z4142⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1111 85),Z2222,Z3318⟩,⟨(R Z298 u69 69),Z1390,Z2385,Z3578⟩,⟨Z516,(R u36 Z1724 36),(R u116 Z2626 116),Z3817⟩,⟨Z737,Z1983,(R u121 Z3028 121),Z3992⟩⟩,⟨⟨(R u65 Z65 65),(R u32 Z1196 32),(R u37 Z2278 37),Z3375⟩,⟨(R u1 Z408 1),(R u21 Z1461 21),Z2406,Z3660⟩,⟨Z538,Z1782,(R u101 (R u85 Z2745 85) 101),Z3876⟩,⟨(R u85 (R u65 Z862 65) 85),(R u120 Z2045 120),(R u57 Z3117 57),(R Z4028 u20 20)⟩⟩,⟨⟨(R u65 Z115 65),(R u121 Z1268 121),Z2342,Z3454⟩,⟨Z472,(R Z1547 u96 96),(R (R Z2459 u16 16) u64 64),Z3718⟩,⟨(R (R Z587 u16 16) u44 44),(R u101 Z1889 101),Z2825,Z3927⟩,⟨Z934,(R u121 Z2102 121),Z3204,Z4086⟩⟩,⟨⟨Z173,(R Z1337 u122 122),Z2365,Z3524⟩,⟨Z495,(R (R Z1600 u79 79) u96 96),Z2537,Z3763⟩,⟨Z622,(R u101 Z1933 101),(R u57 Z2923 57),(R Z3958 u60 60)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2170,Z3260,(R Z4151 u60 60)⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1131 21),Z2255,Z3323⟩,⟨Z320,Z1422,Z2389,Z3613⟩,⟨Z520,Z1729,(R u120 (R u116 Z2680 116) 120),Z3825⟩,⟨(R Z748 u16 16),(R u101 Z1988 101),(R u121 Z3038 121),(R Z4011 u60 60)⟩⟩,⟨⟨(R u65 Z70 65),(R u120 Z1221 120),(R u101 Z2311 101),Z3417⟩,⟨(R u65 Z434 65),(R u85 Z1478 85),Z2413,Z3666⟩,⟨Z547,Z1811,Z2771,Z3881⟩,⟨Z883,Z2052,(R u121 Z3137 121),(R Z4033 u20 20)⟩⟩,⟨⟨(R u65 Z125 65),(R u121 Z1280 121),Z2346,Z3463⟩,⟨Z476,(R u32 Z1556 32),Z2468,Z3724⟩,⟨Z592,(R u101 (R Z1904 u69 69) 101),(R u120 Z2840 120),(R Z3937 u60 60)⟩,⟨(R Z957 u20 20),Z2135,(R Z3209 u122 122),Z4117⟩⟩,⟨⟨Z184,Z1341,Z2369,Z3550⟩,⟨Z499,(R (R u32 (R (R (R Z1629 u16 16) u28 28) u30 30) 32) u64 64),(R (R Z2562 u52 52) u58 58),Z3778⟩,⟨(R (R Z668 u69 69) u79 79),(R u101 Z1938 101),(R u57 Z2927 57),(R Z3964 u79 79)⟩,⟨(R u85 Z1069 85),(R (R Z2193 u44 44) u59 59),Z3291,(R Z4157 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1143 21),Z2262,Z3331⟩,⟨Z353,Z1429,Z2394,Z3618⟩,⟨Z525,Z1758,(R u120 (R u116 Z2691 116) 120),Z3854⟩,⟨Z818,(R u101 Z1998 101),Z3088,(R Z4018 u20 20)⟩⟩,⟨⟨(R u1 Z90 1),Z1235,Z2330,Z3432⟩,⟨Z460,(R u85 Z1488 85),Z2425,Z3680⟩,⟨(R Z559 u79 79),(R u36 Z1831 36),(R u120 Z2793 120),Z3886⟩,⟨(R Z906 u20 20),(R u57 Z2067 57),Z3158,Z4049⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R Z1310 u28 28) u30 30) u58 58),Z2351,Z3491⟩,⟨Z480,(R u32 Z1560 32),Z2480,Z3752⟩,⟨Z612,(R u37 Z1908 37),Z2858,Z3944⟩,⟨Z985,(R Z2142 u58 58),(R (R Z3233 u59 59) u64 64),Z4133⟩⟩,⟨⟨(R Z270 u5 5),(R (R Z1366 u28 28) u59 59),Z2373,Z3564⟩,⟨Z503,(R u37 (R u1 Z1672 1) 37),(R u116 Z2579 116),Z3784⟩,⟨(R (R Z694 u16 16) u30 30),(R u37 Z1959 37),(R u121 Z2937 121),(R Z3973 u79 79)⟩,⟨(R u21 Z1079 21),Z2197,Z3296,(R u21 Z1079 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
