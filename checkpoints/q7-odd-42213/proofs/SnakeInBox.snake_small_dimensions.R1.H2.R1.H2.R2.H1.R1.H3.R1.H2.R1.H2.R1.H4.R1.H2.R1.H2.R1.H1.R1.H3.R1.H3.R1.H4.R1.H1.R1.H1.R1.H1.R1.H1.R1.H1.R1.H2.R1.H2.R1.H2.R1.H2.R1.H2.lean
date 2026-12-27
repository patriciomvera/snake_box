import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2739457 : Store4 := (node (node (node (node (node (lf 57349) (lf 101716973740197) (lf 15101305051) (lf 3293509)) (node (lf 7674638247921714299016) (lf 34638307647519) (lf 130307766132933) (lf 15771828248)) (node (lf 50579481247756) (lf 114912455614661) (lf 13503516619794991923246) (lf 138550545711156)) (node (lf 1433763) (lf 62127843418185) (lf 68727664771132) (lf 138553901154406))) (node (node (lf 4630585349) (lf 7010591510958326464662) (lf 1826911) (lf 3260753)) (node (lf 1482905) (lf 1614019) (lf 131407277777063) (lf 10469859356)) (node (lf 319523) (lf 745539) (lf 1007667) (lf 15033172035)) (node (lf 11611185293) (lf 1008921229322190992) (lf 1153058960071049438) (lf 11611185293))) (node (node (lf 10134560903) (lf 12819341499) (lf 14967070935) (lf 3211631)) (node (lf 47830836371475) (lf 15369609413) (lf 136355080093896) (lf 1925150)) (node (lf 810742502000967812) (lf 7315497029) (lf 2040055) (lf 125357748158536)) (node (lf 16040583343) (lf 47834326425623) (lf 3260675) (lf 16040583343))) (node (node (lf 1677860873) (lf 33538661785629) (lf 1153045214564942032) (lf 9664593936)) (node (lf 963853893275631750) (lf 118210990497927) (lf 68727060930605) (lf 917539)) (node (lf 1035923583015338118) (lf 5436465167) (lf 136905708339384) (lf 126458870415456)) (node (lf 3691421747) (lf 14967087323) (lf 3162411) (lf 3691421747)))) (node (node (node (lf 1106053) (lf 12416622757) (lf 14832853149) (lf 3227975)) (node (lf 1237139) (lf 105015844192430) (lf 1044961022799544484) (lf 10469228572)) (node (lf 12684894365) (lf 1044949476249747652) (lf 16040714415) (lf 117659958689846)) (node (lf 1925307) (lf 62128917192721) (lf 141304224653533) (lf 16644923512))) (node (node (lf 11074084997) (lf 9076653869361651826838) (lf 53332690001951) (lf 3293533)) (node (lf 810733705035399300) (lf 1613893) (lf 9076870068535266394310) (lf 138548935098396)) (node (lf 1466531) (lf 1794253) (lf 67076786634802) (lf 15435874371)) (node (lf 8707709976289488437388) (lf 1761491) (lf 1153056760510791870) (lf 8707709976289488437388))) (node (node (lf 13355835527) (lf 1548349) (lf 53332690051153) (lf 3252619)) (node (lf 47832447049751) (lf 47834058006599) (lf 909419) (lf 12080930868)) (node (lf 3691372583) (lf 14832771277) (lf 2023655) (lf 13422690376)) (node (lf 401455) (lf 51682885550102) (lf 3227913) (lf 401455))) (node (node (lf 79791760533807327459983364) (lf 139100906021045) (lf 1153045214430625952) (lf 10200793112)) (node (lf 204822) (lf 127007486173319) (lf 110016824881924623630434348) (lf 100067638165556)) (node (lf 3288637449) (lf 14027448519) (lf 8389615675) (lf 136354475212896)) (node (lf 3691405331) (lf 16846151899) (lf 3309867) (lf 3691405331)))) (node (node (node (lf 1204359) (lf 34638307581975) (lf 139103322218701) (lf 3195211)) (node (lf 1253523) (lf 4161241136) (lf 61029808136231) (lf 100066027552796)) (node (lf 88521223381137) (lf 1044949476249747592) (lf 62129856716849) (lf 15772074038)) (node (lf 7315267629) (lf 123709085573321) (lf 1139548160517701820) (lf 16912449648))) (node (node (lf 13221798021) (lf 136901614297241) (lf 12913153249393756520526) (lf 3318163)) (node (lf 47830433718291) (lf 11953832472922519257092) (lf 9076870067985174806694) (lf 548894)) (node (lf 6778363941) (lf 1794243) (lf 2023603) (lf 917571)) (node (lf 4228243495) (lf 14430134419) (lf 17249018081) (lf 4228243495))) (node (node (lf 7305658333200028598407) (lf 33539064504349) (lf 6510329936) (lf 9663922192)) (node (lf 100615582834835) (lf 56630687948871) (lf 1958123) (lf 13423108168)) (node (lf 6912532487) (lf 13758931085) (lf 16577781943) (lf 125358687682646)) (node (lf 7583703085) (lf 999917328870719638) (lf 3277079) (lf 7583703085))) (node (node (lf 110511187370117) (lf 1135011022429847708) (lf 15504023779) (lf 10201096216)) (node (lf 10805780631) (lf 8486466157489704943750) (lf 130307497500845) (lf 117659824472116)) (node (lf 3221520392) (lf 16040714439) (lf 2056379) (lf 15772450916)) (node (lf 12550856883) (lf 53332555816989) (lf 3309885) (lf 12550856883)))) (node (node (node (lf 1597587) (lf 34088551759894) (lf 14832738461) (lf 3342667)) (node (lf 12147990681) (lf 565315) (lf 60480052314150) (lf 117658213859356)) (node (lf 88521156264080) (lf 745549) (lf 62129789599792) (lf 13422362691)) (node (lf 7315365933) (lf 114912724066449) (lf 17248936159) (lf 7315365933))) (node (node (lf 4764803079) (lf 136351858458776) (lf 15101321435) (lf 3195245)) (node (lf 30238247673863) (lf 112713432342661) (lf 136904835899593) (lf 15033171998)) (node (lf 88255274414894044026257412) (lf 5436448837) (lf 1859795) (lf 16912449603)) (node (lf 7449600047) (lf 1810629) (lf 3187075) (lf 7449600047))) (node (node (lf 4899020807) (lf 8389107765) (lf 141302345490641) (lf 9664225296)) (node (lf 118209782161559) (lf 118211393167559) (lf 68727060930661) (lf 15302156388)) (node (lf 127005875364007) (lf 1695823) (lf 141303956185273) (lf 14362214486)) (node (lf 7583703057) (lf 9076798001593970114710) (lf 3227943) (lf 7583703057))) (node (node (lf 113261375774854) (lf 4228309039) (lf 59380406698052) (lf 123155503644696)) (node (lf 10404369013426501148690) (lf 43985364631620) (lf 1957999) (lf 12080472116)) (node (lf 1433773) (lf 53331750412361) (lf 68727731888189) (lf 15435915366)) (node (lf 32988906012708) (lf 68725987057693) (lf 3350935) (lf 32988906012708))))) (node (node (node (node (lf 286725) (lf 12416622771) (lf 139103322218715) (lf 3342661)) (node (lf 7674638256168252850312) (lf 11732412989545260630046) (lf 130307766132901) (lf 10201464856)) (node (lf 414364153013288972) (lf 110514274869385) (lf 16040911055) (lf 12214362166)) (node (lf 1532079) (lf 62128917192781) (lf 68726725247036) (lf 917611))) (node (node (lf 4630814725) (lf 9076653869361651925158) (lf 53332690034775) (lf 3293521)) (node (lf 1286277) (lf 1630403) (lf 128108608413863) (lf 15771861020)) (node (lf 811043) (lf 12175328519692063703106) (lf 811091) (lf 15033983072)) (node (lf 15906218149) (lf 1728595) (lf 1153058960071049406) (lf 15906218149))) (node (node (lf 11208302727) (lf 12685107355) (lf 14967038159) (lf 3285391)) (node (lf 47832446984211) (lf 15369543813) (lf 136355080077512) (lf 917534)) (node (lf 1026915284114751620) (lf 7315628109) (lf 16712130791) (lf 126457259802696)) (node (lf 16040452239) (lf 51682885648454) (lf 3293443) (lf 16040452239))) (node (node (lf 40133852274697) (lf 68723570810925) (lf 1013431976714698912) (lf 136349106503696)) (node (lf 963870386017198226) (lf 127007083520135) (lf 68726792429645) (lf 1335408)) (node (lf 3288653861) (lf 6375989319) (lf 140754200363192) (lf 15033262176)) (node (lf 3959857203) (lf 14832853203) (lf 3195179) (lf 3959857203)))) (node (node (node (lf 1204357) (lf 12685058213) (lf 15101305037) (lf 3293511)) (node (lf 1269907) (lf 4228358193) (lf 1062975421309026468) (lf 10469269532)) (node (lf 52231030431771) (lf 936859236700815496) (lf 1076488969238724782) (lf 123157516910646)) (node (lf 1053944579064430754) (lf 101553310987325458780586000) (lf 1153060609606910172) (lf 16912449643))) (node (node (lf 11074117765) (lf 9076653868811560468630) (lf 53332689936415) (lf 3162463)) (node (lf 1237015) (lf 55530505183301) (lf 9076870068535266394278) (lf 1335326)) (node (lf 1859747) (lf 1695939) (lf 2056439) (lf 15436636262)) (node (lf 3288719399) (lf 1794259) (lf 1126035162746568894) (lf 3288719399))) (node (node (lf 11208417415) (lf 4094124085) (lf 53332622934096) (lf 3187075)) (node (lf 47832446984199) (lf 56630151028807) (lf 876643) (lf 12215148598)) (node (lf 6912598055) (lf 15906513101) (lf 2023639) (lf 136352864600136)) (node (lf 7583703087) (lf 122609976631447) (lf 3326217) (lf 7583703087))) (node (node (lf 110510650499207) (lf 139100905971885) (lf 1859683) (lf 10939990040)) (node (lf 1677901832) (lf 127008023044231) (lf 110016824868412175078228012) (lf 12080144436)) (node (lf 3221536804) (lf 14966989007) (lf 2072827) (lf 138553498501216)) (node (lf 12282405043) (lf 9224371956933029675162) (lf 3326251) (lf 12282405043)))) (node (node (node (lf 1335431) (lf 34088551858214) (lf 123709890863261) (lf 3244363)) (node (lf 1286291) (lf 507952) (lf 60480052543558) (lf 10469531676)) (node (lf 123705863938201) (lf 1044949476249731208) (lf 62129722499121) (lf 12214730806)) (node (lf 4094009381) (lf 114912858284177) (lf 1153060608667254972) (lf 138555109113976))) (node (node (lf 1105927) (lf 136901614280857) (lf 12913153249393756454942) (lf 3342687)) (node (lf 17044108140551) (lf 11953940561512599404548) (lf 136904835916005) (lf 1597470)) (node (lf 3557072901) (lf 1925339) (lf 2056419) (lf 1597552)) (node (lf 3154436111) (lf 14832787653) (lf 141304224751841) (lf 3154436111))) (node (node (lf 1122313) (lf 68723570860085) (lf 6510313552) (lf 10939924496)) (node (lf 118207768879251) (lf 56630687883271) (lf 1925347) (lf 14362632278)) (node (lf 56628540203047) (lf 15906611405) (lf 16577650871) (lf 126458199326806)) (node (lf 401425) (lf 1108007568553951382) (lf 3326235) (lf 401425))) (node (node (lf 110511187435657) (lf 1564735) (lf 8634112179769926238370) (lf 13087473688)) (node (lf 101715631349911) (lf 1646665) (lf 139104127393965) (lf 123157382692916)) (node (lf 385069) (lf 16040845519) (lf 16846119099) (lf 15301738596)) (node (lf 12282388627) (lf 68725718605853) (lf 3211583) (lf 12282388627)))) (node (node (node (lf 873787397950718084) (lf 105015777091763) (lf 16980353181) (lf 3178833)) (node (lf 1286297) (lf 581699) (lf 128108608643271) (lf 123155772080156)) (node (lf 123156108116120) (lf 647235) (lf 62129655382064) (lf 13423370312)) (node (lf 11879686309) (lf 123709085556881) (lf 17248936127) (lf 11879686309))) (node (node (lf 2617434119) (lf 4228358203) (lf 123710025162959) (lf 3260781)) (node (lf 47830433718279) (lf 15369576645) (lf 136355080093924) (lf 15301640222)) (node (lf 125906229502117) (lf 6241787981) (lf 1859763) (lf 16913031292)) (node (lf 4058562945784431820814) (lf 14765670596) (lf 3195139) (lf 4058562945784431820814))) (node (node (lf 1677795333) (lf 4094009373) (lf 123710025113761) (lf 13087408144)) (node (lf 118209782145171) (lf 127007486189767) (lf 62129722662989) (lf 15436374118)) (node (lf 127005338427527) (lf 5436465223) (lf 140754200477928) (lf 136353804124246)) (node (lf 11879694480) (lf 1794139) (lf 3260711) (lf 11879694480))) (node (node (lf 44533509398537) (lf 4228309023) (lf 59380406698020) (lf 125354526933016)) (node (lf 102265051635858) (lf 40136872591368) (lf 62129856897103) (lf 15772057652)) (node (lf 1417379) (lf 62127843434569) (lf 68726792364093) (lf 15772467302)) (node (lf 4026966066) (lf 68725718491165) (lf 3178821) (lf 4026966066))))) (node (node (node (node (lf 155655) (lf 12148170917) (lf 123709890977949) (lf 3162439)) (node (lf 7674638256168252833928) (lf 12819325111) (lf 1062977070778040516) (lf 136349643374616)) (node (lf 10805813403) (lf 128107132035271) (lf 16040911023) (lf 13087719478)) (node (lf 1925295) (lf 62128917192777) (lf 141304224768237) (lf 1925232))) (node (node (lf 306264566675865605) (lf 9076653869361651925142) (lf 53332690034719) (lf 3178845)) (node (lf 1482909) (lf 1728707) (lf 127008828350631) (lf 10469900316)) (node (lf 1351843) (lf 1695949) (lf 811059) (lf 15301640259)) (node (lf 15906349229) (lf 6107619411) (lf 1153058960070918334) (lf 15906349229))) (node (node (lf 13355786375) (lf 16845889723) (lf 1008928926708973774) (lf 3309935)) (node (lf 30238650327047) (lf 8412634141899923931268) (lf 1925227) (lf 16643981342)) (node (lf 1026919682161262724) (lf 7315496973) (lf 16712130775) (lf 13422649416)) (node (lf 8781505959783715618958) (lf 51682885648406) (lf 3326211) (lf 8781505959783715618958))) (node (node (lf 4899086345) (lf 68723570810909) (lf 1153045214564941984) (lf 138548129792016)) (node (lf 963870386017198214) (lf 127008023109831) (lf 68726792429613) (lf 16644333688)) (node (lf 2617548809) (lf 7449731143) (lf 2056315) (lf 15772418144)) (node (lf 3557187603) (lf 16846135515) (lf 3244331) (lf 3557187603)))) (node (node (node (lf 1335429) (lf 846777897163571364) (lf 16980386013) (lf 3342663)) (node (lf 1466515) (lf 4161241136) (lf 1062977070777794724) (lf 10940022812)) (node (lf 52231030431767) (lf 8560226109437932765320) (lf 62129856946257) (lf 125356540198966)) (node (lf 3288703013) (lf 101553901283135817486237712) (lf 1153060609606910140) (lf 16913358972))) (node (node (lf 1351813) (lf 101717107974297) (lf 52232909938719) (lf 3211615)) (node (lf 17044108140563) (lf 55530236715013) (lf 9076843046387410583718) (lf 12080021534)) (node (lf 1351717) (lf 1794255) (lf 2023651) (lf 1925187)) (node (lf 4228259887) (lf 1728659) (lf 17249050873) (lf 4228259887))) (node (node (lf 13355901063) (lf 4094124061) (lf 6510329948) (lf 3219847)) (node (lf 84022336846697872777953286) (lf 56630687899719) (lf 1007723) (lf 1335363)) (node (lf 3691307015) (lf 14832738501) (lf 2023607) (lf 138551887888456)) (node (lf 7583703087) (lf 122609976533143) (lf 3326221) (lf 7583703087))) (node (node (lf 110511187370119) (lf 139100905971869) (lf 6913040483) (lf 98966247473176)) (node (lf 1677901832) (lf 7896134315035445444742) (lf 139104127590605) (lf 13087703092)) (node (lf 2550431752) (lf 16040730831) (lf 16980599003) (lf 126459138850916)) (node (lf 12550840499) (lf 1810525) (lf 3178813) (lf 12550840499)))) (node (node (node (lf 1597575) (lf 34088551858198) (lf 139103322218653) (lf 3260747)) (node (lf 1482899) (lf 491568) (lf 60480052543526) (lf 13087506460)) (node (lf 123705863938193) (lf 647245) (lf 62129789829200) (lf 136351656640566)) (node (lf 7315234853) (lf 123709085573265) (lf 17249034479) (lf 7315234853))) (node (node (lf 1543577607) (lf 101717040857240) (lf 12913148743045081579550) (lf 3309923)) (node (lf 30238650343447) (lf 13758963909) (lf 128108608659657) (lf 13422362654)) (node (lf 6778429477) (lf 1053962173398220994) (lf 2056403) (lf 16643981379)) (node (lf 7449468967) (lf 1810643) (lf 141304157634784) (lf 7449468967))) (node (node (lf 1677795335) (lf 4094074925) (lf 123710025212113) (lf 98965710602256)) (node (lf 100615582834823) (lf 98530627489893313900199942) (lf 2056427) (lf 15033720928)) (node (lf 56628540137479) (lf 15906480269) (lf 2039929) (lf 14362173526)) (node (lf 925745) (lf 1108003719927611542) (lf 3178789) (lf 925745))) (node (node (lf 9887797121270329483268) (lf 4228341815) (lf 1876069) (lf 109961363914776)) (node (lf 12416458905) (lf 44535120453641) (lf 1067481769849749676) (lf 125356405981236)) (node (lf 483373) (lf 16040714383) (lf 2072701) (lf 136354743648356)) (node (lf 6863008549520194945170) (lf 68725987057741) (lf 3277119) (lf 6863008549520194945170)))) (node (node (node (lf 1089541) (lf 105015777091735) (lf 139103053652125) (lf 3211601)) (node (lf 12147957893) (lf 680003) (lf 135805726957799) (lf 125354795368476)) (node (lf 123156108116112) (lf 745551) (lf 1007715) (lf 14362001475)) (node (lf 15906250925) (lf 123709085524113) (lf 17248805055) (lf 15906250925))) (node (node (lf 4764917767) (lf 4094124083) (lf 15101321431) (lf 3309933)) (node (lf 47832447000599) (lf 13490495621) (lf 128108541542600) (lf 15435874334)) (node (lf 125905692565637) (lf 7315529805) (lf 1728691) (lf 117661166649416)) (node (lf 12819226791) (lf 1761367) (lf 3227907) (lf 12819226791))) (node (node (lf 40133852209157) (lf 8389107757) (lf 141302345490593) (lf 117657408552976)) (node (lf 118209782145159) (lf 113812943986823) (lf 62129722662957) (lf 1335403)) (node (lf 127005875298439) (lf 6376005711) (lf 1153058410315186360) (lf 138552827412566)) (node (lf 11879678096) (lf 6376104027) (lf 3309863) (lf 11879678096))) (node (node (lf 6493974569610265067656) (lf 4228243487) (lf 55531914428452) (lf 126454038577176)) (node (lf 119857237680274) (lf 43985364631560) (lf 62129856897071) (lf 12080513076)) (node (lf 1532077) (lf 62128917192783) (lf 68727664902236) (lf 15435956326)) (node (lf 3557179428) (lf 12839366271999406604316) (lf 3195205) (lf 3557179428))))) (node (node (node (node (lf 9518817198302440767492) (lf 12685090997) (lf 16980353243) (lf 3211591)) (node (lf 1204243) (lf 12819292335) (lf 1062977070778040484) (lf 138548666662936)) (node (lf 10805813389) (lf 128107132035269) (lf 131407143362735) (lf 109963377180726)) (node (lf 1532067) (lf 62127843385361) (lf 141304224768221) (lf 16643981419))) (node (node (lf 1122437) (lf 9076626847213796245654) (lf 53332690001999) (lf 3277149)) (node (lf 1482885) (lf 1859779) (lf 131407143297191) (lf 136349911810076)) (node (lf 1368227) (lf 1679555) (lf 679987) (lf 15302418532)) (node (lf 15906218125) (lf 5839151123) (lf 1153058959534047422) (lf 15906218125))) (node (node (lf 11208351879) (lf 9224227824150620029082) (lf 1843297) (lf 3342703)) (node (lf 47830836371463) (lf 1630279) (lf 893035) (lf 16912449566)) (node (lf 1368103) (lf 14027432133) (lf 16712130743) (lf 15772221512)) (node (lf 1450033) (lf 47834259308566) (lf 3350935) (lf 1450033))) (node (node (lf 4899151881) (lf 95509714816837451367415836) (lf 1153045214564843680) (lf 85772107743256)) (node (lf 1253401) (lf 118211393151111) (lf 110016382146554406048989228) (lf 16912769148)) (node (lf 3288653833) (lf 7449862223) (lf 8389615707) (lf 15033303136)) (node (lf 3959873587) (lf 14967070931) (lf 3260715) (lf 3959873587)))) (node (node (node (lf 1597573) (lf 1499191) (lf 15101304989) (lf 3162443)) (node (lf 12147957907) (lf 507964) (lf 1892455) (lf 98966515908636)) (node (lf 423372451913875470) (lf 1044945627757707400) (lf 62129856946225) (lf 126456051843126)) (node (lf 4094042157) (lf 101553901350691461298487312) (lf 1153060609606779068) (lf 16643981424))) (node (node (lf 1613957) (lf 136901614297269) (lf 52232641437727) (lf 3293535)) (node (lf 30238247673875) (lf 11953940561512800755778) (lf 9076870068535266164902) (lf 12214255646)) (node (lf 3557138469) (lf 1925327) (lf 2023635) (lf 1597547)) (node (lf 7449485359) (lf 14698602707) (lf 17249050849) (lf 7449485359))) (node (node (lf 13356032135) (lf 8389107771) (lf 53332622934096) (lf 85771570872336)) (node (lf 84023517546408279781031942) (lf 47833655336967) (lf 1941739) (lf 1597603)) (node (lf 6912663591) (lf 15906480325) (lf 16577781975) (lf 123159664394326)) (node (lf 401453) (lf 1108007568553951430) (lf 3211543) (lf 401453))) (node (node (lf 110510650499205) (lf 851282596235411612) (lf 106993846205060452603936802) (lf 100065759117336)) (node (lf 204808) (lf 8486430125394151096454) (lf 139104127590573) (lf 109963242962996)) (node (lf 3221536776) (lf 14966972615) (lf 2056411) (lf 15301697636)) (node (lf 12148170899) (lf 68725987057755) (lf 3277117) (lf 12148170899)))) (node (node (node (lf 1335443) (lf 30239925518358) (lf 16980353229) (lf 3293515)) (node (lf 10537345157) (lf 1597507) (lf 56631426072614) (lf 109961632350236)) (node (lf 123705863905425) (lf 630851) (lf 62129789829168) (lf 138550679928886)) (node (lf 4094009357) (lf 123709085556937) (lf 17249001711) (lf 4094009357))) (node (node (lf 2617319431) (lf 136351858475160) (lf 123710025195735) (lf 3178861)) (node (lf 47830836387863) (lf 125907840344261) (lf 136904835915977) (lf 14362001438)) (node (lf 6778298373) (lf 1679437) (lf 2056371) (lf 16644595832)) (node (lf 4228243471) (lf 1728709) (lf 3162371) (lf 4228243471))) (node (node (lf 40133852209159) (lf 4094074909) (lf 141302345490653) (lf 100065222246416)) (node (lf 118207768879239) (lf 98531217785703672605851654) (lf 1941613) (lf 15301640227)) (node (lf 88859811120685952352403462) (lf 8707854109071898083468) (lf 136905775456441) (lf 15772336214)) (node (lf 7583703057) (lf 1108007568553853078) (lf 3227941) (lf 7583703057))) (node (node (lf 96216999387271) (lf 4228341791) (lf 59930162274341) (lf 117657945423896)) (node (lf 828750302635278472) (lf 44535120437257) (lf 1135037413930401964) (lf 126455917625396)) (node (lf 10994736881380318609442) (lf 1712209) (lf 68727732019261) (lf 138553766936676)) (node (lf 1482805) (lf 53332555702301) (lf 3326271) (lf 1482805)))) (node (node (node (lf 2483101701) (lf 101717107859607) (lf 9298167940976811278492) (lf 3244369)) (node (lf 1253509) (lf 811075) (lf 131407277777095) (lf 126454307012636)) (node (lf 303139) (lf 876623) (lf 1007699) (lf 14362894422)) (node (lf 12684992677) (lf 1008921229322191048) (lf 16846282943) (lf 12684992677))) (node (node (lf 4765048839) (lf 4094124059) (lf 15101321423) (lf 3342701)) (node (lf 30238650327059) (lf 125907571875973) (lf 1117020816129425608) (lf 876574)) (node (lf 125906229436549) (lf 6241755205) (lf 1126035161941164210) (lf 123158724870216)) (node (lf 16040452263) (lf 52232641470535) (lf 3252619) (lf 16040452263))) (node (node (lf 4899020805) (lf 8389107741) (lf 141302345474257) (lf 123154966773776)) (node (lf 819738705199775878) (lf 127008023060679) (lf 68727060930637) (lf 1925283)) (node (lf 819750800901554310) (lf 7449747535) (lf 140754200477880) (lf 125359358771296)) (node (lf 1466419) (lf 6241869907) (lf 3326247) (lf 1466419))) (node (node (lf 7674566190327676371080) (lf 34638576148511) (lf 59380406452260) (lf 10201423896)) (node (lf 1286173) (lf 43985364615176) (lf 13503521126143666798638) (lf 136351522422836)) (node (lf 1925293) (lf 53331750395977) (lf 68727664902204) (lf 136354877866086)) (node (lf 4026966052) (lf 12839492372788972978204) (lf 3227973) (lf 4026966052))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xf0a3cac27b051d 0x109c1e14797859a 0x106c353479985a2 0x1e6e12482570b22) (w 0x88611085310451 0xf9c11583cb0889 0x7ac11242298a7a 0x1e7621483c887cf)) (q (w 0x1e7e2a58443079d 0x1a3d0c2cd0791 0x12aa3d1c05500b6 0x16823d2c5310a76) (w 0x3ea3d3c52f0a6a 0x3b2082c1050116 0x149c1e247a980c6 0xbc049801a8f57))) (q (q (w 0x78410a47ad8776 0x162a3d8c0c90f5f 0x152c1e947b38ad6 0xf4c2a782ee8f6b) (w 0x14bc1eb47b787a2 0x10ec16c83d187a2 0x1ee612b81fa87af 0x176a3cec0b70f39)) (q (w 0x16b43d945db8c86 0x1ef637f87010f77 0x157a3dfc46d0925 0x193430847c18a82) (w 0x18ee321863a8f87 0x163a3e2c56b0b1d 0x1f1e2d7856b04d6 0x12dc3e4c5ad0ab5)))) (q (q (q (w 0x1dac3b487cb8a86 0x1a123e6c7610e7e 0x1f3e33a867b0972 0xeea3e8c2df07a9) (w 0x15ac2c647d3856a 0x1f5e2d787c48fab 0x1a3a066c5cf0199 0x6cc10945cf8142)) (q (w 0x7840fe41b3836e 0xfb426b8590836f 0x1f6e05086e88fb3 0x1bf23eec2bb0de9) (w 0x18c430b47df8142 0x1f860bb83230bd2 0x6a3f1c5450abd 0xb8400d47e5812a))) (q (q (w 0x5dc2e385ea8fcf 0x1fa62a682248bd7 0xa4a3f5c26d0b1d 0x26c2e747ed84e6) (w 0x102420c83348b9f 0xc3c1a383108fdf 0x1b9439b801a8fe3 0x1fce17083d48e6f)) (q (w 0x1fd620d856b0fd5 0x1572142c2850315 0x1f9a3fbc5410b5a 0x135c2c947e78546) (w 0x14bc29e82268ff3 0x1ff62a682268ff7 0x1f5a2f4c5e902ed 0x10543f547ff881a))))) (q (q (q (q (w 0x1aac359801a8fd7 0x1b2c2a982268d67 0x1ee2400c1270252 0x1a5c37787b983c2) (w 0x22400d80a3014e 0x49c3db821f0e0e 0x1eb23dbc5610752 0x7840fd47ef8fde)) (q (w 0x201609a81fe9007 0x29c3f2480784ca 0x1d0440386ef0fcb 0xd4c1a6874d090a) (w 0x1a5c1f08335082e 0x49c3a383a90fde 0x202612b8804900f 0xfa419a82c10e82))) (q (q (w 0x25404686ef0a7e 0x201c1dd802f0036 0xea43db87ef0d2e 0x150c151874705da) (w 0x1294251804f024e 0x201e1fc85808f6f 0x1fbc1d680a30035 0x27c048801a8fdf)) (q (w 0x754149480b8546 0x203e1f68580901b 0x19a2408c3a907a5 0x19ba409c25f0f2a) (w 0x1ba240ac66d045e 0x205640a82310466 0x19ea40bc27b0519 0x206626b84d9090e)))) (q (q (q (w 0x202a40dc13503f1 0x1222405c04f024e 0x4d433d881d8576 0x14842c0481f825a) (w 0x208e09387e49043 0x19b412b881f03fd 0x20961398212903f 0x1fbc3338823103d)) (q (w 0x13c09382a305b6 0x207e34084a50946 0x19a2413c38508a1 0x19a2414c3c30852) (w 0x4b440c482b84f6 0xe140ea816b0a36 0x20b6096816a9033 0xeea417c2350ac1))) (q (q (w 0x2064343483187da 0x97c14a48198d06 0x51c2d688189067 0x128c2a1855b0cea) (w 0x84a40cc81f094a 0x15ac2d0481f83c2 0x179432485bc906b 0x68c27b4837800e)) (q (w 0x62a41cc4850912 0x4d40b5483b84d6 0x20ee134883a907b 0x146a41fc2c31071) (w 0xe1417c484189b2 0x21160f081f89087 0x1212423c1d50a35 0x4d423e484989da)))))) (q (q (q (q (q (w 0x17162e385c49097 0x62a2e3c1f10a7d 0x15b429f484d83e2 0x1c3426c8712909f) (w 0x214e1c2845290a3 0x128c42ac5430ab5 0x21662b8818a90af 0x5ba42dc2590529)) (q (w 0x217e033885d83aa 0x19c430c38505f9 0x219603382fc90c7 0x85a433c2c710c5) (w 0x13842bf486983c2 0x21b605b80ec90d7 0x21c6356886f80ce 0x3b2439c1d510b5))) (q (q (w 0xddc22948758156 0x16fc2de800690ef 0x21ee26c875090f3 0x21f63a084d90e91) (w 0xbea43fc06101d9 0x2ac074488180ce 0x56442682249107 0x7ac106484d824e)) (q (w 0x20de41b8176910b 0x11e22f2c5e502ed 0x184c19148878a3a 0x222626c85828c27) (w 0x1e42445c5ad0eed 0x14c077488d8b5a 0x22460ea883c911f 0x1e8a449c22f1109)))) (q (q (q (w 0xf9a2dec5bf0b7a 0x13bc24343e7845e 0x1e8e05a82188b7f 0x16de2dc85b7000d) (w 0x21622dcc0bd078d 0x1084226485989aa 0x225e05c80ec912b 0x168a44cc27b0431)) (q (w 0x9cc10c489b8ad6 0x227e43686c2913b 0x227a42fc85f0e79 0x228e3a488a180ce) (w 0x208a452c5ad10ad 0x1582411c04f0546 0x149c10b48a7845e 0x22ae05e88a9878e))) (q (q (w 0xf1a456c2c30911 0x19c07648af8a4e 0x49c15187ee9163 0x20840fd47ef809e) (w 0x22d60ef81fa9167 0x22de1d5856f0a7e 0x22ca45cc25903f5 0x1a2245dc25907f2)) (q (w 0x78445c48bd84f6 0x22fe45887489173 0x1b1a460c0b70d69 0x1d34461c06710da) (w 0x1d7440c82db118b 0x75414a48c7914a 0x1aa412b87911193 0x1e3446387ef1197))))) (q (q (q (q (w 0x19c07748c7914a 0x231c16f874d119b 0x1eda463c819114a 0x206416f82e5119a) (w 0xad440783ba8f6f 0x1a72467c5650a6a 0xf941dd82bb100a 0x1fbc17688cf066a)) (q (w 0x135412c804f0546 0x21b434448cf8a6a 0x1eb434c869700ce 0x1eb602781270546) (w 0x14d43d68259101d 0x1edc46782db0aca 0xa3a3d6c819118e 0x233e2d5880f84e6))) (q (q (w 0x233c2b288070f59 0x9641b784a70a86 0x7cc29f44a7918e 0x21c437747ad875a) (w 0x206425386f1100f 0x129e16d82e51046 0xbb2438c8530df9 0x13c25382a30f6e)) (q (w 0x97c46486fc8f6f 0x1bec3f788d18d1e 0x7ea469c4a71046 0x22dc19a48d58a42) (w 0x14c1bb8313056a 0xa8c1fc80ef08a6 0x129c12c8819094a 0x234c25185430f6e)))) (q (q (q (w 0xa540ea86a4894b 0x9643f784a50f6f 0x1e12252c8d3094e 0x1294253c29503aa) (w 0x1c02252c8d304b2 0x229441184a5118e 0x1fbe1188560894b 0x232240cc27b0525)) (q (w 0x9ec40f48a584ae 0x231e26c857c916f 0x234e27082630afd 0x10d419187c30c59) (w 0x235e05583c68f87 0xa5246cc1d90521 0x3241e448db83a6 0x129640584a491bb))) (q (q (w 0x1572405c2330ac1 0x19c0b748df845e 0x238e26b851691c3 0x1daa472c0b70d71) (w 0x1d9c0ea85ad10b6 0x216e25288570b62 0x1bca473c27b0d71 0x215c2d8885b1046)) (q (w 0x1e5435c4823894a 0x7f4292847a90af 0x23a6291849290b7 0x11c425648eb878e) (w 0x62a476c5430966 0x10ec1e748ef8a0a 0x23ce016889291e3 0x154c06d83b107a9))))))) (q (q (q (q (q (q (w 0x23de1d483d491eb 0x125247cc0db0e6d 0x19342fe48fb88da 0x158247ec61d0bfb) (w 0x50c10648ff8972 0x89a480c17d03da 0x125a481c04d009e 0xa8c3f249058a46)) (q (w 0x241e23884aa8fcb 0x582484c4b70ac1 0x1fec112890b837a 0x53c24c490d8a7a) (w 0x894481890a921f 0x242e06c83d5044e 0x1044488c39708d1 0x245626b858c9227))) (q (q (w 0x2002105c20b0915 0x242e485880181b2 0x3da48bc4d90afd 0x12cc2b04919804e) (w 0xe1c17f491b8a86 0x247e48283c6923b 0x12b2490c40d0b25 0x153c2584923808a)) (q (w 0x249e1a58468924b 0xf422e2c5c5000d 0x10f41e84929886e 0x24b60ce848a9257) (w 0x89a497c06505fd 0xb341e3493182ba 0x1c4c06486c29267 0xa161438284926b)))) (q (q (q (w 0x88a49bc18304e1 0x15ac14385a3037e 0x10f43da42878a9a 0x7540e986609273) (w 0x24f61c3851a9277 0xb3449fc46d092d 0x7ac143883a9283 0x10c023807c9287)) (q (w 0x39400880e2808f 0x396025822281c7 0x162a400c20f1001 0x97c34849458902) (w 0x32438b49478e2e 0x14ac2d449498d8e 0x4a40fa45a78b4e 0xbc615182f083eb))) (q (q (w 0xbba285c4d10a15 0xa9c23942ef8546 0xbb615182ec88e7 0x57a162c2a10589) (w 0x49c0b0415f824e 0x13d626784f482c3 0x50a27bc4cf09ed 0x4940a04143824a)) (q (w 0x51609281448283 0x156a1f3c54707cd 0x151c46f45a98a8a 0x252e2a2856091bf) (w 0x13a2275c4c709d5 0x131c27344e9898e 0x55e090815689cf 0xaca157c299055d))))) (q (q (q (q (w 0xa6c16a42b38532 0xb5e14d82d685ab 0xac227fc4c909fd 0x132428042b18532) (w 0x11be265846e8a03 0x242209cc11f0271 0x32444c49098a86 0x8a629782289133)) (q (w 0x2402426c5511099 0x14bc4864901830e 0x25361fc844c921b 0x1a485c20f1215) (w 0x16ec00345c38b86 0x1e2e080068b77 0x5da2e0c5e102ed 0x179c0bb45e18bc6))) (q (q (w 0x178e307832282ef 0xc8a2f3c6110645 0x185c191460f8c2a 0xc8e30c83228c23) (w 0x1812237c63508dd 0x192c31546058c96 0x170632585c08c2b 0x18e22f1c64b0bc5)) (q (w 0x19342dd46178c9a 0x178632685e08b77 0x17222f3c64d0bcd 0x19242eb45c98c92) (w 0x176632485d88baf 0x18222ffc6490bfd 0x190c31046098c92 0x1e32180068c33)))) (q (q (q (w 0x183a0bbc64302ed 0x18c4300460f8c86 0x182e318860a8c03 0x18a2310c6310c45) (w 0x18c431746238c62 0x170e31885c28c53 0x17da308c6310c21 0x17e42e945f78bf2)) (q (w 0x177e2fc85de8ba7 0x17322e5c5f90b95 0xcac00d45cd8bf2 0xa96152801a8657) (w 0x6a150c2a10035 0xa5c00d45f98e5e 0xa8e151801a852f 0x6a153c2a70035))) (q (q (w 0xcc400d4327864e 0x18ae393801a8663 0x6a317c71b0035 0x1ccc00d46318e76) (w 0x18e638f801a8c6b 0x6a321c7050035 0x19cc00d46498e56 0x1936391801a8c97)) (q (w 0x6a339c6ed0035 0x1a5400d465b8cb6 0x6600c83348037 0xcd234ac6cf0669) (w 0x5419a400f801e 0xcd636f8694802b 0x17e2239c12b08e5 0x1b3414b45f98dba)))))) (q (q (q (q (q (w 0xa9e09582a6852f 0x18aa237c12308dd 0x1b44317462b8db2 0x18c637386308c5f) (w 0x18e231ac6e30c69 0x1b2c32146398da6 0x192636d86488c87 0x1932325c66b0c95)) (q (w 0x1b24339464d8daa 0x194e329865a8ce7 0x88200dc68d0035 0x154c485465b909a) (w 0x1a5609a885a8d1b 0x1ec2367c4d70915 0x96435446ed84f6 0x78c41b470584ae))) (q (q (w 0x7ec099871b83ca 0x6439b471f83fe 0x1c8e3c4800f002a 0x1c9e13d80c90429) (w 0x52395c5510959 0x163a397c439087e 0x1cee27a8733834a 0xa523c4c2850fd1)) (q (w 0x136449e484d84ae 0xd043f0485b83b2 0x11ec23e84c70322 0x1bbc16686f68683) (w 0x16940e082889217 0x21e249ec56b106a 0xf141e483a7059e 0x10bc2168610929f)))) (q (q (q (w 0x254e0ec829292a3 0x255612c825f0d1d 0x1c1a39dc73b0b15 0x1cea4abc6b504f6) (w 0x15ac4acc3bb069e 0x257620687b312b7 0x19ca4afc25f0f29 0x1e524b0c0d501a2)) (q (w 0x1840b8496384ae 0x2d4362496583ae 0x245c290881a92cf 0x25ae124829492d3) (w 0x7b44b6c02d0419 0x17ec15849019202 0x11ec23c85e3026e 0x11ec28e857c92df))) (q (q (w 0x25ce1c282fe92e3 0x13d24bac38308a5 0x8341a989778346 0x14ac298858d0b1e) (w 0x52c0a888368a63 0x25e62b585a4906f 0x25ee26b84f90a2d 0x83401681a30285)) (q (w 0x25f62c9858f0a6e 0x25fe096814702d5 0xc8a4c0c0af10f1 0x146a4c1c37d0706) (w 0x11323ecc4530fb2 0xa0c1f88985884a 0x260c2f685f304ce 0x8ec2f585c10bc2))))) (q (q (q (q (w 0x8ac1e5853e930f 0x13e40a3846b0b56 0x4c428b816b08f6 0x5ba4c4c55309ba) (w 0x16824c5c0ed0422 0x145a4c6c4f90842 0x5aa4c7c4c70992 0x17424c8c121023e)) (q (w 0x1402003c0cf000e 0x18f427540cf8c8a 0x7a410a45d18c22 0x152c4bc4993815e) (w 0x265e05680e8932b 0x17ba4ccc05302e1 0x1a724cdc26702ee 0x294348499d814a))) (q (q (w 0x268605a80ec933f 0x11e423d81370561 0x22f645e82929347 0x26244c3827d0d11) (w 0x9cc45e899f03d6 0x7dc4ce8293052a 0x1f644c789910aea 0x3a24c4c0a50ad6)) (q (w 0x16f42f2499f815e 0xa4c13a82791316 0x267c4c8829504b6 0x11cc16f830a8b7b) (w 0x7ac2c8853f0772 0x1abc35a805309ae 0x9f40b785170d82 0x7dc4c381b10372)))) (q (q (q (w 0xea44c789910aea 0xa4c3ec838506ee 0x26242de829504b6 0x26262b5854b131e) (w 0x1ac24cfc14f092d 0x2ac3f949a584f6 0x29c07482970fe7 0x26943818553012a)) (q (w 0xa6c43187190526 0x1ada4c4c3a91312 0xc2a4d2c29304f6 0x18e400a89a785ba) (w 0x29c20b84070772 0x14c26b8591012a 0x6c40dc816f0a2e 0xb8c25849a98eae))) (q (q (w 0x1eb43a9822b01c2 0x13e4235846d028e 0x64c28b847b02d6 0x1cf44d489870332) (w 0x15343ec8377070a 0xa4c14a82730ad6 0x1d444d2870903d6 0x26444c789890e3a)) (q (w 0x261e2ba81f701ce 0x1e7a4c4c3530b1d 0x105c3e949a985b2 0x19c4b380ec9357) (w 0x5c423b851a92cf 0x19c1c282ff135b 0x261e4b58986935f 0x3b24d8c14d042d)))))))) (q (q (q (q (q (q (q (w 0x1b5a4d9c0550166 0x1b5e08f812308f6 0x26024dac3670a29 0x7544c349818172) (w 0x26de0b380ec930f 0x1ce44dcc4d908f1 0x26ee14c829f0e4a 0x131c266857f0f15)) (q (w 0x26fe2b38982937b 0xc8c28c836708a1 0x25ba4e0c98f1306 0x15f24b7c51d0ace) (w 0xfe44ce49c3899a 0x3a43f98630933b 0x152c3a68095014e 0x1fce1d48777135e))) (q (q (w 0x5c423f805b0561 0x14040dc8292938b 0x19044d1846d138f 0xfbc2f185e70bf6) (w 0xdf41c1896f0afa 0x13644d7851b0a2e 0x109435d496f931e 0xa5412785eb1382)) (q (w 0xe0c226898f1322 0x9f435d49af88a6 0x16024d7c9af0526 0x152c2d549c18ad2) (w 0x138412e85829393 0x7543f9896f135e 0x25bc4ce89871376 0x261c4dd81d50fe6)))) (q (q (q (w 0x1d740ea896e8fe7 0x261c4dd87f30ea2 0x13f40a584948fe7 0x23e606e88f892df) (w 0x154076803b02d9 0x178c31b84e8930f 0x131c0c8833d133b 0x2676263899c935f)) (q (w 0x268a4e5c5e30c35 0x18742fe85e7053e 0xb7c1e749cd871a 0x64427449cf8a9e) (w 0x273426589a293a3 0x18742fe861713a2 0x109436149cd871a 0x274e179835d139a))) (q (q (w 0x3b42a980ab1021 0xcf423f81690e26 0x274e21089d30672 0x27560768167042d) (w 0x16ec4ebc05b01dd 0x14944ea80af0172 0x185c4e886d71346 0x273430e83210bfa)) (q (w 0x18b421a4321871a 0x2bc05c80b50b76 0x1b5c292813713aa 0xce419e847908fe) (w 0x274c19083170632 0x1fcc0e982f306ba 0x220205cc44d08a6 0x11ea190c29b0532))))) (q (q (q (q (w 0x23343a446d78996 0x2e605c87f31347 0x270a4e6c0b50d8d 0x47c0b649c3898e) (w 0x63c2c141218242 0x27024e9c4e5031f 0x221c2be49c1849e 0xe32443c4e30672)) (q (w 0x270c2f48621119a 0x2704229888706ba 0xac447e838c8c43 0x48c090847d00ce) (w 0x7243108003023e 0x114c443835d13a6 0x47e2a588108007 0x2e43f981d30005))) (q (q (w 0xf424b4003889a 0x6bc0d588fa8173 0x48e236847a8243 0xac2310c3670925) (w 0x171430180ef00ce 0xee01d80b891fb 0x11e205cc3390561 0xc641c649d388da)) (q (w 0xd0c4ce431d863a 0x5d61a0847b02ea 0xd0619f834308fd 0x27444cec5eb0c7d) (w 0x265c2e249d5898e 0x27661ee87c30646 0x9dc147823f021d 0x43e4d988790bca)))) (q (q (q (w 0x5d211fc16901dd 0xd041ee89d90996 0xac44e8847e82eb 0xe3430e85fd0c2e) (w 0x48c0ab46178682 0x5d430b84508c3b 0x185e21586c282eb 0x1b0a4ecc10f000d)) (q (w 0x11441b089d9015a 0x19c0ba831f0c2e 0x3a44c381cf01de 0x8fc4eb81d30392) (w 0x11fa0bac0030fe6 0x171431f89d111fa 0x3a405789d70682 0x1fcc0ba823f130e))) (q (q (w 0x1fcc37087310006 0xc7e26386d682eb 0x1a2a30bc0a50d25 0xe34228468b814a) (w 0xd84228438d886a 0x1c191842b021e 0x29434446d78b8a 0xfd436b80ad13a3)) (q (w 0xfe4345861707de 0x1b5e4eb8987063e 0x27661278277051d 0x84a36bc6d701d1) (w 0x17a40b3852504ea 0x23f42e180ef08fa 0x2bc0e781c9063e 0x261c36b80e913ae)))))) (q (q (q (q (q (w 0x1a2c1fa81c9039e 0x5d411f83f90c2e 0x25431540038006 0xea41ea80a705c2) (w 0x8fe466874082eb 0x1c342a980ab02ea 0x2d435d417581d2 0x225a0bac17501d2)) (q (w 0xc0ba431f80aa 0x6400a862a8007 0x6440c74175801e 0x1a2e0868282831f) (w 0x4dc14180ad021d 0x11441bc8361138a 0x17842fd85f30d16 0x8ec4c887e10b82))) (q (q (w 0x2742087c2950526 0x3a4149810f04fa 0x1a82087c29504ba 0x15ec0878361814a) (w 0xa541fa83ef07f2 0x5ac4c3861c821f 0x17842ed81310332 0xa0c4c885f30bea)) (q (w 0x176e14982950476 0x27140ab85df0c05 0x4dc02d81708bbf 0xfe430b810e8c3b) (w 0x17a44cb85c2821f 0x48c03385de8d17 0x6640b581710682 0x176c4d9868b0262)))) (q (q (q (w 0xa54149823b1322 0xaa41dd45db8c3a 0x132c23c83a90bbf 0xc74228468b898e) (w 0x10d4228431d87ba 0xc741ff83150676 0x17c430a86190c46 0xc7613385ed0bde)) (q (w 0x17be149827d0d85 0x11e412d899d09d1 0xa6414f83170c2e 0x43c34585ef0bb6) (w 0xa4c11d899107da 0x59410b410f852a 0x27140f480af062f 0x17042f485fb0b86))) (q (q (w 0xd84033861d1322 0xfe42bd825d0c2e 0x844074436187ea 0xe32108c13102d6) (w 0xfdc30d86330636 0x17042f583f10b7a 0xd843458211063a 0x9e413d806700c2)) (q (w 0x7dc087831f1316 0xa4c11d899107da 0xe00187f3052a 0x5ba087c0a70c61) (w 0x5741154211828e 0x1084441811e8637 0xe001811f889a 0x1a2218ec10d01d1))))) (q (q (q (q (w 0x64151431f8836 0xc3f9877286c3 0xc3f987588007 0x7240e785e88007) (w 0x3c00a8638871b 0x11422dec7570032 0x17d414145db86f2 0x17c603388748bdf)) (q (w 0xa4a2fac06705fd 0x9d4147461584f2 0x14cc2d54617849e 0x186e13d87a28c33) (w 0x188e2a988f907a5 0x154c17080dd07a9 0x1b5e15a830a8d17 0xeea3f9c0b501d1))) (q (q (w 0x11b423e48fd8a6a 0x267620b8722930f 0x50a4d9c3a9139d 0x50e117888511e6) (w 0x1132479c13108fd 0x273e1dd89c587da 0x1aea30ac1c90c29 0x16b43ea49d184f6)) (q (w 0x27764ab829293b7 0x277e3a481d5041e 0x16aa4f0c42108a1 0xda41cf49e386e2) (w 0x4a4092820c93cb 0x2ac16383d893cf 0x294053801a93d3 0xb64170836093d7)))) (q (q (q (w 0x27b612f88c886c3 0x1e1400c80150c69 0x27c613d880c93df 0x15f24f9c25f051d) (w 0x97414a49f58ace 0x27e6035831093ef 0xcd24f5c09513d5 0xa9c1518129109e)) (q (w 0x12a40df815e909f 0x1fc41d0415f895a 0x134c23947f18622 0x27ee12488c888e7) (w 0x27f6096814f02d5 0x29c17080950545 0x28060e0850a93ff 0x276a4cac995106a))) (q (q (w 0x10418549899312 0x245612489149407 0x2102502c3b10549 0x8bc2af4a0783aa) (w 0x250c0a14a098a82 0x68c4494a0b845e 0x15ac4a18a0b0b1a 0x1ada505c22f0b5a)) (q (w 0xf3a506c75913e2 0xa4a4ffc3a913fe 0x9ec36241218242 0x18861658620941f) (w 0x138e15584e308f1 0x2d4508c27b0429 0x28561a782c49427 0x54e13c81530425))))))) (q (q (q (q (q (q (w 0x170c4c08155042d 0x124a50bc5e90bca 0x114250cc35f06b6 0x11041e74a1b8856) (w 0x287e28f8580943b 0x12a4411c8230955 0x9642bf4a218a82 0x127c1b882ee9447)) (q (w 0x289e214844c944b 0x1f02514c5b30abd 0x136428b47c18b62 0x28b62a6889a9457) (w 0x1cea517c5471451 0x15444984a318902 0x28ce51285a09263 0x2222491c0431245))) (q (q (w 0x3641e9488984b2 0x28de03682a4946b 0x124a51cc38908a5 0x112a165c4fb0596) (w 0x24143cb4a3b8852 0x28f62a1855c920b 0x28fe25484a50955 0x1212520c42908a1)) (q (w 0x23b2521c4b308e2 0x3941f34a4582ba 0x146a072c1eb0a8e 0x11c451f43e7870a) (w 0x1572523c5430966 0x26e22aec5430966 0xea41dd4a4988da 0x29362a089789497)))) (q (q (q (w 0x23da527c2bb0775 0x108c2264a5181ba 0x63c14a4a5387de 0x11c429f418f84ba) (w 0x295e12c896894ab 0x119252cc02f0775 0xa6c4214a5b81ea 0x2d435848438532)) (q (w 0xa7414d88d694bb 0x140c16d84a894bf 0x96414742db8a92 0xa7414d83c694c3) (w 0x299621f85a694c7 0x299e00c800f052d 0xbea4c3c135130d 0xf52534c2990536))) (q (q (w 0xa644254a6b8a9e 0x68c0a0484b853e 0x29be28184b094db 0x16423e8c54f0fa1) (w 0x284c3584a718836 0xf4c1b783d494e7 0x29de2a283d294eb 0x2152526c5ad1499)) (q (w 0x9640fc4a79896e 0x29f60fb823494f7 0x29ee0f0813514f5 0x22da53fc44314ed) (w 0x12cc42a4a81829e 0x16c42a0855a9507 0x2a1e1d483ce950b 0x2a261e7804d07a5))))) (q (q (q (q (w 0x2a22545c34f09e9 0x11e2546c5450752 0x12c1ea4a8f8aee 0x2a4e27881409523) (w 0x2a5614e829b0785 0x28062d08a010b49 0x3a43384a978a82 0x2a6e1d489aa9533)) (q (w 0x2a6254ec2e707b1 0xc3a52ec67114ba 0x14d45444a9985c6 0x1ee43494a9f8a56) (w 0x298e531871c9543 0x299a551c3a90fa1 0x13da533c72d002a 0x10fc53341a7834e))) (q (q (w 0x1c0c0508a5c954b 0x26c539867094bb 0x2974375870303c2 0x10e42b783ea94e7) (w 0xdac1b685a6954f 0x1bac5398aa09553 0x162a381c70314ba 0xd2c1dd8a5d8a6a)) (q (w 0x97c1484a73868e 0x21ae12e886a9543 0xa5a555c3af1511 0xd245394aad8122) (w 0x2abe0ea851894e7 0x2a54558c4290d61 0x2ad61d887d09567 0x252a556c09f1559)))) (q (q (q (w 0xdac185494b846a 0x2ade06b83d100da 0x27c06b80d3052d 0x2ae61d4854b07a6) (w 0x1baa55dc2ef079d 0xaec5254abd8142 0x2b061d783d2957f 0x2b0e2a980d91021)) (q (w 0x36455c836f11ed 0xeea55cc7030aa6 0x299c1d783d307c2 0x1c0c2a980d91572) (w 0x1c844a6873894cf 0x1a4c210840b082e 0xea404d83d30776 0x299c38180d90aa6))) (q (q (w 0x1224014829694cf 0x88429d81f30086 0x1212014c703044a 0x14ee29c848914da) (w 0x2132536cab10e41 0x11c4394849702c6 0xa6c0ff812d0912 0x26c3498257053e)) (q (w 0x2ac6381822d0dd6 0x1c7255cc09f0a75 0x1c62559ca671566 0x2acc3904ac594d2) (w 0x2b1e12b828e9567 0xf0c08680a10dd6 0x44c3588693078e 0xa7414d8a5f01ee)))))) (q (q (q (q (q (w 0x2acc533871d1562 0x1a4c20787d694bf 0x92412c82570e72 0x15340148273051e) (w 0x297c5588ab30e06 0x1c45624029957a 0xa402080d1052e 0xa63818a5f00a6)) (q (w 0xa3252fc06d01ed 0x26c34981d504ae 0x125c0a3822104e6 0x2af4381829f0536) (w 0xa7414d88d70e52 0x1cc425a8a670e3a 0x29b41e140298052 0x19407b8659022e))) (q (q (w 0xa7414d8a6900a6 0x299c38e80290e32 0xa6c533871d11ae 0x1fb42d54029853a) (w 0x19663f6822a853b 0x75404d884d0d25 0xa411686eb0e62 0x9cc14640298e06)) (q (w 0x2ac06c8a6291af 0x299e2a9822a94c7 0x157a536c1b509fd 0x212c3924ab18b5a) (w 0xeea014c0291567 0x16bc3d94ac5881a 0xa455e4ac9881a 0x2b2e2a387ee8053)))) (q (q (q (w 0x173a425c84b1579 0x892566c25904be 0x28413986eb116a 0x15345668703051e) (w 0x153438148b58e06 0x1ca4139831a959f 0x5a40ef8497051a 0x2ab40ff81fb02ca)) (q (w 0x1bac12c829f0536 0xaec38c8a69045a 0x22d4014884b0e4a 0x2a9218dcacf0e06) (w 0x1ecc2d2834f0872 0x1534206856b0b5e 0x1f5c3d981a5050a 0x1cb4366840d0b5e))) (q (q (w 0xc6c39c80290e06 0x1c6415d8ab28637 0x1c8401487311086 0x1c0c5318abd0636) (w 0x151c25c87ee8053 0x1ca62ec81568637 0x19c23f7c1a10281 0xc2a190c0290642)) (q (w 0x1eac10b484380de 0xf4c1758a049097 0x12a245ac54f07a2 0x15442e34a058a92) (w 0x12be2a484ae8b8f 0x192a018c0310281 0x1a0400780150032 0xe441cb801494c7))))) (q (q (q (q (w 0x14d41058590954b 0xa14516420b8a72 0x2ab63d58214945b 0x9040c54ab3817a) (w 0x2af62c7858b034a 0x27be3c2800f13dd 0x287238dc71b03f5 0x122a50ec54b075e)) (q (w 0x102c3e94acf89e2 0x26c606589b08fa7 0xb5a568c5e90b86 0x16c42af4ad386b6) (w 0x290256ac22f0a8e 0x3641ea4ad7870a 0x26440ea86e095b3 0x16ac21083c48dc3))) (q (q (w 0x241e0ac89069323 0x3ba56dc4d708f5 0x4ec2df4add80c2 0x2b7e29c881c8b7f) (w 0xfb426b82490b21 0x2b86229851b052a 0xf62571c4210b4d 0x8cc2af43d98a6a)) (q (w 0x2b9e1fc845295cb 0xbb2574c3f90b9d 0x2bb62558aeb86e2 0x212a577c34b0909) (w 0x9243fc4af1817a 0x28be1188a2e8ff3 0xffa579c36b08d1 0x15444834af58676)))) (q (q (q (w 0x10841bb8450920f 0x2ad60698ab495ef 0x19c257cc3ed14b1 0xa7c23740298052) (w 0x69e1aa81a688df 0x29da072c22f01c9 0x150455846718752 0x28fe2a18a3e94ef)) (q (w 0x295253fc3a914fd 0x154c5284ab18a86 0x26be28989ae94a3 0x25724c4c56b1311) (w 0x131c2e8495d8b5e 0x26562a589948ba3 0x77257dc1d113ed 0x26220edc1db02f2))) (q (q (w 0xcec44341dd8b5a 0x262609a81b6910f 0x2bf630985ff0561 0x164a57fc14f042d) (w 0x53c4a04b01869e 0xe9c05883c69607 0x124a583c2cd160b 0x2c2e2368b09859a)) (q (w 0x5d2586c0bd01d5 0x153429f41758ee2 0x18b42194b0f8ad6 0x7a410b462d8bce) (w 0x6d42804b118186 0x13641fc85829627 0x165c2ca853e962b 0x12c426888ee8b2f))))))))) (q (q (q (q (q (q (q (q (w 0x65427448ef8a92 0x11e6291847d08f2 0x20d2274caf308c9 0x6d428c4af38b5a) (w 0x6442e84b178356 0x210a58cc5150a32 0x10b41e24843857a 0x183416b4b1b816e)) (q (w 0x114419d844c8c1b 0x1c7e370871e963b 0x16da41bc6e1106d 0x1b842dd45b78dc2) (w 0x171637085c48b77 0x170a43cc6e110f1 0x1b842f445c38dc2 0x17ae37085ea8bd3))) (q (q (w 0x17022f2c6e10bc9 0x1b842f045c18dc2 0x5de37081768bc3 0x1a4a7c6e1129d) (w 0x1b843f040078dc2 0xe36370838c8fc3 0x27524cdc6e11335 0x1b844c049d58dc2)) (q (w 0x285e3708a169303 0x2b4238dc6e10e35 0xde43f046e18dc2 0x183e307862695a3) (w 0x170c2f44af595ea 0xb7c10f84ae963f 0x4d43a8421f9546 0x12dc10f89089643)))) (q (q (q (w 0x2bce2a08af2843f 0x1932591c3850a31 0x1d9400c800f002a 0x2c9e2e28322964b) (w 0xa3c14a82750719 0x154c06d83d29653 0xd345804b2b8762 0x9c1a4830a869b)) (q (w 0x162a580c2b514b2 0x18941fe4b2d8a6e 0x16ec06643fd8bc6 0x5e40c1826e819b) (w 0x109c21186128307 0x133c26a858c8c4b 0x6d42e085fa8b1b 0x146c28b80210172))) (q (q (w 0x94c41e817108fe 0x4d426c896904c6 0x2cc60338b0c965f 0x2cce0f0814f0425) (w 0x1e8a2c6c58d0f19 0x53c0b747a3829e 0x2cde15d84c0966b 0x2aea59cc54511fd)) (q (w 0x2cee2a28a8d0752 0x133c2438b370915 0x13843f04b3789a6 0x2cfe0a78868967b) (w 0x53c5784b41817a 0x20f60a7883c95e3 0x1c442a684450b55 0x2d162a485a29687))))) (q (q (q (q (w 0x18325a3c0030df5 0x29c4351460d8b8a 0xc42424b498f1a 0x133c0bf8031890e) (w 0x30c1e24b4b89a6 0xbc04582a28187 0x92412c858c805f 0x96412b8b488117)) (q (w 0x163612484cf09aa 0x29625a4c3a91589 0x2d3e2068b4d8752 0x16aa5a8c27b0d81) (w 0x2d4e26884d5087a 0x156a5aac2590519 0x2641384b578b62 0x9743f04b59841a))) (q (q (w 0x9cc055822a96b7 0x2416166890496bb 0x247e16980cb123d 0x2a425afc06702e1) (w 0x17ac3234a91809e 0x2d8e02782ee96c3 0x1f825b2c12d03f1 0x15042b04b6789fa)) (q (w 0x2dae2a3855a96d3 0x151c5b6c2310abd 0x150414485a296df 0x2dac2688189030a) (w 0x4d40914b6b89aa 0x1dc45b9c4d916e3 0x2daa5bac6fb1696 0x2dd43c24b778b5a)))) (q (q (q (w 0x28fc3bd8b690466 0x2ddc3c684d309a2 0x2dd42d8876496eb 0xb344324b7596d6) (w 0x260c28d4b79870a 0x203452982790bd6 0x75412e824f16f7 0x8bc38880031192)) (q (w 0x1d945b4872d098a 0x11d45ba86810b62 0x1e345b5878509b2 0x21cc37d4b6b96ee) (w 0x1e145bb878d16d6 0x1c445a8880c96d7 0x2d2c3c28b69045e 0x7fa5a5cb6b0ee2))) (q (q (w 0xb141dd4b51825a 0x26c3514b6994b2 0x26c20f4b6b87f2 0x111454b4b758776) (w 0xccc19784d516ef 0x2df65a584b7088e 0x93c0a18b7b0e21 0x232437d824904ba)) (q (w 0x1cb4262817f10e6 0x1e3426c875703aa 0x12e43b88b7d0b5a 0x2d1a0a1c7851696) (w 0x27fc37d4b4790e6 0x16ac139829104b2 0x1a045b5844d0842 0x13542d6878d168e)))))) (q (q (q (q (q (w 0x12e40ea86df09a2 0x1f8c2a283bd1696 0x16420a1c7850286 0xa4622683ed12d6) (w 0x1e140a188270e8d 0x50c210829c8287 0x1e140ea84d109aa 0x1f043b241438a82)) (q (w 0x22c14741438286 0x614144822f0df6 0x155c2d182730312 0x13545a581430ab2) (w 0x754146408b89a2 0x616096848a8287 0x112a2abc02d0281 0x170431b49ff87de))) (q (q (w 0x4c40e781708c6f 0xe3e4e5838e968f 0xb4e0a882d3127d 0xdfc17f833f08a5) (w 0x2d2e1ce84629397 0x2dae2f2814d10f1 0x21e25bdc4cf1591 0x1542f28991074e)) (q (w 0x21b44ec80b700b6 0x134426a86c104fa 0x1b06139872d098a 0x15243888af10ef5) (w 0x2d4a360c6c10a9a 0x9cc36087570a96 0x138434082930d83 0x2bc63c28b7b0f1a)))) (q (q (q (w 0x1c443bd89fd166d 0xa74045854d0a92 0x134426a8af10842 0x2dec3c684d90ee2) (w 0x22e3c281d50f0a 0x1e3434089f70d81 0x754149876516f6 0x21ac2f2429d8f0a)) (q (w 0x2c4410b88790a42 0x2f40a7805b00aa 0x1c443bd8275166a 0x152c2a685490eae) (w 0x135413981b90b56 0x108439684c509a2 0x22c3408517053a 0x1e143b28b7b0f1a))) (q (q (w 0x159c1ee857c8117 0x7540458292853b 0x1354148408b8f0a 0x260a148c08b099e) (w 0x133e226845107de 0x51c0a788ef0ef5 0x2f41e4884b058e 0x134c0c486df02fe)) (q (w 0x134426a83bd1686 0x1a042238333065e 0x1dc20bfc2730116 0x29455f86fb165e) (w 0xfe41c286a30e8e 0x1d5c226845107da 0x1314148878d02fe 0x17120bfc7850116))))) (q (q (q (q (w 0xa4a0c4c0b10176 0x6542f4417f82fe 0x260c24a851b0372 0x170c2e2852503ce) (w 0x1540b58b11042e 0x2f459a814f00b6 0x1d5c388877b0846 0x16ac2a5854d0a92)) (q (w 0x131426884d504e6 0x1e1404586810e5a 0x22e149817f0842 0x5fe2b482530afd) (w 0x22e3c281d50115 0xa4612e81d10519 0xbe2197c5c90bc9 0x1682199c35d06c6))) (q (q (w 0x28404544c58b6a 0x134628e84948117 0x10a406487ab0e4d 0x13560aa891e89a7) (w 0x12560d881b90929 0xa3440f816303f1 0x163404586fa82c7 0x4c42f4408b894e)) (q (w 0x2ec07544a78c22 0xfc0b740eb80aa 0x14622c6c2d70072 0x3a22e4c36706ba) (w 0x16bc4bc4681816e 0x1396272857e8d47 0x5b40b881ab02ad 0x5b62b4857e82af)))) (q (q (q (w 0x2262360c5150f05 0x76428d46df829e 0x139612e84e48df7 0x263a388c24f02d9) (w 0x574256472d83aa 0xd6c1b285148e8f 0x4bc12a81fe8eaf 0xb34308846e8ecb)) (q (w 0x153411542c98592 0x13ae1a184ea88df 0x1dc613b827d0bc9 0x1fba3bdc5af0ecd) (w 0x1e16245802b8056 0x1e3609481270445 0x986097826103fd 0x166167805905f5))) (q (q (w 0x502167c1d515c1 0x22c0c547ab89de 0x1fbe045883e8317 0x20e232dc08b0cb5) (w 0x22c14248398116 0x20ee045883a850b 0x1e2241fc08b1285 0x22c00747898116)) (q (w 0x560458014801f 0x1cba00cc08b0031 0x22c505472f8116 0xd860458360923f) (w 0x28b24a1c08b1579 0x22c55249fd8116 0x146c0d785008117 0x3c3394a0b8a2a))))))) (q (q (q (q (q (q (w 0x2a9613c85e8945b 0x2af600780190c85 0x28b2570c0190c61 0x10ca516c019002a) (w 0x160a219c3150632 0x14840fc4af184b2 0x3c00a8ae0965f 0x92c12a85e895c3)) (q (w 0x2d0e5978580966f 0xa3a5a9c4f90b4d 0xdcc2224b7b849e 0x6a5bec9791136) (w 0x2dfe0078019002a 0x1b2a5c0c83b0b1d 0x1b2e09481270ffa 0x1ff608981170c9d))) (q (q (w 0x146255ec0151579 0x7341494b8389fa 0x68c0c54b8584f2 0x2e2619d82f8970f) (w 0x1b12576caed0959 0x16b43e24b8b8852 0x2e3e05e80e8971b 0x1e6419184d50b89)) (q (w 0x121c1a784f689ab 0x276a5c9c4891723 0xf225cac1dd09ea 0x2cf25cbc42705a2) (w 0xd7c28b4b3d89be 0x2dc3614b998a36 0x2e760f6818a9737 0x19525cfc7c10ecd)))) (q (q (q (w 0x18e08a80ed00c6 0x122208ac2c70785 0x240c1514ba18a5a 0x18de31b84e69747) (w 0x89a5d2c8790ee1 0x9d455240d181a2 0x2e9e00f81fe954b 0x15ac2d1837312f1)) (q (w 0x2bae575815e92f3 0x2ea6163814711d9 0x1a525d5c2610e3d 0x156a3fcc1ff0ff2) (w 0xe4c1864bad8972 0x67e0cf8140975f 0x1eae24287ab0911 0x1b12025c04b0959))) (q (q (w 0x5431744ad816e 0x21225d8c019001e 0x240a04849856e 0xc40cd84869767) (w 0x1a0c5b78712976b 0x2ee6285889a976f 0x249e2c589270e75 0x1b0a5ddc5c3166d)) (q (w 0x10742c54bbd8852 0x9ec356441d89da 0x2f060f187e0977f 0x2ee25e1c34b0e75) (w 0x9041374bb992f2 0x2f0e5e1858a8483 0x241a5e2c1cd166d 0x1ca43b849078a0a))))) (q (q (q (q (w 0x13ec5b3472984fa 0x95401b872896cf 0xa54149889102e2 0x7e2394c13503aa) (w 0x140c3d34bc7825e 0x2d2e08b8b4a9793 0x2c6a4eac19113a9 0xa40664b1b874a)) (q (w 0xa6e14d860c819b 0x2cf214fc29f0591 0x13245b342c9898e 0xd3c51885628c1b) (w 0x10342c5852f0776 0x158e2d9855f0a56 0x247a14fc4cb053d 0x16cc53c44cb8dc6))) (q (q (w 0xe0402f8b269463 0x14ac29b822a964f 0x2d9e0368310967b 0x2c9e17c8b2705f5) (w 0x8343ea8901170d 0xa1e1168287107e 0x121a480cb610a01 0x7ac1434b618b12)) (q (w 0x2e1e0a7885c850f 0x11c425985031441 0x1f262a087c89797 0x2f360e881cd0bd5) (w 0x1d2a5e7c6810d89 0x156c3a54bd1919a 0x1fe609a87f897a7 0x201412b86a70836)))) (q (q (q (w 0x156c3ba8bd58dfe 0x7940fe4bd78aa2 0x2b4c1ef83c283cb 0x1a520fec60b0c22) (w 0x15ac3cd83df89ae 0x16b4569c775100a 0x2f642d686fe97b3 0x106c34b4bd797ae)) (q (w 0x95c0338bd98b1e 0x2f6e40280ef0492 0x8fa5eec4290d75 0x16cc2ad423f97b6) (w 0x1cfc2d98bd297b7 0x15ac2d6823e97a7 0x1bba11fcad3096e 0x1bfc25b8ad3919a))) (q (q (w 0x1a04361423f847e 0x8fe11f8bd697bf 0x95c333841b1719 0x19b433d88050492) (w 0x1c1a11fc23f0d0a 0x3bc03387f7096e 0x8fc38a866f046a 0x207401687aa847f)) (q (w 0x12cc2388bd78576 0x218c5d488e097c3 0x95c5ec4ba983aa 0x15ac2d682950492) (w 0x2f844d181d51752 0x2f844668bd297b3 0x8fc259854317b2 0x171c1d5872297a7)))))) (q (q (q (q (q (w 0x15ac48382db0316 0xaec40e84850346 0x1b9423884b51092 0x8fc5e9871517a2) (w 0x1bcc5d486fc85b7 0x12cc5eb8bdb0dde 0x11c416d86ff0a86 0x290433442db847e)) (q (w 0x2f4e27c85189753 0x2f860ea8bd9870a 0x19e43418be3948e 0x12cc5eb8bdb0cea) (w 0x11c416d86850a86 0xb4456423f847e 0xfb45de844c85b7 0xa540b481fe97cb))) (q (q (w 0x2f9e34086ac82d3 0x1cce2b587330f65 0x89a5f4c24b0719 0x1b0a5f5c129024e) (w 0x89429b859111c6 0x106c14982730372 0x95c59b86890392 0x1afc2e181690492)) (q (w 0x2ac05886b10d5a 0x3ac07780e900b6 0x155411c85510d02 0x5a634086af047e) (w 0x135c27786950cf5 0x199c1398a710cb6 0xa5442682930492 0x196e2b5868303aa)))) (q (q (q (w 0x6e44c883a50fc1 0xdf426b851709f2 0x9cc3ec8a710706 0xa4c124824b0cce) (w 0x1a0c0ea8295109a 0x154433f80290ad6 0x8e43b2865b0156 0x19d232dc5550cda)) (q (w 0x196c33749919646 0xa4a11fc23f02d2 0x55a32dc28f178a 0x4cc2e14bc58266) (w 0x11c425a881c97db 0x13b4160848a97df 0x2fce05b86ac97e3 0x1a0a5fac2490fad))) (q (q (w 0x10345fa81691192 0x5a60b4823f0cf2 0x17ba11fcb8b0899 0x101c4ce417782ee) (w 0x101c20b8b7e8bdf 0x3a45ae828e933b 0x14f44ac8b2c96bb 0x96c2f445378a6e)) (q (w 0xd1c1624b2d849a 0xa140f8822a97ef 0x78e0f181fa97f3 0x19ca5d4c3851751) (w 0xc5c0db4bfb8126 0x2c345f380bd03c2 0x24c39b431782d2 0x2ffe53c873e97fb))))) (q (q (q (q (w 0x5a40f087270cd1 0xf220b4c3170cda 0xfe0658217007e 0xa82065c1d302e1) (w 0xb0419a80150032 0x21b436241d38586 0x30063a5831780ce 0x1c0c0f0812f0dc1)) (q (w 0x6e447146e1841e 0x301652086c49807 0xca42224c07870a 0x105c5164445864a) (w 0x386070822a9813 0x3022559c27b1565 0x90c1374c09880e 0x30361d283c49817))) (q (q (w 0x31e43c80c7129d 0x1f82061c3a70185 0x111449e4c0f87ee 0x135c1bb88469823) (w 0x1b0a609c58b08d2 0x24ec4264c1583aa 0x1ee400d4c17822e 0x200c38a4c198c86)) (q (w 0x30760f08a109837 0x206a162c2c51589 0x135c5b84c1f83c2 0x308e1d583ba9843) (w 0x2b8c4824c25880e 0x309e29183c295c7 0x2ee07480bb1755 0x1b1207ec0fd048d)))) (q (q (q (w 0x14fa123c71509a6 0x4ac19a8c298756 0x5f41444c2b8252 0x9045ca4c2d82f2) (w 0x6400780a8972b 0x28541dd4c2f89da 0x206a618c58b14b2 0x24560f08b71122a)) (q (w 0x30ce295852f1861 0x53c10b85271265 0x22745264527817a 0x1a0435c489d829e) (w 0x155e2ab848a986b 0x2c9261bcb8f0e15 0x19d261cc407082e 0x192a61dc67d1616))) (q (q (w 0xb1261ec6b30d02 0x2b12162c40d14b2 0x53c4554c3f854a 0x28404d8c0a9883) (w 0x10343eb83ab154e 0x310e15083ba9817 0x44c55480a10481 0x2aa621f84e908c2)) (q (w 0x141c0ad82e90961 0x31161c884608a0f 0x1f5c6058aa913dd 0x2a2623c40d0e66) (w 0xe5c2304c498112 0x30b66168b949897 0x15044bc8ae516de 0x15ac103858e989b)))))))) (q (q (q (q (q (q (q (w 0x3d42b58926989f 0xb12493c563081a 0x14d45624c518a6a 0x24842c78a1518a7) (w 0x103450ac207014e 0x2f0c5398c5098ab 0x14ac5ed4c51881a 0x15b44a28c2498af)) (q (w 0x163c2408c52928b 0x2b12240c40d1242 0x10340e98c2f14ba 0x30be19a82a494bb) (w 0x28c29a841d002a 0x74c52e8ac50126 0x163c2408c5694bb 0xc1c6294c57881a))) (q (q (w 0x103448984690e76 0x9040c18bb8860f 0x10343eb87330212 0x3166308838c98a7) (w 0x114a62dcb2d1651 0xdfe1bf8c5d87ee 0x32a30ac61518b5 0x26bc0b840cb80ca)) (q (w 0x4dc02f847f05fe 0x184415580590b86 0xe3459682948557 0x142628485a685ff) (w 0x1cc1d181150615 0x201437e41159356 0xa544d5c1d50ee6 0x30c1bc82aa935f)))) (q (q (q (w 0x45438987491652 0x24ec1bb8575050e 0x1dcc37187830e62 0x227a08ac29503aa) (w 0x1a0c08d808500a6 0x1cec1aa834f022a 0x1a942b587b307e2 0x11441bb81d51276)) (q (w 0x1fd414a81c7089a 0x3052042c249135e 0x92414a80850852 0x1dcc3fc86fc810b) (w 0x27bc284883a822b 0x10840ea89ab0dc6 0xa54147844d04e6 0xfb420384170492))) (q (q (w 0x2f942c74085810a 0xfb43e242878ad6 0x6e428b42ab889a 0x14262e887e1069f) (w 0x10843ea897b0b4d 0x75414982730556 0x21604282870557 0x1b223d9c8fd0b1d)) (q (w 0x2fb40fc47c593ce 0x2a9406181e1007e 0xde45278748807f 0xf6c1d582770fc2) (w 0x1c4c2a68b7d0d86 0x114458e8273007e 0xa540e481cf051e 0x1f7c3c18731077a))))) (q (q (q (q (w 0x2ef44e28249010a 0x1e741ad8af4807f 0x15345be86c307b6 0x11342288b1d04e6) (w 0x72414787130176 0x5a43be82951682 0x1cc41de85750dfa 0xa52042c6830f06)) (q (w 0x2ee05e884b136e 0x2ec3898207107d 0xfc34186e3010a 0xfe4fd8bbd0492) (w 0x6e40bb4085850e 0x21401f82aa8177 0xfc4fd8766807f 0x1a6c4528766810b))) (q (q (w 0x15ac2c7841b0393 0x8da143c03f010a 0x25e42a685310142 0x15540ea829304e6) (w 0x15ac2c78c390ece 0xaae01f86f3010a 0x5ac2eb801f0271 0x13f40a78b350bca)) (q (w 0x1d843f68b4487b7 0x215c12d824d07b6 0x145c27c89fd0e16 0x7542b586d50ec6) (w 0xa1c155847509de 0x1a6c3ea84d70ece 0x2142b5858f0836 0x744552403f807e)))) (q (q (q (w 0x1642042c295051e 0xa1e1248b2d1806 0x1f62155c2950526 0xaac12486110706) (w 0xe0c62e42ab852a 0x253c06080c687b7 0x14c630783fe818f 0x1efa2ebc18901d1)) (q (w 0x1132307c4fb05a2 0x1f7a3eaca950a62 0x300c3f048579012 0x934149856b0b22) (w 0x1cb41be824904b6 0xfc442b88c903aa 0x2c74226845107da 0x1a9242bc0e70052))) (q (q (w 0x1cb43c1489f8136 0x48c0fe80ce91fb 0x6e434a899b0262 0x164401e84d70a2e) (w 0x92411d83c3078a 0x2bd44648293074a 0x754014857507da 0xf7c2c840cf870a)) (q (w 0x15ac2e788050492 0x227c0678a27063e 0x114447e856b01ce 0x227a18fcb1d10ae) (w 0x215c18f845106fa 0x15ac16786c2863f 0x1407c8100859f 0x5bc09b806900ea)))))) (q (q (q (q (q (w 0x93459681b102d6 0x174c2e585cd04b6 0x260c46482930c22 0x7541c283890706) (w 0x23f416784490d86 0x108c21380e70052 0x114a03ac31f0852 0x39c01485750a62)) (q (w 0x1d447e8423084e 0x136c42340f9863e 0x10a407c86c30203 0x6c459b40f9863e) (w 0xa4c2e782cf9122 0x184436181d51192 0x108c21380e70052 0xc7c03a88fd0852))) (q (q (w 0x1d41c186c280eb 0x1d618f842901f2 0x11e207cc5d70645 0x624301863f0172) (w 0xd6c1bc83c30792 0x2a5434189d701f2 0x1844143431f963a 0x7541be88c90526)) (q (w 0x11441f683f1063e 0x15d454a8b1d089a 0x275c07c428791fa 0xf1a07cc7310d06) (w 0x1540c485c5074e 0x23ec09b858d0cd2 0x6c40dc816b02de 0x189419187e10c12)))) (q (q (q (w 0xa4c2148423084e 0x1f641c2824d04b6 0x15ac0ea88c90492 0x109c47e80f90d62) (w 0x15ac14384290846 0xc7c1ed86c2863f 0x1d42b582870852 0xcf419c847e850f)) (q (w 0x2c6c361431f88a6 0x15d434187d507bf 0x11e647e828700ea 0x180c14d80b913a5) (w 0x62426b803d0162 0x18742c883c3078a 0x14c40678249074a 0x114441388c907da))) (q (q (w 0x75454a8575089a 0x15ac47e828708f2 0xd6c3ce86c2819f 0x11e634184510537) (w 0x11e623c837d08a1 0x33a080c3830201 0x33e03a8479163a 0x23ca07cc8fd01f1)) (q (w 0xb3c05c826709ba 0x178c30885ff0bda 0x8ec21184270c4a 0x114c334861d070a) (w 0x14c40ea88c90526 0x10a403a80f90d62 0x108c14388fd084e 0x1bf203ac575019e))))) (q (q (q (q (w 0xc7a067c135014a 0x40435280cf0682 0xa5203ac28700ea 0x3e612d80cf839e) (w 0x4061f683f10555 0x40422684230a11 0x96c12687d906fa 0x15d446482930492)) (q (w 0x7542b587250ede 0x1aea080c0750ee6 0x15d422685311636 0x19ec5ee87250ede) (w 0x9243ec837d0136 0x15ac3b981d51192 0x40603a81010d3a 0x4041c18a410d75))) (q (q (w 0x1eaa03ac0750ee6 0x40615d80a1013e 0x99e17c805f0565 0x1742143c38510c2) (w 0xb34505850102e6 0x179c2fd8641050e 0xe1458c84c90bc6 0xaae25a8312850f)) (q (w 0x175a143c321050d 0x266418642cf93ae 0xaec5f784b5025a 0x123423884c0863f) (w 0xaa426b812d0916 0x194497851b02e2 0xbea1a0c2f303ae 0x1e5c16683a30bbe)))) (q (q (q (w 0x124c0a584fe88f3 0x1e5c16689050a46 0x55c09987de88ff 0x31c000805f08fe) (w 0x184430985dd0c8a 0x10a407380290f06 0x290441383f106f2 0xdfc21484d3144e)) (q (w 0x11fe41386c282af 0x11d42ba82870d85 0x108c213837f00ea 0x11320abc15708fe) (w 0xd3a143c42307e2 0x9342f5834f8ba2 0x260c1be829304b6 0x2c7422881d51192))) (q (q (w 0xa1c2ba874906ff 0x10a435a447f8e8a 0x11d40ab847f09bb 0x55e073802900ea) (w 0x1b432983890c69 0xf0c163830b00e6 0xddc04f8a4f0746 0xaec226845107da)) (q (w 0x55c5de80738122 0xd3c596447f80ea 0x2324308829304b6 0x11fc1ed88fd03aa) (w 0xa1c0ab8073084e 0xa403a84750aea 0xd3e44f815781ce 0x170c248813302d5))))))) (q (q (q (q (q (q (w 0x2643778b3703fa 0x1d1407380290182 0x145c35a81b9007a 0x29c41e283c309ae) (w 0x2bd41498249074a 0x1d1434b81d51192 0x114458e882706fa 0x39c0148575089a)) (q (w 0x2661a7856b02ae 0x2c62060c343108d 0x114c06085310992 0x39c0148575070a) (w 0x109c21184290d6a 0x1d423a834f0132 0x26c344409982ae 0x55c04c80730852))) (q (q (w 0x2f7c341407380ea 0xdfa060c0730133 0xa1c2ba8a9511fa 0x934358850882af) (w 0x754464829304b6 0x55c213842911fa 0x15d414380c107b6 0x2bd2060c07508ea)) (q (w 0x1e0c341829b07be 0x2c7406080730aea 0x55e228844d152a 0x7c0c9832f00d1) (w 0x19f4248816f02d6 0x1a61638675063e 0x65c0c9805b0049 0x17f42f085bb055e)))) (q (q (q (w 0x2c405e82830be6 0x145c0dc80691636 0xf141e184d7007a 0x92411d83a50b22) (w 0x1cb4464829315ea 0xe241be856b03aa 0xfb41bb8157104e 0x11342288b1d152a)) (q (w 0x1cc03a84750aea 0x53c58940258182 0x1914141816b0a2e 0x5cc0c981990bee) (w 0x8ec28489830c22 0x15ac3ec86b10706 0x1cb446482930492 0x108c2148bbd03aa))) (q (q (w 0x11d42ba8025084e 0x81429f402580ea 0x11341f88982807b 0x134c361406988a2) (w 0x2145c28b2c80e7 0x132436040758c22 0x99c17e4085898e 0x55e1ed80748183)) (q (w 0xa920b9c1690cf9 0x2e9c0774197801e 0x19f4581867a83fb 0x2202102c6750cde) (w 0x21b43564267859a 0xe9421687968507 0x211c28b83810c1a 0x92c12a859109ae))))) (q (q (q (q (w 0x1ae40ea82950492 0x1d843b3856b0e42 0x213434d429b804a 0x1d9c0ea829b0836) (w 0x21b435c429b804a 0xa6c37942af80ce 0x19e214dc0250e7e 0xa6c46680250142)) (q (w 0x1ff214dc0250e7e 0x8ec24a85c305fe 0xe9c01d806500be 0x11e414a82930a46) (w 0x108449d87970f42 0x31442348461022e 0x19b201dc8fd081a 0x103401d867b0ff2))) (q (q (w 0x1fe43a0403b8052 0x103401d82ff8dde 0xacc09a86ac8077 0x54401185c50c06) (w 0x4540ea816f02e2 0x99c432886d0672 0xc841668067160e 0xa6c206803b05fe)) (q (w 0x13e43e389fc8077 0x19ec33582051876 0xa540ea84fe822b 0x20dc2e1824d0c8a) (w 0x2d1c1568a190296 0x11b41698b0b1282 0x219443686890d76 0xb340338b0704ce)))) (q (q (q (w 0x2fd414a41518642 0xab63a4824d83aa 0x28408a88fd02a2 0xa6c206803b0fea) (w 0x2b242768c468077 0x103412641158d06 0x180a08ac11502a3 0x275c07682b30312)) (q (w 0x19c13388650672 0x11d416681150642 0xa6c206803b055a 0x1df201dc29b0b5e) (w 0xa6c01d811582a2 0x62605086f28077 0xa345d585250929 0xcc0ea825703f6))) (q (q (w 0x26c32686f30d36 0x1d8c390809f0142 0x1d9c33c8091004a 0x9244024267804a) (w 0xab60128c348537 0x99a169c0a50d35 0x1fe43ef4267855a 0x103412687730d06)) (q (w 0xab613385af04ce 0xbfe18980450611 0x1034340824d0d85 0x1a92126c267055a) (w 0x27bc04d84e9182e 0x304a156c6830fbe 0xc7e20681f718a6 0xcbe0508aa91459)))))) (q (q (q (q (q (w 0xcbc531843f1889 0x6942978c25063e 0x162c27682bb0f66 0xab42068a4f0a6a) (w 0x162c27682bb184a 0x103401d8a4f0a6a 0x1b0a156c24d04ce 0x92415686811192)) (q (w 0x93420682bb0f66 0x99c2d7803b04ce 0xec08a87608077 0x29c325403b804a) (w 0x74c19a8c3e822b 0x302c048809f002a 0x10343eb85af1552 0x93656484ef09da))) (q (q (w 0x754133c8190d71 0x9401f877b055b 0x1d7c3b18728863f 0x19e418f81890d72) (w 0xfc3bd803b091e 0x6260128c35004a 0x24d218fc40d0ff1 0xa541e287e903aa)) (q (w 0x3c407a84210482 0xe8c23484610136 0x9244ae8bc30a6e 0x2b242d787d7034a) (w 0xec0b4840d0ad6 0x69605080f18312 0x7ac2a8824916b9 0x21b4357432f82b2)))) (q (q (q (w 0x7545af434380ce 0x7544b5897c869f 0x1a0a11bc713046e 0x233435a415182a2) (w 0x8da1bfc1510d02 0xcbc41d42378b5e 0x10343eb8c4f0d96 0x8dc2d780e90156)) (q (w 0x624206803b0aaa 0x6940788151171e 0x22943bd40f18312 0x1a6c01286f3007e) (w 0x9401d81690136 0x626156876682a3 0x19e20a8c0a102a1 0x9439f8151055e))) (q (q (w 0x3c4126837e82a3 0x4040b4415182a2 0x3c401d84b508e2 0x11c408041a582a2) (w 0x544078803b096a 0x2c941718bae8203 0xeb41d582a51246 0x154461b42378a5e)) (q (w 0x259432f8237007a 0xfc3b386790b0a 0x21240968125004a 0x11c425a82bb090a) (w 0x5445f781a5027e 0x9608080f10076 0xa9404582e30611 0x10345278c25012a))))) (q (q (q (q (w 0x4940d2813f004a 0x5445f782bb096a 0x2322012c03b01e2 0x1e3c09184d70f36) (w 0x1dd43bf81350ad6 0x12f43e480250dfe 0xf618b86848077 0x16cc61984bd17b5)) (q (w 0x1da4603878e807f 0x28410240f1804a 0x40625e803b11be 0x310438588630e25) (w 0x12f407888df0202 0xf2078c2cd0076 0x9401d803d8142 0x19f2078c0f10b5a))) (q (q (w 0x1c3a080c0a1161a 0x19c36d8101123e 0x943bf80a10cfa 0x212a078c0f10076) (w 0x53c05e889d0842 0x19d425e88df0e0e 0x943a5803b0142 0x1d2c2d680f10e86)) (q (w 0x1d2a078c02501e2 0xf601d8025007a 0xec01e8c550ac5 0xee07885af01e2) (w 0xf61c280251809 0x1d2c3b480250f1e 0x26b44b940f1804a 0x1c34080c38503aa)))) (q (q (q (w 0x5460338b310e26 0x132c08086d9123d 0x1a0a0a8c06702a2 0x5460b481511752) (w 0x1cec2c782691821 0x1fb44bc41a58ad6 0x69420384171762 0x1b443a4891f03aa)) (q (w 0x3c42a183bd02a2 0x19e20a8c03b02d2 0x5445ff81a5919a 0x2df20a8c03b01e2) (w 0x1cec194809b172a 0x150c05083bd0e66 0x8162b5803b01e2 0x28b44ce88a513dd))) (q (q (w 0x106c2038417189a 0x54407882050142 0x5a2078c0f10b5a 0x16cc2b18c55124e) (w 0x1a1201dc0f10076 0x13d20a8c025179e 0xec0a84205869a 0x5440508bd482a3)) (q (w 0x16bc012803b0eea 0x3643e840f181e2 0x8de21e83ce82a3 0x212126c43d1021) (w 0x28f2134c783070a 0xabe3d282210b36 0x26cc10f859914f1 0x7742418976862f)))))))))) (q (q (q (q (q (w 0x237c41f889313b6 0x9a61348744865f 0xdfe26384cd1445 0x1ab21efc6ed0d8d) (w 0x1a3c380881512be 0x2daa23cc23301ce 0x1c140a1447f8292 0x16c43b3414388f2)) (q (w 0x2a1435c41438286 0x50e2ac814304f6 0x1c2a248cab90775 0x8c40a184cb8b62) (w 0x133646487128287 0x1c1414a44f58e0a 0x258c352450183aa 0x11e427a85010d86))) (q (q (w 0x229444644798462 0x36411544f58d52 0x28641ae8c268a13 0x161629688388a6f) (w 0x4122ddc5af1329 0x15b41d583eb0486 0x11942b6858f0806 0x27a417e41058806)) (q (w 0x2cc2e2424381da 0x14fa201c323015a 0xf3a2e5c1290256 0x126c23945cd85b2) (w 0x121c0d0803088e7 0x126e21d85cc8343 0xbba2e6c55315b1 0x8da2e8c369002a)))) (q (q (q (w 0x36c15042378a96 0x73c4fb45d381ba 0x63c4e085e48baf 0x152c21e86a28bbb) (w 0x17b62b585908bcf 0x150c23884b30951 0x74c20583ba8be7 0x17f61318bc68bef)) (q (w 0xf3a320c3ef0645 0xd02329c2a3054a 0x12cc2444341870e 0x15a42b382c8870f) (w 0x23ac4c683c88ad3 0x14e40c281fe8cbf 0x15fc1f684d7149e 0x28b2351c2bb0b02))) (q (q (w 0x1bc2358c4430882 0x49c49246c1804a 0xadc27b47218256 0x295c36c8489090e) (w 0x4940bd87c90dce 0x2d62394c6e30256 0x61c092812902f6 0x1ca625c87288edf)) (q (w 0x1b9a3bdc27b0d55 0x20043c1c6431172 0x5c53b876f0ce6 0x2e4a3b7c013001a) (w 0x15d452b86d90966 0x1b8c095812502f6 0x15ac1d485ca8f3b 0x1b6c3ce86e70b97))))) (q (w 0x1dbc11986730a8a 0x1e9600b800d0026 0x1e940a788b70d65 0x8cc11886730c86) (w 0x4c00680170ede 0x28459986728edf 0x1e96009800d002e 0x1f562a085ad1771))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1026920227353051161),(3,212945636025492529259076435972),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(18,16979533911),(20,548888),(21,12080947341),(23,896324638614970502),(24,8707908163813707776172),(29,1139547610224853079),(30,9335169456133538242633),(31,76473745605127276378947784),(35,6494006103054195196039),(37,74357498236005667501695111),(44,47833655312391),(49,557127425280862479029104746518),(52,123314603042287727302688797),(57,61579161428023),(58,279806488733480985624857468957),(66,876624),(69,1013429776953188487),(76,10201464919),(92,1459210814321369092),(93,33551602487808252008824862),(96,11953940563712092479558),(97,51682885427219),(99,119989355976491107170377732),(101,4899242001),(102,16321605477540953080250372),(103,491565),(104,74355727132375418844422291),(112,4990002658265853808806547474759814),(113,117659959230615),(114,1121500773102297223),(117,5838675975),(120,139103523373143),(124,368669),(126,619035913110468662295442718866),(128,508962289740226568),(130,1153060607929073883),(135,1135006621698670716),(138,815235105236762648),(143,118204010299417),(144,56631627333679),(145,59380540940324),(156,10773348927599370608644),(160,98967590576260),(161,77682782190751096599945312),(162,125356406513796),(168,8523364151435908800665),(169,56628540227631),(171,279806488991789446951831265309),(175,74357498236005667501949062),(176,126455515504774),(177,279256165937225778),(180,1139537711398584407),(182,68726724984891),(185,9334863232799689334808),(186,1026940575633997924),(187,32038858770779428822024222),(191,68726724976693),(193,103915929854108),(194,1062975421309026341),(196,15033172023),(197,102266259734690),(199,8389361709),(203,65894242622850079749456006),(207,103915929772164),(208,8707908163813707776141),(210,123155503644745),(211,16913375373),(217,30239925592079),(219,3691421732),(228,123155772080181),(233,125908712800453),(237,1450128),(238,139104932700348),(241,4027015221),(242,3557064723),(250,837769598330101906),(254,32988905807877),(258,77380587575316033448673452),(261,76473265985273361317003445),(264,11207573512),(271,9187550532426693943479),(272,855785096552431766),(276,67708074096648892068585638),(283,123709488251078),(287,1116958684795863127),(288,860291444757594268),(289,609133602644441458771784572936),(291,1116992771199869015),(294,135255031472278),(304,3557138461),(307,123151745212464),(308,13422649441),(321,810695765172363272),(322,105015642783906),(323,53332421566493),(328,68727060545581),(331,80273342496835),(333,12684402741),(334,68726725271643),(335,30226798351064124178899015),(336,887298196832829572),(337,896305396087570564),(338,950348591616016516),(339,124804368744580),(341,8523427200731180466312),(342,123152886399031),(343,616564265784881550394473627798),(344,1459208065542299652),(345,1459221259950268420),(354,9335079445721226248392),(356,309519165997544756919495245870),(357,508963389319012425),(359,224855966892057),(361,123157449801756),(362,12027664488512367419398),(363,12027736546106405347334),(365,127558718603397),(374,963883583378350214),(375,1035941177416278150),(376,1035945575865442438),(383,1044949476249731207),(387,77380587557301636818346144),(395,1121523315238314167),(397,1121522214787014809),(398,52231030431769),(399,1153060607928082485),(400,598083),(401,15053020595190753755202),(403,923326993851793540),(405,932334193106534532),(407,77380587629335038781726882),(408,986377388634980484),(409,52232104517700),(410,119860593524899),(416,1117018609253163025),(417,819702965836627993),(422,1153060606586691772),(423,62127306211353),(432,65894390187793823386845316),(447,8389484597),(451,9187519006130528878756),(454,222108462825521),(455,2271892347914856037619194541916176),(488,122060220711062),(491,1013428127551529110),(492,9261373532570748764310),(493,62128917159965),(495,1134975281657208885),(499,508966138030923824),(510,262472305979671133941301526556),(513,2150158270771006118226982751887364),(526,9445872513899338244253),(537,1576312652513779742),(546,123160269340877),(567,855784546461073558),(569,128108407316679),(572,1135044007711441049),(575,262463237744594294381683556356),(576,9445872504553489572028),(584,8560320695475333660825),(586,56631426015279),(589,9076811512392852299977),(594,1121523314164293729),(595,2150185509078721687468452836917285),(598,1116958684124225559),(599,1071984270166769830),(610,76171551124786456274141406),(613,1157562005646475318),(614,12214304822),(615,123315045795675641727402050),(616,67627347927078),(617,53332152868895),(618,144296839352540226358780054595468219531268),(622,900773258164101192),(625,563005485335814217),(626,68727664844845),(627,13429734148748914294828),(628,1153045214430617760),(629,13429788191944442880044),(634,9482761497892474552373),(635,138554371571884),(639,1648379043718479918),(640,138548935008309),(643,9076838540037728886919),(644,74356870862035935812698265),(645,131407076245678),(659,463918595274367001),(664,307041169708493860410606764060),(667,463918595811434566),(669,8560320690527531335812),(683,8707894651363544957100),(686,1153058409308528824),(689,139104932864184),(692,37783470270965980770877486),(706,9298271529816292950212),(710,12027736546106405347376),(715,1157556511042060466),(723,140753462083774),(724,140754200363223),(731,1751936540138848260),(732,391858252256043033),(733,9335088452921286385870),(734,981902380337037398),(735,9335097462319832539309),(736,1751958533056086060),(737,1823994134176776196),(738,1842008532686258180),(739,9224412492627606724791),(740,62128782958640),(741,139104731455651),(742,968389381894627481),(743,10268082204),(744,8486484173537817460935),(745,7932987261437885997188),(747,1024045),(748,3252519),(749,53332622827593),(750,1783494179029745710),(751,14765670469),(752,1769972931565568044),(753,14352044320389790793794),(754,1783483730447679532),(755,139103322169534),(756,1819512527466643500),(757,1842030525603495980),(758,139104060407996),(759,1139547059999326328),(760,10134036505),(761,1121527164602982598),(762,43985364615193),(763,8449622215535994978509),(764,80273342496875),(766,68723033915437),(767,3252549),(768,3318085),(770,3187015),(772,3252551),(773,3318087),(774,279808000370424893023302664236),(775,508963389520404559),(776,14942340130748496445506),(777,14610298737421724516418),(778,222108462800925),(779,8389091383),(780,1108016365452378302),(781,30239120154649),(782,55528558632965),(784,463924644064911433),(785,74961592138865116760277112),(786,119687567288493311217205314),(788,3318111),(789,1026900988382969956),(790,262472306053458110236139733022),(791,900800198816596040),(792,1134987379439861884),(794,80273342496880),(795,277331515939669825596911108140),(796,963850593599782998),(797,3285357),(800,1010196854899879905402200621122),(801,819735405523927094),(804,1035908187637710950),(805,684627416702812184),(806,1008886589873487968),(809,74357129229031411410845828),(812,9076622340864584368176),(813,1819516378978697269),(815,77380476935315260978020374),(824,136904097587350),(825,810728206269186100),(832,5838725145),(837,968389382095954055),(838,69521167673649961752739993),(842,7248584757),(849,8449514078011740618805),(856,1004420928095289396),(857,80273342496798),(864,1139528365549494324),(869,101166009729078),(871,1031448572636463213),(875,936861435925414024),(879,56630687752223),(880,2150150837085366486082543669100548),(886,47832447229983),(893,62129655382033),(897,1491011),(898,138548934582325),(904,8389492795),(909,262463237818372264577114095620),(911,32038969460250520578260998),(912,1071983719337214115),(913,1117012568181407864),(915,47832447205407),(916,1121522214786850869),(917,8560329705973257527462),(918,925803),(919,123710025072775),(921,140754468700333),(923,1116972980930379896),(925,9445872513899271258316),(931,74357498236005667501957255),(939,62129655373895),(946,434221),(951,136903627399321),(952,1783483730783207455),(957,10939260983),(961,76169041984731480887164981),(962,8707894651363544957069),(964,6789226075725002719382),(966,1107989974287311011),(970,4026982431),(971,463922444504809545),(972,463924093772251215),(973,76473782579684608089497653),(974,1121523311748030517),(975,118211594543302),(976,463922444504735766),(977,463904850170863641),(978,734170858813636663),(979,140753462083795),(980,40133852315665),(981,76473118411324069168709764),(982,1126035161940942995),(983,34088551882774),(984,391847256133115935),(985,1153060607593316540),(986,122060220809366),(987,10469474332),(988,3691421725),(989,139104932954332),(990,8707854093673298853940),(991,60480052568134),(992,16711950520),(993,262472003637517751443241058334),(994,103366442377268),(995,1139534415548293293),(996,16980582632),(997,139104932913353),(998,8264699857353216622664),(999,8596867351469420511256),(1000,1040449725517078678),(1001,123709152665801),(1002,1139547610358988974),(1004,76473782309401008938811440),(1005,100065826226228),(1006,905331839077220404),(1007,10268573748),(1008,262470492037476332793191841836),(1009,140754200223928),(1010,109413554995334),(1011,7933005284632488460420),(1013,9445872513899069612189),(1014,1564720),(1015,9298203974172413624453),(1016,70125962606845551457730696),(1017,3691241497),(1018,140754468380829),(1019,139104932921528),(1020,1153060607592538165),(1021,950360688727212182),(1023,16980385980),(1025,4026982453),(1026,6778486837),(1027,900818887359496217),(1028,6778429469),(1029,1121531562716209305),(1030,925758),(1031,1564732),(1032,135254830145686),(1033,684615866528276504),(1034,1121498015665127448),(1035,32989040214047),(1036,3691380767),(1037,55529364168754),(1038,1044961022799585444),(1039,34088551882790),(1040,68725651243059),(1041,75264709141079201391853767),(1042,105007051849766),(1043,62128917299273),(1044,5608247095405817937944),(1045,83567112019992),(1046,11073355814),(1047,9187586561771253956760),(1048,14094467165),(1049,8389001245),(1050,1153060609338491102),(1051,262474420603587145679784525828),(1052,9298203974172413624516),(1053,1139514621721690274),(1054,463926290647785520),(1055,77380587359119061139497122),(1056,563012082606932016),(1057,936859236700397701),(1058,32989040255012),(1059,7584186448),(1060,9335097462319832735945),(1062,3557163037),(1063,5132058759699407531524040141357188),(1064,1026920778988101686),(1065,62128917282889),(1066,140754200363239),(1068,138000387637410),(1069,563012082606874641),(1070,7583612936),(1071,7896107245601340833817),(1072,508960089106333704),(1073,508960089106333721),(1075,896278454763855897),(1076,30240126844950),(1077,68727664943149),(1078,47830836387848),(1079,47833655009305),(1080,810701265415249972),(1081,8389533749),(1082,10133643272),(1083,14026547292),(1084,1787965337157812228),(1085,8412679136658873753686),(1086,1026930674592751688),(1087,1677901841),(1089,1237017),(1090,846777897297813668),(1091,68726255394893),(1092,563012082607030325),(1093,1157562008733712484),(1094,141303955292272),(1095,1122329),(1098,14966071388),(1099,30238247550983),(1100,47832447107103),(1101,1153060609338491070),(1102,9335174019656951717910),(1104,61578490224665),(1105,109958679683097),(1106,7583735837),(1107,1121531562716225717),(1108,391851654179504150),(1109,391851654179504153),(1110,1044961022799282309),(1111,47833453846550),(1112,4899151894),(1113,68725651243061),(1114,8523395679379461947524),(1115,30240126844959),(1116,8389058613),(1117,68725986730013),(1118,85765598347292),(1119,109958679175190),(1120,900767759061950487),(1121,1134975281657356313),(1122,1135017065582354457),(1123,563017031214735452),(1124,925756),(1125,138548935098421),(1126,598041),(1127,1126035162746568764),(1128,98966516506676),(1129,563017031214342189),(1130,8254881845),(1131,12818284592),(1132,62126568210449),(1133,491537),(1134,423386198426705951),(1136,40135395950617),(1137,130299712094256),(1138,1008859098927800343),(1139,123151745278007),(1140,60480052420678),(1141,495452589698629654),(1142,1121523316177813670),(1143,69823804902881143901438114),(1144,9076811512392852299974),(1146,118210789040275),(1147,135254360244374),(1148,9150553435095270719608),(1150,107),(1151,1121531562515046584),(1152,33551602663459632861003820),(1153,9076694401758298259591),(1155,1044962122512392367),(1156,136904701452472),(1157,8486403092793753395252),(1158,69521019982603230599364742),(1159,60480052314167),(1160,9445746396615486808224),(1161,9445872500153832251552),(1162,77380587633794102684213301),(1163,563017031214735420),(1164,828750302635278469),(1165,136904701681848),(1166,508946894630821896),(1167,9335174022960856342690),(1168,1153060608667295932),(1169,9076843046387410083975),(1172,1013430327111630998),(1173,123709488152726),(1174,8449626707038779580580),(1176,8523224525002509566087),(1177,463918595878494230),(1179,1135011021691650204),(1180,123709488251030),(1182,9445872511699845071030),(1183,56631627399206),(1184,463926292795432998),(1185,77380587633858430155210914),(1186,9445872504553489531099),(1187,1135007172124975158),(1188,1135007169977704471),(1189,9187523502030621933720),(1190,68725987065885),(1192,122407650373614628820762655),(1193,7583809553),(1194,98966516506685),(1195,109963377180735),(1196,77380587633867778487451858),(1197,9445872506752445677778),(1198,139103523578066),(1200,6752319063033396625460),(1201,30240126787613),(1203,1116958683184947225),(1204,563012082606768181),(1205,1548336),(1206,846777897163571333),(1207,62129319985199),(1208,563009333827960868),(1209,508960089106317320),(1210,62128917282893),(1212,1153060609338237118),(1213,131407545245744),(1215,11208532016),(1216,14647012062339038109700),(1217,123314603042287727034376258),(1218,53332488708127),(1219,56631627382837),(1220,6778445877),(1221,283757016315535368),(1223,7584178224),(1224,60451899299897103981346840),(1225,34088551653395),(1227,2080579603),(1231,56631426072631),(1232,30238650343432),(1233,13422690329),(1234,117653515984944),(1235,7674777890300112208007),(1236,118211594543305),(1240,47832447205383),(1241,127008492937417),(1242,508966137896763471),(1244,563012082607079492),(1245,138553766846531),(1246,16912310332),(1247,1010196855527141268650463993922),(1248,8389361723),(1249,8389484636),(1250,14831853662),(1251,1648378493358686256),(1252,1126030763626258622),(1253,53331481927688),(1254,1134975279509479447),(1255,115461875048542),(1256,125351036969015),(1257,59380540940356),(1258,37480832969660160073408558),(1259,204805),(1260,8389091359),(1261,139104932954300),(1262,109963377180720),(1263,13422362679),(1264,14966071376),(1265,9224480044422792798398),(1266,1008921229187940551),(1268,9076798001593969074199),(1269,12147802140),(1270,8389533725),(1271,119860593524848),(1272,7583752223),(1273,8389115933),(1274,68726725247067),(1276,8560226109437932347527),(1277,1548401),(1278,9445872507299181199522),(1279,563003286044237904),(1280,9445859000901500125390),(1281,7674750867053080666247),(1282,1071984270166999238),(1283,68727060865104),(1284,140754199961781),(1286,14362001463),(1287,136347495424055),(1288,30239925461014),(1289,30239925461017),(1290,633901773084934054531068010677),(1291,144296838723706290810476723457673614475268),(1293,53331683303455),(1294,14698602694),(1295,68725651431484),(1296,1121527164670107874),(1297,68727664902197),(1298,1076488417469587590),(1299,53332488675359),(1300,1139547611433017528),(1301,563012083211083824),(1302,981897982156111924),(1303,1139547610023387289),(1304,1139547610426384585),(1305,633900867054688160109261545606),(1306,9076798001593969991833),(1307,63778253305456582278062212),(1308,62128917282833),(1309,436899747228942367),(1311,9187550532977523703905),(1312,53332153073695),(1313,1121526065091354820),(1314,9187519006128649724039),(1315,1121527164602982497),(1316,563012082741321796),(1317,14765711556),(1318,139104932839614),(1319,125908847050953),(1320,118210789040263),(1321,68725987041367),(1322,9224480049372071608498),(1323,68727060865077),(1324,14765670533),(1325,9445746397716004937881),(1326,633901773121827541579378098328),(1327,7416419867933875028103),(1328,8389115957),(1329,981897982155882520),(1330,1153052361591742654),(1331,7932955736241568268438),(1332,4899495944),(1333,1040449725517054102),(1334,1648379043718479911),(1335,9076838540037729075366),(1336,1139548160517439645),(1337,140754468610253),(1338,1108003719927685270),(1339,16980582584),(1340,140754200355017),(1341,68726255181877),(1342,101717040627765),(1343,136903627759766),(1344,56628540252191),(1345,140754200355045),(1346,16712007905),(1347,135254830145734),(1348,1108007568553951367),(1349,130307430326444),(1350,136904097587335),(1351,4612240016713468903485),(1352,1108003719927357575),(1353,8744788127965018103940),(1354,6308945987),(1355,9445859002550767567054),(1356,8560329692229227577479),(1357,139102650998985),(1358,74357129229057803783684231),(1359,138003609215111),(1360,68723637878813),(1361,127008023060630),(1362,1819512527802261548),(1363,1013430877135978650),(1365,1108007568822427783),(1366,423386197889835030),(1367,7584202832),(1368,9224493560170953719986),(1369,423386197419876377),(1370,1040449724912705683),(1371,64987400661665223802036359),(1373,609136020754357694537387278470),(1374,981897982156128310),(1375,125908847091913),(1376,1108007568822427798),(1377,122060220588185),(1378,139103322128580),(1379,4161183773),(1380,16980476129),(1381,136904768413849),(1382,10268680253),(1383,8449626711987856973988),(1384,17614238560735380151456110419145769004),(1385,109963242799129),(1386,136904298651829),(1387,508960090045882399),(1389,130298906689572),(1390,204817),(1391,1044961021792952484),(1392,1135026966690889852),(1393,77380033961255912816058406),(1394,1153058410314768537),(1395,68725986951197),(1396,689119468974743604),(1397,4990064567963310287404148496711814),(1398,609136625549358436973267959942),(1399,8560320698774741164228),(1400,68726725247029),(1401,139104932970718),(1403,14966988897),(1404,14093951069),(1405,8389533741),(1406,262470492037476336092465086468),(1407,56628540227606),(1408,945868635180155013),(1410,47833453633555),(1411,463918595274121235),(1412,495452590436966473),(1413,495452590638293065),(1414,47832447000584),(1415,1139534964633034930),(1416,47832447107091),(1418,4612194980717128024093),(1419,62127776063527),(1422,6510329933),(1423,262463237744553761983627837444),(1424,1026938368556441637),(1425,508967237542551600),(1426,1008926177124515936),(1427,18777495598732707600222072009180463110),(1429,122060220588179),(1431,67623992074276),(1432,47833655205913),(1433,56629010030645),(1436,1121522215726686392),(1437,9187514498681872695496),(1438,1130507972356915350),(1439,56628540252182),(1441,563000534983155748),(1442,1153058959534121150),(1443,6778363912),(1444,139103322169540),(1445,8302034753246343667857),(1446,14765711493),(1447,139103322169477),(1448,11073454133),(1449,140752388079727),(1450,68723637919792),(1451,136905708339425),(1453,2535563670948496279326199804018734),(1456,77682819007702244307738788),(1457,1035941177416278183),(1458,90713736257586),(1459,8560226109437932413063),(1460,1026941675414061256),(1462,1153058410314784921),(1463,140754199961753),(1464,59380540940341),(1465,563012082741321781),(1466,76170591758966841065111705),(1467,633900867165355114853356454094),(1468,4169428084752130842649),(1469,8389115963),(1471,981897982155915292),(1472,77380587633858429484122274),(1473,508963388110798895),(1474,7583752239),(1475,62129319632904),(1476,418877101442646084),(1477,1116958684795887703),(1478,139104932823228),(1479,5838921753),(1480,76170886956420411942076580),(1483,463924093772226582),(1484,62129655373872),(1485,61578489831447),(1486,815249950523097250),(1487,136901546606688),(1488,1112516666678870180),(1489,609126650177158998776142250116),(1490,262463237929012188374643032068),(1492,5608319158497749573656),(1494,1153058410315161801),(1496,981897982156275784),(1497,98967590576263),(1498,8707908163813707776177),(1499,1153058401321140248),(1500,9445872511700381974702),(1501,262463237855265752722788368388),(1502,61579161493591),(1503,98960274808884),(1504,2150158270771006118239079124811820),(1505,9445872513899271258321),(1506,88859811120689798562496517),(1508,1153048513099751631),(1509,136904701681871),(1510,1842034377115516977),(1511,136347495620633),(1512,136352864600089),(1513,131399223476272),(1515,9335097462319832703156),(1516,1076422439858675760),(1517,1139547611433074913),(1519,7516905497),(1520,131399223615561),(1521,9187519006122944766025),(1523,98961885397017),(1524,1819512527668027441),(1525,1107986675685154966),(1527,127008962584740),(1528,1139536614974398628),(1529,810695765172363287),(1531,1026935627428962436),(1532,74355837812836562566922390),(1533,810734253583138868),(1534,1116979028244332664),(1536,1117002666804437017),(1539,9150125554644139302985),(1540,1139532215585505332),(1542,51683154124822),(1543,17614238568165740544017971682778382365),(1548,6715317484645489082421),(1549,1116992771199565877),(1550,30240126787606),(1551,55529364185141),(1552,130299040931893),(1553,14765744324),(1554,16980336836),(1556,1126035161941237938),(1557,1126035160598937763),(1558,76473745596099733273084060),(1559,65894242622850078675615876),(1560,77380587633862830148174024),(1562,123151745474585),(1566,684627416702812247),(1568,463918595073040409),(1569,8117513237424191357060),(1572,810733705035440260),(1573,9445746397716005101769),(1576,9445872501804441936072),(1578,77380587534781987736199349),(1579,9445872513349582594236),(1580,32039854985043497655418929)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2739457,get4 s2739457 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2739457 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb3424c84f915c5 0x13541fa857c8faf 0x2174211805f0592 0x147429186d50f2e) (w 0x126424b85b109f6 0x18bc16687d71622 0x1b9c52b86d90e52 0x9cc13c82750faa)) (q (w 0x1b340c0814f0f4a 0x1b4c24786e30dba 0x1b9405086730ede 0x4c00680170cd6) (w 0x1ca61188a7689ab 0xc6c3d2ca570c55 0x1b5421487a10da2 0x1ca43738b6d0b62))) (q (q (w 0x8c45f586b30156 0x1b4c2a084d50c86 0x1b9405086730ede 0x1b8c00b800d0026) (w 0x12cc3e444d58cd6 0x1e7437387cb0076 0x28433984d50db6 0x19ac372876f0da6)) (q (w 0x1356009800d002e 0x9cc284877b0c85 0x3409480170e53 0x1dbe093854f0026) (w 0x7843cec0a10d91 0x2b0c0558643042a 0x3400b843d1022 0xe1455747d78026)))) (q (q (q (w 0x1fa43eb86d48fd3 0x5c009800d0c5e 0x12ac27c876f0dc6 0x1b6c09581270a9e) (w 0x49c0098aec8edf 0x1b6c3b785490256 0x16042b288ce8edf 0x1b6c2a480250dce)) (q (w 0xe941ee83c28faf 0xcfe19f8b888ffb 0x200636e86cd18b1 0x144e26c85130181) (w 0x212e3738acd051d 0x9dc3554857804a 0x2174400829490bb 0x1f5c3fe833f10ae))) (q (q (w 0x152425882c706de 0x2b3436d812b024e 0x18bc1ac80250dce 0x1f5e009800d002e) (w 0x1f5c17685490961 0x1b6c09581270da6 0x172c42547d78026 0x5c09381290e52)) (q (w 0x1f5c2a78013001a 0x10f454347d78db6 0x1b8c3f486d49097 0x18bc24e84f91096) (w 0x4c5128017001a 0x212e36d876f0fae 0x74c160856f1855 0x75428b84d70916))))) (q (q (q (q (w 0x200242bc12b024a 0x245c28b816d0ace 0xdec42b862b09b2 0x140c3718aaf0702) (w 0x13e4009800d002e 0x943738acd093a 0x1dbc3eb884b0da6 0x4c00680170c5e)) (q (w 0x754515449d8db6 0x2fbc31586350edf 0x494009800d002e 0x1ca23ebc49d0db6) (w 0x3431c81270252 0x941498013002e 0x18e42a786e303aa 0x13e43eb86e7004a))) (q (q (w 0x1b6c009800d002e 0x1c8616f87208e53 0x18ac3718a570f39 0x1b9c2a484ab096a) (w 0x1ca439086d3004a 0x4ac09386db093a 0x1276009800d002e 0x148435181350c55)) (q (w 0x28433981fb03fe 0x2b34009800d002e 0x121a2a4c0250dce 0x18d2390c12b024a) (w 0x4c01286e709b2 0x129a394c00d002e 0x147c2b383c306ce 0x1ca42bf816d08f6)))) (q (q (q (w 0x2c2c4a084e3036a 0xb3436e86cd08da 0x1ca601286e7159a 0x1c8424482c109ed) (w 0x4940bd87290db2 0xa52390c0250256 0x17ec27f80c10a22 0xd9c30885e30c8a)) (q (w 0x2c2424b83c3036a 0x147428f8567067e 0x1b74366857f0b06 0x144601286e7059a) (w 0xaa417d81670529 0x2b3428884d70916 0xb3436c812b024a 0x18bc01286e7093a))) (q (q (w 0x3433584d50a92 0x1aca0b3c0170026 0x11241fe89f3021a 0x148c2c083c30ffa) (w 0x1b3424988eb0a3a 0xbe429b833d0dba 0x144426b848b0552 0x1b640958125159a)) (q (w 0x5c00980250dce 0xe3a2bfc2cd001a 0xf0c03287fd0892 0x125c28e85230b02) (w 0x14dc2bf850d02ce 0xaa417c82fb067a 0x1b6428884d70916 0x1b74366812b024a)))))) (q (q (q (q (q (w 0x943738acd059a 0x135424e85490c5e 0x19ac009800d002e 0x59c23a84be82cf) (w 0x5c2a4862f0e42 0x123c2aa8013001a 0x59e26a866b093a 0x172a1c7c09b1831)) (q (w 0x5c1c744498a96 0x235a1c7c013001a 0x7542a9850904ae 0x26c371838f0036) (w 0x5c31c81270252 0xe3e3ce8013001a 0xe3a24ec3af0669 0x6a0b3c66b02ce))) (q (q (w 0x102c488438f84ca 0x135625c881c897f 0x1b8a284c9eb0d91 0x112431c450d97c2) (w 0x342a4c0250a23 0x169a2bfc013002e 0x9cc2bf85b50a1a 0x1cdc4138421088e)) (q (w 0x14360098017001a 0x213a2bfc9b50fc1 0x5c25882e5093a 0x4ac0938013001a) (w 0x144421486aa893b 0x1446009800d002e 0x4ac09388670961 0x144422845cb82ce)))) (q (q (q (w 0x2941384511870a 0x298437342718f8a 0x214c1fc85090a22 0x144600985110dce) (w 0x1b6c2a18be10b95 0x178e03381008b97 0x172e28885cb0a19 0x18be2e58b7902cd)) (q (w 0x14343ea88730dcd 0x172c247851104e6 0x7544c545cb8302 0x19ae288816700ce) (w 0x19ac321822f0f19 0x18e42a285cb0d92 0x1444139850d0c5e 0x1436009800d002e))) (q (q (w 0xfd43f0817f0a11 0x1b34009857d07f2 0x152439b45118dba 0x15260098017001a) (w 0x27d2158c6030561 0xb3c36945cb87de 0x114c2b38abf1306 0x13dc1fc857d06a6)) (q (w 0xaec24589eb09ae 0x1b34095812502f6 0x1b9c28686d10dba 0x7ea317c0130a92) (w 0x1442335c5210af2 0x145428b837d0396 0xfbc33588d30c1a 0x13dc19b817f15e2))))) (q (q (q (q (w 0xaec324848b09ae 0x4ac092817b17de 0x1b9c28686d10d9a 0x3431786730a92) (w 0x59c36c8013002e 0x93c12e80ba82ff 0x2e3c288c2931456 0xc34081d51192)) (q (w 0x11d436e86950d92 0x1b9c0bf84d902ce 0x49426a417f8a92 0x1f240bf41258256) (w 0x96412f850889ab 0x142600986e71192 0x143436884b709a9 0x9cc3ea44d582fe))) (q (q (w 0x60428484d5101a 0x12cc542417f82fe 0x1b542a18b5689ab 0x2824144450d82fe) (w 0x6042d8843d0b4e 0x1b5452b86c9030e 0x424234418182fe 0x315462880a9069a)) (q (w 0x16cc24e84111692 0x28940c086e70ac6 0x12dc2a1816701ce 0x1b5426a862b0a1a) (w 0x4c006801702fe 0x24ac10e893c8303 0x158c2d985e7087a 0xa4a208c543030e)))) (q (q (q (w 0x28ac373449d8ef6 0x60425884f90822 0x49c26a862b03aa 0x5c0bf86d50256) (w 0x6062a18013001a 0x135431584f90edd 0x3400b817f0daa 0x28c401d44118026)) (q (w 0x135420886e70a1b 0x604369817f0daa 0x61c0bd82708823 0x127432142718d92) (w 0x295c3648271045e 0x18ac01d86e703aa 0x104425584b3096e 0x49c2a181810da6))) (q (q (w 0x4c00680170256 0x6062b289168257 0x2974137810909d1 0x2f6c25e8481128a) (w 0x10342d98547045e 0x31541038c5684df 0x9bc11a42718b66 0x61c0bd82f304e2)) (q (w 0x158c095816701ce 0x4ae0bf86d50a12 0x34315831f0ce5 0x1b4409280170026) (w 0x1b5428485b30256 0x8143d9418782fe 0x61a102c40d1242 0x1b440928205040e))))))) (q (q (q (q (q (q (w 0x16cc2b1817b0256 0x4960bf86d50a12 0x28432586810d55 0x4ae0098017001a) (w 0xea407480ab1271 0x59c0bf86d502f7 0x5c009812b0c72 0x9cc237412b801a)) (q (w 0x3a414786430156 0x943c1417f8f2a 0x61e00680170026 0x1534094880f01c1) (w 0x943738259030e 0x49439b812b0ce6 0x39c00b8127001a 0x38600983bd02ce))) (q (q (w 0x49620584010669 0x4a400b817f0d55 0x59c0938013001a 0x18e422486e704b2) (w 0x4c095867301c2 0xf3a006c017001a 0x152c1e740138a8a 0x3415282a301c3)) (q (w 0x2bdc1854127887a 0xa946214129879e 0x16b42d4412b801a 0x61e0f58b0e82ff) (w 0x3415282a1139d 0xa9415183cf0842 0xcac0938b250a96 0x8160068331064e)))) (q (q (q (w 0x4a2137c43d0025 0xf5405580ed00a6 0x9c625b815e8253 0x6c13288d50d45) (w 0x2a218fc7a50136 0x341528a4f081e 0xc7e0fb831f0f4a 0x18c2208c40f0775)) (q (w 0xa94150831f158a 0x289c359431f801a 0x8142de812b07da 0xc9c195831f164a) (w 0xcc45d8800d0662 0xc7e00683270656 0x30f2224c3f913d5 0x16f418f86730142))) (q (q (w 0xcc4193832b040a 0x150c138431f801a 0x18c4224885284e3 0x11be59886428893) (w 0xc7c050864b15aa 0xc9c19582050b7a 0x192a24ec00d0662 0x16f418f80a108de)) (q (w 0xcc4193832b040a 0x61c224446f801a 0xc7c15282a708de 0xc9c195849d164a) (w 0x24b20c3c00d0662 0x1bb4359419b8336 0x16f43e082310c86 0xcac33980a9040a))))) (q (q (q (q (w 0x10441988327030e 0x104600682a1054a 0x13640c386950ce5 0x2dd4431864a8893) (w 0x20e42598649059a 0xa9c2ba844902ea 0x104459282a50542 0xc9c18f82050b7a)) (q (w 0x112600683310656 0x16b43d584b316ed 0x112431880f10ad6 0xa8415381870822) (w 0xc9c19582050b7a 0xc7c179800d0662 0x104613288b2830f 0x192c033886d0d65))) (q (q (w 0xc9c19582050b7a 0x112618f800d0662 0x11be1d2829d0785 0xfcc24ec09b16fd) (w 0x103c1c7867287e7 0x112a284c3bb0142 0x2c941c285498846 0x159c1f985810a12)) (q (w 0x9431882a50542 0xc9c19582050b7a 0x61c39b800d0662 0x5aa1f9c449063e) (w 0x8f416481cb162e 0x3041df829f0a52 0x189424585ff025a 0x5d426b84df084e)))) (q (q (q (w 0x231c2c0857d0896 0xa8414b85f9054e 0x8142de80250c62 0x3419883270656) (w 0xe141f981870e6e 0xfe424e423d863e 0x16f40128631047a 0xcc4193832b040a)) (q (w 0x11240c38737001a 0x103c1c78580847b 0x284339812b07da 0x94318823d164a) (w 0xc9c19582050b7a 0x61c39b800d0662 0x2d94245412b8892 0x160c26b84d902ea))) (q (q (w 0xa84153801b04ca 0x8142de80250c62 0x3419883270656 0x4ac29081870e6e) (w 0x19ca00dc4490136 0x6e224801b0142 0x15e405081fb0ce5 0x112409585210036)) (q (w 0x61c39b80250c62 0xcac19382050b7a 0x2a2200dc00d0662 0x10dc544412b8876) (w 0x8f628f83c6830f 0x41214bc56f1851 0x23243c741058b5e 0xa9e5778838853f)))))) (q (q (q (q (q (w 0x1254090431f8612 0x97c2c1412188da 0xe3e410881a8663 0xefe0338b0d0005) (w 0x293a1f9c3f508a5 0x51425c82bb0a76 0x9644224449805a 0x12760ea8b54892b)) (q (w 0xf3a284c3ed1685 0x14a62a784a906e6 0x57a2bcc0670485 0x1024007404b8096) (w 0xb9447845f98832 0x64414a462b8a9e 0x15c44b41918332 0x18be129847e8333))) (q (q (w 0x2b02159c3390565 0x11c41c34639886e 0x192628e8a8e870f 0x11c42a088230be5) (w 0x1c415582f08c97 0x1f043b542ab8012 0x1a8e223866b94ee 0x168410e849f1255)) (q (w 0x169a359c43d0b4a 0x24e41378a25043a 0x29e43598535153e 0x1f0421e85b10a8e) (w 0x1b364aa85828d67 0x118426c83ed0826 0xc1437e8a2d0dea 0x169c51283710972)))) (q (q (q (w 0x24e41378701043a 0x14d454f856f0ad6 0x104e3e0843d0b62 0x104c2d2821d0ce1) (w 0x10f42d885470f82 0xcb420f4413950a 0xb6400746d1864a 0x26cc377436186c2)) (q (w 0xdac1a48a2c8db3 0x100451646db87c2 0xe6c1ca8a2c8dbb 0x28941738a008e43) (w 0xf4c1e885350f4e 0x86437880ab087a 0x1ba40a7827b1132 0x12e454186f716de))) (q (q (w 0x16c454286ad0a82 0x1e60e1807885cf 0x2a1a0e1c5b11791 0x216c3de47298a8a) (w 0x1dee1cb834b0dde 0x11a23c1c955051d 0x1bd42aa877b01ea 0x157c37e85b105ce)) (q (w 0x11a23bdc5b10a82 0x19523c6c1170e42 0x102c2d8878d0ef6 0x1dee21c843f145a) (w 0x20ca3c6c40b1459 0x1954347879d83b2 0x1eae2068a5a8f4b 0x44c3568955102d))))) (q (q (q (q (w 0x103c366411388ca 0x1c0426c811307da 0xb9c37a81d50f56 0x2dbc37486fd0ef6) (w 0x34c33941138f82 0x16c408942e781ae 0x1dee52086ac8227 0x8cc0738bbf1029)) (q (w 0x1ece40686fc8f57 0x29dc10782350f56 0x29e407847ab8e02 0x28b420b83ba8f8b) (w 0x29344bc844103a6 0xea438085ad0a82 0x1f5e139880c8fab 0x30b23eac6fd0faa))) (q (q (w 0x16b43f182310136 0x1f8a3fec7d50e02 0x1ff438085ad046a 0x14fc23983d48ffb) (w 0x15043fe821b043a 0x16b43f185a90ad6 0x11ce3ea83a90e02 0x28b454d84171861)) (q (w 0x11cc52689790882 0x15ac2a083a90faa 0x1ef2239c7010b5a 0x1c042d6855512b6) (w 0x1ba418382288b53 0x6fc0c187ab0212 0x163c52684b70a16 0x1f2444d85a90ad6)))) (q (q (q (w 0x16b42a089791812 0x11cc378803b0e02 0x289c356403b8e02 0xfb423986f1037f) (w 0x8a6380840d0de6 0xfb420681bf0de5 0xa143d586e8837f 0x1b2401d82290e66)) (q (w 0x1bba01dc7010b5a 0x1ab405b87a1175a 0x1ccc1428a4d0842 0x1ba45b7866d037e) (w 0xec54186f70f56 0x150436484730de2 0x2a201dc7010b5a 0x104c11a41bf8012))) (q (q (w 0x289413742298226 0x9be21e8535153e 0xa52183c1e708fd 0x17dc516441392aa) (w 0xf4c1f4853e88e7 0x153c1d48089011a 0x1ac4544408d88e2 0xfa6194854f0752)) (q (w 0x27c4d98ad30cd9 0xfa43398a5907c2 0xf521f4c3a9011a 0x19cc05482eb05ce) (w 0x2334336450b8a9e 0x1bbc28580910b53 0x121424584b5005a 0x74c1dd841906a6)))))))) (q (q (q (q (q (q (q (w 0x11c41d483e9145a 0x142e458866c87d3 0x142c2fbc09f05cd 0x2ac29484b50dde) (w 0xea41f48a7505ca 0x1ed21f4c4710a9e 0x2aac177450b8d62 0xdd403c4733943a)) (q (w 0x17402b887880f3 0xfb443b40578486 0x90e20686f300bb 0x1ab23d5c5531469) (w 0x1f5637987bd9476 0xfb41bb8a2d0722 0x1b6c4d986f10692 0x1ff420087d48ffb))) (q (q (w 0xfb41bb89b30de2 0xd2436e47d58db6 0x11dc1a086f48ffb 0x1940b8891d0a36) (w 0x195437e855503ae 0x1bbc1bb87fd072a 0xddc3de40658faa 0x19437983ed072b)) (q (w 0x1bc42a78a8688ef 0x1b6c03289e508ee 0x1e52032c7d50692 0xe4436e447792aa) (w 0x153e1a4805d0de6 0xdb436ec7a70f3d 0x117c2008a2d0ba2 0x1942a783490db6)))) (q (q (q (w 0x27941d4879e80cb 0x153c1a48065073e 0x1941ca86f080cb 0x1c843d2406587da) (w 0x194379840f0802 0x19637e82430e02 0xe7437e88d90ca9 0x1694139803b12aa)) (q (w 0x117c36d854107ca 0x90e03286ff080a 0x1ea21cac4010de5 0xe4432a86ef17e6) (w 0xd241ca8a2d0e42 0x1bfc37981130cda 0xda436e439580ca 0x2894542440586da))) (q (q (w 0x90c377454f85e6 0x2aac50e85a10a9e 0x1bc42028a2d07ca 0x1bcc22f8541072a) (w 0x19437f83490db6 0xda4394405d80ba 0xcb421b8b3a80cb 0x242c50e86f08487)) (q (w 0x1c443064395858e 0x195426c86fa87cb 0xddc527839d0dea 0xe5417c439d80ba) (w 0xe7415486ef06ee 0x1741dd848f0756 0xddc3bd43958756 0x2afc50386f488bf))))) (q (q (q (q (w 0x1741bb845f0de2 0x1bcc1968329073e 0xc0450e4395872a 0x1ac42dd839f184a) (w 0x1c0401d86ff0d82 0xca4196848f072a 0x26cc2d7839e872b 0x1b041f486b10e76)) (q (w 0x15bc194832d00ba 0x117e074866c873f 0x2b4c2a7c5cf0cd9 0x255446445bb81fe) (w 0x1bdc1cf87010b76 0xe242274395872a 0x113e02e8abe873f 0xec37f89b30d81))) (q (q (w 0x9ec37445bb8aea 0x4a415c85d30526 0x10f435883cb0de6 0x19b40ea86ad0b76) (w 0x1b0416f854b0d92 0x4a62ba803b0dfe 0x36437489f10d59 0xec37f86c10252)) (q (w 0x7a458f41298aea 0x86410a815503ce 0x9ec14981d1039a 0xb9c37486ad003a) (w 0x1b0437c86eb01b2 0x1bfc09486f70156 0x2ac22f85750076 0xea454d850a803b)))) (q (q (q (w 0x15d401d86ff0d82 0x1c451b401d803a 0x7600e86fc8253 0x89a0aac2eb14d5) (w 0x89e2a981f301b6 0xea4170854b07a9 0xc2c02e83ba8573 0x152c54486b1056a)) (q (w 0x1bbc17082b90082 0x24433942b98752 0xf2e4f083d285cf 0x1bf2212c4250fc1) (w 0x209c15c450b870a 0x1bcc04f8091040a 0xea43da84211272 0x1142102c6fd0bee))) (q (q (w 0x28c5fd450b8a16 0x19c404482a28b77 0x6fa2fbc729151a 0xbc1f541bf8022) (w 0x154c374402f8776 0x19b405580b51022 0x15bc50040b5840a 0xae615c85ba87d7)) (q (w 0x81422f46b185e6 0x1a3c1fc870088bf 0x1bcc37782b9003a 0x167411046db887a) (w 0xa5413e8b5a8ef7 0x1b6a3d2c9d90526 0x108421e86f30a16 0x250c0e088348a17)))))) (q (q (q (q (q (w 0x14c20e0c56b0b4a 0xa141b386e902ae 0x164426b84f30a2a 0x1bac139828f0492) (w 0xcdc1f686c90df2 0x209c1ee83850ad6 0x55e380801d0dde 0xd9e1ee831d0f85)) (q (w 0xd9c36dc42b0d59 0x135c2f68249051e 0x55c2d584f90a2a 0x1be43758385104e) (w 0x142c1f6854b077a 0x1bbc37e856b066e 0x8143368701003a 0x1c040e085af0de6))) (q (q (w 0x142c1f6854b0d92 0xa3c18e86ac82af 0x169c27c85150af6 0x1bf42858385104e) (w 0x1a3c102866d0572 0x15fa1b3c15707f2 0x2dec148857b039a 0xd9c139828f0526)) (q (w 0x1a3c15c8385104e 0x1bcc2da83f907de 0x15d419b86f90dd6 0x49a0abc1570dfa) (w 0x24e45448a590112 0x17da093c54b0752 0x55a15cc3a914b2 0x142c15c86fd024e)))) (q (q (q (w 0x117a093c6c907da 0xde450d41578156 0x2d4031846286cf 0x81433683950dde) (w 0xfb415c86ff0d62 0x1ab428586fd0d92 0x2d61c2857880c7 0x152c1d480630de6)) (q (w 0x81433686b10dde 0x2a72031c50b0dfa 0x142c2a583a902ae 0x49c0318a2d0b76) (w 0x1f0c4cb805680c7 0x209c36d83bd0c26 0x7437786fd070a 0xfe41f883f70e02))) (q (q (w 0xea437c86eb0de6 0x18c347850b0a96 0x24e202bc2050cda 0x15c031c3a902ae) (w 0x49e200878c80af 0x21c20abc2290f81 0x1bfc0ab86f300ae 0xd6c29b42298dde)) (q (w 0xe941d38b2686b7 0x21ac29085fc872b 0x142e00f81b688bf 0x1e141ab453781de) (w 0xbb41b789e286af 0x2b40598ba486df 0x2b405988788aff 0x1b6e376875c8d63))))) (q (q (q (q (w 0x1d1a376c0250e71 0x1b8a3c2c55105c6 0x22b4150400d801a 0xa8c09f86e38912) (w 0x11c425584a902ba 0x12a62a8800d012a 0x4fc31ac01b0c69 0xedc244413f8dc6)) (q (w 0x167c142853f0276 0x574395804d0456 0x2540f58471027e 0x4fe2548551001a) (w 0x12a62a882eb0e8d 0x27411680d11745 0x228434140d183d6 0x3425180d10a7f))) (q (q (w 0x4fc25a87490aa2 0x1f92068c1d50eb2 0x7ac32c800d009a 0x3442a8813f0946) (w 0x34417587e481a3 0x236c33040d1801a 0x105c2c8413f9192 0x196609d8ace8b3f)) (q (w 0xa14111820701f9 0x340f585510ae2 0xc9c0ae88ef02ba 0x34400680a7014a) (w 0xb0432c8329012a 0xa5c00a40fd88e2 0x57425882978a06 0x11c40f580fd01a2)))) (q (q (q (w 0x35449840d18aa2 0xc9e053863481fb 0x167a068c09501a2 0x3442388bf1033e) (w 0x1966276856b0ae3 0x13c4330c1d30909 0x1cae5fc818a8dc7 0x8c425982af1205)) (q (w 0xabe026815d0aa2 0x11c431a86e30029 0x342a889070e56 0x1cae31a804d02ba) (w 0x1fc1aa83510aad 0x16d203fc45d08b2 0x7140ed807f17e2 0x16ac2d181f10316))) (q (q (w 0x5041428b3d0456 0x5406884710aa2 0x341578049008a 0x127c31a815d009a) (w 0x13c42b8407f8e56 0x57459e801500fe 0xd5a0e2c635009a 0x16d422c84570582)) (q (w 0x2cf42d585a3038a 0xabc06884710aa2 0x1cac24f815d009a 0x18d400a807f09e2) (w 0x20345308790838b 0x1f607a807c83e3 0x7c432a80cb0ddd 0x66c096802b00fa))))))) (q (q (q (q (q (q (w 0x154432c8ba30916 0x12402280d108e2 0x13c431a82e3001a 0xd24040811c80fb) (w 0xac1dd809b0816 0x86c245819b01ee 0x9cc160807d0a7a 0x11c403f84f1038a)) (q (w 0x134022801501a2 0x6fa015c6350092 0x12629e83bb0832 0xa1411c84f11485) (w 0x74c024822b1746 0x57400680d10aa2 0xac31a804d002a 0x15441748a6e8057))) (q (q (w 0x2a4c1c3404982ba 0x12cc23881d30cc2 0x24404f832a80fb 0x32e04a811480ff) (w 0x1f8207bc2ab0281 0xa3c2c181ad067a 0x4560c789c1052a 0xde01c80371151)) (q (w 0x1bd437e89b90e01 0x275c07588788073 0x476259864a81d7 0x66e49f8a6d0f7d) (w 0x2b420dfc54b0499 0x2c74226845107de 0x7c62d781c0838b 0x86e200840b0e45)))) (q (q (q (w 0x16ea082c4390209 0x284065424d814a 0xaae2058c4a8197 0x61a157c5b318ad) (w 0x10fc0e14187875e 0xcae22184048387 0xcba19ec4071289 0xb94294432f8b5a)) (q (w 0xd5622186dc86a3 0x31a032c36b00c9 0x270c2ee40c7952a 0x4564e18114875f) (w 0x24da202c00f0c69 0x1734321417982f2 0x7c222bc2a3054a 0xd4c41c4459887a))) (q (q (w 0x1bbc11987c088bb 0x152c21e8a88893f 0x10042058bb08a53 0xf3c1cb82ee8aaf) (w 0x14ac1928461153e 0x6e424c45718a6a 0xacc17d45a38362 0x2b9401d45bb85fa)) (q (w 0xda439486da8b9b 0x11541a4840115c2 0xeec1d486da88ab 0x25245084347868e) (w 0x13a457084370eba 0x8cc38081e108ca 0x1b1c5b787170d46 0x116c33886da8bbb))))) (q (q (q (q (w 0x11541a385dd01e6 0x1c045b787170d8e 0x1b1a1a3c6a30466 0x119a22ac1e11426) (w 0x19c43f180f3068e 0x3ce343843d0b62 0x1b9c3948a8d0fc9 0x1ca21a3c03b087a)) (q (w 0x2a34512445b887a 0x10f42a285a1150a 0x2a5a2eec45b0b62 0x10f42d885dd05be) (w 0xd1a2eec32508b6 0xaaa079c0f308aa 0x1c5a155c43d0b62 0xbbc35980f381e6))) (q (q (w 0x177454f8a850556 0xaae21e832508b6 0x15bc13783610025 0x8742d285a70a6a) (w 0x16c42a28a850f82 0x10f433880f3087a 0x1f2009c2ab0dce 0x3ce259847105b6)) (q (w 0x17345b783df0e2d 0x16c4009875d0a82 0x9be4e68216843b 0x1a1c155c6810d8d) (w 0x4e009875d043a 0x293a10ec2a9130d 0x57a177c3ab0802 0xd401b434785da)))) (q (q (q (w 0x1a63128068806f 0x24e21efc0d714bd 0xfca22ac0d30762 0x109c21183231306) (w 0x15c08f43f3899e 0x1c403682e6823f 0x25fc25540718dde 0xb9e25a847117de)) (q (w 0x160c2b481cd0825 0x19b2209c6eb0b02 0x1e7432a8b4b17ce 0x19c102866c88b7) (w 0x1b0400e86ef0202 0x7601d86ff0e02 0x7437983a912b9 0xec37f86c108ea))) (q (q (w 0x14a4126401d8e02 0x225436c44cf8752 0x1a3c26786f310a6 0x271a267c0570662) (w 0x1be42e586110c8a 0xd7c0ea84d90dd6 0x19222eec01d110e 0x160c09b856715fa)) (q (w 0x4de26c8971118e 0x159c0dc84a708f5 0x5b448b828d0a3a 0x221c0ea8a2b06be) (w 0xe2a0b6c4d9108e 0x178430f81b912a6 0x11bc2c686070c12 0x97c1fe825d049e)))))) (q (q (q (q (q (w 0xd7c2ee813702da 0x211c44381d51456 0x136437b84cf0de2 0x4de37586f9003a) (w 0xb1c17a8211095d 0x192417b816e8423 0xff43f088c7036a 0xbcc261821108de)) (q (w 0x97c127825d026e 0xd7c44385dd02da 0x1bc4515884709f2 0x11d437586f9099e) (w 0x75400e86f709b2 0x13e451541378aaa 0x2ba411a815d095e 0x2424049867305c6))) (q (q (w 0xfe434780a3096e 0xf9c3774211803a 0x75400e84d90422 0x44c141866c8423) (w 0x29e4377806705eb 0x1bcc08985b10cda 0x1bdc02b86f10422 0x1bc2108c1370dfe)) (q (w 0x1bbc359806705ea 0x2a143e08a79046a 0x1bfc089866d0b62 0xbde17189f885eb) (w 0x1bbc32a84b7049a 0x1bfc1bb83850712 0xbd437986cd0a36 0x75400e84d90422)))) (q (q (q (w 0x255209bc6f7026e 0x1bac37c816d0136 0x180405c4211803a 0xe1442340b98bd2) (w 0x97405c8846849b 0x13644e9816d049e 0x187437586f909fa 0x4dc108866d03aa)) (q (w 0x75400e8a2b003a 0x1bc405887a08173 0x20dc14e88c700ae 0x18342b386f911c2) (w 0x187405c84e30dd6 0x84433681d508da 0x4de00e84d9026e 0x7437586f902d9))) (q (q (w 0x93c09b8a2a82db 0x2e40338b4702da 0x74108866d03aa 0x2e65f983c8803b) (w 0x16c427c8b230de5 0x75437a855d023a 0x149c37b86fd003a 0x47607382350dd2)) (q (w 0x12e409bc01d0de9 0x15042b0816d8dfa 0x39c11a811d0dde 0xbd64578214823b) (w 0xd7e1cd85b108d1 0x151c2d88bad100d 0x1bd4089866d023a 0x1bc2089c6fd003a))))) (q (q (q (q (w 0xc7a089c11302ae 0x28ca08ec3cf0a72 0x15c22641578ab2 0xe2e21081130de6) (w 0x19ca1e4c01d0df9 0x2ce415f82351656 0xb8437e801d0dea 0x1bd21f3c2050716)) (q (w 0x174c15f84a78792 0xf9c1e88561046a 0x8141c585450d92 0x7422786f4857f) (w 0xf9c013831287cf 0x8d41708b2b0ce6 0x7437a8b39023a 0x151401d85750dfa))) (q (q (w 0x5b415f82050716 0x4742aa8228823b 0xe646118a2c823b 0xc3c32a805d06d2) (w 0x5b402980610626 0xeec2248ade80c3 0x18603080ee8453 0x17d415488cd0dde)) (q (w 0x1bf408986f3070a 0x743ee8060857f 0x18615f86ef0dfa 0xaec189805d0921) (w 0x129c030866d0972 0x2c521c5c053057f 0x2b9c2e7439984be 0x44c37983850076)))) (q (q (q (w 0x19b437e838b0dde 0x14944cf438b80c2 0xe2c5c386f687cf 0x113e0308449902a) (w 0x1bcc2278bd9148d 0x84437a81d50226 0x1f72227c0610cda 0x130e030866d0422)) (q (w 0xc7c0d1834b01ed 0x3de1c38a431072 0x11c452385030986 0x44c379803b0aea) (w 0x5b410886f5023a 0x1bbc22480610cda 0x19b201dc061089e 0x1bbc15f806100e2))) (q (q (w 0xee01d86fc82db 0x18433682110df9 0xe2c43040618dea 0x246c48581130de6) (w 0x474378803b00c2 0xee37e816d05e6 0x19ca030c36f02bd 0x14c076411382ba)) (q (w 0x57e59e85aa823b 0x28b20b6c0530505 0x2b9a108c1d3159e 0x21642e34283870a) (w 0x25ec24242bf8316 0x1bbc25a82bb05ce 0x154437e81d50b52 0xb9e1e486f508e2))))))))) (q (q (q (q (q (q (q (q (w 0xaec248845d0909 0x12d401d86ff0d82 0xb9c1e486f508e2 0x17c21680cc863f) (w 0xbec59383c70786 0xaa40438059072a 0xd643f788390ce6 0xb1c0ae82ed064a)) (q (w 0x1bac37c8a050956 0x1bf410784710aa2 0x1bfc37886ef0d82 0x12403f40598076) (w 0xf2437a82e708e2 0x10e42da40498d92 0xac59e85ab168a 0xbb4008800901aa))) (q (q (w 0x1b042a884a30092 0xc7c01d86ff00b2 0xf2437a82e701ce 0x8440ea882c8057) (w 0xeb43d682bf0ade 0x51c36486fd0ce6 0xac258815d02b2 0xf2437a84710aa2)) (q (w 0x57403f82e7013e 0x1544364802b0962 0xf2437a82e708e2 0x15bc3718a2c8057) (w 0x57425086730f5a 0x12628184710aa2 0x26c23980fb154d 0x75459186f3024e)))) (q (q (q (w 0x5f40248b3d0f5a 0x11c42a886c9057e 0x141427c83c90dea 0x1bbc01586fd0a06) (w 0xae1738961063e 0x14f41d681130455 0xb9c2a889610056 0x129a015c2e7013e)) (q (w 0x1eca015c02b07d2 0x15f2015c02b04e6 0x139c0d581af09a2 0x1f8413e81210526) (w 0x184431e89d9031e 0x1c044a685ce8093 0x10a401d86ff0d82 0x19b435682050de2))) (q (q (w 0x1a0408f86f080b3 0x3361ad8322810f 0xfe412f811508a5 0x16404386ac81ab) (w 0x3ac30940598de6 0x1ab2043cb0707ba 0x1bac37c8087085e 0x15c37882cd067e)) (q (w 0x1952043c02b0dee 0x97c08b829500f6 0xbec1bb83fd08c6 0x20c415482f90666) (w 0x1bac37c80870cda 0xfb42108059088e 0xcfc360870107ba 0x1bfc02b86f1059a))))) (q (q (q (q (w 0x15e01586f70076 0x15a203dc40d03e1 0x160c0e6851d0596 0x1832043c2950b02) (w 0x75428d85170702 0x5da07dc5670aee 0x1ab2089c6f9063a 0x2704107811304fa)) (q (w 0x108403d8701031e 0x15c364854d00b2 0x242c54386f08227 0x17fc1d74115858e) (w 0x44c14981cd0a26 0x19b407d857d09be 0x1bac043825f0b9e 0x1ec380818f1382))) (q (q (w 0x45402b86f70d92 0x153402c842105e6 0x6bc24c40878056 0x18840cd40fb8356) (w 0x124316411388da 0x139c060829d06ba 0x17ac32381130c7e 0xebc2ff89c1031e)) (q (w 0x19b44f985ce8093 0x10c447580b7021a 0x10cc18a831909fe 0x17ac31986470092) (w 0x270422386eb0df2 0x3ec1494049831e 0x1c0404380490b46 0x15c37b86c900f6)))) (q (q (q (w 0x16421082f3022a 0x5da024c02b0a9a 0xa5414781ad021a 0x160411e89c1031e) (w 0x103c24d89550de2 0x83c37c83ed024e 0x1ec38080490dde 0x1b242a680590842)) (q (w 0x11b42ef89b880af 0x15c52786f50dfa 0x1ec38080490dde 0x1b242a680590842) (w 0x129a02bc02b0dee 0x15a437e4087949e 0x1bac14a828f035a 0x103c4aa85810b06))) (q (q (w 0x15c1b1808707da 0x1ec38080490dde 0x1b242a680590842 0xd644aa84128093) (w 0x15e1f68127081e 0x1bf43778a4f026d 0x1c0402c86fd00ae 0xec37f82050d82)) (q (w 0x19b40bd805880f7 0x1bdc5f987a0810f 0x51c0af40fb8056 0x1534249849709f2) (w 0x174447830a8227 0xc2a08aca4f0576 0x1bbc05c82c702da 0x21c02486f101f6)))))) (q (q (q (q (q (w 0x11b401c411f8cda 0xe7437e40398dea 0x45401c82a9023e 0x3ec37780b9058e) (w 0x1bc4336804900b2 0x1bdc04386c10e02 0x21e01d86ff0056 0xad41cb80710615)) (q (w 0x1bdc163890b059a 0x81437880590056 0x13641f24071810e 0x147c1d284e50dfa) (w 0x1bd403883c30f7e 0x10fc5168473066e 0xac37b86eb0872 0x1c0437880590092))) (q (q (w 0x1bfc04382050d82 0x1f5c08940718076 0x1e5c3d085230156 0x12437e807b059a) (w 0xac37b80710de2 0x14ea024c087040a 0x1c84231809f0766 0x13041a08655022e)) (q (w 0x1bd401d83ab05e6 0x116a00ec6fd003a 0x1bbc04d868f00ae 0xe8c1e18421003a) (w 0xea436087010de2 0x1bfc01586fd0092 0xaec25d401d8076 0x22c5b380578616)))) (q (q (q (w 0x242c094809f0ce6 0xec364801d058e 0x1bc41d583ad0056 0xe200ec0490752) (w 0x22c18582a90576 0x1bbc1e382c70756 0x1bc436080ab1266 0x1bdc02483a30752)) (q (w 0xe601d86ff0056 0xc2c347805d08b5 0xe433982bd0146 0xf1421083ad0dfa) (w 0x24cc37783c7058e 0x1bc436087010156 0x1bdc02483a30752 0x474015803b0dfe))) (q (q (w 0xe600e866d0156 0x17600482391219 0x19cc02182390ff5 0xac01d86c900ba) (w 0xe400e8049075a 0x2e8c02b831080bb 0x14f429786c90472 0x17401d801d0056)) (q (w 0xeac1d686730116 0x8e411240578092 0x15c051878304e6 0x1b04380853d0a5e) (w 0x1bfc00e80490752 0x24ca01cc0390076 0xe8c01c86ef17e6 0xac37b86f10cda))))) (q (q (q (q (w 0x7600e80490752 0x10a4340894d0a9d 0x1c0400e86f30d5a 0x1241d486f10d82) (w 0x170200ec03b0dfe 0x109c225402b84f2 0x2344380403986fa 0xec37f809b0d82)) (q (w 0x19b45c786f08077 0x7600e86e90076 0x7201dc32d07d5 0xd8200ec05900c6) (w 0x1e8c3a94049866a 0x10e421f85bc80af 0x17604a810e80b3 0x52031c0af142d))) (q (q (w 0xb12038c1870256 0x9439e407b8752 0x2be0aa8634810f 0x2e65a780910c69) (w 0xc1a07dc0d702a9 0x28400e410f83d2 0x23e04786348227 0x45605180930c69)) (q (w 0x2b0208bc0bd15fd 0x1a3208ec54b0882 0x18d40f98ab50762 0x47e06c83df1232) (w 0xc2a090c0250f21 0x18d2021c04f0086 0x1f4a093c0dd01b6 0x18e41b0412b8752)))) (q (q (q (w 0x4de2a980db11ea 0x1d4a0acc0a10d0d 0x943a7415d804a 0x5b6012875082bf) (w 0x5ee1c28a410d5d 0x12cc2388b91070d 0xca407941878282 0x3ce01884f7064a)) (q (w 0x1820c7c6e31579 0x165c15d81f50022 0x63c19483ab1072 0x166c2ca847102fa) (w 0x2a0c2a18bcb01e6 0x1c2c2598471147e 0x8d404d814280c3 0x246c5418061088e))) (q (q (w 0x246c1048bee80c3 0x2a0c5f184ca81e7 0x18438980f30e0e 0xbac025815480c3) (w 0x2af404a807c8097 0x12c1a88643011a 0x150c23884b30752 0x184259847105b6)) (q (w 0x1d62025c4b30f92 0x12a4030c73d17c6 0x23625984710f0a 0x50e259847105b5) (w 0x1eb4046818f8c6a 0x11c451f85950a86 0x228a046ca830966 0x1eb431a878510e6))))))) (q (q (q (q (q (q (w 0x742a1808d0286 0x11c451f859501a2 0x1d32046ca830966 0x11c43c28a4510ce) (w 0x63a0cdc7910966 0x63e23885430f5a 0x28fc2ca808d0336 0x23654184b308e2)) (q (w 0x11c451f8595031d 0x26420c7c4b31506 0x1a0c0ea818f0f0a 0x28fc27c8acb011a) (w 0x1a1a046c4b308e2 0x13dc018418f9596 0x66e5f1874c8063 0x344046816900c1))) (q (q (w 0x3445658bd702fe 0x12c04684b308e2 0x2362908a2280c3 0x16c43b588730ecd) (w 0x34400e84b30f92 0x4c3b541ab9506 0x12c03081aa835f 0x15cc1f18ab08097)) (q (w 0x6ae4f082b880c3 0xd0c384843d0571 0x103c1988690839b 0x1c3426c81cd07da) (w 0x28c049801a839b 0x12c52b870c8037 0x2324052894683d3 0x1c4c2ba81e9003a)))) (q (q (q (w 0x7a43e5871683d3 0x2d24103834c83e3 0xc38585b300f6 0x7c407882350e12) (w 0x7a438b80e70096 0x26c452869080f7 0xb941aa41e98e26 0x7a440a41f18a06)) (q (w 0x164a03dc07b0cde 0x281c38b41e9882a 0x24422b420594ee 0x8461d48155013e) (w 0xe1402582050e19 0x242438387130e16 0x340e6420580f6 0x1c5c38989090e0e))) (q (q (w 0x12c03d82050ac6 0x7343ed866e839b 0x8142b1871714ae 0x12c386871300f6) (w 0x720e6cad500f7 0x9742f5420594ae 0x96404681fa8473 0x8f6052801c811b)) (q (w 0x12dc542429d90e6 0xb1652b869c857b 0xb1416dc2651191 0x73400e829d0096) (w 0x150c3598bda839b 0xa743fc8750853b 0x10340788a09003a 0x7340098a310b66))))) (q (q (q (q (w 0x1d620e6c07b0096 0xa765178169053a 0x4c172c2591009 0x2b543b9801d053a) (w 0x73603d804b039a 0x22fa14ec0a10d05 0x8bc5cd82e79212 0xa7614e87670006)) (q (w 0x1dca176c90901e1 0x73414e801d05ca 0x12c176879100f6 0x2be09380ae85db) (w 0x1e42108c0d90421 0x3410842f985ca 0x2964057421180f6 0x1a0a057c41b0126))) (q (q (w 0x1d2410882fb919a 0xbb617687591212 0x2c041f0837313dd 0x296416f89b3043e) (w 0x268a10fc9a30752 0xea410f81270fa2 0x1d640b482f8843f 0xbb41188683043e)) (q (w 0x12c3b9829d003a 0x1d3210fc1cd00f6 0xa7643987770bc6 0x5a439e85e30ea1) (w 0x87c14ec01d053a 0x12c03d822f0462 0x295c0b4868685bf 0xb7c176c67b0cee)))) (q (q (q (w 0x74118821f0096 0x1ce216fc07b045e 0x1c9438e8a5702d2 0x290436342f9803a) (w 0x199400d82f706ee 0x1ddc4028add0e0a 0x8c400e8169096e 0xb3c1f942f7845e)) (q (w 0x7443982f6860f 0x79400342f7845e 0x75407482930afe 0x16c402825511fa) (w 0x2c843a880ef00aa 0x87c02582f905ee 0x1ec117801d0462 0x87c02582ed05be))) (q (q (w 0x1ec117801d0462 0xb7e4048666800f 0xb7c057c3a9015d 0x12c33d8a570d0e) (w 0x8bc00e8231043e 0x276a16fc00700f6 0x1a54176c24909ae 0x213434e42f7900a)) (q (w 0x12c05781d505ee 0x1ec117801d043e 0x295c3a642f7800e 0xc5c46682f98e82) (w 0x7400382df05ee 0x12c03d821f045e 0xb7e2f883ca800f 0x12943bd42f7870a)))))) (q (q (q (q (q (w 0xea43f1867107aa 0xc46003807b0a86 0x32c00e813512e1 0x13641d48a5907da) (w 0x29dc34343158cf6 0x36406e8127062a 0x87c03d804b0622 0xc00e40dd800e)) (q (w 0xb7e1d482de862b 0xb7a18bca7705f1 0x29c00e8317070a 0x49c06e821f0a86) (w 0x1c484807b0622 0x39c14e40dd8096 0x12c0fb80dd043e 0x1cf407882f8853b))) (q (q (w 0xbe652b875c85bf 0x295c343809b0a01 0xa7410f800714ee 0xc5e04d869c8623) (w 0x1d44078877715ce 0xb7c1c283110cf6 0x87c02580dd053a 0x1a7214ec0071212)) (q (w 0xcc216fc7410506 0x178c34b431187f2 0x199a18cc4d90622 0x28416f83190732) (w 0x231216fc909014a 0x247c16f81591212 0x93439e4159801a 0x1d443ae84d91212)))) (q (q (q (w 0xa7400e891f02b2 0x34025800701ba 0x23a003c21f00f6 0x23e0f580fd013a) (w 0xd3c096896b1109 0x23e0ea808f0cf2 0x23e04789090e7d 0x1d3c0788a57035d)) (q (w 0x1d7c047801d0422 0x12c03d821f1212 0x81204ec007039a 0x1d7c10f807b011e) (w 0x3760e6804b000e 0x1d3c05788090d35 0x374057c76b02d2 0x1ec047801d013a))) (q (q (w 0x1c025875f043e 0x295c057408f839a 0x23c118822f003a 0x73410f80070ebe) (w 0xe3a003c04b00f6 0x17e452c404b84b2 0x23e452801c80f7 0x19d204ec4231819)) (q (w 0x9643ca40af9752 0x3f606b863481bb 0x158c5418a150469 0x83c2d98a31081a) (w 0x20ac1464159800e 0x1c052866704be 0x19ec52b801d03aa 0x56434384d50d06))))) (q (q (q (q (w 0x6060c085a4839b 0x1c0c10a810f0431 0x73433c410f841e 0x8162818a64839b) (w 0x1adc52b850d035d 0x84621e86bb0d86 0x96435d81810d85 0x741088a4d035e)) (q (w 0x16c4541827b15ca 0x239c13980070a86 0x1d9a0c0c1cd000e 0x58a108c181101a) (w 0x3144234416383c2 0x28a451880f5081a 0x8562a185b31506 0x8540d7825902c5))) (q (q (w 0x73410880070302 0x3f607e88b48303 0x6060e681810225 0x150c25b880b01ed) (w 0x98c31740f788e2 0x3da0e6c20f0e06 0x7d2108cbcb0576 0x13c45d9417d82fa)) (q (w 0xe1c41c83471016 0x11c42598bcb1486 0x7d6003820f0a86 0x3f607e80d31169) (w 0x1f210ac5990286 0x2bc33b407d8652 0x21cc00e80f30302 0x19ec52b823c815f)))) (q (q (q (w 0x87e4f6866681e7 0x2be34180af01e6 0x682079c19d1769 0x11c42a1880b034e) (w 0x5f414b419d8966 0x150c050818702fb 0x291c2388007041e 0x6862ba80110302)) (q (w 0x69e2828b9d0b2d 0x83c2a18aeb1441 0x444023424d800e 0x248c17188ed0fe2) (w 0x11e25984710a86 0xc041818081027d 0x3cc023827100f2 0x96407b82b70062))) (q (q (w 0x202c23c801d1796 0x83c2a18909033a 0x2bc2ba8447000e 0x60452384b308e2) (w 0x202c192807c8063 0xc457580090342 0x2bc003820f0a86 0x60452384b308e2)) (q (w 0x2bc2a1880a8063 0xe143b940478966 0x8cc48487411482 0x1aec13d8a61003a) (w 0x2bc0c080070062 0xc402387508063 0x1e601886b6808f 0x1d6403c827b0939)))))))) (q (q (q (q (q (q (w 0x1c0188047003a 0x11e4f880068063 0x44a03cc6b70eb2 0xc4057807d94f6) (w 0x21cc0894031800e 0x11c33486c30103 0x291c10a8a82808f 0x1a0c0c08167015f)) (q (w 0x1dca018c031008e 0x11c341803100fa 0x9241464031800e 0x55a023c1d503ba) (w 0x1f650e84411556 0x7c40ba89d1008d 0x1f242b58a7900fa 0x1ddc3b9888b14ee))) (q (q (w 0x2bc01880070a86 0x5f2023c1670302 0x9340c382c10022 0x1f24108814303ea) (w 0x1c10785431016 0x60452384b308e2 0x1d4444587c4815f 0xc402380af0eee)) (q (w 0x7b40308a62808f 0x20ec5c0818b03ba 0x1fdc28282350b7e 0x291c5e5856b0b5a) (w 0x19ec34384710966 0x604003820f008e 0x1b1a023c03102ce 0x26c354406195ae)))) (q (q (q (w 0x28400e8791114a 0x702079c031015f 0x3ec31a40f78b5a 0x3ee1d4809f0122) (w 0x2843ac808f0d31 0x11c23a80f10136 0x1a62047c0fb01e6 0x37c53a40a18836)) (q (w 0x157c103823481e7 0x23c003820f0a86 0x23c01886870b5a 0x7c403e8a6281f7) (w 0x5fc2b585ad03ba 0x3c433b80fb14ee 0xc42a1808f0d0e 0x11e3e5804708ea))) (q (q (w 0x11c03ec0af0d0d 0x22c0cb40318062 0x30ba023c3970722 0x1364198408f801e) (w 0x1e2c18886a0815f 0x1ac1d040fb898e 0x4fe184830f0692 0x1f3412f88c90ecd)) (q (w 0x123c2aa80a50d36 0x2e3c003415785e6 0x5d601880030062 0x150c2b0820917de) (w 0x7415e8157096e 0x5f604a832682af 0x1a6a0c0cb8f0005 0x624003418793da))))) (q (q (q (q (w 0x12cc01880070302 0x1cfc598874e8303 0x1d9c4f682d28313 0x5d43a780f1035e) (w 0x2a442cc84ae8317 0x150c0c583a90e52 0x65e0c0885502fa 0x158442a82030b2d)) (q (w 0xe1a0cec4710a86 0xb0414b41a18412 0x17cc0ce853d0342 0x6042b0819708e2) (w 0x6820c0c17d0a86 0x6220cbc91b03a6 0x1c1d5819702ea 0x60417582e90062))) (q (q (w 0xbac0c5417582fa 0x12aa0c4c17d0302 0x62423884b3033a 0x5f40c0804f02ea) (w 0x60626a81758a86 0x2da20c4c39b0231 0x6040ba83250386 0x65e21e85f68317)) (q (w 0x754003843d1349 0x11841bb851a833b 0x7540ce85f710f6 0x5d42d88181001a) (w 0x5d400681970eb2 0x20cc5598688832f 0x6760ea8421014a 0x308c00a80a50311)))) (q (q (q (w 0x39c230846517ee 0x62c2d881810062 0x6060ba80950c6a 0x111c0d7819d032d) (w 0x6260ba80070062 0x10840c48ab30d85 0x6bc00381970302 0x111c01880e702b2)) (q (w 0x740ab80a702ea 0x5d612f869882b3 0x91429985070511 0x150c39782050b42) (w 0x5f42818007041e 0x10120bec5b10816 0x2540be8181802a 0x1d3a0bec40b0802))) (q (q (w 0x2bc33541898006 0x246c429875f0d36 0xc05e82e68317 0xc4003818b0ece) (w 0x246c0ac817d07da 0x3c43a6418b803a 0x1d043a480030632 0xc448d818b0e7e)) (q (w 0x740ab815902fa 0x1d2418c874c8007 0x6ba0c5c73f0e82 0x1d9c3af869b015e) (w 0xc40c58007077e 0xea44418a74815f 0x101c20b81890302 0x150c04a80af01e2)))))) (q (q (q (q (w 0x2be018817d07da 0x5c40d7812d16c1 0x1a6c03381d513da 0xc40be873f0ece) (w 0x2bc54184b308e2 0xecc1008a548313 0x161c2c48a43090e 0x62e25984710a86)) (q (w 0xa5c1d583530cc1 0x11c409d8201034e 0x66c18886968277 0x2cc43ac419797c6) (w 0xc400381970e92 0x2bac09d848709ae 0x34003820f0a86 0x291c0c584b308e2))) (q (q (w 0x18d40f78a548277 0x165409d8a8d0752 0x150c0c48a470b32 0x62c0a1817d0da2) (w 0x56400180af1506 0x74052801d02ae 0x29600c81808007 0x23a057c42313fd)) (q (w 0x13b402c408f802a 0x16cc36987bb0382 0x150c11a855e8277 0xc40738007041e) (w 0x50e2d6800303ee 0x55e20384170149 0x56600387b90005 0x39c1078543105d)))) (q (w 0xc4003800303ee 0xe5c052417d896e 0x24079807a8303 0x1c10785430016) (w 0x261d4803101ce 0x24c318888302a9 0x241d480310286 0x4c1430d52))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,16711999540),(3,16711999542),(4,1121523315237683228),(6,163),(7,119860593524869),(9,138555177050236),(10,119860593524871),(12,119860593524883),(13,10537189489),(14,1474612),(18,16979533911),(20,548888),(21,14352044305545041469484),(23,619037123143232545581432062086),(24,16711999512),(27,47832446869511),(28,508960090381541455),(29,1153056759973920987),(30,9335169456133538242633),(31,76473745605127276378947784),(33,936859236566360199),(35,68010121084113462272213138),(36,8043748803320638677191),(37,68726255484981),(43,69521130221648381739261977),(44,1013432526067826774),(46,138550612902012),(48,9297717521632325197897),(49,144296838723706290810476723457673614516228),(50,136903627776207),(52,8276203600957061104902096953032733),(56,9076811512392852275335),(57,61579161428023),(58,279806488733480985624857468957),(60,136904701558870),(62,16912449560),(63,113810326364294),(64,10268680305),(66,876624),(67,1139528366891671624),(69,1013429776953188487),(70,8389492789),(71,981900731069595794),(76,10201464919),(78,53332421566486),(80,1139532216121606172),(82,14631420108),(87,563003285842878544),(90,609133602644441476915337437209),(92,1139534415212519558),(93,33551602487808252008824862),(96,11953940563712092479558),(97,51682885427219),(99,14647138180724011819012),(101,12147802136),(102,1010191112391524742975638306882),(103,491565),(104,127008962437301),(106,4612122917074501124125),(110,68723168157727),(112,122060220809414),(113,117659959230615),(114,1121500773102297223),(117,1787976885251285010),(120,139103523373143),(123,9335174032859078557858),(124,368669),(125,138548934959201),(126,8523395679379461972100),(128,508962289740226568),(130,16980386011),(135,3910988997042844647428),(137,1253428),(138,1286278),(139,463918594066366489),(142,14698602646),(143,7933005276387560652953),(144,68177842012247),(145,59380540940324),(146,123709890871459),(147,118209782145156),(148,7785431311701242953865),(149,123709488210121),(155,68010010372119423368839315),(156,10773348927599370608644),(157,626472924587502962054673383510),(159,574471886228703599404045074567),(160,98967590576260),(161,16980582631),(162,125356406513796),(168,8523364151435908800665),(169,56628540227631),(171,16980353230),(172,16711999517),(174,1139537163924217958),(175,1139533865389334624),(176,126455515504774),(177,34088887443509),(179,1335320),(180,1139537711398584407),(182,1139536064412590180),(185,9334863232799689334808),(186,963856090553565245),(187,32038858770779428822024222),(188,138551150108828),(189,6715123802920322670646),(190,16711999689),(191,139104932921559),(192,1013429776953229513),(193,103915929854108),(194,1062975421309026341),(195,1008892086827491424),(199,9298280537012460027928),(200,892973),(204,40135865606151),(207,103915929772164),(210,123155503644745),(213,9187469458833750630480),(215,138555176222816),(217,30239925592079),(219,3691421732),(223,15101255830),(224,9445872511699845349538),(226,2535563673064706745951360481869868),(228,123155772080181),(230,309517048606315360509656973316),(233,125908712800453),(237,1450128),(241,4027015221),(242,3557064723),(244,9445872506202488275101),(254,32988905807877),(261,76473265985273361317003445),(269,1117016417478754424),(270,108308808376373),(271,702645113143042072),(272,855785096552431766),(275,968375087236694163),(276,75264192591706141794795700),(283,123709488251078),(284,15089999660526044921902),(286,1286196),(287,1116958684795863127),(288,860291444757594268),(289,9187514500331408646344),(291,1116992771199869015),(304,3557138461),(307,123151745212464),(308,13422649441),(311,9297717489743333474329),(321,563012082338439197),(322,105015642783906),(323,53332421566493),(328,68727060545581),(333,12684402741),(335,16643981372),(336,887298196832829572),(337,896305396087570564),(338,950348591616016516),(339,9298203974172413665476),(341,138546787311641),(342,123152886399031),(343,1139547610292166844),(344,1837510434241421316),(345,1459221260285812740),(348,1121518367771648162),(351,69823804956922690296709282),(354,8412417927880485806108),(356,309519165997544756919495245870),(357,508963389319012425),(359,224855966892057),(362,12027664488512367419398),(363,12027736546106405347334),(365,68727060471837),(370,8389435445),(374,139104931913789),(375,125909182669001),(376,1035945575865442438),(378,391851654649405462),(379,74356870952069440016556057),(380,9298122845599056969781),(381,10201464905),(383,1044949476249731207),(387,37783101304552712722464793),(392,68726725287965),(394,1026874047126208537),(395,125354594041884),(397,1121522214787014809),(400,598083),(401,15053020595190753755202),(405,140751918473423),(407,9335173998771600531618),(408,68726725247005),(414,1153060608466002139),(415,51132458672198),(427,584376917884791654870345613492),(431,9187491979583552749713),(432,8043748802220925706402),(435,53331616145439),(447,8389484597),(454,222108462825521),(455,563005484933021749),(463,508960090515800081),(488,122060220711062),(491,1013428127551529110),(492,9261373532570748764310),(493,62128917159965),(499,56629546901555),(513,2150158270771006118226982751887364),(520,68725651185693),(526,9445872513899338244253),(530,17614238573113873849913672600012554271),(546,123160269340877),(554,123709487784083),(556,9335160510515190096034),(559,68727060471853),(567,563009333156831302),(571,810733703222714399),(572,1135044007711441049),(575,262463237744594294381683556356),(576,9445872504553489572028),(584,8560320695475333660825),(586,68723168157732),(589,9076811512392852299977),(591,9187491968584946090036),(598,1116958684124225559),(607,1153045213423935648),(610,76171551124786456274141406),(614,12214304822),(617,53332152868895),(622,900773258164101192),(628,1153045214430617760),(629,13429788191944442880044),(634,9482761497892474552373),(644,995364241152581668),(645,30240126607365),(648,309519165886913822726484787230),(659,463918595274367001),(660,123709488251015),(664,307041169708493860410606764060),(667,30240126738437),(669,8560320690527531335812),(671,83570400616521),(676,436899747497435216),(683,1013431426019295304),(689,139104932864184),(696,633901168695811224612172914893),(700,74357129229057795260227609),(703,262463237929012188375112933380),(706,9298271529816292950212),(719,1139548160517578940),(721,56629546967087),(723,140753462083774),(731,1751936540138848260),(732,391858252256043033),(733,11953940559863398596612),(737,1823994134176776196),(738,1842008532686258180),(740,62128782958640),(741,68726725288027),(742,9445854497296704569396),(744,8486484173537817460935),(747,1024045),(748,3252519),(749,53332622827593),(754,1783483730447679532),(755,139103322169534),(757,1842030525603495980),(758,139104060407996),(759,1139547059999326328),(763,1121518367435669636),(766,68723033915437),(770,3187015),(772,3252551),(773,3318087),(775,508963389520404559),(777,14610298737421724516418),(778,222108462800925),(779,8389091383),(780,1108016365452378302),(781,30239120154649),(785,74961592138865116760277112),(788,3318111),(789,1040455223410835663),(790,262472306053458110236139733022),(794,9798992004),(795,277331515939669825596911108140),(796,1108009218089869462),(797,3285357),(800,1010196854899879905402200621122),(806,1008886589873487968),(809,74357129229031411410845828),(813,1819516378978697269),(815,77380476935315260978020374),(832,5838725145),(837,968389382095954055),(842,7248584757),(856,14647012049144898576388),(869,101166009729078),(871,1031448572636463213),(872,1135030266232430748),(875,936861435925414024),(879,56630687752223),(880,2150150837085366486082543669100548),(886,68177841807427),(893,62129655382033),(897,1491011),(898,138548934582325),(904,8389492795),(909,262463237818372264577114095620),(911,32038969460250520578260998),(913,1117012568181407864),(915,47832447205407),(918,925803),(919,123710025072775),(921,74357424408493128867758280),(923,1116972980930379896),(925,9445872513899271258316),(939,62129655373895),(946,434221),(951,68727060938853),(952,1783483730783207455),(964,6789226075725002719382),(970,4026982431),(971,463922444504809545),(972,463924093772251215),(973,76473782579684608089497653),(975,118211594543302),(978,309517049676330112222436392991),(981,999917328870596761),(983,34088551882774),(984,391847256133115935),(987,10469474332),(988,3691421725),(989,139104932954332),(992,16711950520),(995,1139534415548293293),(996,16980582632),(999,8596867351469420511256),(1003,1564785),(1004,76473782309401008938811440),(1007,10268573748),(1008,262470492037476332793191841836),(1010,109413554995334),(1011,7933005284632488460420),(1012,62129789739081),(1013,9445872513899069612189),(1014,1564720),(1017,3691241497),(1018,140754468380829),(1019,139104932921528),(1020,1153060607592538165),(1021,950360688727212182),(1023,16980385980),(1025,4026982453),(1026,6778486837),(1028,6778429469),(1030,925758),(1032,135254830145686),(1033,684615866528276504),(1036,3691380767),(1037,55529364168754),(1039,34088551882790),(1042,105007051849766),(1043,62128917299273),(1044,5608247095405817937944),(1045,83567112019992),(1049,8389001245),(1050,1153060609338491102),(1053,1139514621721690274),(1054,463926290647785520),(1055,77380587359119061139497122),(1056,563012082606932016),(1057,936859236700397701),(1058,32989040255012),(1059,7584186448),(1060,9335097462319832735945),(1062,3557163037),(1064,1026920778988101686),(1065,62128917282889),(1071,7896107245601340833817),(1072,508960089106333704),(1076,30240126844950),(1077,68727664943149),(1079,47833655009305),(1081,8389533749),(1082,10133643272),(1084,1787965337157812228),(1086,1026930674592751688),(1087,1677901841),(1089,1237017),(1090,846777897297813668),(1092,563012082607030325),(1094,141303955292272),(1095,1122329),(1100,47832447107103),(1102,9335174019656951717910),(1104,61578490224665),(1105,109958679683097),(1106,7583735837),(1107,1121531562716225717),(1109,391851654179504153),(1112,4899151894),(1113,68725651243061),(1115,30240126844959),(1116,8389058613),(1117,68725986730013),(1118,85765598347292),(1120,900767759061950487),(1121,1134975281657356313),(1124,925756),(1125,138548935098421),(1126,598041),(1130,8254881845),(1133,491537),(1134,423386198426705951),(1136,40135395950617),(1137,130299712094256),(1138,1008859098927800343),(1140,60480052420678),(1147,135254360244374),(1148,9150553435095270719608),(1150,107),(1151,1121531562515046584),(1152,33551602663459632861003820),(1155,1044962122512392367),(1159,60480052314167),(1161,9445872500153832251552),(1162,77380587633794102684213301),(1163,563017031214735420),(1165,136904701681848),(1168,1153060608667295932),(1172,1013430327111630998),(1177,463918595878494230),(1187,1135007172124975158),(1189,9187523502030621933720),(1190,68725987065885),(1192,122407650373614628820762655),(1195,109963377180735),(1196,77380587633867778487451858),(1201,30240126787613),(1203,1116958683184947225),(1204,563012082606768181),(1206,846777897163571333),(1207,62129319985199),(1209,508960089106317320),(1210,62128917282893),(1212,1153060609338237118),(1216,14647012062339038109700),(1217,123314603042287727034376258),(1218,53332488708127),(1219,56631627382837),(1220,6778445877),(1221,283757016315535368),(1223,7584178224),(1225,34088551653395),(1231,56631426072631),(1232,30238650343432),(1234,117653515984944),(1235,7674777890300112208007),(1236,118211594543305),(1240,47832447205383),(1241,127008492937417),(1245,138553766846531),(1246,16912310332),(1247,1010196855527141268650463993922),(1250,14831853662),(1252,1126030763626258622),(1253,53331481927688),(1258,37480832969660160073408558),(1259,204805),(1260,8389091359),(1261,139104932954300),(1262,109963377180720),(1263,13422362679),(1268,9076798001593969074199),(1270,8389533725),(1272,7583752223),(1273,8389115933),(1274,68726725247067),(1277,1548401),(1278,9445872507299181199522),(1281,7674750867053080666247),(1286,14362001463),(1287,136347495424055),(1293,53331683303455),(1294,14698602694),(1295,68725651431484),(1297,68727664902197),(1299,53332488675359),(1301,563012083211083824),(1308,62128917282833),(1309,436899747228942367),(1312,53332153073695),(1316,563012082741321796),(1317,14765711556),(1319,125908847050953),(1320,118210789040263),(1321,68725987041367),(1323,68727060865077),(1324,14765670533),(1326,633901773121827541579378098328),(1328,8389115957),(1329,981897982155882520),(1331,7932955736241568268438),(1332,4899495944),(1336,1139548160517439645),(1337,140754468610253),(1338,1108003719927685270),(1339,16980582584),(1342,101717040627765),(1343,136903627759766),(1344,56628540252191),(1347,135254830145734),(1348,1108007568553951367),(1349,130307430326444),(1355,9445859002550767567054),(1356,8560329692229227577479),(1357,139102650998985),(1360,68723637878813),(1361,127008023060630),(1362,1819512527802261548),(1366,423386197889835030),(1367,7584202832),(1371,64987400661665223802036359),(1373,609136020754357694537387278470),(1375,125908847091913),(1376,1108007568822427798),(1377,122060220588185),(1379,4161183773),(1380,16980476129),(1386,136904298651829),(1387,508960090045882399),(1389,130298906689572),(1390,204817),(1395,68725986951197),(1400,68726725247029),(1401,139104932970718),(1404,14093951069),(1405,8389533741),(1406,262470492037476336092465086468),(1410,47833453633555),(1412,495452590436966473),(1414,47832447000584),(1416,47832447107091),(1425,508967237542551600),(1426,1008926177124515936),(1427,18777495598732707600222072009180463110),(1431,67623992074276),(1432,47833655205913),(1433,56629010030645),(1436,1121522215726686392),(1439,56628540252182),(1444,139103322169540),(1446,14765711493),(1447,139103322169477),(1448,11073454133),(1449,140752388079727),(1450,68723637919792),(1457,1035941177416278183),(1463,140754199961753),(1464,59380540940341),(1465,563012082741321781),(1468,4169428084752130842649),(1472,77380587633858429484122274),(1473,508963388110798895),(1474,7583752239),(1475,62129319632904),(1477,1116958684795887703),(1478,139104932823228),(1479,5838921753),(1483,463924093772226582),(1484,62129655373872),(1487,136901546606688),(1488,1112516666678870180),(1489,609126650177158998776142250116),(1492,5608319158497749573656),(1494,1153058410315161801),(1499,1153058401321140248),(1500,9445872511700381974702),(1501,262463237855265752722788368388),(1502,61579161493591),(1504,2150158270771006118239079124811820),(1505,9445872513899271258321),(1506,88859811120689798562496517),(1510,1842034377115516977),(1511,136347495620633),(1512,136352864600089),(1513,131399223476272),(1517,1139547611433074913),(1519,7516905497),(1524,1819512527668027441),(1527,127008962584740),(1534,1116979028244332664),(1536,1117002666804437017),(1539,9150125554644139302985),(1543,17614238568165740544017971682778382365),(1549,1116992771199565877),(1550,30240126787606),(1551,55529364185141),(1552,130299040931893),(1554,16980336836),(1562,123151745474585),(1568,463918595073040409),(1572,810733705035440260)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2739457 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x39c10784b31295 0xc4003800303ee 0x22241f681aa8017 0x255c1c2800d0006) (w 0x83c13d86c30d76 0x2984004817d000e 0xc0ac80090016 0x6bc45c80068013)) (q (w 0x2600480030286 0x1e2005c0dd0d6d 0x262400140098012 0x8d448d4079800e) (w 0xc40738007041e 0x5f43a0800303ee 0x2405e88b100f2 0xaa001c0070062))) (q (q (w 0x101c017400784ea 0x10e401d40098ada 0x292a015c0030a82 0x1e60ab803183a6) (w 0x110c3cf83711069 0x25b400e407b8a96 0x3ce16c8ab681bb 0x176a0a1c2bb0921)) (q (w 0x11043994155884e 0x2f040fd4159865a 0xa3c14a81ad0eca 0x626012878a82fb) (w 0xa54511818d165d 0x6ea0c5c2550322 0x8cc00e418d8366 0x66e106801c832f)))) (q (q (q (w 0x2a20cec22f0039 0x25400e40a983ee 0x686103801c812b 0x72053c0a70039) (w 0x8b400e41a78412 0x6ce0f5801c8357 0x5120a0c1f70281 0x9b400e414583ee)) (q (w 0x70e135801c8377 0x720eec7c70039 0x20ec00e41eb910a 0x7be41f801c83db) (w 0x720f8c7eb0039 0x82c00e40e581ca 0x8060fb853a83eb 0x72101c7e50039))) (q (q (w 0x7dc0c142058fea 0x5a60fb81688307 0x5ca103c1f70481 0x7dc52e417383ee) (w 0x82e197801c8413 0x3122106cb810039 0x7dc0cf421183ee 0x346068801c833f)) (q (w 0xd5a10acad50039 0x32c00e422d83ee 0x8be0fb84768197 0x72114c1f70451) (w 0x17400e4233914e 0x1760fb8142803b 0x50e20484190149 0x15e13d800300ad))))) (q (q (q (q (w 0x7de03588430e6d 0x60211ac9ed0d4d 0x11410141818722 0x1cda022c3090626) (w 0x194a120c095014e 0xea45a780891512 0x9160df843d0a96 0x1e3a11cc24f0471)) (q (w 0xc2c0fb8663073e 0x254053873705c2 0x2a6c1a487931172 0xfb4210875b0e96) (w 0x14c4d041f78772 0xd84362836b0616 0x1b941dc81f70e46 0x7de1f0875b0e96))) (q (q (w 0x26a2126c0a317f9 0x67c245426b8752 0x67e1dd8539013e 0x9b639b80a30d4d) (w 0x4de00b812b026d 0xea43458b4d0c69 0x280c47b4137826e 0x5c017801884e3)) (q (w 0x84405483d707a2 0x4ac1d4852b14b2 0x18e402483d4802f 0xbe24d807101be) (w 0xb841eb89290029 0xbe2a5802e8093 0x1c609581370752 0x6421b80171581)))) (q (q (q (w 0x4404a808907ae 0x12200bc0710256 0x59c1dd82a101ae 0xea4073809f0122) (w 0x24c01740498256 0x4dc1d48049002e 0x9ac00c40178256 0x6600b840b0802)) (q (w 0x49400782a3046d 0x102c00c826b002a 0x561d480170802 0x1b1a00bc3e70425) (w 0x18e40e94019804a 0xbe1d48b4914ea 0x5a024c0d10629 0x2d4c4874017829e))) (q (q (w 0x85a00bc01704e6 0x502038c14d018a 0x121401680898346 0x1d72016c52d1742) (w 0x28612c82570142 0x12342c488b30eb9 0x2841f682bb0972 0x284016855b16a2)) (q (w 0xb625c82bb0452 0x2a62d982f90eb1 0x1d72062c0a11009 0x95c12c869903d2) (w 0x135c60f80df8492 0x2dbc384412596e2 0xc3a980a9024a 0x2a6089875b0ea2)))))) (q (q (q (q (q (w 0x4962a0840d0275 0x1c24092800b0eb9 0x16c43e0819716de 0x276a005c75b0152) (w 0x27f427788c90492 0x12f45e980a98b5a 0x27c438482310fee 0xc36982f3070a)) (q (w 0x754005874f0eb6 0x2454384400b8eb2 0x2eb42e68b6f0ea2 0xc3a9800b0e7a) (w 0x1d742d6856b0a82 0x1d6408988730eb6 0x1b4c054400b8d6e 0x6d40dc881e8153))) (q (q (w 0x4ae0e58519024b 0x4a418582dd00fd 0x1fe15d8091001a 0xbc402682850455) (w 0x4dc40184cc826f 0x26c27884ed0e0a 0x10c08983b5045a 0x12d403f808f05e2)) (q (w 0x14bc15d83130616 0xea41d585390a7a 0x10e048800d0252 0x1b1203fc349083d) (w 0x1a9c1fc81379476 0x17425c87930ed2 0x1fc1d4800b06ee 0x2441d58043008e)))) (q (q (q (w 0xdac2624141801a 0x5020b3c08f06da 0xda400741418136 0x14bc1a48166801f) (w 0x3402180470a6a 0x5042aa80910756 0x1c7c292896e8283 0x1d8c132826103f6)) (q (w 0x59e3b087670d36 0x4cc292896f0e35 0x4be0ff81fb025e 0xb220d1c1cb1705) (w 0x23a0dac57b0a92 0x1f8432783370726 0x6d428d80af03ae 0x98c34c87990346))) (q (q (w 0xe8c097826504a6 0x22ec34f86a506ee 0x2be1bb8167010a 0x94422983f1181d) (w 0x9843cc812f0346 0x1e443c086a90ed6 0xcc057878b0eba 0x17404d82a5096a)) (q (w 0x39c0148141013e 0x11c1bb83a90746 0x2441d5800d0086 0x804424800e808f) (w 0x167a007c539061e 0x23c0ab834b033e 0x164202ec3ab0a6a 0x75c42640af833e))))) (q (q (q (q (w 0x943ac86990cba 0x14d43cd88da8283 0x106c1d481410cc6 0x1972057c535015e) (w 0x50601287590df6 0x5043c786fb0cc5 0x1741c980af09ae 0xaec023800f0972)) (q (w 0x10c1bb81290752 0x44c04883ab001a 0x1d64050812e801f 0xe84368802502ba) (w 0x10e1bb8349010a 0x1d3c34c88bb0eb9 0x68c0da851a808f 0x193c01c838903ae))) (q (q (w 0x22ec129869f0d4a 0x28e433240399166 0x1daa01cc0390f22 0x11c01c805d82ce) (w 0x10c18582dd02ae 0x29201cc03307da 0xbbc205808b134e 0x18d40368a4f0576)) (q (w 0x10e007809f0122 0x1a22042c393134d 0x113421486c71176 0x2140ab804700ba) (w 0xfb407380290072 0x2a6201cc06d0066 0xf8403f4047896a 0x3cc1e8830b02ae)))) (q (q (q (w 0x17603680d705c2 0x16d401d40398072 0x11c01c81128077 0x24431a804300da) (w 0x3c04d8a4f013e 0x4dc3b440398576 0x28600584790117 0xf8405088ff0075)) (q (w 0xda40ab80a50b0a 0x1b402383ed060a 0x24431a804300ba 0xe415d809b013e) (w 0x3c527834906ee 0xddc1f6808a8077 0x1b401d830f0972 0x10c02e80390016))) (q (q (w 0x293c04f80910c6a 0xee15d800f0136 0x1a9c0ab82db0f25 0xc2c25c82dd0f1e) (w 0x1b401c803b0626 0xaec08980910c6a 0x3c527809f0136 0xe6206815e801f)) (q (w 0xee1d683ab011d 0x1aba021c52d0c31 0x1b3c28b40478d02 0x1ac042405d825a) (w 0x3c447868480db 0x29c04a86348117 0x86c16e8240811f 0xaec17781810616))))))) (q (q (q (q (q (q (w 0x283c14940a18116 0x1fec2dc8714815f 0x13402783bb0746 0x1a1455f875b0576) (w 0x3410182c7001e 0x13e4198792809b 0x1e3c0ea84830bda 0x1c540ef811681af)) (q (w 0x35e06b81eb0336 0x35a034c3db00d1 0x12d4353877f13f6 0x1d6c026830f047a) (w 0x3c34282bb157e 0x13a026c78f0116 0x1cdc331808502ae 0x29c04a8add0d4e))) (q (q (w 0x13404582bb047a 0x1e3c0ea800f0d0a 0x1da45c589c4809b 0x7dc070404f8142) (w 0x23c170868b0e2a 0x1da4027875b0752 0x3c34282f30142 0x2c40758068809f)) (q (w 0x8f435380e9059e 0x3c34287870e6a 0x1e3c0278abf0eb6 0x13b44f6879280d3) (w 0xb74353848b0076 0x14e411e81a70406 0xbbc0c08a4f0616 0x13402780690ed2)))) (q (q (q (w 0x22c3c782bb001a 0x1e4c12c829e809b 0x9b2027c22d09da 0x13c01d82dd114a) (w 0x1e3c5278539075a 0xbbc0c0830b009a 0xee15d808b0ed2 0x103435384110f25)) (q (w 0x1da401d83ed081e 0x22ec3c9403b809a 0x1d6a027c03b009a 0x1a9c0a1826b047e) (w 0xee1f6803b009e 0x13ec16888e90785 0x2f3c3ad404f884e 0x1a1401d8abf00d3))) (q (q (w 0x3a4342403b801e 0x17ba042c4ad001e 0xee01d8abf04d6 0x1a1401d80850eb5) (w 0x674105403b801e 0x3541ae894c810b 0xfe42c0856708a6 0x1e603d80788117)) (q (w 0x1f2203dc54101ed 0x151c11940a18972 0x7e40ca85168163 0x145206ac25503a2) (w 0x15c42e840d786f6 0x38629a83cf08c2 0xfa075c0030485 0x1034078875b0006))))) (q (q (q (q (w 0x94506403f85e6 0x60c2c7403f807e 0xac2078c56b1772 0x11ec01084db0b8a) (w 0x9fc3d8402188fa 0x1a0c439868681e7 0x7141b3842481ef 0x4a63eb8682822f)) (q (w 0x1d44062829b1719 0xb639e802d018b 0xe140628bd30151 0x6743ac81d5005a) (w 0x151c09d402d94ee 0x2a6016874f081a 0x2a605486950ea1 0x2a426b80df1191))) (q (q (w 0xb43a785b30eb2 0x1d3c0ce85628153 0x1ada016c0a9005a 0x1554005867700ae) (w 0x162a016c02d0e12 0xf04593405792b2 0x17ec434837b0566 0x1b842db81cd0256)) (q (w 0x7844d88133026a 0x6dc12983a5074e 0xd82054c0291006 0xb841d48a9b0012) (w 0x1d940d6871a8013 0x3a414a8035051e 0x1dba01ac25701de 0x31638880bb8176)))) (q (q (q (w 0x1ad206fc0250d31 0x2d3c093412b802a 0x51c470812a824f 0xa4c13981270456) (w 0x7542a986c70366 0x18141be82d4824f 0x5dc2ea81a30b46 0x7c0c980550272)) (q (w 0x11d4470816b02de 0x754149823b062a 0x51c4418a66803f 0x23241498273003e) (w 0x1ae40ea80490d7a 0x6cc10783bd024e 0x214362401f8d7e 0x1b1c00f86b7004a))) (q (q (w 0x1c6200fc6c30d56 0x9438440498642 0x110422180a4824f 0x16621e80588257) (w 0x562015c5b10055 0xc54b412f8a96 0x3f600680fc826f 0x18da09cc4c91201)) (q (w 0x152c22c413b898e 0x51e14c8afc8283 0x11120acc0ff045d 0x4cc370416786be) (w 0x38629580e08307 0x64e10786cb0f11 0x184c0cac3ef1309 0x3b44e583670d62)))))) (q (q (q (q (q (w 0x22424440ed93ae 0x14241dd4089890a 0x122c26b808c8337 0xd2046c19b025a) (w 0x1e2c01ac25703fa 0xc3bc412d8e72 0x1a2c126419b8f0e 0x13ec06b419f8752)) (q (w 0x68e507828e81af 0x1a1a0dac8c10ce9 0x17c5e241c5804a 0x62ec80c70002) (w 0x17e200840b14c5 0x31e05380950c99 0x2d8c110859d0abd 0x3643d5823107aa))) (q (q (w 0x156a0e6c5410006 0x110c1e841d1897a 0x47436a8361164a 0x135c34a875e823b) (w 0x106c3dd84b9040a 0x75e0d787c90b5a 0x272203cc3a900f1 0x267c27c8525104a)) (q (w 0x44a0efc14f121e 0xc2a0f4c91711aa 0x2a6c15a83bb00fe 0x9ac1d48a1d164a) (w 0x7ac170820283d7 0x2afc3af41eb8daa 0x7de208896907da 0x95c08e8a9b0ed6)))) (q (q (q (w 0x1d9c0298875023b 0xb8402088f683f3 0x7e40fdc0c70083 0x4743b341f98a96) (w 0x1dac12b81f6823b 0x1b5408e83cd0012 0x25a43af411d8ece 0x1dac1a48767157e)) (q (w 0x287459286d71536 0x7e40f58257023a 0x84208ec69b04d6 0x7ec0f541f794b2) (w 0x14b415341eb8a96 0xaec25c88ff008a 0x2fe05f8bba83f3 0x7ee5d18a510c69))) (q (q (w 0x31e1d4868b018d 0x89c11281bd02c1 0x18b20dec1f301b6 0x26c0e441f38676) (w 0x8c0db41fd8226 0x78e12981e2836f 0xa3a0ffc2670e15 0x4364998797021a)) (q (w 0xeea002c0050e35 0x80625c82bb0402 0x152c21e85291575 0x82e45c8780840b) (w 0x119c23284010301 0x10fc21c80a48427 0x196a109c4bf0426 0x2f3419142178b86))))) (q (q (q (q (w 0x1c0c4c982168437 0x1d940314217841e 0x1a1c09686a880c7 0x288c16582c8825b) (w 0x9dc28f8523074a 0x88616685a3021a 0x2d54511850f1611 0x434110851f0a46)) (q (w 0x6dc28589728443 0x8961be8a1a836f 0x19e20f8c56b03e1 0xfd410d422783fa) (w 0xa5413b83dd0856 0xe14147882708a6 0xdf421384508437 0x8a614383db00ea))) (q (q (w 0x8ae2f2898101d1 0x8b61498be9051d 0x2ac16383d90b49 0x2ccc59f801704e6) (w 0xb1c0ef40178a96 0x152c1e983d10a6a 0x1a1c3f986c6845f 0x2cfc055822e8467)) (q (w 0x72c140818c845f 0x4960f08149024a 0x5243d780bf02c5 0x78403888b704f6) (w 0x1d943b8822c80e3 0x2cc02d88790b86 0x2b607480ef015a 0x7c2059c21f0d0d)))) (q (q (q (w 0x16423340bf8b5e 0x16bc08289130302 0xbf41b28aae80b3 0x3a2077c06706f6) (w 0x25d2082c2930afe 0x100c074416387ea 0x58c4eb8225032a 0x114c2bd875682c7)) (q (w 0x18244c1884505ae 0x17942f581830152 0x2cfc46e80c3078a 0x10a409280f3013a) (w 0x7842fe89b10192 0x4e41648516813b 0x5240a78363085a 0xa4417a8aad03ce))) (q (q (w 0x9ec06487271132 0x7cc1e240a983aa 0x159c4238b990b06 0x97443584e10a3e) (w 0x16c58640c983aa 0xb5c033898a80b7 0x11fc0618b050b92 0x9d40ea814f029a)) (q (w 0x2f40648aa50c16 0x5bc01b85c28187 0x32455280c31622 0x75402d80bd0fe6) (w 0x1fcc064805b021e 0x1eac33e4037817a 0x7842fe405b8e1e 0x32613b81168187)))))))) (q (q (q (q (q (q (q (w 0x2a1a076c06701d9 0x152c54d812b0012 0x220c1e84009801a 0x13aa079c33f058e) (w 0x189c23681910c76 0x14c41ff82cb01ae 0x209c21083dd01e6 0x1c1c3378853006a)) (q (w 0x1c4c38588fd0e1e 0x3a206bc5750e06 0x18e0f0815300c6 0x1ad2079c7f30d85) (w 0x1a0a087c6750fe6 0x1fcc35c40f381e6 0x142e141178cf2 0x2c8c06a828b154a))) (q (q (w 0x2e1413985a709f2 0x209c21081e1042e 0x35608b870a800b 0x45e38b8c1d0d8d) (w 0x18a045c25f0115 0x18e29b88030496 0x1a42092caf90b01 0x1a1a0a6c70b1176)) (q (w 0x1594092415381d2 0x1a1c09482591392 0x12092cac30752 0x16d4002c1b70332) (w 0x96410d86688253 0x19e4341802911fa 0x17e02f8a588307 0x3405180930fcd)))) (q (q (q (w 0x1b1c38287948127 0x27c31a418d8e2e 0xf4c54480d30323 0x77a069c3a90a96) (w 0x6562a58b3f13d2 0x6543be87e90e85 0x15ac06b85ab09f2 0x66606983a90a96)) (q (w 0x1c5c3c881290e99 0x4a638185550d0e 0x654139880d0ef9 0x4a42b580d70332) (w 0x35e06983a904d2 0x1c2c3b0856b0329 0x35e1d480d70ed6 0x1c4a094c8730d05))) (q (q (w 0x143a1419590e6 0x4a40ca80170efa 0x1d82002c37f0e06 0x16d4002870b002e) (w 0x35c2ba80d30aaa 0x534117820a800b 0xf3c055809302a6 0x34c00280091022)) (q (w 0x3f2002c3a90a96 0x19ba00bc005013e 0x152c3898707016a 0x1c4334409f8752) (w 0x5c0db82690e06 0xe142bc80051366 0x27c08783a90a96 0x3cc00289b3002e))))) (q (q (q (q (w 0x5c00289b3013e 0x2722002c01701aa 0x75455784f90fda 0x1a1c33a856b070a) (w 0xbec3a440179586 0x2b435a40719586 0xea42a58017016a 0x14038804911fa)) (q (w 0x20440558152802f 0x14561854b0012 0x5c0d2873e80e3 0x5e0028ac300e2) (w 0x1ad2038c1830ce9 0x152c0388163016a 0x12400b88fd0752 0x1b0a038c0051586))) (q (q (w 0x1c43a4868301da 0x1447e8ac30092 0x22ec3334071802e 0x1a940b18688813f) (w 0x24c04f88bb0d26 0xea42a58071079e 0x5c00288fd1586 0x1d9c4398016800b)) (q (w 0x17ec2dd4005800a 0x1c6172869c802f 0xb943af409f9176 0x1d240ea89dc816b) (w 0x152c544808e81a7 0x19ba002c0050752 0xea429487170172 0x9cc2f381168173)))) (q (q (q (w 0x6fc05580b90f5e 0x11540c840b9800a 0x3561d485290cde 0x1c0998165002d) (w 0xb1c1bf82e5092a 0x21a4061854b150e 0x2ac05c80d50f5e 0x2ac4588005037e)) (q (w 0x14a41018005037e 0x141d4854b150e 0x341224007801a 0x1d3445c8202802f) (w 0x14a400a80070e0e 0x5c2a58a870752 0x17a003c00d000a 0x2b0c107805b0c56))) (q (q (w 0x14a40df80db0c6a 0xdc4092405b8752 0x5402d848f040a 0x18d400b854b150e) (w 0xea429481bf01b6 0x1a0a02dc007000a 0x5c02d823d0166 0x22c400280071586)) (q (w 0x16e00281bf0156 0xea4315855714b1 0x10c046405f802a 0xa3c3a082730586) (w 0x17c102837105ca 0x18d42a58a8704b2 0xea429481bf01b6 0x5c02d874d000e)))))) (q (q (q (q (q (w 0x1d22003c005002a 0x10e11e869713da 0x5c02d874d000e 0x1a0a002c005002a) (w 0xa52003c679104e 0xfc40be405b8472 0xde404d86a504ae 0x10844138451089a)) (q (w 0x110c22080a5066e 0xbcc1348049000a 0x1e46680068093 0x1421e84210092) (w 0x12408980068093 0x1e002843d0842 0x19e4002843d03fa 0x2334002843d000e))) (q (q (w 0x1a1c54d8674800f 0x201416087408093 0x1a5c20b82570776 0x275423d405f8e9a) (w 0xa5413e827703aa 0x5443c0846d051e 0x1ddc3828135031a 0x17c54d800f0d8e)) (q (w 0x29419b83a90136 0x1c00284430882 0x26c4a6869680bf 0x17c00380050842) (w 0x10844a68070811b 0x23404d800f00be 0x4a4024405f800a 0x1104052800700be)))) (q (q (q (w 0x9c2024c0050886 0x8f406587e700fe 0x2a6c15a80950776 0x1240898675014e) (w 0x29421e83a90a96 0x1c00284430882 0x1c640564049801a 0x12400386b50e8a)) (q (w 0x24c04f812c80bf 0x2afc07480ab07aa 0xea42a5844d07da 0x2a6c02480e70842) (w 0x110c22080a500be 0xdf43a4405f800a 0x275c1f886b10c26 0x114411e869701d2))) (q (q (w 0x29419b8421089a 0x17c3a287190d6a 0x110c22080070092 0x9c431a4049800a) (w 0x25411e807f0fce 0x29c54d82b50776 0xea42a5805f0092 0x110c22080a5087a)) (q (w 0x472024c00d000a 0x3c55f86790832 0x1cfc54d876b016a 0x110c22080a5000e) (w 0x17e002843d0092 0x1cfc02f823d03d5 0x1421e80070092 0x3c42798206800b))))) (q (q (q (q (w 0x1ec5c685ad0256 0x342a280030f76 0x23dc47c8c1a800f 0x126051854b0126) (w 0x33c530827d0191 0x1b1439a878704b2 0x96435380490e96 0x74c4c387408093)) (q (w 0x23343a1812f0886 0xae452582a90006 0xfe41fa8049001a 0xad4095405f87da) (w 0x17c00682b91496 0xfb41fc83f50092 0x1a7c04d867c80bf 0x1fe18b867a80e3))) (q (q (w 0x1fc046c2c10255 0x292c1548071130e 0x17c00680030572 0xfb41fc83f50092) (w 0x1dd44c487148093 0x1a9c5e8803b033e 0x2f440fb8aa280bf 0x1c607f83a901ce)) (q (w 0xec3ba821d0775 0x17c038877f17a2 0x1e3a02fc3ed0752 0x26c038c6a7114a) (w 0x1a02fc05f0d0a 0xc466867d0136 0x16b420e812a80ff 0x1ee006856b00f6)))) (q (q (q (w 0x1e041f6807f0e85 0x2402f80030092 0x17c00180490f02 0x1ddc41e871680ff) (w 0x23343a68abf0d16 0xea408a809b0d0e 0x15a049c79103aa 0xea42b585ad00f6)) (q (w 0x232c03dc3ed0126 0x24c1f680068127 0x1fc02f804900f6 0xcac0708136800f) (w 0xac21e84610302 0x440de402b8b62 0xaa008c5450006 0x2343af402b8006))) (q (q (w 0xaa40018761130e 0xac00682b91496 0x452015c00707da 0xac3b483a90a52) (w 0x7dc0df4049800e 0x1c3b483ed0752 0x50202fc02b0092 0x56438a407b801a)) (q (w 0x1ec3c98ac30d8a 0x124353805f087a 0xfb4003802b0ed2 0x10dc21d8030800f) (w 0xea405186228057 0x126429874a8063 0x1e3a02fc3830fc1 0x12600387690092))))))) (q (q (q (q (q (q (w 0x2403dc8890f25 0x1e3c003803b0eea 0x22243ba403b8092 0x1fe00681ec8093) (w 0x27f2046c00d03dd 0x340424093801a 0x27e006820c810b 0x702055c00d0bed)) (q (w 0x3415f40b5801a 0x11600680448173 0x7e2061c00d03f5 0x95c0d1400d801a) (w 0x84401740c98d4e 0x32438a8553169e 0x22cc3c9402f8076 0x1a9c12b8007005e))) (q (q (w 0x84421e83d2805f 0x154c01d83a9169e 0x1dd403d80c90e2a 0xbe3c78007005e) (w 0x306a03dc0170075 0x103c12c802b0062 0x1ec3c980490076 0x26c003878f005e)) (q (w 0x16b403c402f80e2 0x1f22018c003025e 0xc018803b897a 0xbc46680f70093) (w 0x1e6024802e80e3 0x1e43a688730e91 0x102c052407180e2 0x29f2015c43b0056)))) (q (q (q (w 0x29fc0e64079841e 0x82a03dc3a901b2 0x22e436340c98006 0x32602480c91502) (w 0x12403d88730e2d 0x2a0436140498192 0x1ec38980030efa 0x12601780710092)) (q (w 0x50c08a806505fd 0x19655f82bb0972 0x1e040f0814f04dd 0x1a1a038c0030e2e) (w 0x22cc27a407b8012 0x2eb42d680650e0a 0x26243b940658a8a 0x1c443987130193))) (q (q (w 0x1c60328a7d14ee 0x1ddc404801b0d51 0xe3c3b940cb8f22 0x1a2c065825910e6) (w 0x19403883a90012 0x12e4439818e80cb 0x29f42a28bad0b5a 0x1c603286831672)) (q (w 0x1c433d8a5700f5 0x12400380650d06 0x1240078065805e 0x295c004878080e3) (w 0x1ee001877d0eda 0x2dc440d82ed0d8d 0x78454086bb14ae 0x2438b40cb80f6))))) (q (q (q (q (w 0x32e065870d14ae 0x135c29e81a90325 0x18d40ed81230d16 0x25c0838111028a) (w 0x4d440282490e0a 0x4453b88730eee 0x32c06c8231023e 0x12c3c8407b80f6)) (q (w 0x1c403d87730012 0xbc003804900ca 0xbe3428069000f 0x15c5e183b70615) (w 0x12e04881908093 0xbc452809b0d4d 0x290435e402f8f1e 0xbc003802d0006))) (q (q (w 0x14c041865080af 0x146443081c703b2 0x13e41ba811b06da 0x10842148af3026e) (w 0x11441c2856b0b5a 0xb41c28057059a 0xb404c8007005e 0x3a202bc007005e)) (q (w 0xb402b8675036a 0x1b0a02bc02f000e 0x196452871312c6 0x1a63528ad70d11) (w 0x16b402b8b6f00ca 0x1960178007005a 0x1c1c34b89630d69 0x16b402b8b6f00ca)))) (q (q (q (w 0x1d7202bc1c9005e 0x19600387590506 0xe14573805700c2 0x1c65de894c80c3) (w 0x15c03280610f22 0x184034869880c3 0x13744a64061800e 0x1d3434b80070e7a)) (q (w 0x1d3a02bc05700c2 0x1c030c227186a 0xb6c3ae405780ae 0xbc0038759005a) (w 0x22345d680c880cb 0x1a60178541114a 0x15c03488a50e25 0x19f4007876c80d3))) (q (q (w 0x20e4528bde80f7 0x20c452888d176d 0x194034820f005e 0x29f453b40659176) (w 0x1a445c86a880d3 0x276a034c0e70d22 0x11b4402824915b6 0x16b45d6869d026a)) (q (w 0x151c001869f0d52 0x1a6352887300d2 0x1a745b882ed1035 0xc34f86a9001e) (w 0x20e0f0802f0cce 0x199c041800f0589 0x8c453b86a88107 0x20c348831b058a)))))) (q (q (q (q (q (w 0x15c01780690cce 0x1c03080650d4a 0x2e005867680af 0x22940038bdf0eb1) (w 0x8c42238b9e80c3 0x229434187b90e26 0x18602b802f00c2 0x2f6c25e89fb0901)) (q (w 0x16cc0738a7d0a8e 0x19600186a50ac6 0x11a42328a730e5d 0x158c2d980f50096) (w 0x1a7461089208097 0x151c4648bad0492 0x12c3338a7d00ca 0x6bc2d98563081a))) (q (q (w 0xbc001869f088e 0x12e03080570d4a 0x18402582590f6d 0xb6016875c8097) (w 0x15e612806d0149 0xbfa030c86f0d79 0xaec08a845306ee 0x15ac2d6865e80cb)) (q (w 0x1b64fd8b8c80d3 0x20e017804b0836 0x4d40f2802102e1 0xcc100877708da) (w 0x1ce40ea801b0146 0xc3c08b790e9a 0xce25c80648037 0x7940b880550041)))) (q (q (q (w 0xcc3bb846d026a 0x754025801b07da 0x1e045bc874d0e72 0xbc003802d0006) (w 0x8605182008037 0x1a200dc0830035 0xb34293870b0a8e 0x1cfa019c0030ec2)) (q (w 0x1c016803303ae 0x6c472802f035e 0xbc003802d0096 0x20c04d86868037) (w 0x2f7c00dc04b0036 0xce003802f005a 0xcc02ac09b0d05 0x82200dc04b0036))) (q (q (w 0xabc19e810909d2 0x1b2019c5b3082a 0x12c00d8013082a 0x1fe43b94065805e) (w 0x1c4c2a38bdb0066 0x10542b1807900ca 0xbc00985b30096 0x19ea032c0e70036)) (q (w 0x151c5ed80330ff2 0x10542b1809b14fa 0x6c03280130b66 0x1d6200dc04b005e) (w 0x82019c007177a 0x21cc00d4065938a 0x1c451875880d3 0x1e6402877280db))))) (q (q (q (q (w 0x1b412c803300ca 0x12c01780690ece 0x3c35d40338036 0xcc034805480cb) (w 0x228402a40338096 0x1a43ac804b0e92 0x8403c4007800e 0x103c034800704b2)) (q (w 0x6c025802f0066 0x6e0ae8780800f 0x1a010c0df0d51 0x143ac402f800a) (w 0x12e00286768067 0x1a02ac007119a 0x88433440698096 0x5cc07b406d84b2))) (q (q (w 0x15203cc8cd00aa 0x20e4668007038a 0x1e4041806d00a9 0x15646686830052) (w 0x1d72036c0050e11 0x1435b4079800a 0x246002874e8107 0x1daa04bc0050e39)) (q (w 0x49c38b4099804a 0x30423780cc8147 0x17ac30182cd0276 0x3063f98082814b) (w 0x1d22064c0050ea1 0x2b404140cb802a 0x5a400387550e3a 0x20e003802f0036)))) (q (q (q (w 0xbc04182ab0eb9 0x83c38180628107 0x3360c4875480c7 0x5dc0dc88e30bd9) (w 0xa4c12482550496 0x1d640ea88c9015a 0xd401280210836 0x1c01780cd00c6)) (q (w 0xd43768096806b 0x1e201ac083000e 0x1c01a80638556 0x20e002873c806b) (w 0x190204bc0050d31 0xcc00340ad87ea 0x2f7c01a8873019f 0x354439803481ab))) (q (q (w 0x15400a8674806b 0x1a601a806881ab 0x19e206bc0350cd1 0x3da06ac03501aa) (w 0xd406a8677004a 0xd434140d5800e 0xd452b81c481b3 0x36e00380d900d2)) (q (w 0xc341d182c71051 0xa9c09e80270172 0xaec5f789070112 0x36c33d84b508e2) (w 0x15d406a80550cea 0x1c01a8069038a 0x1a40f181c4804f 0x27d2044c035000e))))))))) (q (q (q (q (q (q (q (w 0xe0c2f587e1015a 0xa428b85150396 0x354027845f0cfe 0x1a40e280d90112) (w 0x112a05cc035000e 0x17ac056857d137e 0x19fc01480b909fa 0x19f4044804f08be)) (q (w 0x1c0e280d9004e 0x1a406b8429006a 0x2b451340b981aa 0x6140b540db8bd6) (w 0x72c4b7814b08d6 0x35c05c84d701b6 0x13c33d82bb0112 0xa4013867d16e6))) (q (q (w 0x35402a86750cfe 0x1a40e280d908be 0x19a2013c007006a 0x714013866f013a) (w 0x1a433f802901aa 0x9e01a800701b2 0x287c0c583fb0149 0x88408689d9035a)) (q (w 0x39c014884d158e 0x1ada01ac259004e 0x6601780070032 0x1c9c01789f10eb1) (w 0xbc051801903c2 0x65445c8019800e 0x19435a40198032 0x9c04d8020809f)))) (q (q (q (w 0x9a010c007005e 0xbc34c80558136 0xbe06781d5109a 0x1d22032c0070242) (w 0x1543524069801e 0x1dca010c02110e6 0x194132880500d2 0x8445280270042)) (q (w 0x40c1a28af080ab 0x44a8810b07f6 0x9f40e7838d0bca 0xd44f9884d04ee) (w 0x6410780e70052 0x26f4013880500aa 0xbc012802104ca 0x603286c3000e))) (q (q (w 0x600088a50041 0x6ec53840078226 0x172421a40198002 0x209c229862907ba) (w 0x15ac00c86990c2a 0xe1440c884709ae 0x943ac81d5010e 0x1c03186868033)) (q (w 0x84012804a8043 0x940604027800e 0x8f2014c0270042 0x275c115402f8002) (w 0x1a6411d825b04f2 0x75411e88c90526 0x401286770e3a 0x11ac02e816a806b))))) (q (q (q (q (w 0x5dc4b781b109fa 0x3e44eb810500ab 0x21c15d802f0d32 0x92411d87d9070a) (w 0x1c740ea88c90526 0x34400d80250ad6 0x19dc3ac80290146 0x3340038021004a)) (q (w 0x21a00dc001000a 0x15c08c4029919a 0x7d431a84ed00b2 0xaec5278095014e) (w 0x1d3c01c802f0052 0x1c00286770036 0x6e0008021004a 0xb8425c8041061d))) (q (q (w 0x42a282bb011e 0xea417b87908043 0x1d340d780070d0e 0x6c3c985450042) (w 0xe600880c28053 0x1a14018c0210061 0x106014801b000e 0x2f4202bc067170d)) (q (w 0x10400d8001009a 0x3002014c0290062 0x1d6c0038685009a 0xc6000801b0052) (w 0x8f400e86d1027d 0x14e462083bb058e 0x11405882a70e2e 0x4c3a682bb0972)))) (q (q (q (w 0xa401680070d0e 0x401880030f02 0x1a1c014802d1186 0xaba00ec031000e) (w 0x10600085630342 0x1a0c5d487cf0f91 0x6c0038475044e 0xc40208029005a)) (q (w 0x2844ef401b803a 0x284042870680b3 0x1c4a02cc0590002 0x164293808502f6) (w 0xa4016801d0036 0x1c2a02ec0010062 0x10402e80850a4e 0xb400e801b00b2))) (q (q (w 0x18400080310052 0xb400e801b00b2 0x6e01480310006 0x7617781810089) (w 0x19a2014c0051349 0x19dc10787030152 0x1c3418685000a 0x10606080318036)) (q (w 0x29a02cc0cb0eb1 0x2e3c020405d8002 0x259c3a540418062 0x4020804d0062) (w 0x1060ea80ae8063 0x1400081130ced 0x15d411e80b280c3 0x1c34180010036)))))) (q (q (q (q (q (w 0x11c018806c80c7 0x31a023c03100c6 0x1d6402c87310116 0x19600086a50e92) (w 0x6c03289ed012d 0x18c023802f119a 0x1a0415d805480cb 0xa4c34b869f049e)) (q (w 0x2f7c0ea89ed1192 0x6c06885d711fa 0xc4023802f0002 0x18c466806500c6) (w 0xc408986848063 0xc40268bd10002 0x20ac40640318002 0x1c33780070d06))) (q (q (w 0x15c30d86c2808f 0x1d82026c0d3029e 0x1563a1877d05ee 0x1c1c38582f70e25) (w 0x15141d48055009a 0xac055404d8006 0x8402e804d01d6 0x135c19840218062)) (q (w 0xfb434c802b891a 0x14e41dd823d034e 0x12e40068045054e 0xc400d85750576) (w 0x53c3ac885f0002 0x11c01087530e12 0x72010c0310006 0x401882bb0972)))) (q (q (q (w 0xfb40158666803b 0x14e41dd823d034e 0x12e40068045054e 0x6c2ba800f0576) (w 0x13a007c0010062 0x199a015c6750dbe 0x1c026c6830506 0x3c015804f805e)) (q (w 0x3e010801b08ea 0x401881970f81 0xac36f86688057 0x3e010800f044e) (w 0x1f040fe8ad70d79 0x19f43be8743032e 0xc23a800f00f6 0x3e00080210062))) (q (q (w 0x53c05e89570431 0x15602d80ac8057 0x18d436882c7027d 0x29c1dd8c41047a) (w 0x7404a82a70a72 0x15d415d84b9008a 0xac00080310036 0x3e010800f0a4e)) (q (w 0x1df40ea88190d79 0x3e0188003001e 0x1c4c4f6823d0d21 0x3e000801b001e) (w 0xc400d85750019 0xe439e400d8002 0x40ce81b30a8e 0x6cc2a38038803b))))) (q (q (q (q (w 0x1a62010c001033a 0xbc01087590506 0x29c006801d0036 0x40078031033a) (w 0x6740068042803b 0x400d800f0062 0x1c11e804c8057 0xe6000802b0036)) (q (w 0x21bc573802f0d11 0xac01c88a1070a 0x1d3a00ec01d0036 0x29c010801d042a) (w 0x860008031001e 0x61a015c8a30d05 0xac10a8039805e 0x3400e80070036))) (q (q (w 0x84018800f033a 0x1bc31a400d8002 0x404a400f80d6 0x7600081a08037) (w 0x70a010c0010365 0x40ee402b8002 0x10e00087de8063 0x232022c00100fd)) (q (w 0x418a404d8002 0x16e00080e480af 0x212031c00101b9 0x404f40658002) (w 0x1ae000821480d3 0x2c2037c001093d 0x40d5407b8002 0x216000819c80ff)))) (q (q (q (w 0x2fa00fc001003d 0x1bc3a540018002 0x6bc3c9406f8cea 0x22e04887688113) (w 0x18d2046c17902c1 0x18d2031c01b00c6 0x30a047c01b00ba 0x442a2802100ba)) (q (w 0x176437801e8023 0x1c5204ac1c50d09 0x5b43bb40978146 0x19ea04dc00d0eea) (w 0x18a040c00d0102 0xc02d8223011a 0x862a380850042 0x16e006803f0e79))) (q (q (w 0x1b2008c0850021 0x8cc04b40638182 0x39c03183bd004a 0x23619c814680c7) (w 0xfc41fb815500e9 0x11441be8074813b 0x1d204fc3f7050e 0xa1c1fb809f084e)) (q (w 0x114c1c18074813f 0x1d62268427050e 0x286003804b0d09 0x15a021c0430d05) (w 0x1cc38940a5801a 0x1ce3b38043014a 0x15a00fc681003d 0x296006804317be))))))) (q (q (q (q (q (q (w 0x10c0528c350121 0x1e3c0328790814b 0xbc03886a4814f 0x294053804300ae) (w 0x1c63b3800d00e6 0x1c40218bdf00b1 0x16659880568087 0x1ce006824700ad)) (q (w 0x74202cc00d00b1 0x3400185410b62 0xcc003853e814b 0x10c17980a50f1e) (w 0xa4036403380e2 0xc1c119402983aa 0x143818057006a 0xd6006872d01ce))) (q (q (w 0xd404880370131 0x1b201ac72d0e06 0xd438580a3060e 0xd638180050e5a) (w 0x3402b878700e9 0x1e1c01786a7013e 0x10e00680570e06 0x16b44bc81570091)) (q (w 0x9cc02986c70ad6 0x22ac149816f058e 0x150402b81d5029e 0x8a434f4049801a) (w 0xc024819b005e 0x3402b87030086 0xcc01a80728087 0x14e02f84528093)))) (q (q (q (w 0xbc07d80550bae 0x7545cb829304f2 0x294c30b85750e06 0x1af40068057017a) (w 0xd402180490006 0x11c019805709a6 0x27c2264043801a 0xbc44e86970842)) (q (w 0x1d1402b80bd0e9a 0x12600680030e86 0x48c02a813100a5 0x9d4024887d14a6) (w 0x1d0c5cb829304f2 0x1d043a2874b0006 0xd438181d50086 0x11c02b80bd0066))) (q (q (w 0x940304043801a 0x172c011808c8093 0x136452481231082 0x1cb433d804b0c1e) (w 0x754024807d000e 0x4e2011c00d0066 0x145c025cb990372 0x175c14984d9049e)) (q (w 0x8c01380811192 0x8e01981d5044e 0x194013c0070d09 0x199c1398aa080a7) (w 0x1c342802f0042 0x8c0ea805300fa 0xbfa011c033008e 0x15ac0188bc31516))))) (q (q (q (q (w 0x16bc2068ac9011e 0x1c33a4031801a 0x1c01780b2808f 0x123c25d80470062) (w 0x3401185550066 0x1364025876e808f 0x93c00382930cf6 0x12403e829515f6)) (q (w 0x34023803303aa 0x742b18094808f 0x12603e87ff000e 0x1ac33388130cdd) (w 0x1240038685005e 0x11c03780150016 0x15c048400b8046 0x7c01a4023801a))) (q (q (w 0x11e00580330046 0x1a0457d80bb0ebd 0x8ec396820f060e 0x8c46481d50526) (w 0x26ec0238049801a 0xcc01a8023004a 0x1daa011c00d0016 0x15c39f874f0012)) (q (w 0x2c1558009801a 0x1cec0b380b4808f 0x21fc32b8a2707da 0xef407380b70236) (w 0x342d685410ad6 0x10c04b802f0d5e 0x2c0048047077a 0x12e01981d503fe)))) (q (q (q (w 0x11c0258065179d 0x2600580230012 0x2144188802f0d21 0x10e00680090086) (w 0xcc02182ad0e15 0xdf41c187a48087 0x294c0ea884103aa 0x11e006803300ae)) (q (w 0x1cd402385111191 0x8c0ea87870eea 0x2c10780330012 0x1fb40104023801a) (w 0x15d40ea8023005e 0xe402180330012 0x1e2004c0330012 0x3c02840218ffe))) (q (q (w 0x38c0ad807705c6 0x84c03484bb0232 0x23c2b580310036 0x2242d7840d0002) (w 0x18c0068015088e 0x743ff400181ce 0x600080130ac6 0x1d2c00b802500b5)) (q (w 0x4052874d0e0e 0x12ec28280928003 0x16bc018802b008a 0x7c00680790042) (w 0x3e004800b0002 0x16bc3ff801d0099 0x400784470112 0x158a007c00b0012)))))) (q (q (q (q (q (w 0x21a009c013010a 0x3c3a6874b002e 0x2400580010026 0x3e01782348003) (w 0xbc4f688bd0d21 0x4e019800103aa 0x75401781750529 0xbc34e4015802a)) (q (w 0x1a040bb81b91456 0xa5411d825f0e5a 0x340ea85d70526 0x4004800b002a) (w 0x4e009820f0066 0x2bec14986810189 0x21f43a58083006e 0x1d043a28719014a))) (q (q (w 0x2422380010026 0x34005803303aa 0x3406487748003 0x1406680188013) (w 0x1c52005c07d0082 0x114a005c00b00da 0x2a009c385013a 0xbcc0198227007a)) (q (w 0xea005c07d0002 0xbcc03e800b0006 0x15a005c00d0002 0x3401a8769180e) (w 0x1d3c0bf876a802b 0x1a7a00cc00d00ae 0x263c29387610026 0x2de4387401383aa)))) (q (q (q (w 0xbc009870b0037 0x5400184bd0032 0xbcc01987030016 0x252005c00d0002) (w 0x1f403280a1000e 0x15c04540138016 0x4040194015801a 0x1da200cc00100ce)) (q (w 0x26c00c876b02be 0xb200ac015077a 0x4c00a801100ba 0x2005c0010016) (w 0x460058227009e 0x343b480190ee9 0xd453480488027 0x19c019800b0026))) (q (q (w 0x6a009c0110002 0xe4006805700b2 0xc25e807b0006 0xcc00580110026) (w 0xe006800105e6 0x2e006803f012d 0x9a008c07d002e 0x19ea009c0330052)) (q (w 0x19a200ac00d000e 0x4438180a9000e 0x7a401789468033 0x442ba80190cde) (w 0x40198013002a 0xfc03c40118006 0x1600680050146 0x143c980170eb5))))) (q (q (q (w 0x2c4f886c6800b 0x1600283bd012e 0x1c4407781390edd 0x5bc098814f0292) (w 0x19c0ea806d02e2 0x14004800f09b2 0x1cb401b86ae8013 0x24381844710de)) (q (w 0x40198011000a 0x25433b40058006 0x5c3ff804d00fe 0x199a004c07d0b5e) (w 0xa54003825f005e 0xc019800903aa 0x1600088cd000a 0xc00082f30149))) (w 0xa 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h20 h28 h32 h44 h52 h58 h59 h64 h74 h79 h96 h106 h108 h120 h122 h127 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2739457 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1316,(R u106 Z2356 106),Z3639⟩,⟨Z402,Z1570,Z2579,Z3935⟩,⟨(R (R (R Z693 u10 10) u16 16) u142 142),Z1845,(R Z2832 u63 63),Z4048⟩,⟨(R u85 Z1065 85),Z2023,(R (R (R Z3181 u58 58) u64 64) u190 190),Z4152⟩⟩,⟨⟨(R u1 Z39 1),Z1388,Z2382,Z3692⟩,⟨(R u106 (R u74 Z501 74) 106),(R u101 (R u65 Z1692 65) 101),Z2627,Z3955⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1882 37),(R u57 Z2925 57),Z4085⟩,⟨(R u85 Z1108 85),(R Z2061 u120 120),(R u127 Z3258 127),(R u85 Z1108 85)⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1475 85),(R u127 Z2420 127),Z3820⟩,⟨Z525,(R u106 Z1755 106),(R (R Z2698 u84 84) u120 120),(R Z3976 u79 79)⟩,⟨(R Z930 u84 84),(R u37 Z1911 37),(R u127 (R u121 Z3026 121) 127),Z4106⟩,⟨(R u85 Z1170 85),Z2185,Z3323,(R u85 Z1170 85)⟩⟩,⟨⟨(R u20 Z158 20),Z1517,(R Z2482 u108 108),(R Z3914 u120 120)⟩,⟨(R Z560 u79 79),Z1800,Z2768,(R Z4009 u120 120)⟩,⟨(R Z985 u84 84),(R u37 Z1962 37),(R (R Z3102 u108 108) u122 122),Z4134⟩,⟨(R u57 Z1239 57),(R u101 Z2304 101),Z3517,(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u74 Z1328 74),(R u106 Z2362 106),Z3645⟩,⟨(R u74 (R u65 Z434 65) 74),(R (R Z1600 u79 79) u96 96),(R Z2591 u122 122),(R Z3940 u79 79)⟩,⟨(R u74 Z709 74),(R Z1865 u108 108),(R u127 Z2852 127),Z4055⟩,⟨(R u85 Z1073 85),Z2031,Z3198,Z4157⟩⟩,⟨⟨(R u65 Z64 65),Z1392,Z2389,Z3747⟩,⟨(R u74 Z506 74),Z1712,Z2641,Z3959⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1891 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4089⟩,⟨Z1128,(R u121 (R u106 Z2093 106) 121),(R u127 Z3262 127),Z1128⟩⟩,⟨⟨(R u65 Z127 65),Z1500,Z2437,Z3854⟩,⟨Z531,Z1770,(R u37 (R u21 Z2716 21) 37),Z3984⟩,⟨(R u20 Z941 20),(R u101 Z1933 101),(R u127 (R u121 Z3036 121) 127),(R Z4110 u120 120)⟩,⟨(R u32 (R u20 Z1187 20) 32),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3353,(R u32 (R u20 Z1187 20) 32)⟩⟩,⟨⟨Z163,Z1533,(R Z2487 u108 108),(R Z3919 u79 79)⟩,⟨(R (R (R (R (R Z588 u10 10) u16 16) u28 28) u44 44) u140 140),Z1810,Z2777,Z4034⟩,⟨(R u20 Z1001 20),(R u101 Z1985 101),(R u57 Z3112 57),Z4138⟩,⟨(R u57 Z1251 57),(R u101 Z2316 101),Z3524,(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1358,Z2369,Z3663⟩,⟨(R u106 (R u74 Z489 74) 106),(R (R (R u32 (R Z1630 u16 16) 32) u64 64) u160 160),Z2613,Z3945⟩,⟨Z814,(R Z1869 u108 108),Z2869,Z4060⟩,⟨(R u21 Z1080 21),Z2042,(R Z3209 u122 122),(R Z4163 u120 120)⟩⟩,⟨⟨(R u65 Z71 65),Z1430,(R Z2403 u63 63),Z3756⟩,⟨Z516,(R Z1734 u42 42),Z2646,(R Z3967 u79 79)⟩,⟨(R u20 Z896 20),(R u101 Z1898 101),(R u121 Z2938 121),(R Z4095 u120 120)⟩,⟨(R u21 Z1140 21),(R u121 Z2106 121),(R u127 Z3296 127),(R u21 Z1140 21)⟩⟩,⟨⟨Z139,Z1506,(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),(R Z3897 u79 79)⟩,⟨Z541,Z1782,(R u101 (R u85 Z2742 85) 101),Z3994⟩,⟨(R u20 Z946 20),(R u101 Z1938 101),(R u121 Z3040 121),Z4125⟩,⟨(R u32 Z1197 32),(R Z2218 u108 108),Z3427,(R u32 Z1197 32)⟩⟩,⟨⟨Z182,(R Z1550 u96 96),(R u121 Z2516 121),Z3926⟩,⟨(R u74 Z592 74),Z1817,Z2798,Z4040⟩,⟨(R (R (R (R u20 Z1015 20) u28 28) u52 52) u148 148),(R u101 Z1996 101),(R u127 (R u121 Z3144 121) 127),Z4143⟩,⟨(R u121 Z1274 121),Z2333,Z3603,(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u106 Z2373 106),Z3670⟩,⟨(R u74 Z497 74),(R u37 (R u1 Z1666 1) 37),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3951⟩,⟨(R (R Z824 u79 79) u96 96),(R u37 Z1875 37),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4079⟩,⟨(R u21 Z1085 21),Z2050,(R u127 Z3245 127),(R u21 Z1085 21)⟩⟩,⟨⟨(R u1 Z92 1),(R (R Z1446 u84 84) u96 96),(R u127 Z2411 127),Z3811⟩,⟨Z520,Z1751,Z2687,(R Z3972 u79 79)⟩,⟨Z908,(R u37 Z1906 37),(R u121 Z2942 121),Z4099⟩,⟨(R u21 Z1144 21),(R u106 (R u74 Z2161 74) 106),Z3318,(R u21 Z1144 21)⟩⟩,⟨⟨(R u20 Z151 20),(R u32 Z1513 32),Z2469,Z3904⟩,⟨Z548,Z1796,Z2764,Z4002⟩,⟨Z980,Z1958,Z3096,(R Z4129 u120 120)⟩,⟨(R u32 Z1202 32),Z2222,Z3501,(R u32 Z1202 32)⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R u32 Z1558 32),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3931⟩,⟨(R Z644 u5 5),(R (R (R Z1839 u44 44) u52 52) u164 164),Z2806,Z4044⟩,⟨(R u85 Z1060 85),Z2016,Z3168,Z4148⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2345,Z3613,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u74 Z1317 74),Z2358,Z3641⟩,⟨Z404,(R Z1579 u63 63),Z2580,(R Z3936 u120 120)⟩,⟨(R (R Z695 u16 16) u142 142),Z1848,(R u127 Z2849 127),Z4051⟩,⟨(R u85 Z1066 85),Z2025,(R (R (R Z3184 u58 58) u64 64) u190 190),(R Z4154 u120 120)⟩⟩,⟨⟨(R u1 Z45 1),Z1389,Z2383,Z3694⟩,⟨(R u106 (R u74 Z503 74) 106),(R u101 (R u65 Z1698 65) 101),Z2630,Z3956⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 (R Z1888 u5 5) 37),(R u57 Z2926 57),Z4086⟩,⟨(R u85 Z1109 85),Z2064,(R u127 Z3259 127),(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1481 85),(R u127 Z2425 127),Z3823⟩,⟨Z528,(R u106 Z1758 106),(R (R Z2699 u84 84) u120 120),(R (R Z3977 u79 79) u120 120)⟩,⟨(R Z932 u84 84),(R u37 Z1913 37),(R u121 Z3027 121),Z4107⟩,⟨(R u85 Z1171 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3325,(R u85 Z1171 85)⟩⟩,⟨⟨Z159,Z1518,(R Z2483 u108 108),Z3915⟩,⟨(R Z561 u79 79),Z1801,Z2770,(R Z4010 u120 120)⟩,⟨(R u20 Z990 20),(R u37 Z1969 37),(R (R Z3104 u108 108) u122 122),Z4135⟩,⟨(R u57 Z1242 57),(R u101 Z2307 101),Z3519,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u74 Z1331 74),(R u106 Z2366 106),Z3649⟩,⟨(R u74 (R u65 Z437 65) 74),(R u32 Z1608 32),(R Z2592 u122 122),Z3941⟩,⟨Z740,(R Z1866 u108 108),(R Z2855 u120 120),Z4056⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2033,(R Z3205 u122 122),Z4158⟩⟩,⟨⟨(R u65 Z67 65),Z1393,Z2391,Z3750⟩,⟨Z512,Z1724,Z2642,(R Z3962 u79 79)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1894 101),(R u121 Z2935 121),Z4090⟩,⟨(R u21 Z1130 21),(R u121 (R u106 Z2096 106) 121),(R u127 Z3263 127),(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z128 65),(R u32 Z1501 32),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3866⟩,⟨Z532,Z1771,(R u37 (R u21 Z2719 21) 37),Z3986⟩,⟨(R u20 Z943 20),(R u101 Z1934 101),(R u127 (R u121 Z3037 121) 127),Z4111⟩,⟨(R u20 Z1189 20),Z2209,Z3359,(R u20 Z1189 20)⟩⟩,⟨⟨Z174,Z1544,Z2488,Z3921⟩,⟨(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),Z1811,Z2778,Z4036⟩,⟨(R (R (R (R u20 Z1011 20) u28 28) u52 52) u148 148),(R u101 Z1986 101),(R u127 (R u121 Z3132 121) 127),Z4139⟩,⟨(R u121 Z1265 121),Z2325,Z3525,(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2370,Z3665⟩,⟨(R u106 (R u74 Z492 74) 106),(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3947⟩,⟨Z816,(R Z1870 u108 108),Z2875,(R Z4061 u120 120)⟩,⟨(R u21 Z1081 21),Z2044,(R Z3210 u122 122),Z4165⟩⟩,⟨⟨Z88,Z1436,(R Z2406 u63 63),Z3757⟩,⟨Z517,(R Z1737 u42 42),Z2675,(R Z3968 u79 79)⟩,⟨(R u20 Z897 20),(R u101 Z1901 101),(R u121 Z2939 121),(R Z4096 u120 120)⟩,⟨(R u21 Z1141 21),(R u106 Z2148 106),Z3302,(R u21 Z1141 21)⟩⟩,⟨⟨Z141,Z1507,(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3899⟩,⟨Z542,Z1785,(R u101 (R u85 Z2745 85) 101),Z3998⟩,⟨Z954,(R u101 Z1939 101),(R u121 Z3041 121),Z4126⟩,⟨(R u32 (R u20 Z1199 20) 32),(R Z2219 u108 108),Z3449,(R u32 (R u20 Z1199 20) 32)⟩⟩,⟨⟨Z185,Z1553,Z2537,Z3927⟩,⟨Z597,Z1818,Z2799,Z4041⟩,⟨(R u21 Z1044 21),(R u101 Z1998 101),(R u121 Z3150 121),(R Z4144 u120 120)⟩,⟨(R u121 Z1277 121),Z2339,Z3608,(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1368,(R u106 Z2374 106),Z3689⟩,⟨(R u106 (R u74 Z498 74) 106),(R u37 (R u1 Z1672 1) 37),Z2623,Z3952⟩,⟨(R (R Z826 u79 79) u96 96),(R u37 Z1878 37),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4080⟩,⟨(R u85 Z1103 85),Z2052,(R u127 Z3246 127),(R u85 Z1103 85)⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1449 21),Z2413,Z3814⟩,⟨Z521,(R u106 Z1752 106),(R (R Z2695 u84 84) u120 120),(R Z3973 u79 79)⟩,⟨Z927,(R u37 Z1907 37),(R u121 Z2943 121),Z4100⟩,⟨(R Z1154 u151 151),(R (R (R u106 Z2164 106) u108 108) u122 122),Z3319,(R Z1154 u151 151)⟩⟩,⟨⟨(R u20 Z155 20),(R u32 Z1514 32),Z2470,Z3905⟩,⟨Z554,Z1797,Z2765,Z4004⟩,⟨Z981,(R u37 Z1959 37),(R (R Z3099 u108 108) u122 122),Z4130⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),Z2276,Z3503,(R (R (R Z1233 u84 84) u96 96) u120 120)⟩⟩,⟨⟨Z372,(R u32 Z1559 32),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3932⟩,⟨(R (R Z665 u69 69) u79 79),(R (R (R Z1842 u44 44) u52 52) u164 164),Z2812,Z4045⟩,⟨(R u85 Z1061 85),Z2017,Z3178,Z4149⟩,⟨(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),Z2349,Z3632,(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u74 Z1322 74),Z2359,Z3642⟩,⟨Z405,(R u127 Z1592 127),(R Z2588 u122 122),Z3937⟩,⟨(R u74 Z698 74),Z1850,(R u127 Z2850 127),Z4052⟩,⟨(R u85 Z1068 85),Z2028,Z3186,(R Z4155 u120 120)⟩⟩,⟨⟨(R (R Z61 u10 10) u130 130),Z1390,Z2386,Z3742⟩,⟨(R u106 (R u74 Z504 74) 106),(R u101 (R u65 Z1703 65) 101),Z2636,(R Z3957 u120 120)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1889 101),(R u57 Z2927 57),Z4087⟩,⟨(R u85 Z1111 85),(R u57 Z2076 57),(R u127 Z3260 127),(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1488 85),(R Z2430 u79 79),Z3824⟩,⟨Z529,Z1761,Z2700,(R Z3978 u79 79)⟩,⟨(R Z933 u84 84),(R u37 Z1915 37),(R u121 Z3028 121),Z4108⟩,⟨Z1180,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3327,Z1180⟩⟩,⟨⟨(R u20 Z160 20),Z1519,(R Z2484 u108 108),Z3916⟩,⟨(R Z563 u79 79),Z1808,Z2771,Z4012⟩,⟨(R u20 Z992 20),(R u37 Z1970 37),Z3105,Z4136⟩,⟨(R u57 Z1245 57),(R u101 Z2310 101),Z3521,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z1336 u122 122),(R u106 Z2367 106),Z3651⟩,⟨(R u74 (R u65 Z440 65) 74),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R Z2593 u122 122),Z3942⟩,⟨Z743,Z1867,Z2862,Z4057⟩,⟨(R u21 Z1077 21),Z2034,(R Z3206 u122 122),Z4159⟩⟩,⟨⟨(R u74 (R u65 Z69 65) 74),Z1423,Z2395,Z3752⟩,⟨Z513,Z1728,Z2644,(R Z3964 u79 79)⟩,⟨Z883,(R u101 Z1895 101),(R u121 Z2936 121),Z4092⟩,⟨(R u21 Z1131 21),(R u121 (R u106 Z2100 106) 121),(R u127 Z3291 127),(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z129 65),(R u32 Z1503 32),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3868⟩,⟨Z533,Z1773,(R u37 (R u21 Z2720 21) 37),Z3991⟩,⟨(R u20 Z944 20),(R u101 Z1936 101),(R u127 (R u121 Z3038 121) 127),Z4112⟩,⟨(R u32 Z1191 32),Z2214,Z3380,(R u32 Z1191 32)⟩⟩,⟨⟨Z176,Z1545,(R u57 Z2490 57),Z3923⟩,⟨(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140),Z1813,Z2796,Z4037⟩,⟨(R (R (R (R u20 Z1013 20) u28 28) u52 52) u148 148),(R u101 Z1987 101),(R u121 Z3137 121),Z4141⟩,⟨(R u121 Z1268 121),Z2329,Z3598,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2371,Z3666⟩,⟨(R u106 (R u74 Z495 74) 106),(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3948⟩,⟨Z818,(R u37 Z1873 37),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4062⟩,⟨(R u21 Z1083 21),Z2046,(R u127 Z3239 127),(R u21 Z1083 21)⟩⟩,⟨⟨(R u1 Z90 1),(R (R Z1441 u84 84) u96 96),(R Z2408 u63 63),Z3773⟩,⟨Z518,(R u106 Z1749 106),Z2676,(R Z3969 u79 79)⟩,⟨(R u20 Z898 20),(R u101 (R Z1904 u69 69) 101),(R u121 Z2940 121),Z4097⟩,⟨(R u21 Z1142 21),(R u106 (R u74 Z2150 74) 106),(R (R Z3316 u96 96) u120 120),(R u21 Z1142 21)⟩⟩,⟨⟨(R u20 Z149 20),(R u32 Z1511 32),Z2463,Z3901⟩,⟨Z546,Z1787,(R u101 (R u85 Z2746 85) 101),Z4000⟩,⟨Z956,(R u101 Z1941 101),Z3052,Z4127⟩,⟨(R u32 (R u20 Z1200 20) 32),(R Z2220 u108 108),Z3488,(R u32 (R u20 Z1200 20) 32)⟩⟩,⟨⟨(R Z270 u5 5),(R u32 Z1554 32),Z2541,Z3928⟩,⟨(R u74 Z603 74),Z1825,(R Z2802 u120 120),Z4042⟩,⟨(R u21 Z1046 21),(R u101 Z2000 101),Z3158,Z4145⟩,⟨Z1282,Z2343,Z3610,Z1282⟩⟩⟩,⟨⟨⟨Z35,Z1373,Z2375,Z3690⟩,⟨(R u74 Z499 74),(R u37 (R u1 Z1677 1) 37),Z2625,Z3953⟩,⟨(R (R Z827 u79 79) u96 96),(R u37 Z1879 37),(R u57 Z2923 57),Z4083⟩,⟨(R u85 Z1106 85),Z2055,(R u127 Z3247 127),(R u85 Z1106 85)⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1452 21),(R u127 Z2414 127),Z3816⟩,⟨Z522,(R u106 Z1753 106),(R (R Z2696 u84 84) u120 120),(R Z3974 u79 79)⟩,⟨Z928,(R u37 Z1908 37),(R u121 Z2944 121),Z4104⟩,⟨(R u85 Z1166 85),Z2170,Z3321,(R u85 Z1166 85)⟩⟩,⟨⟨Z156,(R u32 Z1515 32),Z2471,Z3908⟩,⟨Z558,Z1798,Z2766,Z4007⟩,⟨Z982,(R u37 Z1960 37),(R Z3100 u122 122),Z4131⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),(R u37 Z2278 37),Z3505,(R (R (R Z1234 u84 84) u96 96) u120 120)⟩⟩,⟨⟨Z400,(R u32 Z1561 32),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3933⟩,⟨(R (R Z666 u69 69) u79 79),(R (R (R Z1843 u44 44) u52 52) u164 164),Z2813,(R Z4046 u120 120)⟩,⟨(R u85 Z1062 85),Z2019,(R (R (R Z3179 u58 58) u64 64) u190 190),(R Z4150 u120 120)⟩,⟨(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R Z2351 u42 42),Z3633,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u74 Z1326 74),(R u106 Z2361 106),Z3644⟩,⟨Z406,(R u127 Z1597 127),(R Z2589 u122 122),Z3938⟩,⟨(R u74 Z708 74),Z1856,Z2851,Z4053⟩,⟨(R u85 Z1069 85),Z2030,Z3187,Z4156⟩⟩,⟨⟨(R u74 (R u65 Z63 65) 74),Z1391,Z2387,Z3746⟩,⟨(R u106 (R u74 Z505 74) 106),(R u101 (R u65 Z1704 65) 101),Z2639,Z3958⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1890 101),(R u57 Z2928 57),Z4088⟩,⟨(R u85 Z1112 85),(R u57 Z2080 57),(R u127 Z3261 127),(R u85 Z1112 85)⟩⟩,⟨⟨(R u65 Z126 65),Z1496,Z2435,Z3825⟩,⟨Z530,Z1765,(R u37 (R u21 Z2710 21) 37),(R Z3979 u79 79)⟩,⟨Z936,(R u101 Z1932 101),(R u121 Z3029 121),Z4109⟩,⟨Z1182,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3328,Z1182⟩⟩,⟨⟨(R u20 Z161 20),Z1525,(R Z2486 u108 108),Z3918⟩,⟨Z565,Z1809,Z2776,Z4014⟩,⟨(R u20 Z995 20),(R u37 Z1972 37),(R u57 Z3111 57),(R Z4137 u120 120)⟩,⟨(R u57 Z1248 57),(R u101 Z2313 101),Z3522,(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1341,(R u106 Z2368 106),Z3661⟩,⟨(R u74 Z488 74),(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160),Z2594,Z3944⟩,⟨(R (R Z748 u16 16) u143 143),(R Z1868 u108 108),Z2863,Z4058⟩,⟨(R u21 Z1078 21),Z2035,(R Z3207 u122 122),(R Z4162 u120 120)⟩⟩,⟨⟨(R u74 (R u65 Z70 65) 74),Z1424,Z2400,Z3755⟩,⟨Z515,(R Z1733 u42 42),Z2645,(R Z3965 u79 79)⟩,⟨(R u20 Z894 20),(R u101 Z1896 101),(R u121 Z2937 121),Z4093⟩,⟨(R u21 Z1133 21),(R u121 Z2102 121),(R u127 Z3293 127),(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z130 65),(R u32 Z1504 32),(R (R (R Z2459 u16 16) u64 64) u176 176),Z3896⟩,⟨Z538,Z1774,(R u101 (R u85 Z2736 85) 101),Z3992⟩,⟨(R u20 Z945 20),(R u101 Z1937 101),(R u121 Z3039 121),Z4124⟩,⟨(R u32 (R u20 Z1193 20) 32),(R Z2217 u108 108),Z3424,(R u32 (R u20 Z1193 20) 32)⟩⟩,⟨⟨Z180,(R Z1547 u96 96),Z2511,Z3924⟩,⟨(R (R (R (R (R Z591 u10 10) u16 16) u28 28) u44 44) u140 140),Z1814,Z2797,Z4038⟩,⟨(R (R (R (R u20 Z1014 20) u28 28) u52 52) u148 148),(R u101 Z1995 101),(R u127 (R u121 Z3143 121) 127),Z4142⟩,⟨(R u121 Z1271 121),Z2332,Z3602,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u106 Z2372 106),Z3668⟩,⟨(R u74 Z496 74),Z1659,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3949⟩,⟨Z821,(R u37 Z1874 37),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4063⟩,⟨(R u21 Z1084 21),Z2048,(R u127 Z3242 127),(R u21 Z1084 21)⟩⟩,⟨⟨(R u1 Z91 1),(R (R Z1445 u84 84) u96 96),Z2409,Z3810⟩,⟨Z519,Z1750,Z2681,(R Z3971 u79 79)⟩,⟨(R u20 Z899 20),Z1905,(R u121 Z2941 121),Z4098⟩,⟨(R u21 Z1143 21),(R u106 (R u74 Z2152 74) 106),Z3317,(R u21 Z1143 21)⟩⟩,⟨⟨Z150,(R u32 Z1512 32),Z2464,Z3902⟩,⟨Z547,Z1788,Z2753,Z4001⟩,⟨Z962,Z1957,Z3087,Z4128⟩,⟨(R u20 Z1201 20),(R Z2221 u108 108),Z3491,(R u20 Z1201 20)⟩⟩,⟨⟨Z332,(R u32 Z1556 32),Z2560,Z3930⟩,⟨(R Z616 u108 108),Z1831,(R Z2803 u120 120),Z4043⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2011,Z3167,Z4146⟩,⟨Z1288,Z2344,Z3612,Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1375,Z2379,Z3691⟩,⟨(R u106 (R u74 Z500 74) 106),(R u37 (R u1 Z1678 1) 37),Z2626,Z3954⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1880 37),(R u57 Z2924 57),Z4084⟩,⟨(R u85 Z1107 85),(R Z2058 u120 120),(R u127 Z3252 127),(R u85 Z1107 85)⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1455 21),(R u127 Z2416 127),Z3817⟩,⟨Z524,Z1754,(R Z2697 u84 84),(R Z3975 u79 79)⟩,⟨Z929,(R u37 Z1910 37),(R (R u121 Z2945 121) u122 122),Z4105⟩,⟨(R u85 Z1168 85),Z2181,Z3322,(R u85 Z1168 85)⟩⟩,⟨⟨(R u20 Z157 20),(R u32 Z1516 32),Z2475,Z3909⟩,⟨(R Z559 u79 79),Z1799,Z2767,Z4008⟩,⟨(R Z983 u84 84),(R u37 Z1961 37),(R (R Z3101 u108 108) u122 122),Z4133⟩,⟨Z1235,(R u37 Z2281 37),Z3506,Z1235⟩⟩,⟨⟨Z401,Z1565,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3934⟩,⟨Z671,(R (R (R Z1844 u44 44) u52 52) u164 164),(R Z2830 u63 63),Z4047⟩,⟨(R u85 Z1064 85),Z2022,(R (R (R Z3180 u58 58) u64 64) u190 190),Z4151⟩,⟨(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),(R Z2354 u42 42),Z3635,(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
