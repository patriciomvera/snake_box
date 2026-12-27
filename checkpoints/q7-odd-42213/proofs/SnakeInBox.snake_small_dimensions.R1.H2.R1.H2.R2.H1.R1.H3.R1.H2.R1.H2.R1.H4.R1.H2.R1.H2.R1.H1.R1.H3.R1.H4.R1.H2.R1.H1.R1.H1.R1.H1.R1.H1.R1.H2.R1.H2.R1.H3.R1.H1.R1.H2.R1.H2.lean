import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s2675390 : Store4 := (node (node (node (node (node (lf 155655) (lf 7449468943) (lf 16711868629) (lf 3359055)) (node (lf 113810124955783) (lf 103366241058964) (lf 132506789404841) (lf 105562780467216)) (node (lf 119859250946194) (lf 35738356260913) (lf 2056439) (lf 12214689846)) (node (lf 30239724216359) (lf 1925327) (lf 3449251) (lf 30239724216359))) (node (node (lf 2483200005) (lf 62125695672361) (lf 794701) (lf 3473761)) (node (lf 14161207443) (lf 12685107355) (lf 1941613) (lf 123155906297886)) (node (lf 8191210140627843072142) (lf 1153027620096835744) (lf 2056315) (lf 14362894422)) (node (lf 127005338427527) (lf 7449731143) (lf 3440927) (lf 127005338427527))) (node (node (lf 1543626759) (lf 106114751766673) (lf 106993846205060452603936802) (lf 3195245)) (node (lf 14295670933) (lf 139100906021045) (lf 1957999) (lf 16912769148)) (node (lf 12953329809) (lf 55531042021381) (lf 139105000063164) (lf 131955623329876)) (node (lf 792726454291169416) (lf 6510223437) (lf 3309867) (lf 792726454291169416))) (node (node (lf 9740061023700435124228) (lf 12550856883) (lf 1612349146651181094) (lf 3187075)) (node (lf 118209782145171) (lf 4228341815) (lf 1657386792527724592) (lf 12080144436)) (node (lf 55528357404677) (lf 963883583311200390) (lf 141303419248833) (lf 138553498501216)) (node (lf 12685025453) (lf 5839167571) (lf 3440961) (lf 12685025453)))) (node (node (node (lf 1335429) (lf 12819226791) (lf 1843413) (lf 3490133)) (node (lf 82209907429036952849072140) (lf 1396149973036711974) (lf 136904835899561) (lf 117657408552976)) (node (lf 270357) (lf 1441187619047702576) (lf 2056419) (lf 12885450816)) (node (lf 56627600613383) (lf 7315529805) (lf 3547567) (lf 56627600613383))) (node (node (lf 10000343173) (lf 62126769446953) (lf 123710025195679) (lf 3342691)) (node (lf 3556941843) (lf 9224227824150620029082) (lf 62129722466349) (lf 16644292638)) (node (lf 6509830175) (lf 811075) (lf 16980599003) (lf 15435874371)) (node (lf 22542605918217) (lf 14027448519) (lf 3211559) (lf 22542605918217))) (node (node (lf 11208302727) (lf 132503030800529) (lf 1603340847750594596) (lf 3244399)) (node (lf 47830836371475) (lf 139100905971885) (lf 7449927759) (lf 11274838056)) (node (lf 811043) (lf 1026937276964839618) (lf 25636585534) (lf 125358687682646)) (node (lf 1044931881915941000) (lf 7584096337) (lf 3473717) (lf 1044931881915941000))) (node (node (lf 11342520453) (lf 33538661834789) (lf 127008828350631) (lf 3359103)) (node (lf 1319063) (lf 4228243487) (lf 9445818464107210014928) (lf 125356405981236)) (node (lf 125905692598437) (lf 5436383241) (lf 3162371) (lf 16644866148)) (node (lf 11611185293) (lf 14295916691) (lf 3547567) (lf 11611185293)))) (node (node (node (lf 1597575) (lf 16040583343) (lf 14967070875) (lf 3424599)) (node (lf 7674638256168252850312) (lf 855784546461073558) (lf 1117024664621449384) (lf 16644177936)) (node (lf 10478020867438598586380) (lf 1441187618913386528) (lf 1728691) (lf 126456722931776)) (node (lf 88859811120685952352403462) (lf 14027432133) (lf 3326223) (lf 88859811120685952352403462))) (node (node (lf 13221601413) (lf 97318524493969) (lf 193520556703776) (lf 3539301)) (node (lf 5704425477) (lf 4094124085) (lf 139104396091621) (lf 14228414548)) (node (lf 6509830161) (lf 1859779) (lf 2072701) (lf 16912449603)) (node (lf 1333088032240467976) (lf 16040714439) (lf 3375401) (lf 1333088032240467976))) (node (node (lf 13355901063) (lf 3691421747) (lf 1062977070778040516) (lf 3441009)) (node (lf 47832446984199) (lf 35738356244535) (lf 131407143362735) (lf 125355600674856)) (node (lf 1859747) (lf 5839118407) (lf 141304224751841) (lf 16644751446)) (node (lf 1433773) (lf 132506252353743) (lf 3408183) (lf 1433773))) (node (node (lf 112161729937549) (lf 1387137825643986964) (lf 8781695141208057757862) (lf 3473791)) (node (lf 1319049) (lf 106115691372703) (lf 9445818463007429755056) (lf 16644472884)) (node (lf 99517413499013) (lf 180325276221448) (lf 3252619) (lf 16107044971)) (node (lf 15906218125) (lf 1531270608053633044) (lf 3457353) (lf 15906218125)))) (node (node (node (lf 1089541) (lf 35737416622121) (lf 745557) (lf 3318163)) (node (lf 82814444134824463330082835) (lf 1107989974220062870) (lf 1007723) (lf 100066161770526)) (node (lf 10551816850933027094542) (lf 1153027620231151792) (lf 16577781943) (lf 138551351017536)) (node (lf 100616656707719) (lf 15906480269) (lf 3227927) (lf 100616656707719))) (node (node (lf 7231862348606289805445) (lf 132503030849681) (lf 17248821409) (lf 3457383)) (node (lf 14295408787) (lf 4094074925) (lf 139104396091565) (lf 15436374118)) (node (lf 12953329823) (lf 6778691653) (lf 141304224653501) (lf 125358553464916)) (node (lf 92919941079177) (lf 1712209) (lf 3506473) (lf 92919941079177))) (node (node (lf 2751537159) (lf 3691405331) (lf 1062977070777794724) (lf 3359091)) (node (lf 10671546503) (lf 35738356211743) (lf 62129856946225) (lf 16644374568)) (node (lf 29139809902597) (lf 56630687883271) (lf 141304224555201) (lf 15033262176)) (node (lf 1053944579064430754) (lf 132505178579089) (lf 3522871) (lf 1053944579064430754))) (node (node (lf 87420906365063) (lf 103366241173668) (lf 132506789404901) (lf 10939924496)) (node (lf 3959676955) (lf 864796144299327662) (lf 811091) (lf 116560447045686)) (node (lf 6641602578041397330052) (lf 1794253) (lf 3350935) (lf 138554572243056)) (node (lf 7449485359) (lf 188022327492630) (lf 3195211) (lf 7449485359))))) (node (node (node (node (lf 9518817198302440767492) (lf 11879702695) (lf 1761493) (lf 3375445)) (node (lf 113811198828687) (lf 1499191) (lf 136904835915945) (lf 9664225296)) (node (lf 221205) (lf 35738356260897) (lf 2023651) (lf 131953610063926)) (node (lf 56628003282983) (lf 1794243) (lf 3482023) (lf 56628003282983))) (node (node (lf 4630814725) (lf 35737416605713) (lf 1024097) (lf 3490145)) (node (lf 14161240211) (lf 16845873339) (lf 68727060930661) (lf 125354929586206)) (node (lf 8191210140077751713934) (lf 565315) (lf 1024123) (lf 15033172035)) (node (lf 127005875298439) (lf 5302181903) (lf 3490079) (lf 127005875298439))) (node (node (lf 4764852231) (lf 132504104607917) (lf 15504023779) (lf 3309933)) (node (lf 117110136283269) (lf 106115557138605) (lf 7584211047) (lf 98967321215016)) (node (lf 15101075617) (lf 125908377247941) (lf 140754468831420) (lf 16644735060)) (node (lf 1044931881915957412) (lf 7583965261) (lf 3326251) (lf 1044931881915957412))) (node (node (lf 9731907719) (lf 12282388627) (lf 1612345298024710182) (lf 3219847)) (node (lf 7896026205551422750854) (lf 4228341791) (lf 141303419363565) (lf 116560312827956)) (node (lf 55528894275589) (lf 5436399685) (lf 1157563659344281824) (lf 126459138850916)) (node (lf 11879686285) (lf 6107619411) (lf 3473729) (lf 11879686285)))) (node (node (node (lf 1597573) (lf 11745419407) (lf 2040021) (lf 3539285)) (node (lf 6493974569610265067656) (lf 1396149973036711958) (lf 136905372803241) (lf 123154966773776)) (node (lf 499745) (lf 1441187619047702560) (lf 2056403) (lf 116561118134336)) (node (lf 56628540203047) (lf 630853) (lf 3383707) (lf 56628540203047))) (node (node (lf 11074084997) (lf 62125695639569) (lf 123710025097375) (lf 3375461)) (node (lf 5704425491) (lf 1548349) (lf 68726792429645) (lf 12080930868)) (node (lf 53328528793617) (lf 1614019) (lf 16980598971) (lf 16107044931)) (node (lf 26940786647049) (lf 14966989007) (lf 3227943) (lf 26940786647049))) (node (node (lf 13355786375) (lf 132504104607889) (lf 1603336999258325028) (lf 3342703)) (node (lf 47832446984211) (lf 864795044787683500) (lf 110620845065368920025317422) (lf 116559507521576)) (node (lf 1351843) (lf 954875284410613892) (lf 25636487230) (lf 126458199326806)) (node (lf 385069) (lf 6510223377) (lf 3506485) (lf 385069))) (node (node (lf 11342585993) (lf 29140480991253) (lf 131407143297191) (lf 3383707)) (node (lf 1237129) (lf 106115691405495) (lf 9445818464107210014896) (lf 126455917625396)) (node (lf 99517145063557) (lf 180325276237892) (lf 3187075) (lf 138553766936676)) (node (lf 15906218149) (lf 14698602707) (lf 3375433) (lf 15906218149)))) (node (node (node (lf 1335443) (lf 16040452239) (lf 14698569883) (lf 3473751)) (node (lf 7674638256168252833928) (lf 1107989974220161190) (lf 893035) (lf 10940039198)) (node (lf 1302559) (lf 106115691421857) (lf 1126035161941164210) (lf 12885778496)) (node (lf 100617059377319) (lf 14027432077) (lf 3522833) (lf 100617059377319))) (node (node (lf 11074183301) (lf 132503030849705) (lf 15101321425) (lf 3359079)) (node (lf 5704687637) (lf 35738221977645) (lf 132507057823949) (lf 14362632278)) (node (lf 6510092321) (lf 1613893) (lf 1711436586065690684) (lf 16913031292)) (node (lf 1333091880732508168) (lf 13893165199) (lf 3408169) (lf 1333091880732508168))) (node (node (lf 13356032135) (lf 3959857203) (lf 1062977070778040484) (lf 3457393)) (node (lf 10256632915856606773254) (lf 35738356244511) (lf 1080995317913600174) (lf 126455112319016)) (node (lf 1351717) (lf 6912925767) (lf 141304224751809) (lf 138552827412566)) (node (lf 1532077) (lf 132505178595473) (lf 3424567) (lf 1532077))) (node (node (lf 112161729912964) (lf 11363464594523139899412) (lf 9076843046387410583718) (lf 3506559)) (node (lf 87970997764232) (lf 106115691307167) (lf 1007715) (lf 138550545711156)) (node (lf 125906229502117) (lf 12175328519692063703106) (lf 3293443) (lf 2031723)) (node (lf 1433647) (lf 117112082825364) (lf 3490121) (lf 1433647)))) (node (node (node (lf 1409359877) (lf 62125695688745) (lf 6510256205) (lf 3375457)) (node (lf 10134659219) (lf 9076653868811560468630) (lf 1941739) (lf 13087522846)) (node (lf 7010483411371519295630) (lf 1153027620231151776) (lf 16712130793) (lf 14227767363)) (node (lf 127005875314855) (lf 1695823) (lf 3293463) (lf 127005875314855))) (node (node (lf 1543577607) (lf 106114751766697) (lf 1153045214564843680) (lf 3506535)) (node (lf 117110136283283) (lf 8389107765) (lf 139104127590605) (lf 1925283)) (node (lf 15100813471) (lf 5704818693) (lf 140754468946156) (lf 126458065109076)) (node (lf 128104984289447) (lf 6510223439) (lf 3522857) (lf 128104984289447))) (node (node (lf 1140924421) (lf 12282405043) (lf 1892455) (lf 3391859)) (node (lf 12282224791) (lf 4362592311) (lf 1657386792662171728) (lf 138549740404776)) (node (lf 55528894308389) (lf 127008023109831) (lf 141303956250849) (lf 15772418144)) (node (lf 1417261) (lf 132506252353681) (lf 3350935) (lf 1417261))) (node (node (lf 96217938927759) (lf 103366241173652) (lf 136904835916005) (lf 92368640737296)) (node (lf 6107160603) (lf 864796144299262110) (lf 811059) (lf 117659958689846)) (node (lf 8412490009117514285188) (lf 1925325) (lf 3375365) (lf 16913465468)) (node (lf 4228243495) (lf 1540278906820018198) (lf 3244363) (lf 4228243495))))) (node (node (node (node (lf 1106053) (lf 12819243183) (lf 1843415) (lf 3391829)) (node (lf 927837190414786694) (lf 30239992635415) (lf 136905372803301) (lf 13087408144)) (node (lf 499739) (lf 35738221944865) (lf 2023635) (lf 16644489270)) (node (lf 30239321546759) (lf 1053962173398220994) (lf 3514795) (lf 30239321546759))) (node (node (lf 78582687194285503361908741) (lf 62126769446957) (lf 696397) (lf 3514795)) (node (lf 7748434236364146507923) (lf 12819325083) (lf 62129722662989) (lf 126454441230366)) (node (lf 1318945) (lf 581699) (lf 1007707) (lf 15033983072)) (node (lf 6715398561535624495238) (lf 7449731087) (lf 3522847) (lf 6715398561535624495238))) (node (node (lf 2617434119) (lf 106114751733905) (lf 1876069) (lf 3342701)) (node (lf 954862087049461892) (lf 139101174472885) (lf 7584211023) (lf 100066832859176)) (node (lf 303139) (lf 125907840311429) (lf 25636585582) (lf 138552693194836)) (node (lf 1044928033423917192) (lf 5436448785) (lf 3375413) (lf 1044928033423917192))) (node (node (lf 11342520455) (lf 12550824083) (lf 1612349146650951718) (lf 3375485)) (node (lf 1237141) (lf 4228309039) (lf 141303419363561) (lf 117659824472116)) (node (lf 88255274378863047984037892) (lf 4765294601) (lf 1157563658807279808) (lf 15301697636)) (node (lf 15906250925) (lf 5839151123) (lf 3506497) (lf 15906250925)))) (node (node (node (lf 1204359) (lf 16040452263) (lf 2040033) (lf 3359063)) (node (lf 7674566190327676371080) (lf 1396146124410372118) (lf 1117024664621465828) (lf 125353990062096)) (node (lf 499733) (lf 11806208975238779502624) (lf 2056371) (lf 117660629778496)) (node (lf 56628540137479) (lf 7315497029) (lf 3178761) (lf 56628540137479))) (node (node (lf 10000375941) (lf 62126769446929) (lf 1008928926708973774) (lf 3391845)) (node (lf 46732801122323) (lf 35738222026805) (lf 110016824881924623630434348) (lf 1597603)) (node (lf 53330676293663) (lf 1630403) (lf 16846119099) (lf 2031683)) (node (lf 1333091880732508196) (lf 16040730831) (lf 3309863) (lf 1333091880732508196))) (node (node (lf 13355835527) (lf 8855301943827497320592) (lf 1603340847750348836) (lf 3375473)) (node (lf 47830836371463) (lf 1135012671898730668) (lf 132507192058063) (lf 117659019165736)) (node (lf 1368227) (lf 1026932878448541828) (lf 210014909087806) (lf 15772336214)) (node (lf 483373) (lf 7583965201) (lf 3522869) (lf 483373))) (node (node (lf 1140957189) (lf 1387141674136125476) (lf 9076870068535266394310) (lf 3408255)) (node (lf 1319061) (lf 106115691405471) (lf 9445818464107209818288) (lf 12080472116)) (node (lf 125906229469349) (lf 180324605132808) (lf 3195139) (lf 15435915366)) (node (lf 12684992653) (lf 8043744303020015894674) (lf 3408201) (lf 12684992653)))) (node (node (node (lf 1597587) (lf 8781505959783715618958) (lf 6510305365) (lf 3490135)) (node (lf 1204243) (lf 1107989974220161174) (lf 909419) (lf 92369580261406)) (node (lf 10551816850933027127318) (lf 106115691323553) (lf 16712130791) (lf 131954281152576)) (node (lf 96218610196615) (lf 15906480325) (lf 3522835) (lf 96218610196615))) (node (node (lf 13221666949) (lf 106114751783057) (lf 17248821471) (lf 3408231)) (node (lf 46732801122309) (lf 4362575925) (lf 132507057823917) (lf 15033172003)) (node (lf 53330676293649) (lf 5704884293) (lf 141304224768237) (lf 117661971955796)) (node (lf 1333091880732491784) (lf 16040845519) (lf 3424553) (lf 1333091880732491784))) (node (node (lf 7305658333200028598407) (lf 3557187603) (lf 1044961022799544484) (lf 3482023)) (node (lf 10671546515) (lf 4362592315) (lf 1974385) (lf 11275165736)) (node (lf 29140078370853) (lf 5839052807) (lf 141304224686305) (lf 125359358771296)) (node (lf 1532079) (lf 132506252353741) (lf 3473719) (lf 1532079))) (node (node (lf 43432789811215) (lf 1387141674136010772) (lf 9076870068535266164902) (lf 3539327)) (node (lf 1269787) (lf 105015911309471) (lf 1007699) (lf 105565330604086)) (node (lf 125905692565637) (lf 1695949) (lf 3318163) (lf 2031851)) (node (lf 3288719399) (lf 1761367) (lf 3539273) (lf 3288719399)))) (node (node (node (lf 2483101701) (lf 62126769446959) (lf 8389402709) (lf 3408225)) (node (lf 10403094675) (lf 1531963) (lf 1958123) (lf 116558836432926)) (node (lf 8191075032088930599054) (lf 9445602264933595480224) (lf 17249018089) (lf 14228676692)) (node (lf 127004935774343) (lf 5436465223) (lf 3391773) (lf 127004935774343))) (node (node (lf 2617319431) (lf 97318390276241) (lf 1859683) (lf 3539303)) (node (lf 12147925125) (lf 106115557187765) (lf 139104127590573) (lf 2031651)) (node (lf 106113677910161) (lf 6778560517) (lf 1153060609606910140) (lf 14227955796)) (node (lf 128104447402121) (lf 7583965263) (lf 3195179) (lf 128104447402121))) (node (node (lf 2751537157) (lf 12550840499) (lf 61029808365607) (lf 3252619)) (node (lf 12282159239) (lf 4362592303) (lf 1657386792662171696) (lf 100067638165556)) (node (lf 55528088969221) (lf 127008023044231) (lf 141303956250817) (lf 131956428636256)) (node (lf 7315267629) (lf 1080987069898670284) (lf 3375425) (lf 7315267629))) (node (node (lf 113810124972175) (lf 99517749035156) (lf 128108608659625) (lf 98965710602256)) (node (lf 102815008776339) (lf 860289795624386718) (lf 679987) (lf 123157516910646)) (node (lf 8412526040113556504708) (lf 1695939) (lf 3391749) (lf 8412526040113556504708)) (node (lf 7449468967) (lf 188022327394326) (lf 3293515) (lf 7449468967))))) (node (node (node (node (lf 1204357) (lf 16040468655) (lf 2040023) (lf 3473749)) (node (lf 1187857) (lf 34638307581975) (lf 132506789388457) (lf 116557896908816)) (node (lf 4093911061) (lf 11806208975238779502624) (lf 2023603) (lf 138550679928886)) (node (lf 56628540153895) (lf 663629) (lf 3522821) (lf 56628540153895))) (node (node (lf 9463472261) (lf 35737416572945) (lf 1024085) (lf 3539297)) (node (lf 1220629) (lf 16845889723) (lf 62129722662957) (lf 131951999451166)) (node (lf 4362346527) (lf 680003) (lf 1007675) (lf 15301640259)) (node (lf 1384489) (lf 12322920481182758518798) (lf 3178789) (lf 1384489))) (node (node (lf 4764917767) (lf 132504104607913) (lf 1603340847750594628) (lf 3211631)) (node (lf 1237015) (lf 139101174472877) (lf 7584210991) (lf 105564391079976)) (node (lf 319523) (lf 125908377182341) (lf 210014909087806) (lf 123159664394326)) (node (lf 1044931881915957384) (lf 62128917192781) (lf 3391797) (lf 1044931881915957384))) (node (node (lf 9731907717) (lf 1482805) (lf 128108608413863) (lf 3416479)) (node (lf 10805764233) (lf 4228309023) (lf 141303419363505) (lf 123157382692916)) (node (lf 99517413531813) (lf 5436399625) (lf 1157561459784024256) (lf 131956697071716)) (node (lf 12684992677) (lf 14698586323) (lf 3522881) (lf 12684992677)))) (node (node (node (lf 1335431) (lf 12819226767) (lf 136354475983060) (lf 3408215)) (node (lf 7674638247921714299016) (lf 11437260579116744491030) (lf 1117024664621465768) (lf 131951059927056)) (node (lf 499725) (lf 1441187619047604256) (lf 1859763) (lf 123158187999296)) (node (lf 88859811084653856798556166) (lf 7315496973) (lf 3326217) (lf 88859811084653856798556166))) (node (node (lf 11074117765) (lf 106114751783081) (lf 1843297) (lf 3457381)) (node (lf 3556941829) (lf 4362575931) (lf 110016824868412175078228012) (lf 14227767331)) (node (lf 4362346513) (lf 1728707) (lf 1135045110511911098) (lf 2031811)) (node (lf 10920688686960707141640) (lf 14966972615) (lf 3326247) (lf 10920688686960707141640))) (node (node (lf 11208417415) (lf 1466419) (lf 130307766132901) (lf 3408241)) (node (lf 47832447049751) (lf 1564735) (lf 132507192058031) (lf 123156577386536)) (node (lf 1466531) (lf 1630279) (lf 141304224751857) (lf 131955757547606)) (node (lf 10994736881380318609442) (lf 62128917192721) (lf 3359031) (lf 10994736881380318609442))) (node (node (lf 3020005381) (lf 1387141674136125460) (lf 9076870068535266394278) (lf 3441023)) (node (lf 1220745) (lf 106115691372719) (lf 9445818464106941382832) (lf 131953475846196)) (node (lf 125905424130181) (lf 180325276237832) (lf 3227907) (lf 16644882534)) (node (lf 15906349229) (lf 1744981) (lf 3424585) (lf 15906349229)))) (node (node (node (lf 873787397950718084) (lf 1450033) (lf 794715) (lf 3539287)) (node (lf 1543675923) (lf 1107986125593821334) (lf 876643) (lf 98966650126366)) (node (lf 10551816850933027127310) (lf 869299194305052832) (lf 16712130743) (lf 16644571200)) (node (lf 127005338443943) (lf 13758931085) (lf 3211543) (lf 127005338443943))) (node (node (lf 13221798021) (lf 132504104607919) (lf 17248821457) (lf 3424615)) (node (lf 12147925139) (lf 4362575917) (lf 139104396091597) (lf 15033720928)) (node (lf 10805829777) (lf 6778626117) (lf 139105067180221) (lf 123159530176596)) (node (lf 97318121824421) (lf 16040714383) (lf 3457321) (lf 97318121824421))) (node (node (lf 1122313) (lf 3959873587) (lf 1062975421309026468) (lf 3539313)) (node (lf 12282159251) (lf 35738356211759) (lf 62129856946257) (lf 131952670539816)) (node (lf 55528357437477) (lf 56630687948871) (lf 141304224686273) (lf 126458870415456)) (node (lf 1532067) (lf 123709085556881) (lf 3506487) (lf 1532067))) (node (node (lf 9961593105863934074886) (lf 103915996881045) (lf 9076870067985174806694) (lf 86871082516496)) (node (lf 2080595987) (lf 105015642808479) (lf 1007667) (lf 12214362166)) (node (lf 125906229436549) (lf 1679555) (lf 3326211) (lf 16644964464)) (node (lf 4228259887) (lf 188022327492678) (lf 3162443) (lf 4228259887)))) (node (node (node (lf 2483134469) (lf 35737416605737) (lf 794709) (lf 3440993)) (node (lf 14161191059) (lf 12819341499) (lf 2056427) (lf 117658348077086)) (node (lf 8191210140627843104918) (lf 1153027620231053472) (lf 140754200477928) (lf 14362001475)) (node (lf 127005875364007) (lf 7449747535) (lf 3359007) (lf 127005875364007))) (node (node (lf 4764803079) (lf 132503030833321) (lf 6913040483) (lf 3178861)) (node (lf 14295408773) (lf 139101174472891) (lf 9298240007368015970476) (lf 2031779)) (node (lf 123708011454623) (lf 55531042086981) (lf 140754468946108) (lf 15772319828)) (node (lf 128104447385737) (lf 62128917192783) (lf 3244331) (lf 128104447385737))) (node (node (lf 2751602697) (lf 12148170899) (lf 1612349146651181126) (lf 3449251)) (node (lf 14429905047) (lf 4362592287) (lf 1657386792661942320) (lf 105565196386356)) (node (lf 55528894341157) (lf 1035945575865442498) (lf 141303956119745) (lf 16644833376)) (node (lf 11879686309) (lf 1728595) (lf 3408193) (lf 11879686309))) (node (node (lf 96217938911367) (lf 846776247694688404) (lf 136905372803303) (lf 100065222246416)) (node (lf 120407194820755) (lf 1581121) (lf 1666398938913718322) (lf 126456051843126)) (node (lf 1368103) (lf 1794255) (lf 3416479) (lf 1368103)) (node (lf 7449600047) (lf 14430036119) (lf 3342667) (lf 7449600047))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa623bec35307ed 0x187a148c2910a0e 0x96c14a42998cbe 0x1e0629185488eff) (w 0xf841fc478385ce 0x1e1e27a85488f0b 0x1832316c6670c59 0x1e2e2f587898cd6)) (q (w 0x175c23184fb0519 0x18542c185850c72 0xd4c0c383fd0c26 0x1e3633585ce8b07) (w 0x73c17281810511 0x15c42d385bf02ca 0xc2b4856f0ad6 0x141c287846e82cb))) (q (q (w 0x1e3e26185468b4f 0x175c2a484f70515 0x18542c085850cde 0x13f41fc47918c22) (w 0x33c128828a8f27 0x2dc05e80168f2b 0x1e6633586688f2f 0x1e6e1f080cf07f5)) (q (w 0xf84067879107f1 0x1e7e279854c8f3b 0x1e862c586690a95 0x1bbc37984b10dd1) (w 0x154c2a8870e8f47 0x1d842af87188f4b 0x140429d47a78f4a 0xbb417981d88f53)))) (q (q (q (w 0x1eae21f845e85e7 0x17722cec6670b39 0x117a183c3070f42 0x199c2ef479f8f3e) (w 0x1eb633185f88f43 0x1ebe0a181390d41 0x19a43d8c66b0c35 0x13fa3dac4310f67)) (q (w 0x152232cc58b0cb2 0x1ede2ee858b0cd2 0x1ee631c86550c25 0x18323ddc6670c09) (w 0x189431147b18f62 0x10c43dec5e50c47 0x171a3e0c30d0f7f 0x148c2a247a18f42))) (q (q (w 0x16142e582708f87 0x13d42a247c58c12 0x15223e4c3f70f8f 0x1efc18847cb8f6a) (w 0x1f3e16d85488f9b 0x19ac2ee47d18a46 0x162c2ee830e8fa7 0x19ac33247d58cd2)) (q (w 0x165e2cb80d28ccb 0xa243ebc78d0bb9 0x141c13d47d9861e 0x1f7611d81d88fb7) (w 0x19323efc2470641 0x3043a147e18cd6 0x12c42a147e38de2 0x15d62ba859a8fcb))))) (q (q (q (q (w 0x166e37780c10e81 0xdcc2e086190bf9 0x97c13d47e7839e 0xe943e447e98176) (w 0xb1429f47c98746 0x1fb6155853e8fd7 0x170e0e785790b85 0xa423f7c78707ed)) (q (w 0x13ec22547f18332 0x1fd61a783f68fe7 0xc3a3fbc52b03b1 0x19742cc47f98f7e) (w 0x1fee261854a8b33 0x171a3fec1df03b1 0x1cbc00b47ff8cce 0x12dc2a1472f8d7e))) (q (q (w 0x182431285ca9003 0x18263e283f08b97 0x195430347c584a2 0x112c1f888038c5e) (w 0x66c28c8474900b 0x20263e98668900f 0xc423eac7d50a95 0x50c385480b8f42)) (q (w 0x5340e2480d8e6e 0x12842a1480f8296 0x204e33586329023 0x152240ac5250a91) (w 0x13f41f8481789ee 0x17062e081ce9033 0x152c26f87e10cd1 0x206e3c383f88fc3)))) (q (q (q (w 0x19a62c5860d0cd2 0x1a4e349869b002d 0xc2a34dc7d70615 0x15fc2ef87d785b6) (w 0x2076128826f0b8e 0x1d3c16d82290fb1 0xb6c14447d98a9e 0x20862ee830a903f)) (q (w 0x208e1048203062d 0x1a6e16d869b0511 0x20962e386670b65 0xebc413c4110859) (w 0x144a414c1210236 0x18341fb452d8a5a 0x1eb4323482b8b16 0x1eb616e84cb06e6))) (q (q (w 0x161433786150fdd 0xa242e985d70b02 0x197c308458185b6 0xfdc416c66f0b0b) (w 0x13dc27e87cf105f 0x197c2f745818b02 0xdbc419c61f1063 0x197c2e948358862)) (q (w 0x19742b745d38cde 0x12fa41bc0030b7e 0x20e6228845503d6 0x9c241dc2c903b1) (w 0x18342e383f709fa 0x16c42d9858b0afe 0x16d22bfc15b035a 0x6b4328858b8cbe)))))) (q (q (q (q (q (w 0x1154250815309c2 0xb0441d45c788a2 0x20e241ec27b1077 0x944136483f868e) (w 0x210e12d827c9083 0x211630286670bd9 0xa22423c4bb08a5 0x56c225484984a2)) (q (w 0x1f2e16f87ca9097 0x48408e82a505f1 0x15de2bc857685f3 0x7622bcc25f0149) (w 0x9f413d82f503ce 0x144a426c25b0efe 0x189430a484f84c2 0x6b2429c5d710a3))) (q (q (w 0x9840ec485582b6 0x216616d884890af 0xfda340c0910d01 0x1e84185485b87c2) (w 0x17ca42fc26f10bb 0x6cc1b785b90c4a 0x10c2430c2290792 0x15bc0014863879e)) (q (w 0x80c18c456f8ae2 0xfac29645718412 0x219619c86e88a5b 0xa52433c5c30c95) (w 0x21a60a6819f10ae 0x16d2435c25b04f1 0x16242dd42998532 0x17662c485d88b77)))) (q (q (q (w 0x762436c25f002d 0xf241b7486f832e 0x16262c485cc90e3 0x21aa2e6c837039d) (w 0xf241b5483782e6 0x16fe2df81ce90e7 0x7622fdc5fb06e5 0x5ac4364875857a)) (q (w 0x194a436c28104f6 0x21de31086538caa 0xf2443cc33906d5 0x21f6114885490f7) (w 0x9ea43fc03304f5 0xad434d488183ce 0x17c632a85f09107 0x114a422c84507e1))) (q (q (w 0xccc1f84885897a 0x15a4001488788aa 0x19542db45698ad6 0x222606383fc8ad7) (w 0x7fc26582d510cd 0x1832433c5450a92 0x14d442747d38fa6 0xf243a7488b83b2)) (q (w 0x65c41d886c911b 0x96c41e486d829a 0x1b3241ec14d034a 0xd1c22a488f8b02) (w 0x224e04886869123 0x223244ac15b0361 0x1ec4218488d86b6 0x144a44bc3fd0f63))))) (q (q (q (q (w 0x171a44cc3e904c6 0x8a4374836b0666 0x66c2f586c310f2 0x160430686dd0cd6) (w 0x1bbc36f83f70792 0x1b942a7855307c2 0xd3c0bf86e30de6 0x119c203840b08d2)) (q (w 0x24409284309137 0x17c335867f0c36 0xf24430860d00ae 0x1be438186c510b6) (w 0x93c13e489d8b02 0x494039802f0fb2 0x17c3448091011e 0x1d3c37d886100ae))) (q (q (w 0x153c203889d0d9a 0x17c09286808fb3 0x186c438843100ae 0xf24306866b0bd6) (w 0x1b1c386871510b6 0x80c0cf87d90e16 0x154c436883d03a2 0xe041a7817f0a9e)) (q (w 0xd841d983a906ea 0x14c0a68797080e 0x107c3a24681865a 0x102c44d86810d8f) (w 0x1a0623385150a3e 0x1c0c42d83c90f61 0x17ac43c47978df2 0x1f66033808c8f63)))) (q (q (q (w 0x114c44283ed1115 0xd241a58037000e 0x1c1f685128693 0x12f40ec817904c2) (w 0x14d622884550a6a 0xff409280c701e5 0x195430f86130862 0x16d42db80a70cbe)) (q (w 0x1ce402b88550afe 0x14d443083c90452 0x154c1a487410e16 0x1d1439a86cb0a9e) (w 0xd841ba837f083e 0xd3c0a6817f080e 0x67c1338053065a 0x119c23486810336))) (q (q (w 0x119c28a851f0a2a 0xe0420383608693 0x14c196840b0692 0x18942f9887a8693) (w 0x1b121c0c87d0b72 0x16043814535911e 0x4cc3cb457f8e9e 0x16d61a7817f0b02)) (q (w 0x1a242dbc06b0121 0x4cc1878217045a 0x16e409288828b73 0x21642e7866b0bba) (w 0x16d437d825105b6 0xcb41b083b30752 0x5fc1a7857f00a6 0x145428f854f0816))))))) (q (q (q (q (q (q (w 0x101c1a4868108ce 0x16e616f87c08b6b 0x49409b8699056a 0x15c02f867f0122) (w 0x8a42c088610792 0x171c018834a8b9f 0xe043448749011e 0x102c39a805700be)) (q (w 0x8a42e7888d10c2 0xdd4196834f0afe 0x13ba018c3b30752 0x80c01883818a9e) (w 0x5fc2da81a50a6a 0x11a4233834f029a 0xea41a4868108d6 0x14c196840706c2))) (q (q (w 0xd26173879c8063 0x147c2a9841f0e15 0x119c28a80310816 0xc420586c68063) (w 0x11a642e826c8063 0x1cfa018c4230061 0x101c39a45358816 0x107437c457f8816)) (q (w 0x171e11383108b6b 0x173e147885307f5 0x21d22f9c41d0dc5 0x79c166467f8586) (w 0x16de12485b68d03 0x114a34cc5150a3d 0x1372362c455072a 0x19ac31547978942)))) (q (q (q (w 0x217616f854890a7 0x1122430c0db0529 0x21c6138886d89f6 0x21d617380cf0b9d) (w 0xc7c18d82350cfd 0x14f4227827890f7 0x14340ef827890fb 0x2420efc1e50a7a)) (q (w 0x130c2a2488380f6 0x3e407d87e69117 0x223e32f866e911b 0x226e0e881d305f5) (w 0x145423d844308e5 0x96c43f886a913b 0x14cc332863290ff 0x14ce21f84a308c2))) (q (q (w 0x18ce23287b907f5 0x74c12e817b04f1 0x227e33386348ccb 0x14e0288053052d) (w 0x118a450c3b109a5 0x1e2c1b648a389f2 0x229e221846e914b 0x137a328c65f0ca1)) (q (w 0x130c29948a98c9a 0x18ec23145338a46 0x185630a84fb0c4a 0x173a31dc4c308bd) (w 0x111a2e7c3fb0c2a 0x128429e46159006 0x223e44786369157 0xc6c190824305e5))))) (q (q (q (q (w 0x18e632a8638915b 0xfc2302c89f0c09 0x11da44fc3e110ca 0x31c14b48af869e) (w 0x195431748b182fe 0x9ec14f86808c5f 0x19442f7465584fa 0x1946101831e8bdf)) (q (w 0x1a06161867f05e6 0xc6c190824105e5 0x8d403d82149167 0xb0c33f868105e6) (w 0x143413d42159166 0xfc4053853f0d03 0x1434455844c916b 0x22ae140827b02a6))) (q (q (w 0xbac177824303b1 0xa4a45bc31b0642 0xbac0ec48b9833e 0x22f641687849177) (w 0x22fe014802b0501 0x1832460c4b10a79 0xce41fd844b10a6 0x1ff2429c43f06a6)) (q (w 0x22f43c147fd840a 0x12c2394783819e 0xa0412e87fc917b 0x9e2461c32104f6) (w 0xf341b848c58a1e 0x2326287827c918f 0xdc22bbc5770005 0x8dc33f48cb80be)))) (q (q (q (w 0xbbc3288292919b 0x233e0d182968ca3 0xc8418f82ef0cfd 0x234e3c186a891a3) (w 0x9f246ac29f05f5 0x40c08a48d782ee 0x197c30185a107e2 0xfe430686110cd6)) (q (w 0xa4a2d0c3e10672 0x82414b460d841a 0xc1a308c25b0efe 0x18440ec43078986) (w 0xdba46cc5010a56 0xf3426184df0bde 0x236e28c88b88bdf 0x235246ec5190efd))) (q (q (w 0x9f246ac77f0c22 0x1407148819102 0x21141b648df800e 0xc1e16f830691c3) (w 0x238e0bf82cf0521 0x1a3e11482270d1d 0x179a472c2a30a25 0x239e18685e78bd2)) (q (w 0xbdc148820b0241 0x23ae101829091d3 0x23b61a9843f08c5 0x2352477c5210a81) (w 0x96c13d8611109a 0x23ce113869091e3 0x18ce26183530c65 0x23d609f82f3063d)))))) (q (q (q (q (q (w 0x18da447c88f0a95 0xafc0ec46378cbe 0x110c236465f858e 0xbbc475831e91ef) (w 0x23e6260847691d7 0x169247dc2f10521 0x233445b45a58bd2 0x90c19048cd91a2)) (q (w 0x142422b48d18586 0x126c29e48fd8a76 0xc6c13d88c30a1a 0x33c37f48c3858a) (w 0x97c07148ff8d4a 0x127c29740e384b6 0xd7e196835e893f 0xfb21b0c32d06c1))) (q (q (w 0xcac1a543ed865e 0xd36195834c8697 0x134a0d2c14d0349 0x126c25f44d3893a) (w 0x5ee0a5817a8937 0x5f20bcc14b02f1 0x145c3bf417d8296 0x14be28b851e897f)) (q (w 0x22823fec14b0ff9 0x124c25748a1893a 0x12b624984ac895f 0x63a0c8c1470321) (w 0x12542654147828e 0x110624b8440831f 0x77a265c51710c1 0x146443441df8592)))) (q (q (q (w 0x75e0eb866490c3 0x852332c13d1165 0x18444264215827a 0x5160a28164909b) (w 0xa0b2c5730005 0x15f401240038ada 0x15ce2bd80248adb 0x262012c5870049)) (q (w 0x16f40e740998b2a 0x15ee2fb8372839f 0xdca2bec5f906e5 0x17fc1b945878bfa) (w 0xe9e30083a686e7 0x13fa220c6290881 0x19ac2cf44ff8cb6 0xe9e33583a68b2b))) (q (q (w 0x13fa2b6c6670ad9 0x18942d144ff8cce 0x164e2f485928b3f 0x262012c5e90049) (w 0x19842bd40998bd2 0x168e33186408af7 0x73a001c6630005 0x198c2be41cf8cc6)) (q (w 0x16ae32e85aa8afb 0x161a0b2c61902c9 0x176c2c845878c32 0x16be2ed85ae8b23) (w 0x5a2c7c5db0b1d 0xcbc00b437d86fa 0xcae1958016865f 0x5a196c32d002d))))) (q (q (q (q (w 0xddc00b43318662 0xe0e1c1801686ef 0x5a2dec71d002d 0x1c8400b45db8e66) (w 0x17de39280168bd3 0xe1200bc685002d 0x1ab41c24015802a 0x2e00583848bf3)) (q (w 0x17e2008c0110709 0x54419843858d76 0x5260a484408663 0x176a220c6b10b79) (w 0x1acc2f445bd8d82 0x17a635b85f68bb7 0xa4200bc679002d 0x4b43e545f790c2))) (q (q (w 0x17f60ad88708bf3 0x17fe0ad87f304d9 0x180612a82530b99 0x186613a826f02b2) (w 0x9f4440802b02f5 0x1ffc31685fe8c4b 0x4400a872e8bff 0x1cba314c7750016)) (q (w 0x9b2320c0dd01ae 0x1464239465b90da 0xa2a330c19b0cbb 0x199e33a86638bb2) (w 0x1baa126c2050499 0xd542b7466b86a6 0x19e61fc83fd07ca 0x1a1637784c30dd5)))) (q (q (q (w 0x96c356c16b04f9 0x1aee3c887848d67 0x22ea38ec80b04d9 0xc8418d82350482) (w 0x1c96177831e8e43 0x22a399c33307e5 0x9e23e5c205041e 0x75c12e87f38066)) (q (w 0x77c10281d903af 0x202e46183210636 0x9ba430c3c906e1 0x20663ff87bb1032) (w 0x150c29f81e50fed 0x60c0c485cc8fef 0x202e162880a8b9b 0x9ec01981eb02f5))) (q (q (w 0x150c29f850d04f2 0x21b60bf81ac90d3 0x9ea438c2ff0acd 0x7620ebc25d03ae) (w 0xdca120c241046a 0x1a421dfc3bf078e 0x22ce35f87750482 0x12ba45dc6270861)) (q (w 0xa2a257c5870c86 0xbc414a464384b2 0x240e295853e9203 0x18ea482c18708c5) (w 0x614146463b887e 0x242625084da920f 0xc72171c2e30a91 0x7e42a3490b859e)))))))) (q (q (q (q (q (q (q (w 0x18fc25641f983ee 0x15ee0ee84930af6 0x9ea31fc1dd0959 0x125c224490d84b6) (w 0x1274106883a921f 0x13ec231449d829a 0x244e0fb82889223 0x2432023c04708c5)) (q (w 0x1140234915858a 0x245e1dd85fa808f 0x124c31f85c30c89 0x126424a85448c7f) (w 0x246629385488c8b 0x10fc023491b85aa 0x2476250853a808f 0x247e218839f0a89))) (q (q (w 0xcaa487c493121d 0xb3c2a44921806e 0x24860a589209247 0x111a324c649031d) (w 0x63a492c493092e 0x87c2e0464b8c96 0x67c23749278432 0x442ed4929899e)) (q (w 0x1d363a680150016 0xdc2495c2ef0631 0xc2a419c4311066 0x107c3a1492d8bce) (w 0x1ede3db830a925f 0x18a248dc91b0fcd 0x13042a249318a52 0x4642c880769267)))) (q (q (q (w 0x24de211877a926b 0x5ea49cc52b0a79 0x235444d886b10fe 0x5fc14b44bf897e) (w 0x21ec108867e91ab 0x85609e8665042a 0x1996121823703b1 0x21ee0a7814b04f1)) (q (w 0x24ee2ee878d0515 0x11cc236820d0349 0x24f616f87d4834b 0x22e23f9c7f304f5) (w 0xeb4269493f85ee 0xcdc25584469283 0x250e0a9827c8957 0x2516192832306d5))) (q (q (w 0x2124a3c3cb0861 0x10a408f811d041e 0x1564461408586fe 0x25262aa853a9187) (w 0x252e09382df0b41 0x1c924a6c4b10a75 0x22dc15f865f0cca 0x253e339854a916f)) (q (w 0xd824a8c519119d 0xd4c2f749538752 0x22f602488bc8bdf 0x152a4aac3531069) (w 0x1e241fc48f991f2 0x2566250844692af 0x5ea45bc557116d 0x257613e895b9102))))) (q (q (q (q (w 0x15024afc4bd0a81 0x149c3f3496183ca 0x152c2a483a1098e 0x258e3c4879907ee) (w 0x1df24b2c3e707e5 0x5cc22948a39146 0x11fc28f4967896a 0xc423749698a2a)) (q (w 0x21444a7403188da 0x10c24a7c77d0986 0xbdc265496b825a 0x25be221845292db) (w 0x11424b8c4850a3d 0x18324b9c47b0886 0x68c44e460d8422 0x25de2a7897092eb))) (q (q (w 0x17e430d84f512ad 0x204c47645f98862 0x25e61a983fc92af 0xc24bdc17f0521) (w 0x25f628a847b0886 0x25fe28a847b0a3d 0x13141a887c9074d 0x117a1d3c7990f12)) (q (w 0x26061fe87c98f72 0x1ea625887a912ed 0x5fc1fe87b908c5 0x260e14a8293018e) (w 0x261621f83391009 0x261e09e8241062d 0xdba091c1010245 0x41408a49898bd6)))) (q (q (q (w 0x185630a83f0820b 0x1122319c3e10c65 0xb6c145498b887e 0x9ec12f8920931b) (w 0x1e424c7c3f30502 0x2414364499185b6 0x1cac23f848b0e52 0xc8c192836b0792)) (q (w 0x264e31c85f10652 0x9ba4cac4c112f9 0x4ac43145cb8b96 0xc8c1928872932f) (w 0x1f5e09987d690e7 0xf6c21d4999856a 0x5b4140499b8aaa 0x267e0e88072933b))) (q (q (w 0x17aa4d0c0b304dd 0x2cc1f849a39056 0x24124d2c323064e 0xfca4d3c329064a) (w 0xb1c29e49a9868e 0x198e33186169357 0x18c24d6c5e70621 0x171413749af8b12)) (q (w 0x3ca4d9c6591363 0xc2a4dac13700d6 0x89c187493b9276 0x26e612884fe936f) (w 0x114a4ddc59f0bad 0xd2c22a49bd8962 0x1c8a4e0c847137f 0x1e2442d49c3881a)))))) (q (q (q (q (q (w 0x61c2c049c58c56 0xc9c19283f68b03 0x1cac12484ee938f 0xf2c1e484c10d06) (w 0xc941b5845f0772 0x1c22341c3290646 0xfdc416855d0fa2 0xc9c192854f0e62)) (q (w 0x1f4603281c68e13 0xa2a416c2f3062d 0x24e24ddc1151376 0x7c424d49398962) (w 0x2726221845483e3 0x26322e5c5cb07e1 0xf3426f498d84a2 0x270c39649cb845a))) (q (q (w 0x268c4a249cd885e 0x1c8c19383250792 0x8a426f4945939a 0x2746203871e939f) (w 0x1ed42a54945928a 0x2756200871a93a7 0x101c38f87090a3d 0x275e37b89450e56)) (q (w 0x264c39486130ef9 0x1c8c19389d708fe 0x1c7c4a2872b139a 0x1b224c9c6f7080e) (w 0x17c431c89a70d06 0x146c39483f70c26 0x1c7c38489930a2a 0x1bdc1938325080e)))) (q (q (q (w 0x251439589cd0e46 0x4cc18546838e5a 0x1c260bf81b28def 0x7124a2c263052d) (w 0x247422349938336 0x148413584fe934f 0x54c421853b0dc2 0x112c05387310942)) (q (w 0x1c6c1f8841d088e 0xca419183270816 0x93c4c146e18d06 0x1e0429182cf09fe) (w 0x19cc370854f0e62 0x18ac1fb860f10a2 0xca419383250c06 0xc9441586830a2e))) (q (q (w 0x153c28f46e1864e 0x27360cd82969307 0x1cb24ebc0c104f9 0x11fc4c149d98816) (w 0x21cc398872b13b7 0x1c6c2068723083a 0x17c4341851713b2 0x1b8439349dd8c26)) (q (w 0x21cc398872b12ee 0x145c4ec871b083a 0x277439489c30d06 0x27444e386130be2) (w 0x5b405b827c8dc3 0x1b86370872c8e4f 0x210a394c0fd0551 0x1e4c146473182da))))) (q (q (q (q (w 0x2c00a844090e7 0x110239fc73f0022 0x134a4e1c0b7017a 0x97413c49d1840e) (w 0x8bc3ee49d982da 0x65c11981c68fbb 0x277e28c829293bb 0x1f9a427c519109d)) (q (w 0x5e24f0c2e105ca 0x110c33049e3806e 0x4d4096867693cb 0x2b405a85768cef) (w 0xfa405d8578815b 0x2ee1528100816b 0x9e01780270381 0xa601980290381))) (q (q (w 0x472080c60104dd 0x4ac21840bb8176 0x2f4440411d8796 0x180623e89e4854b) (w 0x33c2eb88510f09 0xf242fc49e58f2a 0x214e1f0885293cf 0xd4c47687b907f9)) (q (w 0x235e05e88d693d3 0x1ab2357c40b0d5d 0x2f435946ad8186 0x229e0cf88a68d67) (w 0x22123e3c7c707f1 0x4e418d49eb82e6 0x27be098886293db 0x20d24f8c3950695)))) (q (q (q (w 0x4e441649f38796 0x27d615e89d8905b 0x27de23783b106c1 0x27e606e806501e5) (w 0x20424fdc58904d9 0x107c35a48118556 0x9b235ac6bd081a 0x1ad435749fd8602)) (q (w 0x149427f46af8d7a 0xe7427a83f68d6b 0x1464453439d923e 0x229e15a82748d7b) (w 0xd2a4ffc1410641 0x12e42a14a01806e 0x12dc1ea84f09407 0x5261948148940b))) (q (q (w 0x270a0f8c39903e1 0x145401843298182 0x24fe28c893e8063 0x27723d4c54f0f51) (w 0x124c25749c38902 0x24f6096893c895f 0x11c6238850308e9 0xe9a23ac25f0e4d)) (q (w 0x145c25f43a7877a 0x105420d8372897f 0x212e21f884a8e4f 0x1c3a4eec16304e1) (w 0x122c4c14a07881a 0x282e30288ec9413 0x281a506c4070e19 0x28463858a0f883e))))))) (q (q (q (q (q (q (w 0x2842509c3950a85 0x1e244394a118816 0x2b439348738f1a 0x14ba056c6af07e2) (w 0x26bc2254a158916 0xd4c22f49af84e2 0x150a50bc43f08bf 0x71250cc4b90592)) (q (w 0xfea50dc0650332 0x12942234a1d86a6 0xa3250fc4f9066e 0x275a12cc0cb04b2) (w 0x1d7a146c0c112b6 0x1d5c299875d0916 0x7040e4817f032e 0x1d543b0867f0fba))) (q (q (w 0x97403480090eb6 0x5ac14082c50556 0x24da299c6ad0182 0x5ac14086ad858a) (w 0xe424381f092b7 0x7c61a3889108ae 0x102c0f8895b0a65 0x5ac14088c9058a)) (q (w 0xfca0f8c0c100d2 0xd341f945338656 0x1ab620586ac92b7 0xd341ca85410ac5) (w 0x267420581f107e6 0x1ab413d85110a1a 0x1fac49b434d8182 0x304356827b0a1a)))) (q (q (q (w 0x256a1a6c34d0816 0x14444ce81f106f6 0xdee06086ad04f6 0xd342058557126d) (w 0xd7c1ba895a872b 0x83c4e1853300aa 0xc642b880e901e2 0xdec0ec83950fbe)) (q (w 0x9740b3834d048e 0x21ec140851104be 0x304356899d04f6 0x102c3af840303e2) (w 0xd360ca81c083e3 0xbbc0c980e90521 0xe56205875e86f7 0x14ce0fa81fd09bd))) (q (q (w 0x136c26f81dd095d 0x15c63da888a89b7 0x11241c684a70fcd 0x15121c6c6af0896) (w 0xe1c21846ad8a4a 0x1ed63578866870f 0x18623efc6af1119 0x1abc2e646198d5e)) (q (w 0x15a635785688b9b 0x15da001c6af0005 0x1abc2b745778d5e 0x59635781648adf) (w 0x170a2e0c6af0b81 0x1abc2df45c38d5e 0x73e35781ce8b7f 0x246a33cc6af0cf1))))) (q (q (q (q (w 0x1abc3f348678d5e 0x223635789268fcf 0x258a31fc6af0c7d 0x1abc4f0491b8d5e) (w 0x4063578100924f 0x1abe20584030ea1 0x256e3a2854f0e81 0x28524b1c40b0e81)) (q (w 0x4b442f499d8a9e 0x51a4f0c2df102e 0x15da2d6c1650b5a 0x2a408a81170082) (w 0xe7c1b980af0206 0x165424a8431070e 0x1062f286230bba 0x152c096830b0e5a))) (q (q (w 0x40e4f082df102a 0x1c7a08bc1650b81 0x1eec4e389a513aa 0x17742ef80410f12) (w 0x20544f081030616 0x10616f854b025a 0x11ba081c5a7052d 0xe7e221819b08fa)) (q (w 0xb7c020892d0ce9 0x64c0ec4041825a 0x1404286852b052e 0x1c7e1e487e08b2b) (w 0x17a2496c3c909bd 0x1d6c00a800b0022 0x27562bb8372934b 0xc2c18882d11119)))) (q (q (q (w 0xeec1a8836a85a3 0x28860ad827093c3 0x288e0e3802b0385 0x21ba512c50d0a75) (w 0x289e238886f829a 0x215a2cbc0030b2d 0x145c14882950326 0x268615a89a090af)) (q (w 0x2732514c33513a9 0x30c1f949cd8a32 0x28b628c839e9457 0x2752517c04b06c1) (w 0x117a518c0cb01a2 0x20940da4a3389f6 0xa6c1a78888904b 0x114c4f184509113))) (q (q (w 0x28de06583f8946b 0x34028804d0245 0xa3612d828c8247 0x15bc20c84250bf5) (w 0x28ee06d82909473 0x170a51ec40d0ee9 0x1df251fc2ad0566 0x29063c487990f0e)) (q (w 0x1e841844a438bba 0x29160ac826c8f43 0x160a451c3531145 0x24441444a47819e) (w 0x29262ec88131223 0x228a525c50704f1 0x1162451c7891026 0x14d20dbc1bb036e)))))) (q (q (q (q (q (w 0x28f43ad8775083e 0x13cc409845e8377 0xf2421885710c36 0x54c0e445358986) (w 0x1d6e1a9863a8ae3 0x18dc3be84f908bd 0x1dd63e1866f0b0a 0x1f0e0ad82b50e39)) (q (w 0x28f625384a50fcd 0x1e44333c7930ccd 0x20be417888a949b 0x19bc27c863708bd) (w 0xd4c261888b105e 0x293e0ad826c905f 0x2232528c33907e1 0x87c0da4a5382ca))) (q (q (w 0xd042254a5582ae 0x6142b74a5782ba 0xf942b741858b7e 0x296e26385be94b3) (w 0x16a252ec33706d5 0xb542e04a5f839e 0x55430c4a6185ba 0x1894079461984ea)) (q (w 0x222c279846094c7 0x4a42184a658986 0x29a6068856e94cf 0x29ae0bf81530381) (w 0x17024dbc135136d 0x29be2c38a6d82ae 0x15da083c1070611 0x7d40c84a7181a2)))) (q (q (q (w 0x229a0fac1b1036a 0x57c13a48a782b6 0x2dc2f44a738566 0xd444ea4a758346) (w 0x15641904a778676 0x238c3fd4a79858a 0x6ec46c48e394ca 0x29960d1847291b3)) (q (w 0x140429089230529 0xbbc0a681d89247 0x6ec14a829705d6 0x2c60588a3894f7) (w 0x9d251cc14314f1 0xb8a53ec1550566 0x14941b942e38a4e 0x29fe2a585490742))) (q (q (w 0x2462540c2f10635 0x5540a2491985c2 0x152541c15b04a2 0x86c2df4a8580f2) (w 0x16bc0c84a878442 0x2a261a8835306e6 0x29de19a835514ed 0xa4a134c2690cb1)) (q (w 0x9d232cc14f029a 0x1142545c1550572 0x2ac0584a8d8a12 0x2a3e23c84508157) (w 0x5e2321c0cb0c85 0x110c5474a91897a 0x7660dd81d8951f 0x20fa179c1bb05e5))))) (q (q (q (q (w 0x6ec2fb483f8376 0x21360dd884c8bef 0x19fa41cc1bb1071 0x6ec41e467f8376) (w 0x22b60dd88ac907b 0x1ff2466c1bb1199 0x6ec47a47fd8376 0x197e0dd865e91eb)) (q (w 0x23c241dc1bb1075 0x6ec00548f18376 0x202e0dd880a8017 0x1fda390c1bb0e41) (w 0x6ec12047f78376 0x460dd80108483 0x85200ac1bb0029 0x6ec33242158376))) (q (q (w 0x22de0dd88b68ccb 0x1f724c3c1bb130d 0x6ec41647dd8376 0x215e0dd8856905b) (w 0x21ba513c1bb144d 0x6ec2ca486f8376 0x1b8404b85968377 0x16562b088cc812f)) (q (w 0x1382549c97b0361 0x21ec4054a958452 0x29b60b28a6c952f 0x114a04cc0f70131) (w 0x2a662438169096a 0x1fda54dc7dd063d 0x29e61628a79045e 0xc8418d82eb0fb9)))) (q (q (q (w 0x197c3ee8724953b 0x482392ca9d057e 0x20606c80810176 0x2ee11284a709c1) (w 0x11624e4c47d1391 0xfea54fc4870962 0x52c13e43fb86aa 0x3441fd4aa1829e)) (q (w 0x1fc606e87f087f7 0x2a8e119823f03b1 0x762552c16d10d5 0x15217ac2f705ea) (w 0x5a02ac19500fe 0x1ac034868d08ea 0x95404c401780ca 0x1a3613189cc8133))) (q (q (w 0xe425d84bd00e1 0x1c617581d88073 0x197a553c34113a9 0x273254eca9d11d6) (w 0x143c3304aa984b6 0x10bc2074aab939a 0x2abe1fa83ef155b 0x96432181fb028d)) (q (w 0x9662ac8a7883f7 0x1a0616286810fd5 0x29e603280d901e5 0x27b4190823b05e5) (w 0xafc3ee88f493db 0x2ac62ac89ed058e 0x13aa038c2ef00e1 0x7f40a34ab3890e))))))))) (q (q (q (q (q (q (q (q (w 0x2ade28c8610956b 0xfc2514c33b1451 0x16bc0a34ab98156 0x16be17a8a3a828f) (w 0x2aee41d82050381 0x2af60ce847d0389 0xe7a35ac1490d69 0xe7e28c86011142)) (q (w 0xf462aa83d10875 0xc6a0fcc1f90611 0x22941fb4abf8cbe 0x53c4e686b89583) (w 0x2b061a98ac09587 0x2a32555c4811555 0x2a364a684870962 0x152a562c5891341))) (q (q (w 0x1ad255ac849156a 0xcec19c8a290aee 0xc76332831c8d6b 0x2b1e0a588430d55) (w 0x23b2564c0db1099 0x11ca565ca1d0f72 0x2b3624189f793ee 0x2872567c40d0de1)) (q (w 0x1bac33587ab0f72 0x21de43b84de95a3 0x1dea359c6b30c81 0x10e42238923123a) (w 0x3cc3168673084e 0xfdc02b860f10a2 0x96c1a983391582 0x1acc554876f087e)))) (q (q (q (w 0x103c398876907c2 0x10e605383f507de 0x37406b841f0bd1 0x23c4569c16b081a) (w 0x2b1c21c85171086 0x1b9a21cc2ff014e 0x2b5e5678ad5883e 0x4a435444398872)) (q (w 0x2b6e213877a95b3 0x2b760538717122a 0x96c4408a7b11e1 0x2b4e569884294f7) (w 0x2b1c56e851714f6 0x10343734ac7814e 0x2b7e2068ad495bb 0x10e621c8ac715ad))) (q (q (w 0x1da412d89431309 0x1acc554876f0e62 0x9dc55d473187c2 0x1da40a989849287) (w 0x1dec4a18aa510d6 0x1943f88199084e 0x2dc554872f0ede 0x1afc1f086b3017a)) (q (w 0x2b4c359c4390e62 0x10344d2473181ca 0xe0c1bb837d083e 0x28523f8c0bd016e) (w 0x28a41f8455b8ab6 0x6643f88a7a934b 0x96c3988297029a 0x1952359c6b30a2e))))) (q (q (q (q (w 0x279a32ac27b1076 0x28bc0e34731825a 0xec40ec823f0fe3 0x169c33082111142) (w 0x98428782910906 0x26924f3c517052e 0x282c44f49a58f76 0x181431d4aa58dd2)) (q (w 0x1bac33586e9113e 0x14bc37784830912 0x1b9c37985510ab6 0x1bc421c841f084e) (w 0x120c34c44398d66 0x15144ca86ea8ab7 0x36439746059116 0x133c23740d581aa))) (q (q (w 0x222e11981c88d67 0x1ec314883b1001 0xf6c2db842b0852 0x16de35f899b0aaa) (w 0x22c01383d700e5 0x1ec11881970122 0x1e12013c83b0592 0xfc430188018f12)) (q (w 0x424554c3e10672 0x2b1e21586289577 0x1dbc4298a6b1595 0x29ae11983e11386) (w 0x133c513895309dd 0x54c0df88530ede 0x1cbc12f80b704fa 0x8cc535806900ca)))) (q (q (q (w 0x1afc1fa883b0582 0xf4621583d089df 0x150c29484b70c52 0x155450c84ef0a7e) (w 0xfec55c44ef8276 0x177c3c483a70f76 0x214a4a9c3e10bba 0x9c3b7848d0ae2)) (q (w 0x1a4403584450d7e 0x1ddc09d8217045a 0xb6c4a9830c8ae3 0x1ddc155857112a7) (w 0x8044e545718672 0xe9c32980890fce 0x182c30186070b26 0xadc157810f07e2))) (q (q (w 0xf341168953021a 0x22620c842507c2 0x26d4140816b01a9 0x4340538aa8821b) (w 0xce42b880890d22 0x2aec3af84ef0eee 0x12340e4410d8ef6 0x20ec01382770462)) (q (w 0x1fdc21a82f8821f 0x267c17c44ef8462 0x244045843307ae 0x1cbc03c810f09de) (w 0x16dc4da80b7017a 0x43e09d86bf00d6 0x2f413b834d0e5d 0x21213bc0f3016e)))))) (q (q (q (q (q (w 0x6fc502408581fe 0x2dc042827d0c52 0x1a4032872f04be 0x1afc41d823304ee) (w 0x2163bd85550276 0x150c29484b70c51 0x15541e880850a7e 0x1dda042c13b0ef6)) (q (w 0x1a4409780850112 0x4340638339021e 0x1dec22287050d06 0x1e12042c75f05fe) (w 0x107c042410d9322 0x43e16c879c810b 0x152c11283a50fbd 0x19cc1868119022a))) (q (q (w 0x185c42885e70b4a 0x1aa20dfc1270f0a 0x2160428705021e 0x1afc3af814304b1) (w 0x51c393410f8e2e 0x1fec26284c7051e 0x103a0a3c54b102e 0x43a12cc3f507de)) (q (w 0x109c042877b155e 0x8c40e040858872 0x1da40b68691002e 0x3cc034872e802f) (w 0xd444c4410f94f2 0x15544a64277874e 0x5fc319876e85b3 0x20ec3488017004e)))) (q (q (q (w 0x115a00bc13b0d7e 0x4bc04483330072 0x3540348017010e 0xa0423a813b021e) (w 0x143416c87771192 0x5e3b4816d04fa 0x1ddc00b81bf0d51 0x20ec28681f305b2)) (q (w 0x1afc140827d0556 0x1da40b6842505b6 0xccc54f8776802f 0x1eec33983f10ff6) (w 0x1dbc3c2860f10a2 0x2f43978065157a 0x5b41f08017014e 0xb6c3b484750ef6))) (q (q (w 0x12c42438452802f 0x1c143418016804f 0x27d43ee8a38802f 0x1da435f80170e2e) (w 0x48200bc2590ef6 0x1544a1835f075e 0x15641d819500fe 0x1fc0e082050241)) (q (w 0x12f421a81d9032a 0x9e428685410a7e 0x19455e805513b2 0x4ec08780bd0e5e) (w 0x1560b684750d7e 0x1d7a043c88503b1 0x31c02a8089883e 0x5c06786a907ea))))) (q (q (q (q (w 0x2143b484270ef6 0x21a00bc4390e0a 0x80c41d89d9118a 0x18ea02ac1c50392) (w 0x2161a984c3111e 0x103400b408785b6 0x6fe245888a832b 0x109c12cc41f0ec1)) (q (w 0x4cc29a4195832a 0x1bfc37e86f50e06 0x1c3c043875c869b 0x21e1a6841f0eae) (w 0x21a1a6c41f0df9 0xa04162848b0906 0x194566435f881a 0x260c0438197038a))) (q (q (w 0xb14283840d06be 0xa04464827d1076 0xc821afc3f51542 0x9e4076825d0fba) (w 0xe96162855310f6 0xdf419889d108d9 0x7240e2819d065a 0x21c24180ef101e)) (q (w 0x2f405b8a09074a 0x203c0df883a874b 0xb14043848b01de 0x21e1d285151496) (w 0x21a0dfc41f0ead 0x1d52043c35f081a 0xe96206835f883e 0xe921d7c5e70cad)))) (q (q (q (w 0x81c3e84087810e 0xf5e206834c840f 0x13be45588031169 0x10fc1a989c50895) (w 0x54c0df85358672 0x6540438571881a 0x2c22c9c439002e 0x18ac3c483a707f6)) (q (w 0x10f404a88050896 0xf841fa8acd0bd2 0x4bc34540b18672 0x71c10b823112a6) (w 0xce424180b100ca 0x151c260846e8163 0x20ec43780b08463 0x54c0a582ab0582))) (q (q (w 0x28243ae816b02ce 0x120c28f85530e1e 0x81c2d340b1881a 0x97c0ec886f0bd2) (w 0x52c058827b04ba 0x120c206816b02ce 0x246c32780ba8163 0x2c205dc62b0c5a)) (q (w 0x1a0c1eb8593083e 0x10e400b8195010e 0x5c28a85708163 0x5c0ca80870162) (w 0x67411840b18872 0x81e38785e905b6 0x154c10389330061 0x1e640df84830a3e))))))) (q (q (q (q (q (q (w 0xfc4279843d0c06 0xf8419c8985100a 0x6fa103c40d07ae 0x81c28a83e1130a) (w 0x2c405380b7081a 0x654043816b02a6 0x5c1d28439002e 0x232429c8452810f)) (q (w 0x203c02a40b18502 0xcc44e0405582da 0x11d402a806900ca 0xfbc043848902da) (w 0x285a00bc195002e 0xd44f840878f72 0x9f40cac45508a6 0x173a103c5030a0e))) (q (q (w 0x246a118c359031a 0x2b7437843a594c2 0x28721ebc017083a 0x141e375866b114a) (w 0xf5e00b83d70de5 0x1bba1d7c3af061d 0x15c26b81c50916 0xdac223815302fe)) (q (w 0x214c5688acb0a0e 0xf843748865087e 0x141e33586eb0de2 0x51a2b8c017159d) (w 0xf2416d887906aa 0x28242a986ef0dbe 0x19cc28385150ab6 0x21442ec862d0be2)))) (q (q (q (w 0x1e1430b860f0c26 0x10e436e8683034e 0x1b9c37486f107ae 0x1c9a0a3c0170ae2) (w 0x141e2bb85f113c2 0x1df4560801d0c26 0x19f229ac3e10a6a 0x6c4da8833026a)) (q (w 0x13cc1c6401b814e 0x7340e581610b27 0x180c3cc891b0f9e 0x1c9c2bb801b113e) (w 0x34406580c710ca 0x2ec0a380cf0d2e 0x106c16d83c9082a 0x1ba436e85710dce))) (q (q (w 0xf8421c8683002e 0xe9c2f589e08037 0x1bbc36f801b0177 0x14542ad8a090aa6) (w 0x32c06885350dd6 0x10e436e8683028e 0x15c437386f107ae 0x6e00b88650dd2)) (q (w 0x136a0a3c7a90ddd 0x106c20a897d0982 0x17c4329836b0cd6 0xf2422286f10c26) (w 0x8b433e41618176 0xb6c17c871f026e 0x134c36f83b5076e 0x1a5c0cb84c10aa6))))) (q (q (q (q (w 0x33c44e897d0ab6 0x1e141a7866b018e 0x51c26a86dd10b6 0x1a1422f41cb8de2) (w 0x130448441cd8dd6 0x13cc0e6897d12e6 0x194c33983330c0a 0x184c42881610c72)) (q (w 0x135429886830396 0x6c37881470792 0x15c437383d70872 0x11c43b74017802e) (w 0xfec1aa88a48037 0x18e4339879e828f 0x13241fb861310a2 0x10343ae416186ae))) (q (q (w 0x103437e41cb942a 0x5b4103851e839b 0x19419842078912 0x121c02a802700d2) (w 0xa2a1ebc16d08ea 0x184c2ec86391466 0x112a21cca1d0c2e 0x18b427f83f104d6)) (q (w 0x2a8c3f8426b8f76 0x2aac13085a70762 0x1f1223ac19b139a 0xb740fc44db82c6) (w 0x9d453981630202 0x177c336860b0b12 0x1852080c3f11032 0x130423841f9814e)))) (q (q (q (w 0x15c60cd89e68a6b 0xfc440282690c05 0x16de2068ada84d3 0x1a40de89450e5d) (w 0x27520dec0f313f2 0x66c566460586aa 0x18ee28b84430c67 0x2682335c2f510ad)) (q (w 0xa2c2e8867d8ffe 0x66c476876e8d0b 0x21c3be469782fe 0x1b7e029832c810f) (w 0x109c12cc5b704b1 0x1b9e23e89928b6f 0x2b2374c41d0e31 0x2ec430836b007e))) (q (q (w 0x1df427987c8807f 0x1c0e261882f06a6 0x214431c867311c5 0xbdc14d47198c26) (w 0x1e76469870485ef 0x18ca3dcc20f063d 0x122429746338a2e 0x1f4606b82968f93)) (q (w 0x147a3f8c2b50b95 0x5340e148038912 0x10343aa48578296 0xd641ab89d490cb) (w 0xd66059801686af 0xa40f281e10a81 0x6f42868263018a 0x36c09d85af139a)))))) (q (q (q (q (q (w 0xa60cd85190d7e 0x13044e6850f08ed 0xfdc2a580c7069e 0xa435482df0f0a) (w 0xfc430187890f32 0x123428c819b06b2 0x5c13383e107de 0x156438b8339088a)) (q (w 0xa62db875f0aaa 0x143c2d388a10cc1 0x1dbc2d789cd03a2 0x180c409875b0d2e) (w 0xf8406d80b307e2 0x6f63bb83390d7e 0x19cc22584f310b9 0x183c42881530c5a))) (q (q (w 0x31c07587851326 0xd3c29a448d8672 0x1e641fb854b0a6b 0x2cc1f886030f12) (w 0xb7c042876f0336 0x1ddc01481bd0d52 0x1d7c2ac85550e2e 0xce42db801707c2)) (q (w 0xf843f84029955e 0x1c5c1ac82510672 0x16dc00b875f0ab2 0x6f64228860810b) (w 0xa43828aad0109 0x28ea014c3f507de 0x13cc0bf878f059e 0x204c3cc845f08ca)))) (q (q (q (w 0x702042c4c306a6 0x1ac2d78169047a 0x12f40f688ee88bf 0x47c16782f50a8e) (w 0xb601680c5013a 0x24c10b8797036d 0x119431c8671005a 0x1ac4da845f02fe)) (q (w 0xfc44e583330d22 0x130c04286030c9a 0x23a41cf876f06a6 0xf841f78437086a) (w 0x1ddc2ac87170d7e 0x2cc09d80db0aaa 0x1c641fb402d84ce 0x844148409386a6))) (q (q (w 0x1dbc0cd8a2d073e 0x1dba049c7770126 0x214437386730ff6 0x19043c2806902de) (w 0x1aa416f8093018e 0x155438b8777005a 0xb604483e10ab2 0x51404ec01d06d9)) (q (w 0xacc15685d90be2 0xfc42e5860b0c0e 0x20ba0a2c2510f8a 0x32c0a28a290a4a) (w 0x130c0b0843901a2 0x6de16d83e106a6 0x1e343cc85a91569 0x9c419d85c50006))))) (q (q (q (q (w 0x7b616d82510f8a 0x6541a58007021d 0x7b40a98455108e 0x11f435d80d10196) (w 0x2cc0db876f0886 0x1cb40d383e107de 0xb6c2aa87770ed2 0x1c5c1a486a90276)) (q (w 0x43e00b85b70ab2 0xb6c08780c70d09 0x9442db85590e2e 0xfd41f7840f002e) (w 0xa43b4802d0e0a 0x14ca014c0170b6e 0x2ad42d686710ca6 0xc2d482db10b2))) (q (q (w 0x9bc1818430805b 0x17642c4861b0516 0x9443c286170f12 0x9c619f8aa6821f) (w 0x1e12181c34109b5 0x9a408044378cc6 0x95413884fb09ee 0x9a651487f08203)) (q (w 0x2aa2138c36108ed 0x143c47c443986b2 0x1dbc1678519139a 0x1a5c1a783530522) (w 0x1e24409879907ee 0xf8419c83f10c06 0x29fc42d445f818e 0xd043c487990aee)))) (q (q (q (w 0x26842e585c5067e 0xb6c06880cb056a 0xf8422f870504a2 0xd6421c872d002e) (w 0x1aa40678704867f 0x1c5c0a18ab1153a 0x1d7c21c80c7067e 0x107c01486bf0b6e)) (q (w 0x152c2e9802c867f 0x105439383bf098a 0x15dc16d8017034e 0xafc1798a9a805b) (w 0xd0609c89ed058e 0xf4416c83d51261 0xb642848026877f 0x1ddc16f87fa804f))) (q (q (w 0x1e144288673004e 0x1a40b786e70ede 0x1d7c06d86410d52 0x2a3404943d18e0a) (w 0x1eec05983f10666 0x1c141f087850c1e 0x5a40dd43d187a2 0x24c2588949004e)) (q (w 0xf4406386bf07c2 0x10da013c75f0e0a 0x2a8a049c25105b6 0xefc16c84f10a56) (w 0x6ee35f84870962 0xad422a83330b95 0x7b4221847d02a6 0x1ddc1ac81b70ede)))))))) (q (q (q (q (q (q (q (w 0x1cb40d383e10376 0x4ec06580d104a2 0x1d7c04980cf0d52 0x5c19f8769004e) (w 0x412013c5b70052 0xd5c3cf40938216 0x8c4e4876f0986 0x1ddc049827302a6)) (q (w 0xe2c20c8333151a 0xf84059809907e2 0x94419f87690e5a 0x16242d282e7002e) (w 0x18e430787bb0c2e 0x1e1442886730c26 0xa43928705019e 0x1afc0a18ab10d52))) (q (q (w 0x16dc3af80270e2e 0x1c418c4023883e 0x1d52013c2470972 0x147419c81c902d2) (w 0x1ac11e80b307e2 0x180c32689cb0d16 0x19ac3ab80850986 0xf841fa80db0ae2)) (q (w 0x18ec3aa40298d6e 0x120c2b8848d01ba 0x1a8416f894f0eae 0x1adc1f083f50052) (w 0x1d7429887a7002e 0x8c2db85510a9e 0xd442928a288053 0x1e243cc885b0f9e)))) (q (q (q (w 0xad44d085cb0b8a 0x1aec06880cb06b2 0xa437e825105b6 0x5c1f087a70e46) (w 0x16dc01185510a62 0x21609a88628053 0xa2049c35506d5 0xcec0164029883e)) (q (w 0x181c00e8506805b 0xf841f887c5037a 0xf2408780cb01a2 0x4162068756803b) (w 0x24c056410f8ab6 0x183c30987bb0be2 0x182049c33907c2 0xdcc1b6836b078a))) (q (q (w 0x15a42bb85ed0b1a 0x28a40a283030cfa 0x2162056c2510dc2 0x19cc27f854d08ba) (w 0x183c42885250bb2 0x58442d80ad0c2e 0x267439540ad86a6 0x94413441458d06)) (q (w 0xce42bb8148836f 0xad42e589b30676 0x2b1430b41498a4a 0x5240db835110b6) (w 0x32c068835907c2 0x5c16d8251086e 0x10dc06880cb015a 0x72c0e6825105b6))))) (q (q (q (q (w 0xa400b81a707c2 0x16dc011814506b2 0x1c0c08740ad883e 0x2b4014802307c2) (w 0x161c0ed83a4828b 0x1a9420d84150cd6 0x18743c2896b018e 0x2ec30187bb0126)) (q (w 0x1f243b1833907e2 0x1b842ad86b90dfe 0xd640148023002e 0x2b40a287030792) (w 0x32c01640bb87c2 0x1c0c086801d01a2 0x2b41ac83e1028a 0x2ec1418683002e))) (q (q (w 0xb60e581cc803b 0x18b41358521134d 0x21e426b87aa815b 0x185405685ed0c6a) (w 0x2192056c339087e 0x145c0e640bb9006 0xf8405980ad0176 0x107c0878353005a)) (q (w 0x2692016c0170052 0x185c30784190132 0xb9c3cd823102c2 0xd0405986a1019e) (w 0xa41f0840d0d6e 0x281c1a986e1002e 0xa4087802d083e 0x54c4434029883e)))) (q (q (q (w 0x2660ac8a82805b 0x1ada056c40d0d9d 0xc6c10287f7081a 0x2cc13782ab0642) (w 0x21d43d7882b0b8a 0xd4c20f80ad030e 0x2ee128802907c2 0x4360ad83390c11)) (q (w 0x1d5c087c97f0ea9 0x9441f0810d081a 0xa420f80b3015a 0xa640da40bb8176) (w 0x5260268360828b 0x13441da83b705f1 0x2ee05d8a0e836f 0x1bfa0ddc15b1309))) (q (q (w 0x72e28f86990a2e 0x1c820f6c05f118d 0xaac0f6868b0282 0x13ec2c485f104e6) (w 0xfc4402860b0c0e 0x1adc37e833902b6 0x11fc20687550eba 0x107c056810508f6)) (q (w 0x2ec1f081cb0166 0x113c01c41058052 0x28942f4831f0482 0x35c07480e504c2) (w 0xa4414980eb01ba 0x1e7c199817f059e 0x18e433983f108ca 0x183c30988510f76)))))) (q (q (q (q (q (w 0x130c35b83e107ee 0x6ec3aa84850eba 0x103428b86cf0a3e 0x2cc20f8353039a) (w 0x2ec01483e1020a 0x1a0456a4039941e 0x41619c84ee8177 0x1bba05dc40d0175)) (q (w 0x2b520ddc6eb0e06 0x140429f41cb858a 0x1c0c3d18a3483db 0x1aac3fb423d888a) (w 0xc8418d8205152e 0x14ac12e887c84d3 0x6ec43d81df03b2 0x814134897708f6))) (q (q (w 0x147c1f0831b0642 0x6ee20680ed0396 0x146c11e41cb83da 0x1bac36e8187154a) (w 0x72c16382c50d86 0x6ec28185150a2e 0x14c41f080bb014e 0xa650780390052)) (q (w 0xa6014841f0f49 0x43401cc4fb1009 0xd3c0bf889c8177 0x1e242b583f70362) (w 0x2ea086c5c50b92 0x90205dc15b0672 0x4f4390831f057e 0x196455f413d85e2)))) (q (q (q (w 0x72e1918a288377 0x17f20efc2e7086d 0x1dc20f6c2751022 0x11ec4bb876d0e06) (w 0x9a619c8614847b 0x2cc11e826b8eca 0x125c24983e10a3e 0x9ce01487130aa6)) (q (w 0x1d94082833903f1 0x125c24983e1047a 0x9cc37682c50a3e 0x7e601487130aa6) (w 0xfe423082870a99 0x8f630786350cda 0x1c044dc87eb0dd9 0xf8424c84970a2e))) (q (q (w 0xf8411e85530a02 0x1db424b84950932 0x7e428b87010a2a 0x216a014c0290e26) (w 0x2ea0fcc36d0f16 0x33c0ef423d8166 0xd2c1638a1283bf 0x1144229803713c6)) (q (w 0x9ce22184b108f2 0x1cba14cc1391501 0x9440ef42f98346 0x202c11e86f083bf) (w 0x111420f875f0286 0x8c36c86bf07c2 0x8143fb43038052 0xcfe18d83210677))))) (q (q (q (q (w 0x32c53b43578d7e 0x17c41b784190f0a 0x172c2e285c90f12 0x17c1e680b304de) (w 0xb1c15f88f51166 0x94435483570556 0x1b6435f83e103be 0x20042e241df8046)) (q (w 0x2cc063824f04de 0xaac32f88eb0ca2 0x77c3828519067e 0xfbc13382730eee) (w 0x50c01187690d7e 0x28e419d831a83bf 0x50c0ef86f1058a 0x1b84181841f0ebe))) (q (q (w 0x77e014876f0d7e 0x164a139c4c70fcd 0x152c2a484c7098a 0x103a181c81505c6) (w 0xfd41f781df0ab2 0x2a4422a41df8052 0x33c354433b88a2 0x13e0278472867f)) (q (w 0x66c0e380e708e9 0x9844ef40e790ae 0x203c3ee81c686af 0xa43b981de86b3) (w 0x85c0bf81ae83bf 0x23aa0d7c3170522 0x2221b5c13901b6 0x2794382436d8286)))) (q (q (q (w 0x1afc17980710d52 0x7942a143a5859e 0xdb418d8321074a 0xefe01186d883cb) (w 0x21a20f2c02903c9 0x2221e2c1a7088a 0x1afc49c86651472 0x106e381877687a3)) (q (w 0xf143b483e107a2 0xf1400b86d8878b 0x1dcc0ef81e50de2 0x268c1b741e58052) (w 0x22cc3bb805f079a 0xf841d2831f046e 0xefc378836d06a6 0xb1c15f82c50cbe))) (q (q (w 0x1afc3b981df03ca 0x155c20d41e58052 0x77c01483e103ca 0x796179831c83bf) (w 0x1c5a18ec9390cc9 0x762014c02903be 0x8e444141df8972 0xe961a7882a86db)) (q (w 0x205a081c5190205 0x1a6c18583c59012 0x79c22943d185b6 0x140428188c1146a) (w 0x106e242854f0962 0x160221bc17f0a69 0xf8411e443986a6 0x2b7420f8865047b))))))) (q (q (q (q (q (q (w 0x284c500444f883e 0x2304284845108a6 0x117624284b10a9e 0x113c242841b1305) (w 0x113e20f80ac8837 0x113a22fc41f0d9d 0x1186044841b8836 0x155411e87e50ed1)) (q (w 0x11d623c896e88cb 0x118c470805d0b99 0x18d427d825504a6 0x1dbc40c85cb06a6) (w 0x79c47e84750666 0x253429582cb03b6 0x1cb43b982ff07c2 0x8f43b484b10052))) (q (q (w 0x2cc23282ab0aaa 0x106c36c84610de2 0x95617a85f6847b 0x106e1cd81f30fcd) (w 0x12ba230c2b50051 0xe264e784dd0712 0xf241f08339007d 0x187c418861d0f76)) (q (w 0x118e29087ec807f 0x16243298a7d0711 0xe26114860b0c0e 0x43c232c7030ead) (w 0xf8405d841f0eba 0xbde0cf82f6821f 0x43a242c34b0675 0x79c22b410f881a)))) (q (q (q (w 0xef41d387b0891b 0x2cc08744af86a2 0x16244ee8060821f 0xec305858f0202) (w 0xfc404287270f0a 0xfc2578093037a 0x10541e483e10672 0xec4bf86d08077)) (q (w 0x1b5c36486d50d9e 0xee014810f081a 0xf8401d87030da5 0xee059810f0dae) (w 0x154401fc41f0eb9 0x1ab43f340618076 0xe9c53e8335010b 0xb742c488190f32))) (q (q (w 0x195c327864d05aa 0x24e11484df0fc2 0x11540a9810d04e9 0x110c23d833306d2) (w 0xe2433686ac8203 0xef408083f11032 0x2ec01485310126 0x1d6439182b507c2)) (q (w 0xa405d841f0eaa 0xb40d6409387c2 0x185c30785bb0f76 0x11bc1a7817f07ee) (w 0x110c04984c108da 0x1d54114851508f6 0xa405d8551083e 0xf8420f846507c2))))) (q (q (q (q (w 0x1314454402d8aa2 0x2272049c3bd074e 0x273c1a783670e12 0x16ec2c2865307ee) (w 0x1ab433a866f0ce2 0x2cc01641018452 0x154422f803b00c2 0xb611e8adf0076)) (q (w 0xee01684610de1 0xbda030c3c510bd 0x104c1f6410d8a32 0x205c13740a38146) (w 0x17742ef87990ffe 0x28c154410f8612 0x2a520dec261109e 0x1e2432983f706c6))) (q (q (w 0x26842e585c50b92 0x6f40ec810d049e 0xfbc2a084a1097a 0x110c01483e107ea) (w 0x12ec21a853a837b 0x47c21584290c52 0x110c1f785130146 0x28e09d80db0a32)) (q (w 0xb2c19984bd0919 0x28c12782610b96 0x1afc17f83f5037a 0xf8405d87690886) (w 0xb7c35480db059e 0x1d7c3bb8229021e 0x1b64014803b083e 0x28e016823d0de2)))) (q (q (q (w 0x298420c84250b0d 0x14ac08681d903b6 0x1aa406d80a30a1a 0x1cb43b9810f05be) (w 0xec11480930d7e 0x1bc436c823d0eee 0x9ba051c02d0052 0x2ee12882db0f42)) (q (w 0x28c086c7030edd 0xf8401d80bb0e0a 0x1b6401482290de2 0xee11e802d0eee) (w 0x28e01686f10166 0x20c03f821304e1 0x20e12d88d680ff 0x18fa05dc5191251))) (q (q (w 0x1b842cb410f83ba 0x6f6550884c823f 0x2020eec12d0bf1 0x124c51e4081801a) (w 0x9e2ab802684e3 0x1fa118c0d10461 0x2a84478407f8416 0xaa628689228417)) (q (w 0x7ea165caa10ca9 0xef413b40018002 0x9de1aa8a8883f7 0xe3217bc6450f69) (w 0xc8c35a4335921e 0x2061bf80808647 0x276a13bc32504ed 0x6a44ab43258a2a)))))) (q (q (q (q (q (w 0x29444c288e10c06 0xf845058a508353 0xd7c19c81a886d3 0xf840d4c1bf06a6) (w 0x29d21c4c3250f52 0x9541058297054a 0xa9635b825b01b6 0x12fc35080c71295)) (q (w 0x145c17f841f054a 0xf840d4835f0052 0x20f407282948353 0x1c7c4ba8473059e) (w 0x25f4260860d1142 0x110c23d825b0a2e 0x1e243fa846c871b 0xc3c3ea85dd0982))) (q (q (w 0xa94350812705be 0x110c01f8229071a 0xa417f83e108f6 0x6fa0d4c1a90a2e) (w 0x6a401f83e10e06 0x6a6206834d0712 0x6fc0c3836906bd 0x9a2152c7a9064a)) (q (w 0x131c279852504e2 0x180c3cc854b0a92 0x1744ea434d94a2 0xc24157834c86bf) (w 0x1d54528860b0bce 0xfc1148093083e 0xa9416d86e107c2 0x1c7a1a6c0290352)))) (q (q (q (w 0x16ec4364389932a 0x1f3c260867508de 0x1154292810102a6 0x14541f083330396) (w 0x8a4049844308f6 0xb6c35d80cb01a2 0xe3608583088203 0x152c3ea86750bce)) (q (w 0x109420c835e877b 0x1304236834f03f2 0x3440658101077a 0x11ec28a82db0d76) (w 0x1d6411480930886 0xd3401f82290712 0x6a415282db0dc2 0x10e40df403f8052))) (q (q (w 0xfe0d4803f0052 0x295c402818114d9 0x13dc2798527103e 0x6a60c383688203) (w 0xb4227840d007d 0x150c29581de807f 0x1bb400b41bf8a7e 0x5e3ac801683bf)) (q (w 0x74249849704d5 0x18bc492801c84d7 0xf8419c8a510c0e 0x15c406e863a854b) (w 0xf84244826a869b 0x18ec007834c84d7 0xd34381876c869b 0x9a44ce87650ee2))))) (q (q (q (q (w 0x7424984970e02 0xd3601483e107ea 0x1bb44dc866d0c89 0xf8400e8499092e) (w 0xd3601f834d0052 0x5b410380ef0161 0xa94014405580aa 0x2c43b2801c8163)) (q (w 0xa413583ef00aa 0x2b1a01fc03f069a 0x8c01d40558852 0x22201dc03f0ee6) (w 0x2dc17c40b1807e 0x20ec10582970fe6 0x31c3b78ab70a32 0x96c35f83f90efa))) (q (q (w 0x29443018789040f 0xec01482ff07c2 0x2362135c03f0e0a 0x96c460827902e6) (w 0xb2446c894c84f3 0x1da4041864104f2 0xec35f855504d6 0x9ae058803f0e0a)) (q (w 0x144c05b81a3065d 0x1904154820b052e 0x29443b480830886 0x1dbc3dd86730a32) (w 0x81c381860f10a2 0x96c17f86bf07c2 0x1c14014826b0eee 0x20ea135c03f0076)))) (w 0xf5450984e9099e 0x11d422881770696 0x12c42aa84790886 0x4f3)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,93702598165064096694992915),(1,1769950938648330244),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,8264902506141302038580),(13,9150657044827889516646),(14,761166616981053505),(17,1116985623434682453),(18,130868728892618215167950853),(19,626470506403660189539518193826),(20,139094060081216),(22,9335173996571569872981),(24,9187550532977523703905),(28,30528513261094473547677716),(29,1139509667610402836),(31,1139547600761561108),(32,436884902009806879),(35,1612345298225651719),(39,74357498236005667501695111),(41,1107994922022486151),(42,1117016417612955807),(48,97018695380059739314716692),(56,869299743725289634),(63,74357461319992923332534415),(64,999912927468445831),(65,125906363785349),(66,7748152847442993139781359074918444),(67,495452590638293074),(68,16644833365),(73,62128246087728),(75,1992383480595245744132),(76,51509734935509093791522631834990166022),(78,1477219165248200709),(81,1139509673046237269),(85,3911092592480134275078),(86,136900472733736),(88,1139533856866213908),(90,959366236768223379),(93,8892375605650314944687),(106,136350113390724),(113,7896021713497137275014),(115,596757225156450573984707453089),(128,2182505630969378809178502709076338815295919301362651906054),(129,8781695141205171814550),(130,633901771608996330661636382802),(131,11806208975237974073365),(134,1117019159009091666),(135,37480832969660160073408558),(139,262463237744553761983627837444),(142,193520556302353),(143,1992383480595044417540),(145,67103426665348848495616135),(158,77380587377132908483698833),(162,1589797059492610056),(163,3210102801381992759303),(164,117661570228367),(176,463918595878543422),(178,1823994134176776196),(188,810742502202318980),(189,1026915284316102788),(190,1026919682631049348),(194,17613609726801645310645872814238875652),(199,13503521126143398363182),(200,10847144912193109417990),(202,8560320698774942154901),(210,609136625549358428175966994566),(212,31133566489239491094847508),(215,49185350819569433264028064466948358152),(219,591805161882311353947127013526),(221,633901773748872709502720655520),(222,9076622342513382047892),(223,9445872508948784201890),(229,32039855016569794759639046),(230,136901412257846),(231,1769972931565568044),(235,1026924081684324520),(236,102266259734690),(238,3579060207452061687830),(239,810740847498403892),(242,5192893603971370791764669741924511),(246,7221300467344781427904825706971156),(248,1008923427472842921),(250,732949363068065805943653335046),(252,391859901523591176),(253,62128246087688),(259,846827460579740585632155230290),(261,9076662876011016405140),(266,9445602259984048185489),(280,3800421137435886804999),(286,9335137967774550909013),(288,869296994543485073),(294,8855301951524280041616),(298,8523220015354494574742),(300,16912449621),(308,3984951637365402255380),(309,1139458540185239572),(312,279807395833728110513388732462),(313,2292187139941215097370564656316460),(315,262470492369517728868474404903),(316,626470506182461410584500281506),(326,8412674664949647474820),(328,104465886920854),(332,1153027620096893087),(340,210023566729366),(357,7084410011351044702356),(360,1000352269719158943043713048608),(364,1139548160853319905),(369,25636069407),(377,869299742987010207),(378,860288145685758111),(379,115456917283210309908570156),(385,7748761916058974861460329187278879),(387,34155954726159422702485535),(398,633901773564567400001813487778),(401,69288159468272187665677615170941239302),(402,139104932995303),(404,99515802632276),(405,887298196832829572),(406,896305396087570564),(408,124804368744580),(410,59152937974807478921969944492704645156),(413,626467786025566774630070681732),(415,1116979574845399063),(416,9445872482559229968543),(420,47834460512287),(421,116561924366468),(427,1040435980078080166),(428,8560158547195238596744),(432,117661570228358),(437,1153027619761283231),(438,72845455265533977341075592),(441,15053020595190753755202),(443,923326993851793540),(445,869295345141883041),(446,932334193106534532),(448,76473745654672370307825840),(449,986377388634980484),(450,119860593524899),(451,193520556679200),(454,1441187619047604257),(458,15034130528),(462,945892588104166460805685567520),(463,8855477612800871088297),(466,227062506512466),(467,227056735150159),(471,1661864000788758560),(479,1116950987543322664),(488,292766964819214368),(491,1139543212245295273),(502,981902380739747986),(509,1540278906819895303),(525,512560070679870683213390626860),(539,1044962114592628775),(540,463918594737496105),(544,954843394345042004),(558,9335174030110769184956),(561,140754467905597),(564,19647332235247982129479712),(568,1071984270166769830),(570,1085497268072390820),(578,5132024103121443089840328007811204),(589,1135039063399170220),(590,1139542110049312935),(591,138555311210682),(597,1603350193599430733),(598,13429788193594314162220),(599,508962289069236303),(607,616563055420211393316076634262),(613,1121500773102272671),(617,131957436039342),(662,9076816018191838306482),(663,140754200363191),(685,140754200354985),(693,3481897),(694,126033025614159698469126149),(695,1787965337157812228),(696,75264155630643656852258966),(697,124521868339641412000743429),(698,3318039),(699,1842008532686258180),(700,7748447747163028619411),(701,307042983687519092713074475057),(702,14499618272979467206722),(703,16710811732),(704,3800421130839018364969),(705,463918594066292758),(706,3449175),(707,14942340130748496445506),(708,3547445),(709,3449129),(712,3350799),(714,72846082535909922618753184),(716,3252503),(717,1080945831702069300),(718,3416349),(719,3514655),(720,30528587061578267458002966),(721,3219821),(722,3547423),(723,1071984270166614182),(725,3252519),(726,252559716987521837668862312452),(730,954863184950075446),(731,2064469),(732,29319402897473515364286495),(733,3547433),(734,1134987379439861884),(735,1783483730447679532),(736,1819512527466643500),(737,1842030525603495980),(739,11806208974137992675345),(743,255041945254946268964603609110),(745,3137847),(748,3547447),(749,963850593599782998),(755,3547457),(756,1008886589873487968),(759,4169428079251954999304),(760,3481929),(761,954862085438447668),(763,1040435979809554582),(765,14610298737421724516418),(767,15385039458423552778281),(768,1040457421293019305),(770,2150158273491163044394182490865668),(772,25692699239112873404039188),(774,1108016912255041711),(776,1107986125795221654),(780,6247244621162532862840330308976646),(785,3514721),(786,8412530547011919970441),(788,136354073264332),(790,3416421),(791,3481957),(793,75264155684703895750516870),(795,3449191),(796,3481959),(800,136351724003460),(801,1396163717401862163),(802,3129451),(804,14610325770565971460142),(805,15053047628335000698926),(809,3481969),(813,107605761626495690752827428),(814,8560329705973257527462),(815,1139516821281816738),(816,8560329705973257527465),(818,1085473625552068770),(819,14131746239366994255894),(820,227054990114838),(827,711647912471830561),(828,14648255073431129866244),(831,869298644079460514),(832,1153060605781254292),(833,1491011),(838,1040432130579153043),(839,1080943079768596521),(841,711649014467035166),(844,140754200363239),(855,1744982),(857,74357830281905344559308966),(861,391859900986613782),(862,8781695141208258961583),(866,1044961022799618212),(867,138552693194849),(879,74356280534697629862477956),(880,67),(884,1135012665723887680),(891,1441205211435089980),(897,62129319895122),(910,19647258416744840498020384),(911,508967237542461488),(914,77380587377132908953485472),(916,75564874335441879278280851),(919,136349240836228),(920,4169401057655331741718),(921,117112082432069),(927,981901280825409620),(934,981902380337037398),(954,68726859554903),(958,188023401275474),(959,1107989974220185750),(960,25636610110),(961,562997787881824287),(962,188022327517206),(963,25636266046),(964,3383639),(966,3383607),(968,188570405363734),(969,188022327238678),(970,11437373172956055117855),(972,3383679),(974,9150404802561926946901),(975,14094924821460748386366),(979,1157562001754161216),(980,139104932995301),(982,18611443550928946813736404135912677439),(983,106113677393950),(985,3137889),(987,549474892828344352),(988,9445602257236141539471),(990,2892097),(991,176478126473248),(992,29319402897474615681351712),(993,30527775260717240165933088),(995,1720563081526566934),(996,1153058409173934249),(997,7047444454062500708488),(998,3579028674007997480992),(999,210014908719159),(1000,1107986125593821331),(1001,2810177),(1002,495431697299800096),(1003,1441205211435073591),(1004,7674566190327676371077),(1005,135802303979668),(1006,869296994543542434),(1007,262466865186185465618499887131),(1009,136349441753140),(1010,1153060609002873020),(1011,262470492037476332793191841836),(1012,117110606307475),(1015,1720563079982923838),(1017,103366241173637),(1019,9445872479810987868322),(1020,3579028674008131698720),(1022,105015844151461),(1023,3416373),(1026,30528992889958886600376340),(1027,8781695141206178586793),(1030,954851638131720256),(1033,3383655),(1034,25636331582),(1037,1720563079982858262),(1038,2398346975800010735636),(1040,1855518784765788192),(1041,869298093920936096),(1042,1391638675888308232),(1043,1008928926440472731),(1044,554661822473859659052858130574),(1046,7121289985950399873183),(1047,67077793439831),(1048,3449161),(1049,436893148883714056),(1050,436893149017931784),(1051,1031427681043259565),(1052,76171182117838041390874820),(1053,1139514621721690274),(1055,623994323909329235074650570885),(1056,1387141674270367780),(1057,100617461989524),(1060,1396149973036736550),(1061,13134545706772720951337),(1064,3514711),(1065,3800484190580992409622),(1066,10920927384338698674214),(1067,127555161366691),(1069,188022327517254),(1070,210014908719135),(1072,1477242806694608904),(1075,7748142939086975578280643652861996),(1076,9445872501801958678696),(1077,103366375415972),(1079,1040433780048076967),(1080,1157561459784024129),(1081,1860034478551121942),(1083,1589832798251384880),(1087,103366375415941),(1088,99517749108884),(1090,9335097462319832473764),(1092,846825343151766333608108015703),(1094,14905446628855839596585),(1096,8560320698775009263749),(1097,524949447293595765234907906064),(1098,10920927384338228887560),(1099,3579060207452397240342),(1100,9224480046622218576019),(1101,105565935476894),(1102,1121523316177813670),(1104,131957435981998),(1105,227056064061478),(1107,11363649248705133223956),(1110,77380144655277888233537695),(1111,9076870067985174544455),(1112,1107986125592780823),(1113,1116998822943662096),(1115,9335137974922383736992),(1116,9076838520244908998831),(1117,237501021814816),(1118,9076843046387410083975),(1119,103366240837765),(1121,76472859994752709356159124),(1124,124806717800596),(1125,1477224662806372369),(1126,77380144655275140729553056),(1127,9076838516396282527879),(1128,9445818439364506919072),(1130,1107986125593690151),(1132,76473819180408546650243222),(1133,1040435979809603759),(1134,1040435979809628310),(1135,963870386419851397),(1138,9076816013242291151026),(1139,15975173135897138167840),(1142,1612345298226176038),(1145,1116971876787560489),(1146,77379554359460933129224351),(1147,9076870068535266418886),(1149,869295344537821334),(1151,8486322015906839584791),(1152,9076667379610442522774),(1153,140754468438203),(1154,13208332681418425950249),(1155,11437229051169969717255),(1157,9445602263833278414911),(1158,103366375415956),(1159,195720251220004),(1160,108210298300744259745538086),(1161,11437229051170506792998),(1162,1139516820879220884),(1163,119687567288490562035482690),(1164,25636069431),(1166,140754468946029),(1167,14094897806459651350560),(1168,108312969494662),(1171,262470492037476332793527459884),(1173,9445602263833748308143),(1174,1657386792662081584),(1175,16644735073),(1178,67962582246787854555916321520433102854),(1179,16913465441),(1181,19647332235249081641074710),(1182,495449289687171103),(1183,1040432131183337631),(1184,131957436063918),(1187,193520556310545),(1192,1040432131183132807),(1194,3800466176182147350536),(1196,1603411766250586180),(1197,9482747966750479745108),(1198,8412530547011919970436),(1199,1139548160047677613),(1200,1139548157296124077),(1201,136905304703060),(1202,120410819035284),(1203,8892375604550803300525),(1204,140754200436967),(1206,1121496924476006559),(1208,1153058410315260133),(1209,1121526065091354820),(1210,9187519006128649724039),(1211,1139547611433148645),(1212,188023401275414),(1213,104465886789671),(1214,1121527164602982497),(1215,140754200355045),(1216,4058747620859629322262),(1217,1139547611433148648),(1219,58337681405932862709162129),(1221,1603340847884836900),(1222,1396151622304178198),(1223,7859258834688257720454),(1224,188570606690326),(1227,1585329197751197713),(1228,1441205211435032629),(1229,9335137992517187010705),(1230,1139547611097129129),(1235,107603843818215887296282692),(1236,1031441426750275717),(1237,9445872513899807908013),(1238,1950094376806252576),(1239,30528992813381748808515604),(1240,1855516035382657044),(1243,11806353092076256960529),(1245,18740379571072435893780502),(1246,9335137996365948010660),(1247,70126147164364328817426564),(1249,1085494515534733448),(1251,22951944259),(1254,1040432131183288470),(1256,131957436039345),(1257,495449290693918752),(1258,262470492037476332790507159556),(1259,117110136520868),(1263,1040435979809603750),(1267,616563962926232836933973983382),(1268,463926292795146262),(1269,9335097462319832539309),(1271,193521630584849),(1273,436887648909533192),(1275,74357498236005668575559814),(1277,1950091627557437476),(1278,93089686470811945632407588),(1279,1153027620096835729),(1281,1153060609002537133),(1286,136902083264576),(1288,16711680064),(1291,1612349146651205719),(1292,1153060609002479789),(1293,1044935730206638215),(1295,1603343596529541197),(1296,11363649242107862130708),(1297,1044931881915957381),(1301,959382182505652357),(1302,1071983720276615337),(1303,117661570228361),(1304,2150158273491163044391432973639684),(1306,71335183677961894102401192),(1307,1540278906819895315),(1311,15089914069593136472110),(1312,227056064061502),(1313,176478529183806),(1314,11363464594523139940357),(1315,463918594066292767),(1316,130881457447797740938911782),(1318,1724926490199908374),(1319,11363649245956354228265),(1320,1531279404348096532),(1321,2150098845719447346883892655210500),(1322,10920927390935567114248),(1323,13134536697925339521029),(1324,14647106653327127003140),(1325,14610330274165867102252),(1326,1477236208484065350),(1327,1328620168083259436),(1328,1819512527936544812),(1329,68915450241121649203265684),(1330,74357498236005667501957255),(1331,193520556703775),(1332,119989097627488584571437060),(1335,17614319690372888063741565640026431525),(1336,123615875086332472095555588),(1340,761196308627357831),(1341,9076622342513583374484),(1346,59847953106111429574983815),(1347,14610330271413866733609),(1349,1387137825308483604),(1351,1085497268072390852),(1353,89467521238471766490513416),(1354,13577312604387119996969),(1356,1085493419445690537),(1360,12148039828),(1369,77380144857966264240701609),(1371,1040432131384664214),(1377,824251651481321574),(1380,9076622342513583448212),(1388,136350045839393),(1389,16913465429),(1390,136901278040116)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2675390,get4 s2675390 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2675390 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa963058a490c05 0xee41ed88cb0d21 0x7cc41d87f685f3 0x12842b785bf09da) (w 0x112c1348a5702ae 0x1cb43b984fb04ae 0xbe431785550d7e 0xce452886070be2)) (q (w 0xe3c25642578eee 0x5740128a55089a 0x16ec2d1800300ba 0x7f412b8288804b) (w 0x15341a884c1031e 0x1e64058803b10b6 0x9432387730202 0x190c301878907f6))) (q (q (w 0x18bc13582db0bb2 0xf84528860b0c0e 0xfc39680290672 0xefc13581a90a62) (w 0x72a012c03f0ee6 0xa9406583f10832 0x61c11881610b9e 0x9e436c876f06a6)) (q (w 0xfbc012876907ae 0xec35f877307c2 0x2c4014826b05b6 0x6ca012c03f0eee) (w 0x1614142885b06ca 0x19b433785bb0646 0x72c29287cf0cea 0x1aec06880cb07c2)))) (q (q (q (w 0xe34187403b85b6 0xec1f8860b0bce 0x24c16d877307c2 0xa413580250452) (w 0x941f08703007e 0x9601f8773077e 0x16ca01dc0610615 0x16843aa403f8bfe)) (q (w 0x1a84093808305be 0x37406d841f0bd2 0xbfc10580c701ae 0x940538029005a) (w 0x584055402d8a2e 0xc943ab823100c3 0xb6c3ac86e107c2 0x41c18740b18052))) (q (q (w 0x1e241fd80aa8203 0xf84080c1010bba 0x24c01487590dc2 0xb6c058875d0452) (w 0xb420f86cf0dfa 0xb604480250052 0xc3a058c2c103ad 0x1640a341078fa6)) (q (w 0x586206802c828f 0x6a612d80db14c5 0x28c3b483e10209 0x4160b08025014e) (w 0x1a442fa812f11cd 0x6ce21d899b05f2 0x1a441a7805f03f1 0x142411c820308ee))))) (q (q (q (q (w 0x12dc29d84ed0a02 0x1b6401680550866 0x6ca02ac4cf02c2 0x1b6402a899b11e6) (w 0x1c1416d87690672 0x29c016813b0352 0x20ec1558029004a 0x58435f80a3020a)) (q (w 0x154030876e80ab 0x6a438282db028e 0x1dcc05383e10276 0x1b6401480a30e5a) (w 0x1da4012802d0672 0x10fc3b7405582c2 0x140428c862d134e 0x1c141038a7b0c1e))) (q (q (w 0xb7c2d080c7019e 0xce402a86a9024e 0x1da435f80a707c2 0xa417f80250146) (w 0x51c055405582c2 0x6a2030c33907c2 0x41c10340ab8276 0x2ac354812705be)) (q (w 0xf8425780610e0a 0x1cb43b9802d014e 0xbfc01280a30ed2 0xa40b086d90452) (w 0x58402a80618eee 0x1542aa806080ab 0xb6202ac161005a 0x20c320888111b2)))) (q (q (q (w 0x2442030c6bf04b6 0x185c30985d90c72 0x1c1416d81870efa 0x9e43b7835300c2) (w 0x29c1f083ef047a 0x15436c86bf004a 0xb60b0802d0052 0x36c44082550219)) (q (w 0x402030c6bf04b6 0x24c030870505b6 0xb43bb82290146 0x9405383e10052) (w 0x58436c872d0ee6 0xc1c55b876e80c3 0x1904155883b024e 0x1c1412d808304f6))) (q (q (w 0xb43bb82290692 0x1afc01280a70052 0x18435480550db2 0x1752014c0a302c2) (w 0x2cc012402d8ca6 0x5a012c02903be 0xa40128267083e 0x8742e14017881a)) (q (w 0x8c0144025844a 0x28d200bc0170ee6 0x8e221847503ce 0x130414d82cf0a95) (w 0x31c23984710a1e 0x1e641fb83f9069e 0x762014c5190f12 0xe7a02ac83b1206)))))) (q (q (q (q (q (w 0xab408740618422 0x151448f87ac8147 0x19d41c386450f0e 0x2ae19384f50c4e) (w 0x7b2080c253021d 0x4160ad87ff0c5a 0x1a6201ec03d0321 0x10c2083c70b0aa6)) (q (w 0x14a444c410d90ee 0x53c0a682968277 0x53e1ce8430828f 0x9520b0c19f03b1) (w 0x2420a3c519028e 0x1f603e81210756 0x66c22d8ac313cd 0x18cc02886608323))) (q (q (w 0x7ac0be41b38906 0x156a0bec1c31446 0x169c44441c38aa6 0x151416784c108e2) (w 0x146401484f50f0e 0x1982014c7990f12 0x28b20e5c331065a 0xadc2e0406180c2)) (q (w 0xae42e041df855e 0x287c2fd41e78562 0x7b61fc867907c6 0x277a0fcc789074e) (w 0x130416784770a1e 0xff43e38787069e 0x14643c4879907f2 0x130445783f6840f)))) (q (q (q (w 0x1f1a10ec54b0f0e 0x56c32d4225886e 0x4400a832a8463 0x8f61a38343070a) (w 0xdc41b783370c09 0x19e41d0864884af 0xa42134c3fd0f8e 0x7fc3c3426b80a2)) (q (w 0x9a613487c707f2 0x26344c885d31035 0x1e64134427985b6 0xf8c1fc42698f12) (w 0x137c2548a5a850b 0x17ec54383c309c2 0x15bc0668678854b 0xb661f28a36855b))) (q (q (w 0xe1c2188417122d 0xc1e0af85be85f3 0xc8e17281811091 0xc9e1e482290f99) (w 0x19ea197c4090ebd 0x1a32116c229045a 0x226c126433181ae 0xd2603c808c849b)) (q (w 0x1cca1a6c0d1120d 0x41608285ff014e 0x39a1afc5c30c95 0x17da073c481048e) (w 0x12e40f2436980e2 0x79629f85430a56 0x79c05480af02c9 0xe16191834d06e3))))) (q (q (q (q (w 0x197a1c4c251149d 0x82618f83210412 0x214427986730a99 0x13041a983fd1302) (w 0xe3e1238318871b 0x9e35f80270a85 0x8a1cec139116d 0x2a2a011c4b108f2)) (q (w 0x191c00181cf015e 0x13d42a68201031e 0xff41fc83a30086 0x167c42886750232) (w 0x176407b80f90ffe 0x1e544dd85d10bae 0xe12882e7019e 0x1afc18c8a0300e1))) (q (q (w 0x116c09480030e0a 0x10e26a872d0ee6 0x21bc27584b102f9 0x291c38240f98902) (w 0x1c41898a02839f 0x17ac451817f0522 0x1a441e5805f06de 0x73c45b814101d2)) (q (w 0x73e36c86bf06a6 0x15ca100c37b0e49 0x1dc057833d00b6 0x16442bb806f02be) (w 0x3ec07b83730fbe 0x1bc1e08a5c80df 0x1da42588ab280ef 0xe343cf84c900ee)))) (q (q (q (w 0x1e240f987730e5a 0x19cc30986390be2 0x169408c811510a2 0x4a41a983fd0c2e) (w 0x1764147818d048e 0xb9c06783fd0c2e 0x197c100870504a2 0x1da203bc3530d7e)) (q (w 0x1d421087e500de 0x45408c818b031a 0x1e242ec85a5051e 0x33c34883fd0c2e) (w 0xb3c382814104a2 0x1dc1c780270642 0x1dcc39683530252 0x9e35481cf048e))) (q (q (w 0x22dc17780e90bed 0x3e436c80030e0a 0x197c33284cf0252 0x135413382c7057e) (w 0x1dbc35f87730e5a 0x1354094800280df 0x17da001c7730e5a 0x3a40218243062a)) (q (w 0x1afc0018705116e 0x1aa4013806f0ede 0x270c48182fc8007 0xe3c19080f101ce) (w 0x1bc00186d9048e 0x9c3b786a907ea 0x46c41381208007 0xc7a013c07b00fa))))))) (q (q (q (q (q (q (w 0xb1c15f82f30cca 0x79435f80030272 0xe00186bf0272 0xbf2021c0c10d01) (w 0xfda037c1d103a6 0x16243c48a4f09fa 0x27a203ac6310c56 0xa4c14a817f018e)) (q (w 0x1ee0c388ec80ef 0x112a073c0c104f5 0x6fa078c15d067a 0x22c447640f78cbe) (w 0xd4c3c4881307fa 0x3ee50c805481f3 0x45619d83750695 0x22da08cc2370cbd))) (q (q (w 0x7cc0ef418b8282 0x161c50c805505a2 0x10c41c383bb082e 0x77c16840558266) (w 0x73e10c830e837f 0x6a20dfc1bf05ae 0x21a20d4c0c1026e 0x199c40d41e5858a)) (q (w 0x80617380cf0f22 0x197a0e7c2dd039d 0x50418f424386d6 0x36c47d428f846a) (w 0x20bc27a870285a3 0xb760d189de85af 0x13842a482171215 0x150c29f84a10a42)))) (q (q (q (w 0x3041f943138792 0x8c4285891c862b 0x212082c62d020a 0x293c25284d904a6) (w 0x216110821b0462 0xab2118c0c11591 0x9d2156c6790192 0x261a19dc10b0212)) (q (w 0x18c079436b83a6 0x17419e886086df 0x271c16c8a7086f7 0x105c1b981f9071b) (w 0x271c1d3837b0842 0xe3e3cc86450f12 0x53e3cc8789029d 0xc421cfc5190461))) (q (q (w 0x63a1d0c2b7043e 0x1e1c0c7c54503fe 0xdac2fb41ff89ea 0x110c247436b85e2) (w 0x12840a9845708b2 0x232c27081b50666 0xa921d1c22b00be 0xdaa1dec2e3055a)) (q (w 0x95606d8255058e 0x29a20f6c35103d9 0x285c3b6436b8196 0xbac1ab43bf892a) (w 0x13d43be42eb86b2 0xd5e3cc878910ba 0xff21e1c3e5023d 0x155c38b41ed83da))))) (q (q (q (q (w 0xb5c38a43c58a9e 0xf5e16b877687ab 0x1c421edc3c50ede 0xf141ed855307aa) (w 0x28841b88a4e87ab 0x6240c184fd06e3 0x16243c488a30efa 0xf5a0c1c6310c56)) (q (w 0x1dbc37887170006 0xf5e1ea840b0ebe 0xf6e15a813308d1 0x102c36c84390edd) (w 0x1741e143e187ae 0x6d43be83fd008e 0x204c1ab8a410602 0x18ac03a85bb0f12))) (q (q (w 0x1d61a9815b0c62 0xb3c180c97b1145 0x29c453803b0b8a 0xf0e09982b507e6) (w 0x185c264857b1359 0xd4c1fb8087082e 0xf0a043c13305ae 0x1aa406d808707be)) (q (w 0xcdc37082b50082 0x1d4225898b0666 0x1bc4382843f02b6 0x1d7c3b486d90ede) (w 0xf5c1f0840b0a62 0x102c36c40878812 0x3e416788208787 0x141451540f980ee)))) (q (q (q (w 0x1fcc155813301f2 0x144eb892104b6 0x1c14146825b000e 0x1da402187170b02) (w 0x21c1e183530ebe 0x141407c40078816 0xdc155813307e6 0x30414689d704f6)) (q (w 0x1604382825b0ed2 0x21c2a7875f0db2 0x21e00383d506a6 0x21c003887107a9) (w 0xeec43340078816 0x1c205876e810f 0xf5616a87e6800f 0x10c2003c409000d))) (q (q (w 0x1bc20a2c05f028a 0xb6c1ed40038006 0x162408243d784a2 0xf6e313861d020b) (w 0xd541b1803f03e9 0x414307403f82b6 0x27ec05541058c2e 0xd9c01f41f589fa)) (q (w 0x16ac08281f507ee 0xf6c20b843105f2 0x1dcc39682b502b6 0x56c1eb84d508b6) (w 0x1c5c09987690de2 0xe36c80070006 0x1e6418584630f9d 0xb6c313861b0bce)))))) (q (q (q (q (q (w 0x219c1b38a54807f 0x1e243cc858b07ee 0x17842f380ab0776 0x105c21883870bba) (w 0x3ec0f9803f00aa 0x1dcc396813309aa 0x9a4410403f8d7e 0x1aa415580c705be)) (q (w 0x8c400c827b14f6 0x1afc39680c1051a 0x1c1402ac51904b6 0x10c38b8133007e) (w 0x135436c876908b6 0x9c2001c0070006 0xabc3298a95082e 0x4341938621098e))) (q (q (w 0x24c1e481330862 0x1da4396803f8452 0xcec21840438eee 0x1e643f740ab8792) (w 0xd3c055861b0f12 0x162442a817f08e2 0x1c7c260815b0b76 0x13cc2938334820b)) (q (w 0x18c433a8549102a 0x24c38f84c7020a 0xa3c32f410582b6 0x49409883130d22) (w 0x1afc32b86751176 0x7e2118c2cf0792 0xa43168705050e 0x5fc02e861d0c36)))) (q (q (q (w 0x162442a81b50156 0x56c08282310b76 0x4163b9872d0de2 0x1b6402181e50e2d) (w 0x21415589fe8463 0x16243168799074e 0x1cb4313861d0c36 0x8ac34882170ee6)) (q (w 0xc4c1218704810b 0x17c43178653071e 0x17142e486a90f32 0x21421880ab0252) (w 0x56c11586910282 0x1afc11886f1020a 0x1c5c3bb83c90ed2 0xc24886d90086))) (q (q (w 0x1502001c75f000e 0x263a021c17b03d6 0x14342888043000a 0x5c3f180e70502) (w 0x10e2b382c504ce 0x105c042c3bd0d51 0x1e243b9872d0272 0x22ca082c3a70f32)) (q (w 0x6be18b81af00be 0xb3c17888150109 0xda40e98105035e 0xdec32f81f9018e) (w 0xa44188653033e 0x18b43c48799074e 0x186c30f86210b76 0x1dcc39686270c3a))))) (q (q (q (q (w 0x95434840298d7e 0x10c409481310d52 0xa61e486bf0052 0x17242f8862f071d) (w 0x17641c240858b8a 0x2ac5278a210c4e 0xa43828251010a 0x1dcc396875f0ace)) (q (w 0x1da4378815b0eee 0x1b6400384910086 0xf2c0a240298006 0x297a021c135044e) (w 0xc4416a803d0566 0x56c18781b510aa 0xf62f381cf0b76 0xad4020809704e9))) (q (q (w 0x56c02e805904d2 0x21631385890c36 0xd4413b852505ed 0x20cc41a8895066e) (w 0x73c01e821f010a 0x1e6431385bb0bce 0x219a042c4310c36 0x11a2055c2f70a4a)) (q (w 0x87c4468a6104a6 0x17fc1b183f6820b 0xc4401e85df0c2e 0x105c0fa8587020a) (w 0x2141dd83c1056a 0x1cb422d82830266 0x1da40ad84d50ee6 0xf41eb8704807b)))) (q (q (q (w 0x1b643b4800702b6 0x1e640e780aa807b 0xcdc1a880858bce 0x55c055c6270c36) (w 0x10c2188833106a 0x20d2021c3cb00be 0x2ae21888330156 0x21631380850c35)) (q (w 0x4160e781df0615 0xe3435481a90e09 0x17743c48269055a 0x161c1b98a61020a) (w 0xf0404282f9082e 0x5740ab80ab0776 0x1b6409980430d22 0x10e39687730ed2))) (q (q (w 0x10c420b8219010d 0x188c0da8a55070e 0x17842f287990b16 0x412042c1330bba) (w 0xf0420b858714c2 0xe8409980ab0776 0x1dcc3968043010a 0x10e09986d90ed2)) (q (w 0xb7c382839f0d51 0x152042c6bf05b6 0xdac4c8405588b6 0x59415785bf05b2) (w 0x73c1d081050616 0xdac17c40878266 0x17742f282690c46 0x21402a8705010e)))))))) (q (q (q (q (q (q (q (w 0x116c021805d00b2 0x4cc36c87730e5a 0x1f2c3484007800e 0x1c37840438796) (w 0xa426a83c5007a 0xe205875f0006 0xa003c1330f85 0x16c2b640038812)) (q (w 0x58c19e80af00da 0x57c19b87e68053 0x13cc1388335088e 0x152c40a8549098e) (w 0x26bc27e8804807b 0x23da02ac15b0672 0xad4020405b899a 0x21e0c0818480db))) (q (q (w 0xd82055c1350861 0xa5c26683ff00a6 0x1992082c46f08e6 0x234445688f5057a) (w 0x5c3ce877a828b 0x1b8c00b86e482af 0x57e204874282bb 0x110c23b814d02c1)) (q (w 0x1d3400b873e82c3 0x6a600b8750830b 0x6a40d7c40d0e85 0x77e204840d080a) (w 0x1ca20fac2c705e5 0x1be20fcc52b057e 0xe8a113c6fb002e 0x27f442a4231879a)))) (q (q (q (w 0x56c31e85bb0b12 0x93c0bf86e311da 0xb3c26582910efe 0x28a121c0db0a2e) (w 0xcdc185830f039e 0x2904425898b0bba 0x14c4141815b00ea 0x1b8c30880fa8147)) (q (w 0x1ac406d82430146 0x14c44ad87410a2e 0x3a444940a38e72 0x81410783b90c4a) (w 0xbec0ee8329023a 0x1dc06380dd0c36 0x2c439b84bf06ae 0xbfc28b873b081a))) (q (q (w 0x2c639c825b0226 0x108c089c40d0e6d 0x2c60588745040b 0x29ea129c97d0e71) (w 0x233212ac0e901da 0x267405842778aba 0x1c2c21187450f52 0x15fc206873704ee)) (q (w 0x2c6358851704aa 0x108c3a2895b01f5 0x1d04058869d12da 0x1cdc12d873b05ae) (w 0x2c6358857f081a 0xa5c0de81a30651 0x1d1207dc25b01b6 0x1cdc19281bd8846))))) (q (q (q (q (w 0x9de0588255881a 0x1c2c03888b90cfd 0x9ec53d80c703ba 0x15fc12d86b11102) (w 0x145c05880fb0d3a 0x1cdc13b87410792 0x233c19440fb881a 0x96c05880fb01ca)) (q (w 0xf412940b18a2e 0xe9c2a582e30982 0x187430d862d0f32 0xc943a083c90862) (w 0x1cf438d84230e8a 0x2c4371803d8252 0x145c14a80fb859e 0x94e20687370afe))) (q (q (w 0x1c2c15a81330075 0x1cdc129869d1202 0xb3c05886e3081a 0xee0538517052a) (w 0x1a7438585530279 0x4c409481330d0e 0x2884371413d8d62 0x189c2c486cb0162)) (q (w 0x94e1e4813d0862 0x143c13bc47b08a9 0x1d14129895a851b 0x93c28b851f0846) (w 0x108c1298744851f 0x1ce4147847f0e82 0x10340c88737051a 0x31401a8033080e)))) (q (q (q (w 0x98c12780a70162 0x1a1a01dc0e50076 0x49409580f300ce 0xc0c17485be814f) (w 0x1e243cc82ad05c6 0x10c430e861b0c5a 0xf2439e871b014e 0x78418f40a78032)) (q (w 0x29c34e81390532 0x76c14881a30882 0x1a72053c6b106d2 0xb3c178803d807a) (w 0x56c01d8263014e 0x2c4371847b0e72 0x1cdc2bf84830d96 0xee23f8741081a))) (q (q (w 0xa5448082cf0079 0x2c437185170076 0xee20687370afe 0x1cda01ec9970d0d) (w 0x1a742bf840d01f6 0xf2053c03b01b6 0x81c130861b0482 0x6f201ec6b10526)) (q (w 0xc7c01e819f0376 0x36c074869d014e 0x15fc39b803b018e 0x11fc3a08517081a) (w 0x15fa01dc51d0e16 0x103439b871b007e 0x1b2c23d87390076 0xee23f87410906)))))) (q (q (q (q (q (w 0x37c39a80c70e61 0x6f201ec0db0d3a 0xf601d803d020e 0x67c2fb82110205) (w 0x4f4193403f83a2 0x41c05886e3056a 0x15c436584230e8a 0xec01e86b107ea)) (q (w 0x1d0201dc1130afe 0x44a01dc03b04aa 0x2c437182b50082 0x22da01ec0db0d3a) (w 0x1c2c102874501d2 0x27ca01ec6b1007a 0x62c092868700be 0x43a020c6b1116e))) (q (q (w 0x1c23481f705a6 0x212c4c5824f066e 0x56c15a818301f2 0x1ce439e871b025a) (w 0xd4c020870b12ee 0x145c2bf803b0e76 0x135420687370d96 0x1d144ce80b10dc6)) (q (w 0x6b428688d4800f 0x29e15583050a7a 0xc2452782190201 0x171419b84a1014e) (w 0x212c4c585dd0b62 0x90c05180751482 0xf414180070d3a 0x1c2c4bb873902b6)))) (q (q (q (w 0xec39d83530082 0x1cdc36585170afe 0x1b8c26a895b081a 0x108c3a2899d0162) (w 0x15fa003c40d0e6e 0xec39d803d85ae 0x72a003c0070e82 0x66c0e28a1b00d2)) (q (w 0x544239403b8662 0x842d64041829a 0x53400789f680eb 0x101c35f40a382a2) (w 0x2400780130bb6 0x29e203872e801f 0x1afa058c131128d 0x107435b40c58816))) (q (q (w 0x1ac400b86c1081a 0x3e35f800f018a 0x3160a8814b0d89 0x134a07cc3af1259) (w 0x3ee239846d041a 0xc82080c073011d 0x16f2083c31b0ffa 0x102c2208185084e)) (q (w 0xe0c1bb837d014e 0x176a087c72f001e 0x171a089c0d701ba 0x15744b8412b826a) (w 0x11420a8c517027b 0x8a407c41838966 0x13e02781a481f3 0x5720ddc44304ed))))) (q (q (q (q (w 0x57637983f50816 0x5760ae84070dc9 0xffc01f88a10205 0x6c4143854883c3) (w 0x7de20586f08363 0x17ca106ca4d0f01 0x2b74378815d03ee 0x197c18e415d8de2)) (q (w 0x15220fbc557046e 0x18c1a4418f831e 0x8de17389d28433 0x13243be8a590bf5) (w 0x90e16d89b68483 0x902127c21109a5 0xff419e83e3008e 0x18dc255844b0efa))) (q (q (w 0x19b4337862d0b0a 0x11e3ba8353087e 0xf8c120833d0139 0x285c1fe84ab008a) (w 0xd4c02388ed0efa 0x20c42c2866d0c5a 0xefc21f866f0c6e 0x19bc31b86e108b6)) (q (w 0x1af4108829a808f 0x243204ec519033e 0x28446e4241853e 0x237204fc09f0482) (w 0xa8c153890d0136 0x110c28c809f0a26 0x2dc13f409f84b6 0x7640b9845303de)))) (q (q (q (w 0x4c12d8443033e 0x26c14b40a1813e 0x90628c80a104b6 0x5cc22981ef04fd) (w 0x274070836083df 0xec412081ef03b2 0x27c050865d08de 0x110c28c800d0026)) (q (w 0xfb4472400d84b6 0x12d41bf827f03b2 0x5dc2298361032a 0xb040ec4013800a) (w 0xd140f7827f0936 0x4c22a8453032a 0x5340d1832d02ee 0x1464237846d0d7a))) (q (q (w 0x4e006825b0886 0x110c0b9819503dd 0x14c32e409f84b6 0x96c22185190346) (w 0x138c297872e80a7 0xcac07d84510143 0x1464029832d06fa 0x20c009800d0886)) (q (w 0x60c0084013801e 0xa9c28983e7047a 0x11ac1b080510536 0x2ec4b381d904b6) (w 0x146400980a30886 0x22441954053899a 0x5dc05040e188aa 0x14c23981a301c2))))))) (q (q (q (q (q (q (w 0x4c0518443001a 0x38449084510a32 0x110c02984730346 0x146400980a3001a) (w 0xcb40bb80e080a7 0x110c237846d0346 0x146400980a3001a 0x3840bb810e8143)) (q (w 0x14404e88a081c3 0x110c07081a30cba 0x4c051800d04b6 0x28402980a10a32) (w 0x2992029c4030027 0x126a04ec51906ba 0x114c00582c1099a 0xd4490834504fe))) (q (q (w 0x29a01ac4430656 0x14b401a845502ee 0x1040cf809f03b2 0x96c28c847308da) (w 0x4c04e8053001a 0x14dc24d40358886 0x764289819f0d66 0x9fc005852d07d6)) (q (w 0x11542298195068a 0x146404f832d02ee 0x274029800d04b6 0x4c01a835b0886) (w 0x52c06289be801b 0x110c029800d0012 0x20c3e886de8013 0x24007846704b6)))) (q (q (q (w 0x18340b040098a32 0x220415e867f001b 0x3c12d8519121a 0xdfc26940138012) (w 0x19fc41b4035893e 0x3744a8404180e2 0x20c087405384b6 0x1834020405380a6)) (q (w 0x11dc007825b05ba 0x2422185190346 0x2374308804080e3 0x32020c00f0a32) (w 0x1fcc15e867f0586 0x1c4020809b021e 0x3c12d85190026 0x35c10540098012))) (q (q (w 0x2602980090a32 0x2600480b700a5 0x3636580170d99 0x1d0a009c23d08a1) (w 0xe5c4b940418352 0x9843fe40538732 0x2e405f872e80e3 0xdd41bc842c8137)) (q (w 0x27e06c836e813b 0x5dc13d825f021d 0x37c08940a18502 0x29e09c8a788147) (w 0x16a062c2ed03f1 0x155c07b405b88f2 0x3de0a6820881c3 0x29ea089c49506bd))))) (q (q (q (q (w 0x15840a2414d9542 0x5864e38678828b 0x7b2082c5190209 0x243c1814183938e) (w 0x6a60d38230832b 0x7b6245855d0a3d 0x7be3a480170e71 0x1d820d6c9130359)) (q (w 0x1ebc0a180170f06 0x82605e828083f3 0x143c1308a9903b1 0x9061b080fa8463) (w 0x41201cc0390c11 0x78451741058336 0x169c33083590762 0x94e0cd850f04c2))) (q (q (w 0x8441b080511051 0x1fe45083b100fe 0x22b212ac3610349 0x102c3bd42618aba) (w 0xa1e09b809e84ef 0x1ca146c2590e89 0x9dc146428f8726 0xa660cd82ea84ef)) (q (w 0x65631687990329 0x53a14fc4f901e1 0x53e2ee85e50c46 0xa8e51788bd0349) (w 0x202153c3bb0861 0x22c1c983dd0756 0x20603c80630122 0x22e12f80b704f5)))) (q (q (q (w 0x8d43e5828f0121 0x75c332423583a2 0x75e12382c503ee 0x6042ec85bb0359) (w 0x6b6162815c8303 0xa3e221847912cd 0x82a156c4230d8d 0x1844ef42b38a0a)) (q (w 0x96c4eb40618336 0x3a4076814c857b 0xafe28b855d119a 0xb0616780470f01) (w 0x75e16281d70641 0x822162c0d7021d 0x1574269417182e2 0x114c1a1849a85a7))) (q (q (w 0x5e423d84430376 0x102c203822685bb 0xba4211870685d3 0x102c14641cd839a) (w 0x215c118810485d3 0x11ec05d87c909ce 0x9ac4ba40bb8886 0x108c17441058346)) (q (w 0x9ae2b2897e8463 0x22620c8c1b30321 0x7442218515006a 0xd600482dd03a6) (w 0xf720d9c49b1469 0x7840c841d1875a 0x11ec221819b0c02 0x134c0ba811483c3)))))) (q (q (q (q (q (w 0x36c0a3803f110a 0x1d3c114893d0d3e 0x1c0f0800d002e 0xc42608009080e) (w 0x734118847b0886 0xfe11887a90816 0x244ce802308b9 0x102c0a8870b0dd2)) (q (w 0x1592011c1cd007e 0x102c003897f002e 0xfc0e68a0d085e 0xd41be403f8046) (w 0x22841ba8975107e 0x3c23d844305a6 0xd8201ac97f0aa6 0x1344108889d020a))) (q (q (w 0xd62008035033e 0x18623d825300c1 0x5e41ba80050481 0x25cc0dd883903d6) (w 0x41623d84430a2a 0x25fc2a9841d05d1 0xfc0308035000e 0x11ec22180310046)) (q (w 0x109c39b4023839a 0x157c17f87a7007f 0x127c44c406192fe 0x6cc087837f03a6) (w 0xd0c1a381a306c2 0xd4082846f08da 0x11ec221851500c2 0x25fc2a981510012)))) (q (q (q (w 0xd4200803e806b 0x25fc2af82ff0f4e 0x1862068760806b 0x8c01a840d04d5) (w 0x5c3a34035839a 0xd4206840b000e 0xd60e68023080e 0x184205840d007d)) (q (w 0x8e01180350f52 0x8c51680bb03c1 0xffc0c84023839a 0xa4c148850f0cc2) (w 0xd6241819b0a2a 0x72c126802f0fb1 0x3ac06e8299038e 0xec19880db01d2))) (q (q (w 0xedc330850f139a 0x84412788a11282 0xd4241819b001e 0xbc046824c807f) (w 0x3ac36f8299038e 0xec19880db01d2 0xd428a819b001e 0xffc1b083b30752)) (q (w 0x40c2d380510906 0x120c0cd803f100e 0x1bf420585b4806b 0x1bea01dc0350e0e) (w 0x102c20386f9003a 0xec0e186f50e02 0x16da01ac40d006a 0x2544087403b802e))))) (q (q (q (q (w 0x96c05e80b70146 0x18620e8276807f 0xbbc46d40a3802e 0x5c00187408177) (w 0x416211875c8207 0x1d74205841d0e81 0xd40818779081a 0x101c3a741158046)) (q (w 0x2ec33f4115822a 0x1a05dc25b10fe 0xe20a3c0170006 0xce4059805509f2) (w 0x102c003403982b6 0xe60e6803900ab 0x1dac02ac41d00a9 0x8c01c8749028e))) (q (q (w 0xe620381cd006a 0x2ce36680030019 0x101c05984230db5 0xe601a80230072) (w 0x1b340a380550db5 0x2ec01f895c80ab 0x4b42dc40b384b6 0xaac06d83c90d3e)) (q (w 0x8a401f827b0416 0x96c28a80b30e1a 0x1c0a38060807f 0x3c02a840b007e) (w 0x8c203803902ba 0x8e08a81cd006a 0x1d8400b84070e8d 0x102c39b4035884e)))) (q (q (q (w 0x8c01ac40d006a 0xe601d87368047 0x25a4011403f8e8e 0x186211803480ab) (w 0x8c02a854f05d1 0xd541fe402380c2 0x102c102405581a2 0xd9419e82568167)) (q (w 0x1e1c13883f7088e 0x10f416c88151232 0x1e243cc88310e72 0x187c4be80310c5a) (w 0x131c262861d0c36 0x1a0c4e984310982 0xb6c1e4873d0506 0x1cdc2bf81330046))) (q (q (w 0x1d14192840d12c6 0xc624180b30816 0x103439b81c30379 0xc620580310e16) (w 0xfbc0e1828d084e 0x7401840b38062 0x2cc3a3870f0eb2 0x107c018401d881a)) (q (w 0x1a7200ec407003a 0xdc2018c0170006 0x17642c48181069a 0x56c12882830d06) (w 0xa9454380928167 0x15416c89190ade 0x185c32b867506f6 0x15614186830bea))))))))) (q (q (q (q (q (q (q (q (w 0x15405981e502b9 0xd400e8023082e 0x258c39c855312fe 0x1b2c2a9832512fe) (w 0x102c2bf87450e7a 0xd420f8a11003a 0x86202ac0350846 0x9ec0ae40bb826e)) (q (w 0x22740db86a2822b 0xa24145817f018e 0x17643cc854709ee 0x3e432b864d024a) (w 0xb6c17f8283125a 0xd4114893d0762 0x51e260802300aa 0x5460db81250fa9))) (q (q (w 0x49409b822d0fa9 0x15416d82ff036e 0xa0c221804f0982 0x11ec1d885150046) (w 0x8da0adc01d0da2 0xf240ad8695025a 0x154011801d028e 0x2212096c4c1006a)) (q (w 0x1a3c047810103d2 0x5443534147842e 0x1240028147127a 0x11ec44e804f034a) (w 0x1de436b87670886 0xedc1d883ad025a 0xa0c28a84c1099a 0xb6c030801d05fe)))) (q (q (q (w 0xdd401a80550046 0x101c20581ee825b 0x25f40adc76b02a3 0x4b601a8061025a) (w 0x1a1a0adc06102b5 0x1a742f380bb0486 0x25cc10086750722 0x1cd400684bb0a96)) (q (w 0x15416d8061051a 0x95401a897d0982 0x4b400e844308f6 0x14c28a80230506) (w 0x101c12a80110816 0x7401182830a2a 0x56c23d8443025a 0x3e404786768177))) (q (q (w 0x1d3c0ea82130246 0x134c12789d101f6 0x14c4b98391064a 0x61400684bb002e) (w 0x10b412a82a3051a 0x7421782830a2a 0x15401182db00c2 0x130423d8443025a)) (q (w 0xfbc01a815b12fa 0x19da029c4070176 0x51c3ea812500fe 0x27440e8804d0202) (w 0x25cc4f584b101f6 0xa34006834b090a 0x95415180050816 0x7421782830a2a))))) (q (q (q (q (w 0x15401182db00c2 0x110c029837906fe 0x56c4be84c108f6 0x29ba002c407006a) (w 0x13cc2708449078e 0x20543e7891904e2 0x13143cc862d0ca6 0x177c2f18495098e)) (q (w 0x1a0c18787d50bba 0x4cc16d82290506 0xd420f857e809b 0xc94026810280a7) (w 0x8c02a803500a6 0xa340068005088a 0x7403084070816 0x2340f18072800b))) (q (q (w 0x13144e9401d8122 0xd63f9815c8047 0x13618f81190635 0x102c365841d0db5) (w 0x18612f815c80ab 0x572039ca411041 0x9f40ae407f82ce 0x2ee161815c811b)) (q (w 0x572060c0c102b9 0xa040ae40f984fe 0x2de05b815c81f7 0x57205ec0bd02b9) (w 0x5ac0ae40c38186 0x40e12d815c8203 0x57208cc25d02b9 0x5cc0ae412382da)))) (q (q (q (w 0x51e0bb815c825b 0x5720adc2c902b9 0x210c0ae416790d6 0x5b645f815c82d7) (w 0x5720b9c88102b9 0x23240ae41759076 0x38e071815c82ef 0x5720bcc91502b9)) (q (w 0x12740ae4181921a 0x64610a815c830b 0x5720d2c57902b9 0x1f6c0ae40b5816a) (w 0x6de0f8815c8367 0x572041c08302b9 0x2adc0ae414d829a 0x6f6165815c8377))) (q (q (w 0x5720e1c8c302b9 0x39c0ae41cb8b2a 0x5f6133817c81cf 0x572042c08502b9) (w 0xc540ae4145828a 0x7463f4815c839b 0x572050c0a102b9 0x8240ae40098012)) (q (w 0x78615e815c83ab 0x5720ebc1d702b9 0x5c40ae41e38566 0x22e045815c82e3) (w 0x5720f2c2bf02b9 0x1439d415d851e 0x55c3a841e98e86 0x266170809883d7)))))) (q (q (q (q (q (w 0x1d2a0f7c40d0ea1 0xff20f8c1e9002e 0x1e643c48873044a 0x13040be84ea8413) (w 0x27a20bec98102fe 0x5c12c420b819e 0x22620280888423 0x1d4210ac4050ebd)) (q (w 0x132044c03b0112 0x10243a342198aae 0x1340fa88ac844b 0x107c3a3404d8aae) (w 0x7be3a8857f03de 0x1bdc0e783a107a9 0x4fc0a241f58266 0x5fc0c3801a827f))) (q (q (w 0x1e243cc87c68037 0x44400f8274828b 0x2aa00fc59d0ffe 0x24642e040ab8796) (w 0xf244e9411182ca 0x8c620386d8845b 0x3436c80550159 0x2072006c3c30462)) (q (w 0x25642a04055856a 0x1d42056c52109e6 0x1024020423192f2 0x90e08080fa8483) (w 0xa040c1370101 0x5c344424d80d6 0x724006424f8d0e 0x94e0d681148393)))) (q (q (q (w 0x45212ac4070ebd 0x48c00642578a1e 0x2ee05d81708247 0x7520b8c55703ad) (w 0x2243a14147828e 0x1ff2044c1ef0806 0x756190831b0232 0x1d0a0ebc403125d)) (q (w 0x108c13b4259883a 0x101c044425b835a 0xf4c314408983de 0x6860d0847684bb) (w 0x1cba12fc1ad126d 0x99e04f840f03a2 0x2ec133841f0fc5 0x4e4217824b105a))) (q (q (w 0x92e35f808907ea 0x6dc04f80a10005 0x158c00b80410fc6 0x10bc35f81910496) (w 0x97c04483f50272 0x7641018476802f 0x4b4260834f105a 0xc08688350ede)) (q (w 0x4c4115805f05ae 0x6dc08c83cf001a 0x13402082530eee 0x3ec1fa81390d7e) (w 0x22421782570366 0x11ca00bc0170d22 0x1243b7847709ca 0x152407980470096))))) (q (q (q (q (w 0xb3c06a872f0ed2 0x20b418b80bb025a 0x46408385630cca 0x4e435f81d101ce) (w 0x10bc12b81b301f6 0x5c3bd85230112 0x2241fa875f081e 0x11e2868114802f)) (q (w 0x224025c2d703d1 0xd3c0d081d8813f 0x225c09680a10982 0xf24001876f046e) (w 0x52c12b81b305ae 0x1aa43828129019e 0x27c0db840b0ebe 0x5e407d82530232))) (q (q (w 0xe13b80890422 0x84400189630eed 0xb5c3ab40038112 0x224211875f000a) (w 0x1d0a001c003020a 0x60404483f503d6 0xe0018409081a 0x43c3ee80610e51)) (q (w 0x90c05382f3105a 0x3ec0a5804700fe 0x109c3a1409f8006 0x52c0e182770143) (w 0x45408c81070abe 0x1024001813901f6 0x2ee0518754814f 0x128c20e898b0ead)))) (q (q (q (w 0x28c3ae41058c5a 0x1e1430780bb020a 0x41602587408177 0x5b407980c70175) (w 0x154c13b8153028e 0x4140028119020e 0x5c09c81150816 0x22407d80a70006)) (q (w 0x1a2c11585ee8177 0x15c20e875d0eae 0x43c06c828701e6 0x9dc20581050176) (w 0x29c00b80050aa6 0x45408c8061020e 0xc09c809f001a 0x5a001c0fb0112))) (q (q (w 0xc07d814b04c2 0xd4c10686fe802f 0x2414382406187fa 0x23fc1a9877d09f2) (w 0x19bc2c2863700c2 0x80437e40618f02 0x11e4359409f8d42 0xbf40bd882300c2)) (q (w 0x199418b82cf00de 0x39c0a6800d0232 0xfd420780eb036e 0x5c413b82570366) (w 0xac00b80030296 0x752053c08901f6 0x13a05dc1150aba 0x1bc030817b08f2))))))) (q (q (q (q (q (q (w 0x19940288317059e 0x3408c80e311be 0x103c0db80e70302 0x5c05d80a701e6) (w 0x2241fa817104ee 0x3ec0a582570366 0x108c04f40178006 0x40c04480170272)) (q (w 0x9dc2ab853e809f 0x11e0018047009e 0xfd402380e7081d 0x61c10540478112) (w 0x5440f88031044e 0xc6006800507ea 0xab440681f90df9 0x4f40f2840b0062))) (q (q (w 0x5c09c804703da 0x52c0d9808905fe 0x45200bc00301f6 0x50c2b081070232) (w 0xe07d8003002e 0x6b413b84090141 0x1cda00bc40d0006 0x5c213825b072a)) (q (w 0xe00181ad04ee 0x55a00bc2d70111 0x1f8c3bb813f0396 0x3c0018089081a) (w 0x5c200bc0170286 0xab4001800f01da 0x5c39b82d70b36 0xec00180c10112)))) (q (q (q (w 0x19400640178112 0x7a401d80888063 0xe00b80030182 0x109c00bc21100a5) (w 0x13e059863c808f 0x102c01ec03d03d1 0x13c03d4051808e 0x5f4105404f801a)) (q (w 0x122c123869d019e 0x1ce421f804f0682 0x1443a083530f52 0x1cf40f480070df2) (w 0x7bc17485530816 0x11c0078003080e 0x11e2058047040a 0x170a027c1c50019))) (q (q (w 0xc2c18882d5043e 0x26aa028c1cf147e 0x8b43bb40618972 0x103409386a880cb) (w 0x145c097869080df 0x40c0318049052e 0x2b6a024c06f01b6 0x103406087e30082)) (q (w 0x494202804901e6 0x1cba024c06f01b6 0x3cc20680bd016e 0x5cc166407b81b6) (w 0x1040d280fd0116 0x101420482ff0e5e 0x2a4a045c067081a 0x5ac0b9815305ea))))) (q (q (q (q (w 0x22c348409f8206 0x3bc0f1840d025e 0x1bc06d804900f6 0x12617f81250206) (w 0x1c0a988530d45 0x102c0b580830d4a 0x49c3548693000a 0x37406d80c701ca)) (q (w 0x1be06f81ef01ae 0x1bc3af85170299 0x95401f406f8092 0x4cc024806f0182) (w 0x12613280c4807f 0x8d2037c0050109 0x2bc00f407b841e 0x216245800c803f))) (q (q (w 0x32045c23b0019 0x1fc00640a7847e 0x2de117800c80ff 0x3205dc2450019) (w 0x121c00640bd848e 0x35e23e800c818b 0x3206cc4810019 0x8cc00640df8492)) (q (w 0x1ae035800c81c7 0x32034c0690019 0x64c00640e58202 0x3b60cb800c81d7) (w 0x32077c19d0019 0x5a400640fd8336 0x4160b7800c8203 0x32083c1b90019)))) (q (q (q (w 0x70400641158332 0x360e3800c824f 0x6a2096c1a702f5 0x102c397412f89aa) (w 0x4fe02c8a52827b 0xa420a1c10301cd 0x454087414781fa 0x1dcc002876c8297)) (q (w 0x225409f8854829b 0x44005810e827f 0x143c10e400b802a 0x31c1488297059e) (w 0x1e2428c80fd040e 0x3940f040118f32 0x110c0828890802b 0x1c4006410581ae))) (q (q (w 0x722038c291052e 0x102c01c40a7814e 0x37606e82c48073 0x260a01cc0390ebd) (w 0x1c40274151810a 0x12f4080845280e3 0xc4034810e8203 0x1fc0b3415784c6)) (q (w 0xe43a3415b82b6 0x96012837282cf 0x3203fc07f014d 0x29e06c80e301da) (w 0x62d580010add 0x132071c0bf021d 0x197a0b4c00f0272 0x14344b0416d81d6)))))) (q (q (q (q (q (w 0x86c496416f862e 0x8c1394171898e 0x13244e9417993a6 0x14342a0417b8776) (w 0x107c1fa857e82fb 0x1abc3a1418183ae 0x6462038214830f 0x2dc49541818302)) (q (w 0xa440b683188327 0x3c0ec416d801e 0x66600782f2832f 0x5d20cdc00f0cbd) (w 0x3c45b4175801e 0x68600782f4833b 0xe72070c00f01c1 0x3c0c541a5801e))) (q (q (w 0x69e00783688317 0x8620d4c00f03ed 0x3c02641ad801e 0x3e007809e809b) (w 0xb6191802d02e1 0x49c0cd803300f5 0x3dc0d6832101e6 0xce05e814100d6)) (q (w 0x1be203dc2bb0ef5 0xf140b64007800e 0x1d4439409f817a 0x131c137826d07ca) (w 0x5143c983f90e0a 0x186c2c487890022 0x225c21883550c4e 0x1d4439682d70ede)))) (q (q (q (w 0xc5a03ac3c90302 0x67c0a088b30336 0x16fc1038691053a 0x5542b78705025e) (w 0xb3c04c87690042 0x293c137826d07ca 0x1e4c1fc881b098e 0x1e640a288310ca6)) (q (w 0x17642dd85890f12 0x189c30d861f0c42 0x1dbc44b843106aa 0x1dec3b9872d05ae) (w 0x1d41e481810ea2 0x12408740218e2e 0x221407680ef032e 0x35c082844308e2))) (q (q (w 0x1da40b181828093 0x1d443b981530092 0x1d63bb81810082 0x11c406a810701e5) (w 0x4e406b81050092 0x8601087768093 0x94406b82091361 0x13e403a83348133)) (q (w 0xfe448c84c1098e 0x1e640a2862f050a 0x9bc2e285c90f12 0x1dbc39680990ed2) (w 0xd3c128877705ae 0x4240c0875106a2 0x42413740758ef6 0x1d41fe86170b12))))) (q (q (q (q (w 0x1d60c0875104a2 0x1d438280fd05a1 0x6043a882d70ede 0x4f203acad90eee) (w 0x12423880b901de 0x522024c10501ae 0x8204cc8290766 0x21a03ac71700ea)) (q (w 0x1e6443982d91232 0x5540ac89b10f12 0xe2c493408784a2 0x1740da88610442) (w 0xa1448c82a502c2 0x15ac2f886530516 0x17243c687890f32 0xd4404382750b8a))) (q (q (w 0x21c13a40d584a2 0x3541fe86170b12 0x1dcc0c087510212 0x1d401087770e5a) (w 0xc5c09888b280eb 0x1dbc0d381d3058e 0x1c1406d82f105ae 0x1dec38b875100ea)) (q (w 0x8409287770302 0x242010c02115b2 0xee403581410f72 0x47421880e10d22) (w 0x4a405e86690c36 0x27a03ac1690d52 0xb9c0d6870501d2 0x1aa41e28075059e)))) (q (q (q (w 0x6043a8871702d2 0x13ac26780e080eb 0x21e0d484b108f2 0x18c4134829f07f1) (w 0xe2405985c50c2e 0x160c3b780870ed2 0x1d4426a87730e5a 0x1e4c52240878302)) (q (w 0xd4c2c4878904d2 0x47444b86270c36 0x1aa409286910796 0x1c140d2819d0316) (w 0x1d4426a872d010e 0x841e280750302 0x8621187170ef6 0xc6c18f80b70335))) (q (q (w 0x46c2088012810f 0x14e410984d10242 0x482009c4430336 0xc5c4e883b7076a) (w 0x26402480870026 0x110c06b81010332 0xc1a009c1390082 0x1e6442080011232)) (q (w 0x186c2ec85890052 0xb5c4f786270c3a 0x9e03580268003 0x7cc01380010d21) (w 0x1dcc39683170336 0x3443bd842f018e 0x1d4406786a90272 0x129c2e040018302)))))))) (q (q (q (q (q (q (w 0x194c263816509c2 0x1874310810d0052 0x65c4f78131053a 0x2ec05b808b0d22) (w 0xf243b9872d042e 0x20404d80f2804f 0x131c088404980d6 0x186c4e980290f32)) (q (w 0x1a444f781310c3a 0xb3c0cc81db0092 0x1dcc39680270002 0x34406583c90082) (w 0x1aa400987690272 0x1ddc16b876f019e 0x10bc063877b0ea2 0x2b6421840018302))) (q (q (w 0x51c30d82f10027 0x1dbc00087050022 0x31c3bb83c905ae 0x1dba000c1810ea2) (w 0x186c16780111482 0x1a44382811d013e 0x5a43548033019e 0x1c5c3bd8001078a)) (q (w 0x6043a88021018e 0x15ac0d840018846 0x9d42e285c90f32 0xdac02e8159015e) (w 0x9e21084170bf6 0x24c2e281ab1081 0x2a2a014c3a703f6 0x5640578221104a)))) (q (q (q (w 0x149c1b585c100ba 0xa401385fb0b0e 0x1dcc3968421082e 0xb40c087510042) (w 0x4a013c7770002 0xa5433982f10c46 0x12f44af817d0552 0x5bc14a4013858e)) (q (w 0xb1c28c813905e2 0xf245334029834e 0x45a016c6a90eee 0x194c171837b02e2) (w 0x187c31087991062 0x324066802d0c36 0x4c3b480290d52 0x14641e487730e5a))) (q (q (w 0xb5c3b781a703b6 0x31c3bb81810ea2 0x1dec01387050027 0x108c00080210e2e) (w 0x4e40268936804f 0x6043a880cf0d52 0x1dbc03081a68053 0x186c3cc82a912aa)) (q (w 0x1a4402f83cb023a 0x6940c581250d52 0x1c5c3bd83c5033a 0xa43828423005b) (w 0x31c00080270e2e 0x60c087510042 0x10c42c383a70c35 0x42c0f38421082e))))) (q (q (q (q (w 0xb940bc40218792 0x840858421082e 0x1cb41e482b10572 0x1d443bb80010ee6) (w 0xcfc03a40278302 0x1c5c0c0875102d2 0x1dec15d80008053 0x10c2014c0270052)) (q (w 0x1dbc008861b0216 0x1d443bb83c905ae 0xf140c980e08067 0xcc15d87170ef6) (w 0x415580290e0a 0x13403d40298302 0x8043548139004e 0x6043a880010e2e))) (q (q (w 0x842638144804f 0xf2408584310c36 0x1c5c3b9872d0026 0x9c38280290002) (w 0x6043a8877b0eee 0x186a009c0010576 0xf2c058895504d2 0x494348801900be)) (q (w 0x6740c580c70c82 0x1c5c396877b005a 0x1c1400982bb09aa 0x1d440008029004e) (w 0x1efc4cc40018302 0x14944ea40138266 0x1edc0a783c1015e 0xad44cc801300aa)))) (q (q (q (w 0x34406582db0266 0x1dcc396801384f2 0x860c080010ea2 0x10c430d83270021) (w 0x1dbc1e48133056a 0x1c14000877705ae 0x460c087510042 0x1c2013ca430ded)) (q (w 0x36407e829702ae 0x2e407140298a32 0x2440798079005b 0x1a441dc813700d6) (w 0xc340558431042e 0xce52085dd0c36 0x3ca020c0db0601 0x1a4409b806b005a))) (q (q (w 0x454020861b0156 0x1dbc01982cf0522 0x1aa43a180db0052 0x4cc15a806d0146) (w 0x440c087510002 0x2552014c0210e0a 0x72016c05f0796 0x46c04e841104ba)) (q (w 0x2fc39780790242 0x1c7200ec1370172 0x47c2ba8159111a 0x62427e83e501a6) (w 0x1e2445182310efa 0x1b409980210ee6 0xa415a802705aa 0xce00081810ea2)))))) (q (q (q (q (w 0xe1c20b82a706e5 0x4cc2ee861b00a2 0x2ac3de812a8083 0x9bc05480d28093) (w 0xfdc1fc84f706aa 0x177c0ff818f0ffe 0x15f42cc81f50c8e 0xe1c17c8417054e)) (q (w 0x1e2403682b50266 0x1862026c0410f32 0x26a43b44051812e 0x1141fb889507be) (w 0x9a4028835500b2 0x73c2c485bb0032 0x1bdc167801d0f12 0x189c2f3870501b6))) (q (q (w 0x13540208033009a 0x1cb43b980210022 0xa415a80490d22 0x28c3a1806d0d52) (w 0x1d4421780010266 0x68c54240198302 0x8f409f8768808b 0x3d407f817f003e)) (q (w 0x98c05283f30536 0x114087809507d2 0x1d0c00e807d0032 0x18743b785190146) (w 0xc4410b82d50b76 0x1bdc16780990266 0xcc02686270bce 0x1dcc00884d50082)))) (q (q (q (w 0x8438280db0e5a 0xad40248691026e 0x1b435487510052 0x660c0842f0002) (w 0x16c11e813b021d 0x18c2588a8f0886 0x26400c824d00ce 0x189c2f386f7059e)) (q (w 0x1243488137009a 0x104019876f0a32 0x1aa43a1877b01b6 0xad403680a30846) (w 0x8438287730e5a 0x135421781810ea2 0x600080290022 0x57a008c1350059))) (q (w 0x1d7c0c087510076 0x11c38540018002 0x2e1ec800a8033 0x6200ec40b0001) (w 0x1a00cc0010816 0x6400e873d0026 0x40c081ef0dc2 0x27)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2031669),(1,1581108),(2,2040039),(3,136903425425462),(4,127008962437172),(5,1085487370991157393),(6,1044931881714384936),(7,732915817479932728776117788680),(8,3800466176181140791313),(9,6510247989),(10,959367334869762088),(11,16711123029),(13,74962182511230063470780455),(17,4169401053807980822560),(18,2292174755704676234238833057022001),(19,3800466176181140963388),(22,3800466176179530104849),(24,9195020328),(26,103366039478324),(28,15033172055),(29,712789),(30,136903425663060),(31,100609676443681),(33,614075992150516293606721724497),(37,116555816558676),(39,1044926384022028328),(41,2039894),(50,9150665984950156116000),(52,9195003944),(53,9731907624),(55,1040448616273535028),(57,3800421128090038009888),(59,74355948493304299130757207),(63,8892375573758436868136),(65,125906363392052),(66,136905372803112),(68,86),(70,97867541938228),(80,16644735101),(81,6510272597),(83,1085494515534463016),(85,193520556580881),(86,13135221294549273714756),(90,959351393092788276),(96,14295408692),(97,117107988668468),(98,132506789388328),(107,128108608659496),(108,132506789404712),(110,12282159236),(111,132503030603816),(114,90718635196456),(115,117110606282804),(117,100617059360808),(118,127005338427432),(120,1603336999258103813),(124,846774597487591476),(125,103365100077108),(126,127005875298344),(129,12282388532),(135,9798992004),(137,33854018585804027250196524),(138,100616522227752),(140,12550823988),(145,125905154768936),(150,1026915284114505769),(161,117110606323764),(165,824250550828695592),(166,876646),(167,1445708812538994720),(168,1139547611433148456),(173,1139511322648936488),(174,1085494519158644788),(179,15034138720),(181,100616321007668),(185,97868145918004),(186,139100905914420),(187,124805576818740),(189,463924093235216416),(192,215),(194,1139542110049198132),(195,16643702868),(200,1761376),(202,1032566818524301420236925861919),(203,12483674284),(208,105015642783903),(215,15101231188),(221,1040432130981806132),(222,7084410009701508612148),(223,122113314174702019078856736),(230,117112082825268),(232,117110606028852),(238,3579060207452061687830),(239,2072801),(240,117110270623796),(244,14227914836),(247,1753174),(261,3800484190578979160095),(264,8322211925),(274,117662039146582),(280,1540367426364694550),(288,139104865755350),(294,9335079439119793856599),(295,1139528367697166352),(300,136353669947489),(312,279807395833728110513388732462),(315,2064508),(323,87421107708039),(326,16913170556),(328,104465886920854),(339,193520556695584),(352,860256255217541207),(363,7584145495),(407,16644743264),(432,117661570228358),(438,72845455265533977341075592),(441,15053020595190753755202),(448,76473745654672370307825840),(451,193520556679200),(466,227062506512466),(488,292766964819214368),(525,512560070679870683213390626860),(540,463918594737496105),(568,1071984270166769830),(707,14942340130748496445506),(722,3547423),(723,1071984270166614182),(755,3547457),(785,3514721),(788,136354073264332),(790,3416421),(800,136351724003460),(809,3481969),(833,1491011),(880,67),(972,3383679),(980,139104932995301),(985,3137889),(987,549474892828344352),(992,29319402897474615681351712),(999,210014908719159),(1003,1441205211435073591),(1009,136349441753140),(1020,3579028674008131698720),(1034,25636331582),(1105,227056064061478),(1133,1040435979809603759),(1164,25636069431),(1175,16644735073),(1178,67962582246787854555916321520433102854),(1181,19647332235249081641074710),(1183,1040432131183337631),(1197,9482747966750479745108),(1202,120410819035284),(1216,4058747620859629322262),(1246,9335137996365948010660),(1257,495449290693918752),(1288,16711680064),(1304,2150158273491163044391432973639684),(1312,227056064061502),(1351,1085497268072390852)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2675390 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x1439d8439000d 0x4c2068166800b 0x7bc01d81810002 0x77c3a940018302) (w 0x105c15385868027 0x1d1a00cc133070e 0x102401c40138026 0x7e2048166803b)) (q (w 0x48c06281771379 0x3b42d340218002 0x274c3b784c101ae 0x4cc1e482d705b6) (w 0x1c14197800102ea 0x23407d840b0eee 0x304091802102d6 0x13d41d240218002))) (q (q (w 0x1edc26785dd0036 0xaac0ba87d707a2 0x6e000813305b6 0x105c15b82af0835) (w 0x1edc31481970842 0x150429085290a56 0x2a3c1a181330036 0x1b843b7847902ba)) (q (w 0x10e40a682db0962 0x3a00dc0010042 0x228c07985b100ae 0xa44354817f026e) (w 0x190401382cf05be 0x1dbc00886910106 0x50c15580010012 0x304205801b0e0a)))) (q (q (q (w 0x1fe2004c0010042 0xb5c3b7806f0266 0x843bb82290792 0x7bc20580010012) (w 0x284438b4009803e 0xc13b84030012 0x892004c4230002 0x72007c0090806)) (q (w 0x24bc004c00f0012 0x4cc00c81be801f 0x662f386230023 0x9dc00487a90e81) (w 0x5e211800f002e 0x3c00b80090079 0x5c0518052802f 0x8440f7400f801e))) (q (q (w 0x240d78736802f 0x40464009801e 0x7600080fa8037 0x40a00fc0010185) (w 0x408c40218002 0xa600087e2804f 0x5d2019c00102e5 0x40c240398002)) (q (w 0xd600080348077 0x6ea01ec0010169 0x40de40418002 0x11e000806e808b) (w 0x732024c00101cd 0x40e8404d8002 0x14e00080c080a3 0xa02ac00103c1))))) (q (q (q (q (w 0x407240038002 0xfe000803e80af 0x56a02cc0010285 0x403f405b8002) (w 0x17e00080f880bb 0x4a000c0010029 0x3c00482110322 0x3c2138008801f)) (q (w 0x23c1e9800a8013 0x14401a810e8017 0x7c02b801a801f 0x45401c800e8027) (w 0x16c0d0829101d6 0x1874008400f8042 0x107c0c340118bbe 0x1ecc48c40158ebe))) (q (q (w 0x15c00e401b8862 0x760288053021e 0x560f784070029 0x24d200fc0090ed1) (w 0x7f40c683730b4a 0x5ec1e586171302 0x77411883530416 0x1a0c1fa84170842)) (q (w 0x4cc3b9843f0506 0x1aa4067871705b6 0x7201ac01f002a 0x4dc143836d0072) (w 0x2ac1dc8691049a 0xd4520861b0862 0x14c38b813305b6 0x8443a18009002a)))) (q (q (q (w 0x1ddc211801504ee 0x65c0138048806b 0x364053805d0072 0x44c1cd8360804f) (w 0x3b4267822308e2 0x6c4e987c103e6 0x741e582ab0072 0x9c12680310d22)) (q (w 0x1dbc09982db01b2 0x5401a83f50e2e 0x84413b87430012 0x762118777002a) (w 0x1aa43b782df00e5 0xaac01c800f0082 0xfc000805901ba 0x84438b87430e0a))) (q (q (w 0x3e00e801504ee 0x9e07582c10521 0xa84148803d0295 0x3740138197008a) (w 0x14c00080590066 0x1c143b482590042 0x1a402740018012 0x36414b864100ae)) (q (w 0x43b780fd0a32 0x3c3bb87050042 0x102c000c01d002a 0x3401d853e801f) (w 0x37c03583b90702 0x2ac099824f0862 0x2142808a410c36 0x1d044ad815105b6)))))) (q (q (q (q (w 0x3c14681e90e16 0x541fa8001002e 0x342058006801b 0x5400083f5002e) (w 0x54c02f40018846 0x128402684490a22 0x13cc05685410666 0x53c51840078a42)) (q (w 0xaac185893b0842 0x13cc292800701e2 0x18b409982db09ee 0x6433940078022) (w 0x1dcc00387cf0cea 0x5410880290ed2 0x83c03b40078012 0x1344b285050016))) (q (q (w 0xb434882390042 0x2402c80390ed2 0x3a402181dc8017 0x10446d86a9018e) (w 0xac005876f127e 0xe40968037005e 0xfc02c80550066 0xa400387050042)) (q (w 0x1b8413b87770e2e 0x2400a82110002 0x108c00a82110e86 0x12004c40b000f) (w 0x2421183f5002e 0x284400a8001000e 0x92000c003000e 0x9c42708447066e)))) (q (q (q (w 0x194c3e7881509e6 0x186c310862d0f32 0x10c400d84c70c3a 0x4cc1e480650046) (w 0x426a801f0ee6 0x1c5c16d82830d06 0x10416b876e800b 0x9dc02c803901ba)) (q (w 0x1c1401080130002 0x177a003c015000a 0xc3435485dd032a 0xb5c3b78047127e) (w 0x154155803902a6 0x84370827700b2 0x1c114803f003e 0x1438280010e2e))) (q (q (w 0x541088743002a 0x12a002c40b0846 0x400280150146 0x541fa81670006) (w 0x2001c4090003 0x9040004005881a 0xc050400187ea 0x14044800104ee)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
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
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h14 h28 h36 h44 h46 h47 h52 h58 h59 h63 h64 h76 h92 h108 h122 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2675390 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1145 21),(R u108 Z2252 108),Z3680⟩,⟨Z344,(R (R Z1340 u92 92) u122 122),Z2680,Z3903⟩,⟨(R (R Z669 u69 69) u78 78),Z1608,(R u121 Z2935 121),Z4059⟩,⟨Z941,(R u101 Z1896 101),Z3333,Z941⟩⟩,⟨⟨(R u1 Z43 1),Z1195,(R u46 (R u14 Z2344 14) 46),Z3761⟩,⟨(R u65 Z447 65),(R u85 Z1481 85),Z2753,Z3972⟩,⟨Z775,(R Z1658 u92 92),Z3105,Z4084⟩,⟨Z981,(R u37 Z1970 37),Z3463,Z981⟩⟩,⟨⟨(R u1 Z99 1),Z1222,Z2511,Z3811⟩,⟨(R u76 Z501 76),Z1533,Z2806,Z4014⟩,⟨(R u76 Z820 76),Z1732,(R (R Z3209 u110 110) u122 122),Z4120⟩,⟨(R Z1036 u92 92),(R u36 Z2022 36),Z3524,(R Z1036 u92 92)⟩⟩,⟨⟨(R Z162 u12 12),(R u121 Z1274 121),(R (R Z2616 u52 52) u59 59),Z3866⟩,⟨Z554,(R u63 Z1566 63),(R (R Z2885 u52 52) u64 64),Z4036⟩,⟨Z902,(R Z1813 u100 100),Z3310,Z4139⟩,⟨(R u85 Z1104 85),(R u57 Z2067 57),Z3616,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1166 85),(R u108 (R u76 Z2262 76) 108),Z3713⟩,⟨Z377,(R (R Z1363 u28 28) u59 59),Z2688,Z3908⟩,⟨(R u46 (R u14 Z684 14) 46),(R (R Z1628 u28 28) u64 64),(R u121 Z2939 121),Z4065⟩,⟨Z946,(R u37 Z1908 37),Z3339,Z946⟩⟩,⟨⟨(R u65 Z63 65),Z1200,Z2412,Z3774⟩,⟨(R u14 Z465 14),Z1496,Z2769,(R Z3978 u60 60)⟩,⟨(R u14 Z781 14),(R u37 (R u1 Z1678 1) 37),(R u121 Z3137 121),Z4089⟩,⟨Z992,(R u101 Z1985 101),Z3500,Z992⟩⟩,⟨⟨(R u65 Z117 65),Z1227,(R (R Z2563 u52 52) u58 58),Z3821⟩,⟨Z525,Z1544,(R u63 Z2823 63),Z4020⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1759 u100 100),(R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64),Z4125⟩,⟨(R Z1041 u92 92),(R u36 Z2028 36),Z3568,(R Z1041 u92 92)⟩⟩,⟨⟨(R u76 Z181 76),Z1293,Z2636,Z3880⟩,⟨(R u108 (R u76 Z598 76) 108),(R u63 Z1573 63),Z2906,Z4042⟩,⟨Z922,(R u36 Z1831 36),Z3317,(R Z4145 u60 60)⟩,⟨(R u85 Z1108 85),(R u121 Z2100 121),Z3620,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1170 85),(R u101 Z2317 101),Z3719⟩,⟨Z404,(R Z1388 u92 92),(R Z2699 u100 100),(R Z3915 u60 60)⟩,⟨(R u14 Z692 14),(R (R Z1632 u28 28) u64 64),(R u121 Z2944 121),Z4072⟩,⟨Z962,(R u101 Z1932 101),Z3390,Z962⟩⟩,⟨⟨(R u65 Z68 65),Z1214,(R (R (R Z2460 u44 44) u47 47) u64 64),Z3783⟩,⟨(R u14 Z477 14),(R u14 Z1506 14),Z2790,Z3996⟩,⟨(R u14 Z792 14),(R u101 (R u65 Z1704 65) 101),Z3158,Z4099⟩,⟨(R (R Z1013 u28 28) u52 52),(R u101 Z1996 101),Z3508,(R (R Z1013 u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z129 65),(R u57 Z1239 57),(R Z2588 u122 122),Z3828⟩,⟨Z532,Z1554,Z2851,Z4026⟩,⟨(R u85 (R u65 Z875 65) 85),(R u36 Z1770 36),Z3302,(R Z4130 u60 60)⟩,⟨(R u85 Z1060 85),Z2045,Z3574,(R u85 Z1060 85)⟩⟩,⟨⟨(R (R Z297 u69 69) u78 78),(R (R Z1312 u28 28) u58 58),Z2643,Z3884⟩,⟨(R u108 (R u76 Z609 76) 108),Z1585,Z2911,(R Z4047 u60 60)⟩,⟨Z926,(R (R (R u36 Z1844 36) u44 44) u52 52),Z3322,Z4154⟩,⟨(R u85 Z1112 85),(R (R Z2141 u44 44) u58 58),Z3656,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨Z35,Z1187,(R u46 (R u14 Z2336 14) 46),Z3756⟩,⟨Z429,(R Z1392 u92 92),(R u37 (R u21 Z2720 21) 37),Z3965⟩,⟨(R Z749 u47 47),(R Z1654 u92 92),(R u121 Z3040 121),Z4077⟩,⟨Z970,(R u101 Z1941 101),Z3425,Z970⟩⟩,⟨⟨Z87,Z1218,(R u108 Z2480 108),Z3789⟩,⟨(R u76 Z489 76),(R u14 Z1517 14),Z2794,Z4004⟩,⟨(R u76 Z809 76),(R u36 Z1726 36),Z3199,Z4116⟩,⟨Z1018,Z2011,Z3514,Z1018⟩⟩,⟨⟨(R u36 Z151 36),(R u57 Z1251 57),(R Z2593 u122 122),Z3833⟩,⟨(R u76 Z543 76),Z1559,Z2863,(R Z4031 u60 60)⟩,⟨Z897,Z1785,Z3306,Z4135⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2053,Z3579,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z331,(R (R Z1336 u92 92) u122 122),Z2674,Z3899⟩,⟨(R u14 Z621 14),(R Z1601 u127 127),(R u57 Z2926 57),Z4054⟩,⟨Z930,(R u101 Z1891 101),Z3328,Z4163⟩,⟨(R u21 Z1133 21),(R (R (R Z2193 u44 44) u47 47) u59 59),Z3663,(R u21 Z1133 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1156 85),(R u108 (R u76 Z2253 76) 108),Z3707⟩,⟨Z346,Z1341,Z2682,Z3904⟩,⟨(R u46 (R u14 Z678 14) 46),Z1609,(R u121 Z2936 121),Z4061⟩,⟨Z943,(R u101 Z1898 101),Z3335,Z943⟩⟩,⟨⟨(R u1 Z45 1),Z1196,(R u46 (R u14 Z2345 14) 46),Z3762⟩,⟨(R u65 Z450 65),(R u85 Z1482 85),Z2764,Z3973⟩,⟨Z776,(R u37 (R u1 Z1666 1) 37),(R u63 (R u57 Z3106 57) 63),Z4085⟩,⟨Z982,(R u37 Z1971 37),Z3465,Z982⟩⟩,⟨⟨(R u1 Z101 1),Z1223,(R u121 Z2516 121),Z3816⟩,⟨Z505,Z1537,(R u63 Z2811 63),Z4017⟩,⟨(R u76 Z822 76),Z1755,(R (R Z3210 u110 110) u122 122),(R Z4121 u60 60)⟩,⟨(R Z1037 u92 92),(R u36 Z2023 36),Z3525,(R Z1037 u92 92)⟩⟩,⟨⟨(R u76 Z172 76),(R u121 Z1277 121),(R (R Z2618 u52 52) u59 59),Z3868⟩,⟨Z564,(R u63 Z1569 63),Z2887,Z4039⟩,⟨Z903,(R u36 Z1819 36),(R Z3311 u127 127),Z4141⟩,⟨(R u85 Z1105 85),(R u57 Z2076 57),Z3617,(R u85 Z1105 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1167 85),(R u108 (R u76 Z2265 76) 108),Z3715⟩,⟨Z400,(R (R Z1364 u28 28) u59 59),Z2691,Z3909⟩,⟨(R u46 (R u14 Z687 14) 46),(R (R Z1629 u28 28) u64 64),(R u121 Z2940 121),Z4068⟩,⟨Z954,(R u46 (R u37 Z1910 37) 46),Z3341,Z954⟩⟩,⟨⟨(R u65 Z64 65),Z1201,Z2417,Z3775⟩,⟨(R u14 Z466 14),Z1500,Z2770,Z3984⟩,⟨Z786,(R u101 (R u65 Z1692 65) 101),(R u121 Z3138 121),Z4095⟩,⟨Z1001,(R u101 Z1986 101),Z3501,Z1001⟩⟩,⟨⟨(R u65 Z118 65),Z1228,(R (R Z2565 u52 52) u58 58),Z3825⟩,⟨Z528,(R Z1547 u78 78),Z2829,Z4023⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1760 u100 100),(R (R u63 (R (R Z3236 u47 47) u59 59) 63) u64 64),Z4126⟩,⟨(R u21 Z1044 21),(R u36 Z2029 36),Z3569,(R u21 Z1044 21)⟩⟩,⟨⟨(R u76 Z184 76),Z1296,Z2639,Z3881⟩,⟨(R u108 (R u76 Z600 76) 108),Z1580,Z2907,Z4043⟩,⟨Z923,(R (R (R u36 Z1839 36) u44 44) u52 52),Z3318,Z4146⟩,⟨(R u85 Z1109 85),(R u121 Z2102 121),Z3652,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1171 85),(R u101 Z2320 101),Z3721⟩,⟨Z405,(R Z1389 u92 92),(R u37 (R u21 Z2710 21) 37),Z3962⟩,⟨Z724,Z1635,(R (R u121 Z2945 121) u122 122),Z4073⟩,⟨Z967,(R u101 Z1935 101),Z3399,Z967⟩⟩,⟨⟨(R u65 Z69 65),Z1215,(R u108 Z2466 108),Z3784⟩,⟨(R u14 Z478 14),Z1511,Z2791,Z3998⟩,⟨(R u14 Z793 14),Z1712,(R (R Z3180 u58 58) u64 64),Z4100⟩,⟨(R (R Z1014 u28 28) u52 52),(R u101 Z1997 101),Z3509,(R (R Z1014 u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z130 65),(R u57 Z1242 57),(R Z2589 u122 122),Z3829⟩,⟨(R Z533 u12 12),Z1556,(R Z2856 u127 127),Z4027⟩,⟨Z883,(R u36 Z1773 36),Z3303,Z4131⟩,⟨(R u85 Z1062 85),Z2047,Z3575,(R u85 Z1062 85)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R Z1313 u58 58),Z2644,Z3885⟩,⟨(R (R u76 Z612 76) u92 92),Z1587,(R u57 Z2923 57),Z4048⟩,⟨Z927,(R u37 (R Z1888 u5 5) 37),Z3325,(R Z4156 u60 60)⟩,⟨Z1129,(R (R Z2168 u110 110) u122 122),Z3658,Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1189,(R u46 Z2340 46),Z3758⟩,⟨(R u65 Z434 65),Z1393,(R u101 (R u85 Z2736 85) 101),Z3968⟩,⟨Z771,(R Z1655 u92 92),(R u108 Z3086 108),Z4081⟩,⟨Z971,Z1958,Z3428,Z971⟩⟩,⟨⟨(R u1 Z90 1),Z1219,(R Z2485 u110 110),Z3791⟩,⟨Z495,(R u14 Z1519 14),Z2796,Z4008⟩,⟨(R u76 Z810 76),(R u36 Z1727 36),(R (R Z3205 u110 110) u122 122),Z4117⟩,⟨Z1022,(R u36 Z2016 36),Z3515,Z1022⟩⟩,⟨⟨(R u36 Z154 36),(R u121 Z1265 121),Z2594,Z3835⟩,⟨(R u76 Z544 76),(R u63 Z1560 63),(R (R Z2880 u52 52) u64 64),Z4032⟩,⟨Z898,Z1808,Z3307,Z4136⟩,⟨Z1076,Z2057,Z3613,Z1076⟩⟩,⟨⟨Z334,(R (R Z1337 u92 92) u122 122),Z2675,Z3900⟩,⟨(R u14 Z622 14),(R Z1603 u127 127),(R u57 Z2927 57),Z4055⟩,⟨Z932,(R u101 Z1892 101),Z3329,(R Z4165 u60 60)⟩,⟨(R u21 Z1140 21),(R (R Z2194 u44 44) u59 59),Z3665,(R u21 Z1140 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1157 85),(R u108 (R u76 Z2256 76) 108),Z3708⟩,⟨(R Z349 u69 69),Z1355,Z2684,Z3905⟩,⟨(R u46 (R u14 Z681 14) 46),Z1620,(R u121 Z2937 121),(R Z4062 u60 60)⟩,⟨Z944,(R u101 (R Z1904 u69 69) 101),Z3337,Z944⟩⟩,⟨⟨Z61,Z1197,(R u46 (R u14 Z2347 14) 46),Z3763⟩,⟨Z455,(R u85 Z1487 85),Z2765,Z3974⟩,⟨Z777,(R u37 (R u1 Z1672 1) 37),(R u63 (R u57 Z3117 57) 63),Z4086⟩,⟨Z983,(R u37 Z1974 37),Z3467,Z983⟩⟩,⟨⟨(R u1 Z102 1),Z1225,Z2541,Z3817⟩,⟨(R Z510 u78 78),Z1539,(R u63 Z2814 63),Z4018⟩,⟨(R u21 (R u1 Z836 1) 21),Z1757,(R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64),Z4122⟩,⟨(R Z1039 u92 92),(R u36 Z2024 36),Z3563,(R Z1039 u92 92)⟩⟩,⟨⟨(R u76 Z175 76),(R u121 Z1280 121),(R (R Z2619 u52 52) u59 59),Z3873⟩,⟨(R u108 (R u76 Z595 76) 108),(R u63 Z1571 63),Z2890,Z4040⟩,⟨Z906,(R u36 Z1822 36),(R Z3314 u127 127),Z4142⟩,⟨(R u85 Z1106 85),(R u57 Z2080 57),Z3618,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1168 85),(R u108 (R u76 Z2268 76) 108),Z3716⟩,⟨Z401,(R (R Z1365 u28 28) u59 59),(R Z2694 u100 100),Z3910⟩,⟨(R u46 (R u14 Z690 14) 46),(R Z1630 u64 64),(R u121 Z2941 121),Z4069⟩,⟨Z956,(R u37 Z1911 37),Z3351,Z956⟩⟩,⟨⟨(R u65 Z66 65),Z1202,(R Z2429 u127 127),Z3776⟩,⟨Z469,Z1501,Z2777,Z3992⟩,⟨Z787,(R u101 (R u65 Z1698 65) 101),(R u121 Z3150 121),(R Z4097 u60 60)⟩,⟨(R (R Z1011 u28 28) u52 52),(R u101 Z1987 101),Z3505,(R (R Z1011 u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z127 65),Z1232,(R (R Z2567 u52 52) u58 58),Z3826⟩,⟨Z530,(R Z1550 u78 78),Z2838,Z4024⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1761 u100 100),(R u63 (R (R Z3237 u47 47) u59 59) 63),Z4128⟩,⟨(R u21 Z1046 21),(R u36 Z2030 36),Z3570,(R u21 Z1046 21)⟩⟩,⟨⟨(R u14 Z258 14),(R (R Z1310 u28 28) u58 58),Z2641,Z3882⟩,⟨(R u108 (R u76 Z604 76) 108),Z1582,Z2909,Z4044⟩,⟨Z924,(R (R (R u36 Z1842 36) u44 44) u52 52),Z3319,Z4148⟩,⟨(R u85 Z1110 85),Z2112,Z3653,(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1180,(R u46 Z2330 46),Z3722⟩,⟨Z406,(R Z1390 u92 92),(R u37 (R u21 Z2716 21) 37),Z3963⟩,⟨(R Z747 u47 47),Z1640,(R u121 Z3027 121),Z4075⟩,⟨Z968,(R u101 Z1937 101),Z3410,Z968⟩⟩,⟨⟨(R u65 Z70 65),Z1216,(R u108 Z2467 108),Z3786⟩,⟨Z479,(R u14 Z1512 14),Z2792,Z3999⟩,⟨Z797,(R u36 Z1723 36),Z3186,Z4114⟩,⟨(R (R Z1015 u28 28) u52 52),(R u101 Z1998 101),Z3510,(R (R Z1015 u28 28) u52 52)⟩⟩,⟨⟨Z139,(R u57 Z1245 57),(R Z2591 u122 122),Z3830⟩,⟨(R u76 Z539 76),(R u63 Z1557 63),Z2859,Z4028⟩,⟨Z894,(R u36 Z1774 36),Z3304,Z4133⟩,⟨(R u85 Z1066 85),Z2051,Z3577,(R u85 Z1066 85)⟩⟩,⟨⟨Z309,(R (R Z1314 u28 28) u58 58),Z2645,Z3886⟩,⟨Z618,Z1591,(R u57 Z2924 57),Z4050⟩,⟨Z928,(R u101 Z1889 101),Z3326,(R Z4157 u60 60)⟩,⟨(R u21 Z1130 21),Z2170,Z3660,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1191,(R u46 Z2341 46),Z3759⟩,⟨(R u65 Z437 65),Z1447,(R u101 (R u85 Z2742 85) 101),Z3970⟩,⟨Z772,Z1656,(R u108 Z3095 108),Z4082⟩,⟨Z972,(R u37 Z1959 37),Z3452,Z972⟩⟩,⟨⟨(R u1 Z91 1),Z1220,Z2488,Z3792⟩,⟨(R u76 Z499 76),Z1527,Z2797,(R Z4011 u60 60)⟩,⟨Z811,(R u36 Z1728 36),(R Z3206 u122 122),Z4118⟩,⟨Z1025,(R u36 Z2017 36),Z3519,Z1025⟩⟩,⟨⟨(R u36 Z157 36),(R u121 Z1268 121),Z2607,Z3854⟩,⟨(R u76 Z546 76),(R u63 Z1562 63),(R (R Z2881 u52 52) u64 64),Z4034⟩,⟨Z899,Z1811,Z3308,Z4137⟩,⟨(R u21 Z1080 21),(R Z2058 u100 100),Z3614,(R u21 Z1080 21)⟩⟩,⟨⟨Z335,(R (R Z1338 u92 92) u122 122),Z2677,Z3901⟩,⟨Z656,(R Z1605 u127 127),(R u57 Z2928 57),Z4056⟩,⟨Z934,(R u101 Z1894 101),Z3330,Z934⟩,⟨(R u21 Z1142 21),(R (R (R Z2195 u44 44) u47 47) u59 59),Z3668,(R u21 Z1142 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1159 85),(R u108 (R u76 Z2259 76) 108),Z3712⟩,⟨Z353,Z1358,Z2686,Z3907⟩,⟨(R u14 Z683 14),(R Z1627 u28 28),(R u121 Z2938 121),Z4063⟩,⟨Z945,(R u46 (R u37 Z1907 37) 46),Z3338,Z945⟩⟩,⟨⟨(R u65 Z62 65),Z1199,(R u46 (R u14 Z2348 14) 46),Z3764⟩,⟨Z459,(R u85 Z1488 85),Z2766,Z3977⟩,⟨(R u14 Z780 14),(R u37 (R u1 Z1677 1) 37),(R u63 (R u57 Z3118 57) 63),Z4087⟩,⟨Z989,(R Z1983 u47 47),Z3488,Z989⟩⟩,⟨⟨(R u1 Z103 1),Z1226,(R (R Z2562 u52 52) u58 58),Z3820⟩,⟨Z512,Z1541,(R u63 Z2815 63),Z4019⟩,⟨(R u21 (R u1 Z842 1) 21),Z1758,(R (R u63 (R Z3233 u59 59) 63) u64 64),Z4124⟩,⟨(R Z1040 u92 92),Z2025,Z3564,(R Z1040 u92 92)⟩⟩,⟨⟨(R u76 Z178 76),Z1288,Z2630,Z3875⟩,⟨(R u76 Z596 76),(R u63 Z1572 63),Z2894,Z4041⟩,⟨Z920,(R u36 Z1825 36),(R Z3315 u127 127),Z4144⟩,⟨(R u85 Z1107 85),(R u121 Z2096 121),Z3619,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1169 85),(R u108 (R Z2270 u100 100) 108),Z3718⟩,⟨Z402,(R Z1367 u59 59),(R Z2698 u100 100),Z3914⟩,⟨(R u46 (R u14 Z691 14) 46),(R (R Z1631 u28 28) u64 64),(R u121 Z2943 121),Z4070⟩,⟨Z959,(R u37 Z1915 37),Z3359,Z959⟩⟩,⟨⟨(R u65 Z67 65),Z1213,Z2435,Z3780⟩,⟨(R u14 Z476 14),(R u14 Z1503 14),Z2778,Z3995⟩,⟨(R u14 Z791 14),(R u101 (R u65 Z1703 65) 101),(R Z3155 u127 127),(R Z4098 u60 60)⟩,⟨(R Z1012 u52 52),(R u101 Z1995 101),Z3506,(R Z1012 u52 52)⟩⟩,⟨⟨(R u65 Z128 65),Z1235,Z2580,Z3827⟩,⟨Z531,Z1553,Z2839,Z4025⟩,⟨(R u85 (R u65 Z873 65) 85),Z1765,Z3301,Z4129⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2031,Z3572,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u14 Z264 14),(R (R Z1311 u28 28) u58 58),Z2642,Z3883⟩,⟨(R u108 (R u76 Z606 76) 108),Z1584,Z2910,Z4046⟩,⟨Z925,(R (R (R u36 Z1843 36) u44 44) u52 52),Z3321,(R Z4151 u60 60)⟩,⟨(R u85 Z1111 85),Z2117,Z3654,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1182,(R u46 (R u14 Z2333 14) 46),Z3724⟩,⟨(R u1 Z408 1),(R Z1391 u92 92),(R u37 (R u21 Z2719 21) 37),Z3964⟩,⟨(R Z748 u47 47),(R Z1653 u92 92),(R u121 Z3029 121),(R Z4076 u60 60)⟩,⟨Z969,(R u101 Z1938 101),Z3424,Z969⟩⟩,⟨⟨(R u65 Z71 65),Z1217,(R u108 Z2478 108),Z3787⟩,⟨(R u76 Z488 76),(R u14 Z1514 14),Z2793,Z4000⟩,⟨(R u76 Z808 76),(R u36 Z1724 36),Z3193,Z4115⟩,⟨Z1016,(R u101 Z2000 101),Z3512,Z1016⟩⟩,⟨⟨Z141,(R u57 Z1248 57),(R Z2592 u122 122),Z3832⟩,⟨(R u76 Z541 76),Z1558,Z2862,Z4030⟩,⟨Z896,Z1782,Z3305,Z4134⟩,⟨(R u85 Z1069 85),Z2052,Z3578,(R u85 Z1069 85)⟩⟩,⟨⟨(R Z323 u5 5),Z1331,Z2646,Z3897⟩,⟨(R u14 Z619 14),Z1596,(R u57 Z2925 57),Z4051⟩,⟨Z929,(R u101 Z1890 101),Z3327,(R Z4162 u60 60)⟩,⟨(R u21 Z1131 21),(R (R (R Z2191 u44 44) u47 47) u59 59),Z3661,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1193,(R u46 (R u14 Z2342 14) 46),Z3760⟩,⟨(R u65 Z441 65),(R u85 Z1475 85),(R u101 (R u85 Z2746 85) 101),Z3971⟩,⟨Z773,(R Z1657 u92 92),(R (R Z3100 u92 92) u122 122),Z4083⟩,⟨Z980,(R u37 Z1961 37),Z3460,Z980⟩⟩,⟨⟨(R u1 Z92 1),Z1221,(R u57 Z2490 57),Z3810⟩,⟨(R u76 Z500 76),Z1530,Z2803,(R Z4012 u60 60)⟩,⟨Z813,Z1729,(R (R Z3207 u110 110) u122 122),Z4119⟩,⟨Z1031,Z2019,Z3521,Z1031⟩⟩,⟨⟨(R u36 Z160 36),(R u121 Z1271 121),(R (R Z2615 u52 52) u59 59),Z3861⟩,⟨(R u76 Z548 76),(R u63 Z1563 63),(R (R Z2884 u52 52) u64 64),Z4035⟩,⟨Z901,(R Z1812 u100 100),Z3309,(R Z4138 u60 60)⟩,⟨(R u85 Z1103 85),Z2064,Z3615,(R u85 Z1103 85)⟩⟩,⟨⟨Z343,(R Z1339 u122 122),Z2678,Z3902⟩,⟨Z657,Z1606,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4058⟩,⟨Z936,(R u101 Z1895 101),Z3331,Z936⟩,⟨(R u21 Z1144 21),(R u108 Z2205 108),Z3670,(R u21 Z1144 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
