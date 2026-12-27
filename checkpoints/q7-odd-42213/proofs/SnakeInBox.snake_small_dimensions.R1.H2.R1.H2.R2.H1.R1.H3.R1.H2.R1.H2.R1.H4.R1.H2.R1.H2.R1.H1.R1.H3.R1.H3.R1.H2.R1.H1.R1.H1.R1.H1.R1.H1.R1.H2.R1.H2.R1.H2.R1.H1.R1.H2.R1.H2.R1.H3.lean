import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2610896 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139653010145376) (lf 57349) (lf 57349)) (lf 1450033) (lf 6107619411) (lf 16846119099)) (node (lf 112709673787525) (lf 105015642742935) (lf 53332555767885) (lf 3277079)) (node (lf 163848) (lf 1144019321196298414) (lf 8302034753247350751392) (lf 3252619)) (node (lf 8486285992611741450374) (lf 1794243) (lf 62129856897103) (lf 117659824472116))) (node (node (node (lf 1089541) (lf 138554572243056) (lf 1089541) (lf 1089541)) (lf 132503030849681) (lf 119311307415701) (lf 139104127525053)) (node (lf 1543675923) (lf 8254890043) (lf 139103322218701) (lf 3244331)) (node (lf 999903581619568790) (lf 1859779) (lf 60480052543558) (lf 136349106503696)) (node (lf 385069) (lf 15906611405) (lf 131407143362735) (lf 15772074038))) (node (node (lf 1105927) (lf 12282405043) (lf 118211661586583) (lf 140204578824415)) (node (lf 434197) (lf 8389107771) (lf 12913288357382577635406) (lf 3227973)) (node (lf 29140078370853) (lf 5839052807) (lf 2040049) (lf 15033172003)) (node (lf 4094042157) (lf 14027448463) (lf 17248952497) (lf 1925315))) (node (node (lf 2751537159) (lf 101716973625493) (lf 8255152219) (lf 1157564759124410608)) (node (lf 5838659591) (lf 1564735) (lf 17114587343) (lf 3277151)) (node (lf 56628540153895) (lf 43985163288584) (lf 68727060930605) (lf 11274838056)) (node (lf 7449485359) (lf 7583965201) (lf 2039929) (lf 138552693194836)))) (node (node (node (node (lf 548883) (lf 136354877866086) (lf 548883) (lf 548883)) (lf 7583703087) (lf 14295916691) (lf 68726792364093)) (node (lf 11745239183) (lf 855785096552431766) (lf 6510321741) (lf 3293467)) (node (lf 119859250946194) (lf 507964) (lf 9445746396616225063072) (lf 10939924496)) (node (lf 26940786647049) (lf 5436448837) (lf 69826438291535) (lf 15772057652))) (node (node (node (lf 4630585349) (lf 139654889193596) (lf 4630585349) (lf 4630585349)) (lf 132503030800529) (lf 972894631594852500) (lf 1139548160517701820)) (node (lf 10403094675) (lf 12685107355) (lf 1135030266232520908) (lf 3178801)) (node (lf 15100813457) (lf 5704818693) (lf 495452590436827174) (lf 12080021539)) (node (lf 1433773) (lf 5436465223) (lf 9372022478413690945710) (lf 139650191573046))) (node (node (lf 2617434119) (lf 12282388627) (lf 972895731106496662) (lf 1153061709118423230)) (node (lf 5704687637) (lf 499757) (lf 123710025162959) (lf 3293511)) (node (lf 10773132750418740527108) (lf 98531217821735768159698950) (lf 136355549855912) (lf 1925155)) (node (lf 7315234853) (lf 16040845519) (lf 1007667) (lf 16644595832))) (node (node (lf 2751537157) (lf 828761849185206420) (lf 14832853203) (lf 3162371)) (node (lf 10256777044238822162438) (lf 8523341879) (lf 6510329948) (lf 3228003)) (node (lf 88858040197222780681601030) (lf 647245) (lf 16980517101) (lf 123156577386536)) (node (lf 4228243471) (lf 123709085573265) (lf 2056315) (lf 14362173526)))) (node (node (node (node (lf 1335429) (lf 16108052592) (lf 1335429) (lf 1335429)) (lf 3288702993) (lf 1744981) (lf 68726725247036)) (node (lf 44533509398537) (lf 136901614297257) (lf 8389369941) (lf 3326245)) (node (lf 50579279872012) (lf 1597507) (lf 1941701) (lf 9664225296)) (node (lf 26391030824968) (lf 7315497029) (lf 110621361574202983892762670) (lf 139650057355316))) (node (node (lf 9463472261) (lf 1080961228892078224) (lf 52232641470535) (lf 69827243663423)) (node (lf 14161207443) (lf 12550824091) (lf 69825498701915) (lf 3227955)) (node (lf 319523) (lf 117111747289221) (lf 131407143526599) (lf 548899)) (node (lf 1433763) (lf 7449731143) (lf 62129856716849) (lf 14362894422))) (node (node (lf 13355786375) (lf 32988906012692) (lf 136903762043093) (lf 141304359002353)) (node (lf 117110136283283) (lf 8389107765) (lf 15101321423) (lf 3244363)) (node (lf 12148121765) (lf 127008023044231) (lf 876643) (lf 16107462768)) (node (lf 12685025453) (lf 7583965263) (lf 67076786634802) (lf 17047249022))) (node (node (lf 139273) (lf 34638307680295) (lf 9224371956933029675162) (lf 3252619)) (node (lf 12282159239) (lf 11732696719070832541742) (lf 123709890961617) (lf 3309933)) (node (lf 96218610196615) (lf 12175328519692063703106) (lf 139104396091565) (lf 131952670539816)) (node (lf 12819243183) (lf 132505178579089) (lf 8523833435) (lf 138552827412566)))) (node (node (node (node (lf 1597575) (lf 16913358972) (lf 1597575) (lf 1597575)) (lf 7583703057) (lf 46734747664404) (lf 139105067180221)) (node (lf 7674638256168252850316) (lf 136351858458792) (lf 139103322218715) (lf 3309863)) (node (lf 10805797007) (lf 811075) (lf 129757540286628) (lf 123154966773776)) (node (lf 101716168335497) (lf 15906513101) (lf 140203907735727) (lf 117659958689846))) (node (node (lf 11074183301) (lf 3557187603) (lf 47834259308566) (lf 69827176546366)) (node (lf 3556941843) (lf 4094124085) (lf 69825364451415) (lf 3277119)) (node (lf 1368227) (lf 1630279) (lf 2040039) (lf 14227767331)) (node (lf 1925307) (lf 4058707078566841466894) (lf 62129789599792) (lf 15436636262))) (node (node (lf 13355901063) (lf 101716973740181) (lf 136354476007638) (lf 141304358904033)) (node (lf 1237015) (lf 103916332548268) (lf 17114587355) (lf 3178833)) (node (lf 1368103) (lf 4765294601) (lf 1925347) (lf 17046683683)) (node (lf 15906218125) (lf 62128917192781) (lf 1859795) (lf 14227955796))) (node (node (lf 92368171745412) (lf 30239925518358) (lf 6510321755) (lf 3326211)) (node (lf 1543675913) (lf 12819292335) (lf 141302345474209) (lf 3244399)) (node (lf 100617059360903) (lf 1925325) (lf 139104127393965) (lf 100067638165556)) (node (lf 16040452263) (lf 1728595) (lf 16980599003) (lf 15772418144))))) (node (node (node (node (node (lf 155653) (lf 15435915366) (lf 155653) (lf 155653)) (lf 3288719401) (lf 5839151123) (lf 9372081034554964132026)) (node (lf 112711552868493) (lf 855785096552530086) (lf 68725987057749) (lf 3293463)) (node (lf 1269787) (lf 4228358193) (lf 9445746397716005191840) (lf 3187075)) (node (lf 1384489) (lf 1925339) (lf 62129856897071) (lf 123157382692916))) (node (node (node (lf 872488965) (lf 139654083887216) (lf 872488965) (lf 872488965)) (lf 97318390276241) (lf 121510330671253) (lf 1153060609606910172)) (node (lf 1812127763) (lf 4228341811) (lf 139103053717709) (lf 3260715)) (node (lf 999903581619568782) (lf 1613893) (lf 60480052543526) (lf 139647641436176)) (node (lf 483373) (lf 15906480269) (lf 140203773255855) (lf 131953610063926))) (node (node (lf 1543577607) (lf 12550840499) (lf 122609976533143) (lf 140203773386943)) (node (lf 696341) (lf 4094074925) (lf 123710025195735) (lf 3293509)) (node (lf 29139809902597) (lf 6912794631) (lf 1974441) (lf 15033720928)) (node (lf 7315267629) (lf 14966972615) (lf 9445818464107209818288) (lf 16107044931))) (node (node (lf 73735) (lf 103915996881045) (lf 6376087635) (lf 1157564759124410592)) (node (lf 5838921751) (lf 4228341815) (lf 1843297) (lf 3318163)) (node (lf 56627600613383) (lf 4698177544) (lf 62129722466349) (lf 13087604776)) (node (lf 4228243495) (lf 62128917192721) (lf 17249018073) (lf 139652204838996)))) (node (node (node (node (lf 9518817198302440767492) (lf 138553901154406) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3288703017) (lf 14698602707) (lf 68727664902236)) (node (lf 13892722831) (lf 855784546461073558) (lf 8389402717) (lf 3178789)) (node (lf 4093812749) (lf 4161241136) (lf 1859683) (lf 92368640737296)) (node (lf 26391030841380) (lf 6241787981) (lf 69826438291503) (lf 131953475846196))) (node (node (lf 2483200005) (lf 1080961229026328744) (lf 990909030104334484) (lf 1153060608667254972)) (node (lf 12013707411) (lf 16845873339) (lf 1135028616763703500) (lf 3211569)) (node (lf 15033704592) (lf 46734412128261) (lf 16040911047) (lf 12080930868)) (node (lf 1417379) (lf 6376005711) (lf 1974385) (lf 14227767363))) (node (node (lf 4764917767) (lf 6863008549520194945170) (lf 999917878962077846) (lf 1153061708313116862)) (node (lf 5704425477) (lf 8389107757) (lf 140202833862871) (lf 3342663)) (node (lf 99517413531813) (lf 127008023109831) (lf 1925227) (lf 1335403)) (node (lf 4094009357) (lf 16040714383) (lf 811091) (lf 16912449603))) (node (node (lf 73733) (lf 846776247694688404) (lf 16846135515) (lf 3187075)) (node (lf 12282159251) (lf 8523341871) (lf 6510329936) (lf 3342691)) (node (lf 88859811084653856798556166) (lf 630851) (lf 16175177933) (lf 126455112319016)) (node (lf 7449600047) (lf 132505178595473) (lf 8523849851) (lf 15772336214)))) (node (node (node (node (lf 1597573) (lf 16643981419) (lf 1597573) (lf 1597573)) (lf 7583703085) (lf 51132995510293) (lf 141304224768221)) (node (lf 360314359609655304) (lf 136901614280873) (lf 8389369933) (lf 3211559)) (node (lf 50581561622548) (lf 565315) (lf 1941669) (lf 13087408144)) (node (lf 11342766245) (lf 7315628109) (lf 140203907735783) (lf 12214362166))) (node (node (lf 10000343173) (lf 1466419) (lf 52232641372183) (lf 69827243532351)) (node (lf 7748434236364146507923) (lf 16845856923) (lf 53332690001999) (lf 3277107)) (node (lf 417827) (lf 13758931077) (lf 131407143297191) (lf 1597475)) (node (lf 1532079) (lf 5302181903) (lf 62129722499121) (lf 15033172035))) (node (node (lf 11208351879) (lf 29140413874196) (lf 136904298930391) (lf 141304359002337)) (node (lf 117110136283269) (lf 8389107757) (lf 17114603743) (lf 3260747)) (node (lf 11611185285) (lf 963883583311200390) (lf 1007723) (lf 16644333688)) (node (lf 12684992677) (lf 62128917192783) (lf 2056419) (lf 117661971955796))) (node (node (lf 335881) (lf 34638307581975) (lf 1810525) (lf 3260675)) (node (lf 14429642887) (lf 12819325111) (lf 141302345474265) (lf 3342701)) (node (lf 100616656707719) (lf 1695949) (lf 16980484301) (lf 136350717116456)) (node (lf 16040468655) (lf 132506252353681) (lf 8523833403) (lf 139652339056726)))) (node (node (node (node (lf 1335443) (lf 17046683755) (lf 1335443) (lf 1335443)) (lf 91882494582086001678942224) (lf 50583239688212) (lf 139105067049149)) (node (lf 7674638256168252850312) (lf 1531963) (lf 139103053766869) (lf 3326247)) (node (lf 12819112087) (lf 1614019) (lf 1892455) (lf 9664552976)) (node (lf 12416524455) (lf 14832738501) (lf 132507191861423) (lf 123157516910646))) (node (node (lf 13221666949) (lf 3959873587) (lf 51682885550102) (lf 69827176415294)) (node (lf 5704425491) (lf 499771) (lf 69825364418639) (lf 3326271)) (node (lf 1466531) (lf 5839118407) (lf 1892521) (lf 14228414548)) (node (lf 1053944579064430754) (lf 14027448519) (lf 62129655382064) (lf 876611))) (node (node (lf 13356032135) (lf 99517816152213) (lf 136354476007636) (lf 141304224751841)) (node (lf 3691175955) (lf 138551150198964) (lf 140202699579599) (lf 3293521)) (node (lf 30239724216359) (lf 5436399625) (lf 2056427) (lf 17046986878)) (node (lf 1433647) (lf 53331750395921) (lf 1859763) (lf 15772319828))) (node (node (lf 1155085) (lf 34088551759894) (lf 68725718605909) (lf 3350935)) (node (lf 180244) (lf 140200551833775) (lf 141302345441489) (lf 3285391)) (node (lf 127005875364007) (lf 1695939) (lf 9298240007368015970476) (lf 12080144436)) (node (lf 16040583343) (lf 5839167571) (lf 16980598971) (lf 131956428636256))))) (node (node (node (node (node (lf 155655) (lf 15772467302) (lf 155655) (lf 155655)) (lf 62125695688745) (lf 14430150867) (lf 2072701)) (node (lf 112161729912964) (lf 855785096552530070) (lf 6510321749) (lf 3244315)) (node (lf 1270064576834265106) (lf 4161241136) (lf 9445746397716005126304) (lf 3219847)) (node (lf 26940786663461) (lf 1053962173398220994) (lf 69826572574799) (lf 126455917625396))) (node (node (node (lf 1409359877) (lf 138555109113976) (lf 1409359877) (lf 1409359877)) (lf 132503030833321) (lf 990910679573217476) (lf 1153060609606910140)) (node (lf 5570224147) (lf 4228341787) (lf 9298167940976811344076) (lf 3309867)) (node (lf 999903581619536014) (lf 5704884293) (lf 56631426072614) (lf 11274616867)) (node (lf 876603) (lf 8707854109071898083468) (lf 8855513644349823500462) (lf 136351656640566))) (node (node (lf 2617319431) (lf 12148170899) (lf 999917878962176198) (lf 1153061709118554334)) (node (lf 3556941829) (lf 499765) (lf 140202833862875) (lf 3342661)) (node (lf 10773096719422698307588) (lf 56630687948871) (lf 2039977) (lf 15435874339)) (node (lf 4094009381) (lf 16040714439) (lf 1007715) (lf 16107724912))) (node (node (lf 2751537159) (lf 846777897163571364) (lf 8255168603) (lf 1157564758855909600)) (node (lf 47832446984211) (lf 8523341883) (lf 53332690051153) (lf 3342687)) (node (lf 56628540203047) (lf 5369282568) (lf 13429734148749316948012) (lf 116559507521576)) (node (lf 3154436111) (lf 101553901350691461298487312) (lf 17249018041) (lf 123159664394326)))) (node (node (node (node (lf 1106053) (lf 139653412798566) (lf 1106053) (lf 1106053)) (lf 26941055115281) (lf 14430134419) (lf 68727664902204)) (node (lf 1187857) (lf 101717107974313) (lf 68725718556749) (lf 3227941)) (node (lf 6241296397) (lf 507952) (lf 13060772241828601151522) (lf 98965710602256)) (node (lf 22542538801160) (lf 7315529805) (lf 110620845065368920025317422) (lf 136351522422836))) (node (node (lf 4630683653) (lf 1080961229026328720) (lf 990910679573102740) (lf 2089087)) (node (lf 14161191059) (lf 12819325083) (lf 1826911) (lf 3244337)) (node (lf 1335331) (lf 11953868503918561476612) (lf 16040911015) (lf 12214255651)) (node (lf 1532077) (lf 7449747535) (lf 62129856946257) (lf 14228676692))) (node (node (lf 4765048839) (lf 1482805) (lf 999917328870719638) (lf 1148555359906676926)) (node (lf 5704687637) (lf 1024061) (lf 15101321431) (lf 3162443)) (node (lf 99517145063557) (lf 118211393151111) (lf 893035) (lf 1925283)) (node (lf 7315365933) (lf 1712209) (lf 811059) (lf 16913031292))) (node (node (lf 2751537157) (lf 846777897163456660) (lf 16846151899) (lf 3195139)) (node (lf 14429642899) (lf 69823216705591) (lf 6510313552) (lf 3178861)) (node (lf 88859811120685952352403462) (lf 745549) (lf 16175177901) (lf 11275165736)) (node (lf 4058562945784431820814) (lf 132506252353741) (lf 8389615707) (lf 131955757547606)))) (node (node (node (node (lf 1204359) (lf 16644923512) (lf 1204359) (lf 1204359)) (lf 3288670225) (lf 50583239802948) (lf 141304224768189)) (node (lf 6493974569610265067656) (lf 101717040857256) (lf 105181121531399715726983244) (lf 3227943)) (node (lf 50581561622540) (lf 581699) (lf 1613989) (lf 116557896908816)) (node (lf 101716705222823) (lf 14027432133) (lf 132507192058063) (lf 13087719478))) (node (node (lf 10000375941) (lf 3691421747) (lf 51682885648454) (lf 69826438225983)) (node (lf 1220629) (lf 9224227824150620029082) (lf 69825498701911) (lf 3309875)) (node (lf 811043) (lf 14295801989) (lf 1071983720075411622) (lf 1335363)) (node (lf 1925295) (lf 7449862223) (lf 62129789829200) (lf 15033983072))) (node (node (lf 13355835527) (lf 32988905898004) (lf 136904298930389) (lf 141304358969585)) (node (lf 98966046916740) (lf 139100906021045) (lf 140202699612375) (lf 3293515)) (node (lf 12148056197) (lf 1035941177349128326) (lf 1941739) (lf 16912449571)) (node (lf 12684992653) (lf 6510223437) (lf 2056403) (lf 123159530176596))) (node (node (lf 92918464454791) (lf 34088551858214) (lf 53332555817045) (lf 3293443)) (node (lf 14429905047) (lf 140200551866551) (lf 141302345474257) (lf 3162479)) (node (lf 127005875314855) (lf 1679555) (lf 16980484269) (lf 138549740404776)) (node (lf 12819226791) (lf 1080987069898670284) (lf 8255135803) (lf 126458870415456)))) (node (node (node (node (lf 1597587) (lf 17047576702) (lf 1597587) (lf 1597587)) (lf 97318524493969) (lf 121510599237829) (lf 141304224653533)) (node (lf 7674638256168252833928) (lf 4228358203) (lf 123709890928845) (lf 3162411)) (node (lf 855771900466610318) (lf 1630403) (lf 56631493189671) (lf 15771762704)) (node (lf 12416589993) (lf 15906480325) (lf 140203773452495) (lf 126456051843126))) (node (node (lf 13221798021) (lf 3691405331) (lf 122610110881991) (lf 69826371108926)) (node (lf 5704425491) (lf 8389107771) (lf 12913153249393756520526) (lf 3350935)) (node (lf 1859747) (lf 6912860231) (lf 16175128745) (lf 14362001443)) (node (lf 1417261) (lf 14966989007) (lf 17248952559) (lf 1925187))) (node (node (lf 7305658333200028598407) (lf 103916265447589) (lf 1794139) (lf 141304224686305)) (node (lf 5838659603) (lf 138551150198956) (lf 14967038159) (lf 3277149)) (node (lf 56628003282983) (lf 5436383241) (lf 1941613) (lf 98967321215016)) (node (lf 3288719399) (lf 7584096337) (lf 1728691) (lf 131955623329876))) (node (node (lf 9887797121270329483268) (lf 105015777091735) (lf 6241869909) (lf 3178765)) (node (lf 1476558856) (lf 17114325175) (lf 141302345441441) (lf 3309935)) (node (lf 127005875298439) (lf 1794255) (lf 1957999) (lf 13087703092)) (node (lf 16040452239) (lf 6107603027) (lf 17114816731) (lf 136354475212896))))) (node (node (node (node (node (lf 548871) (lf 131956831289446) (lf 548871) (lf 548871)) (lf 3288719377) (lf 14698586323) (lf 68727732019261)) (node (lf 9731956871) (lf 828762948696850582) (lf 68725987057741) (lf 3277083)) (node (lf 14698373275) (lf 4161241136) (lf 9445746397715736690848) (lf 9663963152)) (node (lf 26940786663433) (lf 1679437) (lf 69826572574767) (lf 12080472116))) (node (node (node (lf 2483101701) (lf 139654620758136) (lf 2483101701) (lf 2483101701)) (lf 132503030833297) (lf 990910679573217428) (lf 1153060609606779068)) (node (lf 10134659219) (lf 12819341499) (lf 1008927827197329612) (lf 3326251)) (node (lf 999903581216882830) (lf 5167947781) (lf 60480052314150) (lf 11275624488)) (node (lf 10994736881380318609442) (lf 1695823) (lf 9372026984762365821102) (lf 138550679928886))) (node (node (lf 4764803079) (lf 12550856883) (lf 999917878962176150) (lf 1153061709118554302)) (node (lf 5704425477) (lf 8389107765) (lf 15101321435) (lf 3211591)) (node (lf 10773132748219717271556) (lf 56630687883271) (lf 16712081577) (lf 15436374118)) (node (lf 3020201997) (lf 13893165199) (lf 1007699) (lf 16643981379))) (node (node (lf 1140924421) (lf 846777897163571348) (lf 14967087323) (lf 1157563659344281824)) (node (lf 47832446984199) (lf 4228309039) (lf 53332622934096) (lf 3162467)) (node (lf 56628540137479) (lf 5369266184) (lf 13429788191944845393964) (lf 117659019165736)) (node (lf 7449468967) (lf 132506252353743) (lf 140754200232120) (lf 126458199326806)))) (node (node (node (node (lf 1204357) (lf 16107044971) (lf 1204357) (lf 1204357)) (lf 62125695672361) (lf 8043744303020015894674) (lf 68727664771132)) (node (lf 26939175837705) (lf 136901614297269) (lf 6241820749) (lf 3309861)) (node (lf 32987093827596) (lf 491568) (lf 1892579) (lf 100065222246416)) (node (lf 26391030841352) (lf 6241755205) (lf 110621361578709332567638062) (lf 138550545711156))) (node (node (lf 4630814725) (lf 1080961229026295952) (lf 1761367) (lf 69827243663455)) (node (lf 12013723795) (lf 16845889723) (lf 53332690034775) (lf 3195187)) (node (lf 303139) (lf 14295867589) (lf 15503777959) (lf 12215148598)) (node (lf 1925293) (lf 6375989319) (lf 62129856946225) (lf 14362001475))) (node (node (lf 11208302727) (lf 32988906012708) (lf 123709622509781) (lf 141304359002361)) (node (lf 46732801122309) (lf 68723570810925) (lf 140202833862863) (lf 3195211)) (node (lf 12148088997) (lf 127007486173319) (lf 909419) (lf 16107044899)) (node (lf 3984766962290204639244) (lf 6510223439) (lf 679987) (lf 17046683715))) (node (node (lf 2751602697) (lf 1499191) (lf 16846119067) (lf 3227907)) (node (lf 118209782145171) (lf 69823216672815) (lf 141302345490649) (lf 3244397)) (node (lf 100617059377319) (lf 647235) (lf 139104396091597) (lf 15771959336)) (node (lf 11879702695) (lf 123709085556881) (lf 8389615675) (lf 136353804124246)))) (node (node (node (node (lf 1335431) (lf 16912449643) (lf 1335431) (lf 1335431)) (lf 7583703081) (lf 50583239802900) (lf 139105067180253)) (node (lf 7674638247921714299016) (lf 136351858475176) (lf 123709890978005) (lf 3260711)) (node (lf 50581561573388) (lf 680003) (lf 15906414757) (lf 117657408552976)) (node (lf 11879653543) (lf 14832771277) (lf 140203907735759) (lf 116560447045686))) (node (node (lf 13221601413) (lf 3959857203) (lf 51682885648406) (lf 69827176546398)) (node (lf 172051) (lf 1548349) (lf 69825498701903) (lf 3211583)) (node (lf 1351843) (lf 954875284410613892) (lf 1974503) (lf 1597603)) (node (lf 1532067) (lf 7449731087) (lf 62129789829168) (lf 15435874371))) (node (node (lf 11208417415) (lf 103916265447603) (lf 136354006221012) (lf 141304358969569)) (node (lf 116558232961156) (lf 139100905971885) (lf 14967070935) (lf 3342667)) (node (lf 6641602578041397330052) (lf 5436399685) (lf 1958123) (lf 16912769148)) (node (lf 15906349229) (lf 7583965261) (lf 2056371) (lf 126458065109076))) (node (node (lf 92918464454789) (lf 34088551858198) (lf 68725987057755) (lf 3318163)) (node (lf 118209782145159) (lf 17114325179) (lf 123709890896033) (lf 3211631)) (node (lf 127004935774343) (lf 1794253) (lf 15906480301) (lf 139649252048936)) (node (lf 11745419407) (lf 1080978823360118928) (lf 17114833147) (lf 15033262176)))) (node (node (node (node (lf 873787397950718084) (lf 136355548954736) (lf 873787397950718084) (lf 873787397950718084)) (lf 132503030849705) (lf 121510599237781) (lf 141304224522429)) (node (lf 1204243) (lf 4094124083) (lf 139103322218709) (lf 3195179)) (node (lf 999887088542466190) (lf 1728707) (lf 61029808136231) (lf 131951059927056)) (node (lf 6789194545579406164104) (lf 13758931085) (lf 140203773452463) (lf 12214689846))) (node (node (lf 7231862348606289805445) (lf 92484965266054652776169490) (lf 119311441649815) (lf 141304358985919)) (node (lf 172037) (lf 68723570860085) (lf 12913288357932669026382) (lf 3178821)) (node (lf 1351717) (lf 6912925767) (lf 16711999657) (lf 14362632278)) (node (lf 3288703013) (lf 16040730831) (lf 16175194321) (lf 1597547))) (node (node (lf 1122313) (lf 103916265447573) (lf 6376104027) (lf 141303956250849)) (node (lf 3691175943) (lf 138551150149804) (lf 17114587351) (lf 3211615)) (node (lf 30239321546759) (lf 5369282628) (lf 68727060930637) (lf 100066832859176)) (node (lf 4228259887) (lf 6510223377) (lf 137454121795762) (lf 136353669906516))) (node (node (lf 95117487743109) (lf 101717107859607) (lf 8389369947) (lf 3244301)) (node (lf 180232) (lf 17114325167) (lf 9445746397716005191888) (lf 3342703)) (node (lf 6715398561535624495238) (lf 1925327) (lf 69826572574823) (lf 116560312827956)) (node (lf 8781505959783715618958) (lf 5704933395) (lf 17114816699) (lf 138553498501216))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x3ea415c33f0869 0x904142482d8192 0x20c62f5863a905f 0x1052419c3fb086d) (w 0x18ea41ac60b0b8e 0x32412848378b8e 0x111241dc2351073 0x173413c483d89b6)) (q (w 0xcfc21d483f8a4a 0x210e07180fa9083 0x1912422c57f0c71 0x15a431148478baa) (w 0x212e2e482769093 0x109a426c5cf086d 0x9da427c6230baa 0x17dc3114851846a))) (q (q (w 0x21561fd841690a7 0xb1442bc0c104a1 0x42242dc5cf10b3 0x1a5a42ec249048e) (w 0x193c42946978df6 0x1e343c7879110bf 0x1dd42b4885290c3 0x1b3a431c7710eee)) (q (w 0x17dc31348658e0a 0x17dc16b862690cf 0x137c22348698ca6 0x1e043bf8791080a) (w 0x21b617e828890d7 0x18da437c2fd0509 0x21ce21a88718b8e 0x21ba43ac5f70c49)))) (q (q (q (w 0xba431d48778482 0x5de0bb805c90f3 0x9d243dc65310cd 0x94a0f2c1e903ca) (w 0x157431441e9846a 0x18dc178487d88e6 0x18aa43fc5c9046e 0x19dc34148818ad2)) (q (w 0x1a9437186d48cef 0xa1a341c1a706e2 0xedc439488382e6 0xb8414243b38766) (w 0x21ce15b8626876f 0x1a9e0d3867b0d4d 0x99a442c2e10619 0x1f2400f48878482))) (q (q (w 0x15bc31547c98ea6 0x222e0b782889113 0x1062446c2f50375 0x17c431d488f87f6) (w 0x224e2ee82869123 0x13fa44ac5f908e1 0x173c20c48978942 0x1a9635281a69133)) (q (w 0x16a244dc49f10f5 0xa1c397489d878a 0x183a44fc1390276 0x85c18648a185a2) (w 0x183a452c2e91147 0xba418648a78bd6 0x22ae19784249153 0x1c52456c2e904e9))))) (q (q (q (q (w 0x8d412748af842a 0x22ce2e4860e9163 0x10d245ac5cf04a1 0xf7427548b7896a) (w 0x1bda45dc4b51173 0x163445ec37110ca 0x23062e48878917f 0xb1418748c3915a)) (q (w 0x231e11a8274918b 0x19ba464c5f70c89 0x2c35088cb8e02 0xb5416b81ba919b) (w 0x2c46586d0919f 0x217409348cb86e2 0x175c32648d1850a 0x2356170827491a7))) (q (q (w 0x9a246bc48b09d9 0xfec45b48d98482 0x237612181ba91b7 0x49408f82ad0601) (w 0xab633d8678823f 0x6ea33cc2450165 0x9a413382f303a6 0x177a33dc241105e)) (q (w 0x102c30088df848e 0x238e12381ba91c3 0x177a472c5eb0c15 0x33420b48e78bf2) (w 0x172413a48e9890a 0x23b610b830e91d7 0x13a2477c201061d 0x173c12948f18906)))) (q (q (q (w 0x13b2479c4170192 0xb1c18448f587ba 0x23e6256843a91ef 0x6ea47dc2c7061d) (w 0x85c0c748fd8bfe 0xd92480c07311ff 0x2416039890387ba 0x38c21d49078672)) (q (w 0x242e11a82789213 0x402486c5610c19 0x16bc306490f8182 0x244e06c80fe9223) (w 0x2a48ac3cd09d9 0x10e2337c6710cde 0x245e1fd867181c6 0x3ea48cc6a70dfd))) (q (q (w 0xe44305491b81b2 0x18e40f0830c923b 0x19ac3768564923f 0xa12490c3710d9a) (w 0x238e09c817b11c6 0x18e2491c24104c9 0x23340d3492585c2 0x249e0398364919b)) (q (w 0x942494c8f50ee1 0xb1c064892b8b92 0x24b63ae88a19142 0xb1c497c23504a1) (w 0x228624188a09263 0xf74499c48309d9 0x24de1ee835e926b 0x9d2350c6a1034d)))))) (q (q (q (q (q (w 0x171c30549398b9a 0x1cc1b1493b882e 0x1b463688370927b 0x105449fc5c70c1d) (w 0xf7403987709283 0x251601c82669287 0x251e24280c30835 0x94a4a4c1d304cd)) (q (w 0x30c080494b8192 0x248a4a7c073129b 0x15d43144951851e 0x1cc038870a92a7) (w 0x1be037810092ab 0x18ea4abc28f105d 0x120420a49598b92 0x19ac334800a92b7))) (q (q (w 0x19ae24284168cd3 0x3244aec48510a9 0x258624284e892bf 0x21524b1c0d90875) (w 0x30c20b49658192 0x25a625684e892cf 0x23f24b5c2cd0c21 0x37c07f48fd8ab6)) (q (w 0x25be05a80fa92db 0x19aa4b8c15112a1 0x17dc32349738186 0x20ee162883a92eb) (w 0xd4a4bbc2171189 0x24043f64353863a 0xaa40eb82d89203 0x1634172891892f3)))) (q (q (q (w 0x246631b863b03d6 0x4024bdc0c50201 0x11cc213497d80d6 0x1014223497f816a) (w 0x260e2d884ea9303 0x13a24c2c0e304f1 0x173c13c498788e6 0x262e07189898872)) (q (w 0x26360eb82ab05b9 0x19324c7c4b509d1 0x264e256899185fa 0x235a4cac8b304a1) (w 0xb1c128499787ba 0x22cc4cdc0c11333 0xb1c4cec48b1167 0x268611a899a933f))) (q (q (w 0xa124b1c33912c5 0x25c09549a38466 0x269e039890e934b 0x1dda4d4c3350855) (w 0x177a4d5c767096a 0x263a4d6c4090492 0xac42ef49af8916 0x85418742b18566)) (q (w 0x26c606c84388567 0x21961b888650dbd 0xbd432649b38982 0x4e40d985ff02fe) (w 0x26d610c830e85eb 0xb724dbc15504d1 0x103a4dcc1a90366 0x6b416f40b18162))))) (q (q (q (q (w 0x4fc12a42db85b6 0x26ee039818e85bf 0xc3a4dec0c9111d 0x5644dd49bf859a) (w 0x270e2ae85b69383 0xc3a4e2c0c31085 0x8d442b49c7856e 0x272e20284289393)) (q (w 0x273616884910c1d 0x3344e7c49110a9 0x1f0405885de93a3 0x2c62ad83830ab2) (w 0x274e21c85cb0a41 0xd924eac0c3139d 0x124420b49d787c2 0x276e044809a93b3))) (q (q (w 0x179a4eec57f0c6d 0x167c0dd49df88aa 0x248c15382dc93c3 0x132422249e38072) (w 0x9044a2895093cb 0x102c2618444928b 0x3bc206844893cf 0x27ae07787c893d3)) (q (w 0x1e2a4f6c4d30c91 0x16c14349ef8a82 0x12ac27f49f180b2 0x29c01c87c893e7) (w 0x27d612082671246 0x27de2c4858b0d05 0x6024fcc5cb0a49 0x1774449828503ea)))) (q (q (q (w 0x27f60b0852693f7 0x14824ffc57d0a4d 0x17ac31b4a018b8a 0xf9c26485069407) (w 0x281e19c8534940b 0x10e2504c17b0505 0x12444534a0b93f2 0x283e2278980941b)) (q (w 0x5fa508c55d0a31 0x5fe0fa828100ae 0x2062140c5690c49 0x15fc3eb4a138c4a) (w 0x15fc5014a158fba 0x28662878534942f 0x2a50dc3a30109 0x132c22542ad855a))) (q (q (w 0x287e0be8286943b 0x149a510c33f0871 0xbec4464a23867e 0x28960fc8282911b) (w 0x289e2fb82fb0c8e 0x90441781f5050d 0x28a62fd81bb03eb 0x28ae1f0857f0b71)) (q (w 0x111a4a4c94904d1 0x85c1854a2d8996 0x56417082888617 0x28c62bf85b6945f) (w 0x1c7a519c57d0c99 0x49251ac217042a 0x28de17c828903ee 0x19ea51cc88d105d))))))) (q (q (q (q (q (q (w 0xcfc1b1467b83ea 0x288e2bf8a229477 0x28f61208a27119d 0x28fe00a800d01ad) (w 0x109a520c0570505 0x17ac31c4a43893e 0x291e16687a6948b 0x192c324859911f9)) (q (w 0x292e166880a9493 0x188c526c5d30a31 0x6ec17b8648949f 0x4e40bf4a5191fa) (w 0x92e09d824a82ff 0x16a2301c55b0c05 0x155c2d245a98aae 0xd5618e83548b4b))) (q (q (w 0xcda207c31f081d 0x4e40c043378636 0x169e2ab85a68303 0x55a2bdc5550af5) (w 0x155c44e4157826e 0x186630c898c913b 0x15922b3c54d0acd 0x4c40b445658a9a)) (q (w 0x5b6098816c82d3 0x8fa0b5c13102d5 0xc4c196423f8266 0xd2618a8348865b) (w 0x16422c7c54f0b1d 0x153c2c645918a9e 0x14362a8850c8b1b 0x5220a2c12f0289)))) (q (q (q (w 0x4bc0a34149825e 0x25161478944828f 0x27da1d9c4bb0765 0x8d443f498d8a9e) (w 0x19d633a800a90ff 0x2a336c66d0015 0x1a740d3400b8ce6 0x1a7634f81a68ce7)) (q (w 0x8fa0d3c6a3034d 0x1acc11f469f8d62 0x1abe357823e8d47 0xdc211fc6b5047d) (w 0x1b3c1b846b18d9a 0x1ad636983708d67 0xdc2366c6d506e1 0x1ba428643718dae))) (q (q (w 0x1b4e375850c8d9f 0x1bd2286c6e70a19 0x1c0c33946d58e06 0x1ac638186b08ce7) (w 0x19b2286c7030a19 0x1c1434e466d8e0a 0x1abe38286ae8d3b 0x1a32359c7050d65)) (q (w 0x1c0434a468d8e02 0x1b0638086c08d2b 0x1b3a34fc7010d3d 0x1bec00546cf8e02) (w 0x69e37d81a68017 0x1a2235ac6fb0d69 0x1b8c36146898dc6 0x1b2637186c88d87))))) (q (q (q (q (w 0x19d236bc6e30db5 0x1b8c36646758dc6 0x1aee35e86ba8d9b 0x1a6a348c6bd0d21) (w 0x1f0400f469b8d7a 0xdee1bd801e8d7b 0x7a18fc31f003d 0x1ccc00f431b8636)) (q (w 0x1b8e3df801e8db7 0x7a188c311003d 0xc8400f431d863a 0xdd61ba801e8643) (w 0x7a1c0c381003d 0x1eb400f46e78ec6 0x1bae3e6801e8dd3 0x7a37ac7d1003d))) (q (q (w 0x1ec400f46fb8f8a 0x1c0e3ca801e8e03 0x7a382c7b9003d 0x1df400f47338f6a) (w 0x7e389801e8ec7 0xe1200ec01d0709 0x4c1c247138e6e 0x6600c83848027)) (q (w 0x1af21c2c74d0e25 0x4b436d46bd8e9a 0x1b8e3a586e28db7 0xc82188c7350621) (w 0x4d43694321827a 0x143609a850c8da7 0x1b9a367c1350d9d 0x1cec37446e78e4e)))) (q (q (q (w 0x1bae3ab86ea8dd3 0x1bea37ac75b0de9 0x1cfc38046fb8ea2 0x1c0e39787028e03) (w 0x1cca382c7470e09 0x1cac3b147138e86 0x7e384801e8e67 0x94a384c8e30511)) (q (w 0x284430847378b9a 0x8e411b88cc8e9b 0x95412881430ec7 0x6400e87c88efb) (w 0x189a3cac8150026 0xb7413347ad83ae 0x1ec62eb85ff1292 0x1e123dac88d0509))) (q (q (w 0xd0433747b9867e 0x1efe21b843b0806 0x1f063c5857f0f09 0x9a23e2c2190619) (w 0x1f4612087cd829a 0x10aa40ac3e709fd 0xe413248e38646 0xffc1fe88ca93ef)) (q (w 0x29561ee836694a7 0x94252bc4ad0899 0x11442f348999132 0x5740b188cc94b3) (w 0x296e2fb8648919b 0x224252ec0db0cdd 0xf641b848918962 0x175c3144a5f87a6)))))) (q (q (q (q (q (w 0x298e2ea844894c3 0x16ea532c0bf0201 0x63a43ec4ed10fa 0x1912533c0ff04e6) (w 0x16da534c57d095a 0x62a535c54d0a9e 0x1a02536c131025e 0x159a340c0e90016)) (q (w 0x9da537c6cd0de2 0x29ce06d8a71847a 0x11d453ac4b109d1 0x29e626f8a5a94ef) (w 0x189a53dc5cf04ed 0x11e453a4a7d8bf6 0x29fe1cf808494eb 0x189a540c1610a49))) (q (q (w 0x34c2134a838742 0x137426b8794950b 0x2a2605b8674950f 0x207400980190de9) (w 0x2a3623984169517 0x13b2547c55d0b69 0x20404e4a9187b2 0x15342a785b49527)) (q (w 0x297606f8a5c952b 0x3fa54bc07301fd 0x183440b4187830e 0x182a54cc54d0aa6) (w 0x8ec2e84a9b8aa6 0xb042f7860e953b 0x3b407987c88583 0x27ae07b89ea953f)))) (q (q (q (w 0x2a860ef81e10c71 0x2a8e18b83130829 0x2a960ef81e10c79 0xa5a553c0b50201) (w 0x2aa6136826b0482 0x77c0ee88eb1541 0x2aae33986a891d7 0x232236cc6b10db1)) (q (w 0xbf452d4aad8ca2 0x2ac63288a5a955f 0xa8c34fc69f0d41 0x155c0fc88ce9567) (w 0x17342924ab58272 0x3dc07786ea956f 0x77c0ee827a9573 0x2a6e2a68a9a9577))) (q (q (w 0x2af6098812f0319 0x2aa255fc1c10c21 0x12c2924ac1827e 0x1a406381009587) (w 0xebc1da8520958b 0x2b0e0248ac2958f 0x1b42356c66f0d59 0x2dc3374ac9879e)) (q (w 0x175c3134acb8da2 0x153c31b4acd84d6 0x17cc31d4acf8aa6 0x10142154ad185ca) (w 0x13ac1d6863695a7 0xb941844ad5896e 0x2b661e7836495af 0x40201ec03d0635))))) (q (q (q (q (w 0x1844b64adb80e6 0x2b7e015818c95bb 0x29605d80a5082d 0x2afa570c5650c15) (w 0xc8c5694abf8386 0x2b9606986ea95c7 0x18ea573c17d0515 0x4dc01e4ae985c2)) (q (w 0x2bae07a828a807b 0x12a2576c5f30c71 0x2322577c4290736 0x15c443a4af18b2e) (w 0x19444334af385ae 0xe241c6883495eb 0x2be637f858c95ef 0x1a9256bc2bd15ad))) (q (q (w 0xc3257dc2030416 0x643804afd85d6 0x2bfe3f5801d0026 0x192235cc6b905e1) (w 0x17dc3288af3111a 0x2c0e202844c9603 0x9da582c3fd0829 0x5840c648c19182)) (q (w 0x2c2619c844a960f 0x1892585c37d0951 0x7ec5284b0d8bf6 0x2bce5798a5b1192) (w 0x6ec46785710c49 0x2c461918362961f 0x2922589c48b09d1 0xb343074b1585fe)))) (q (q (q (w 0x1b3258cc48b162f 0x1b4258dc4b70962 0x130258ec4b70962 0x7454544c188be) (w 0x137c3f14a8b903a 0x10142288426963f 0x2c8e26f87ce9643 0x21d2592c0f510dd)) (q (w 0xeec1fa4b278c9e 0xf6e1ed84ec9653 0x2cae2ad86451039 0x2cb609d813704c9) (w 0x1132595c5571655 0x2cc606c8b2f8672 0x204400e80190df5 0x2cd6068831c9667))) (q (q (w 0x111259bc2cb061d 0xba44604b3989ba 0x2cee25684ea9183 0x9bc220889f13f5) (w 0x27de4fb8266967b 0x232459fc1fb0b49 0x2a0c5934b4194b6 0x2d0e23586029507)) (q (w 0x2c925a2c40d063d 0x128c4294b478482 0xbfc3234b498ade 0xbe45044b4b8b32) (w 0x25604380949413 0x9aa5a6c1610b21 0xebc27544238846 0x3fa5a7c3cf06be)))))))) (q (q (q (q (q (q (q (w 0xd6c07f4b5180c6 0x2a8e55187aa96a7 0xd225aac4df0c99 0x2d5e1b3835f00c6) (w 0x1bc25accac709d5 0x2aac10d4b5b8d86 0xb9c0b282749557 0x29740b3827896bb)) (q (w 0x2d7e35286a10cea 0x2d861d683a90a41 0xd740804b5996b2 0xc54189835e96c7) (w 0x26c018809896cb 0x846108830e96cf 0x11125b4c16f0505 0x15f42914b6b89aa))) (q (q (w 0x2dbe163860c96db 0x2dc629583c506a9 0x1641e1844306a5 0x18fc15786028887) (w 0x26c01880848c7f 0x36414440318132 0x2dd632d85e696e7 0x188a5bbc6570bcd)) (q (w 0x2dee2b48b798cba 0x6025bec49f0859 0x2dfe02d81f90a66 0xd525c0c3231421) (w 0x11245c1c4470786 0x160419e8520970b 0x2e262bf863c970f 0x5644fcc9f91055)))) (q (q (q (w 0x210417080d90512 0x145e28b842a9717 0x99c2eb85dd0c52 0x28960fd8a24971b) (w 0x2e3e07580f10dcd 0x11225c8c0d3136d 0x3443734b93880a 0x29044ab4b9581a6)) (q (w 0x28f43134a418482 0x6025cbc5f70c9e 0x5641444b9980ae 0x2e762c286369737) (w 0x1efc06e80e10559 0xee23dfc6d106e2 0xece2c2833b0766 0xd921dcc373094d))) (q (q (w 0x289447e4b9f867e 0x2e86446864b0c92 0x18aa5d1c1ef0301 0x3dc5c94ba5893e) (w 0x2ea60788286974f 0x2eae23b84af09d1 0xc3a5d6c48711e9 0x105a55fc2cb157e)) (q (w 0x9d2231c45f08c6 0x19c25d7c1310266 0x29125d8c317062a 0x10625d9c57d05c2) (w 0x2ed618983170192 0xc5c5dbc0c30831 0xb144e44bb98626 0x109401d84269393))))) (q (q (q (q (w 0x2ef606180fa9777 0x2ef25dfc2cd1419 0x30407d4bc181b2 0x2f1620c87aa9787) (w 0x18e25e3cbb10f5d 0xb3445349119222 0x2f2e2cc864a9793 0x1eba5e3c44f178d)) (q (w 0xc5449b4bcd8ce2 0xf345b24bcf8626 0x2f4e094850097a3 0x19745eac3f30a09) (w 0x2f662c9864497af 0x2f6e18b8315116d 0x2f7618b83150871 0x2f7e2cb84cf0c95))) (q (q (w 0x2f8600e80130621 0xb141284be387ce 0xd8a5f3c0cd17cb 0x2a025f4c313062a) (w 0x2f8a5f5c319062a 0x1cc5f44be387da 0x192a5f7c76117db 0x13843254bf189a6)) (q (w 0x2edc3d54bf38b2e 0xc4c18b844f17eb 0x1ebc266844717ef 0x2f3c3e14bf99762) (w 0x11cc2b7862297f7 0x2ffe5dc87aa97fb 0x30c600c0710201 0x111c1e184489807)))) (q (q (q (w 0x301e2288446980b 0x296a604c5450ec1 0xba41844c0b8c9e 0x109c1cd8428981b) (w 0x2bbe5778426981f 0x21e25f1c7bd17c5 0x304e3e78c118bd6 0x2f2260acbeb0ec1)) (q (w 0xba44224c1788e6 0x306e24e842c9833 0x141a60ec5390f6d 0x1642234c1f8252) (w 0x2fac60e4c21888a 0x3cc1a6844a97d7 0x10142288c20983b 0x12b46088b229847))) (q (q (w 0x309602b84489647 0x309e18b83150869 0x35260cc5eb1831 0x2df2006c00d002a) (w 0x3fa427c84f0a22 0x2cfc3244b7d80e2 0x38c13b4b3f8c8a 0x30ae07180fe9853)) (q (w 0x2f92616c4b51821 0x2c8c3e54be5846a 0x30be1a6844c9647 0x2fb43e185430ec1) (w 0x17546104c31979e 0x30d616683089867 0x115a61bc57f1489 0x188a5e3cbc717ee)))))) (q (q (q (q (q (w 0x2f1a5fbc56908e6 0x1ba5e3c7930bc2 0x2a9c213406f8186 0x1c45d887af080a) (w 0x1c463d581290e22 0x197432c8c130f95 0x304e2808509095a 0x304a5f1c01917c5)) (q (w 0x2ee43884bd197a2 0x1c465e3879317a2 0x14dc2a18c150f6d 0x1f3c2f489ec97a3) (w 0xc24453860f05c2 0x127c3e584f9059a 0x304e38884731546 0x2c325f0c01917c1))) (q (q (w 0x1ef45f14b0d8ad2 0x125c5514be387ce 0xe5c5f14c1588e6 0x1f2c5e487ce97c7) (w 0x30e6239865d0cb2 0x10d424f8b230f5d 0x11cc18b83151546 0x2f8c61c8507095a)) (q (w 0x1c445e38793182a 0x1ef45f047119826 0x2c8e0f885c29547 0x2f3244ac4c31129) (w 0x2ee43d58a43080a 0x1e4c5e38317062a 0x20f41a587b69773 0x229c2d687cf0a42)))) (q (q (q (w 0xb3418c83150c22 0x303c23984971546 0x2d945ff8405084e 0x2ee43e58bb10f5e) (w 0x1c443e18bc70f26 0x3ec06c8bf88e23 0xc5433887af080a 0x2d45e280b5062e)) (q (w 0x1e4c18983170e22 0x2a8e17483068e23 0x2ee61de83bf0c95 0x10945e2c5d50c45) (w 0x24325e3c3950732 0x2fac3c9490d8596 0x1f1c60487110f8e 0xba413b47118e22))) (q (q (w 0x2f860718235179b 0x16e25f1c4d3183d 0x15ea1f0c21907c2 0x102c610457b83ae) (w 0xc6418a852097d7 0x16e25ffc57f17f3 0x93414a4c09842e 0x305623984ec9827)) (q (w 0xa0260fc2e91869 0x1cc45554c39856e 0x19445794aab8f76 0x30ee15b830895e7) (w 0x1ecc5fd8bd10f25 0xd5422247118e22 0x2f465dc85c28f27 0x2fee20584d7088d))))) (q (q (q (q (w 0xc2261ec40b088d 0x22143264c3f858a 0x310e17e828a9883 0x19744404c458bba) (w 0x1744119828a988f 0xc6418b82e10c62 0x19443114c498e22 0x163a625c5f70ad2)) (q (w 0x127c2124c4d83ce 0x31463298852989f 0x5d41434c53893e 0x315e265864498ab) (w 0x5b2578c4cf15e1 0x138c22c4c598d2a 0x5d429287b698b7 0x1c4418c831502b2))) (q (q (w 0xa2c119885898bb 0x1a6262ecc5d0e22 0x1c40b483e50dae 0x2d941b18bff0b16) (w 0xdbc18a8bf90a4a 0xdac18c8313000e 0x1eda1b5c71104de 0xbf43e7836b0a76)) (q (w 0x316c5f6876118ba 0x10e406c85e10e22 0xdae3d78315062e 0x17a431789910f9d) (w 0x18be2be84ad0e22 0x2acc184829f0d3d 0x9bc00487bb0e62 0x3124178469f8e22)))) (q (q (q (w 0x1adc0b4820b061a 0x68c35186af0d2e 0x9bc00480070d3e 0x17440f381590e22) (w 0xc5429085250c5e 0x10d406c8319062e 0x1ebc18b83150872 0xa345f7400986d6)) (q (w 0xdac3bd8241050e 0x2fba178c0d90e22 0x1edc38882f102ea 0xc5c18a84390012) (w 0xa3413340098f5e 0x113c61887b285e3 0x53c46c40098012 0x245fa436b851a))) (q (q (w 0x310a004c313062e 0x14840ac857d11a6 0x213413c462f8a4a 0x4c00e86e88d3f) (w 0x2d12357c7db0032 0x1ade225844706a2 0x5de1a8808702ed 0x1b5e1c9845f06e1)) (q (w 0x1cc617682ef0d05 0x5a2469c0e31065 0x2ace290852503ce 0xf5c305838f06bd) (w 0x34433c4b458abe 0x102c44a46798812 0x22344ba48958932 0x38c426827696cb))))))) (q (q (q (q (q (q (w 0x75c15381ba909b 0x1e2a5f7c6270c46 0x20443a888cf0182 0x20440098b3297eb) (w 0xe4019819e9667 0x1d8e3b1825097f3 0x183a5b5c40b16d5 0x15dc28c4c31859e)) (q (w 0x2ccc0a983331893 0x316e3a885fd11fa 0x169262ec1c90c21 0x93a0fec1fd0796) (w 0x149262ec2cf18ba 0x22b43ac4c5f867e 0x318e25a883298c3 0x2a5a55ec0731579))) (q (q (w 0xb8461d4c6581b2 0x4d40988c5e98cf 0x1d142bf852298bf 0x11cc4534c698e9e) (w 0x14ec2a18c6898d7 0x4d40988abd0e4a 0x1f3606987cc98d3 0xa0a441c0f71105)) (q (w 0x9a44a48193111a 0xa341208749025a 0x1b6c0b98ba88327 0x904146819301a2) (w 0x1c925d4cc690eb2 0x1ce45d48abd957a 0x34c0c98abc9753 0x31a43ac87391752)))) (q (q (q (w 0x2ea61468abc8327 0x1d3c636c21714d9 0x317c592873c98df 0x1d64120853b0e8a) (w 0x2502592cba918d2 0x14941ac8491059a 0x85c3a785370e8a 0x2c943928a6d031a)) (q (w 0x64c09a812f0262 0x67c03a87068327 0xc3c0b882010432 0x34415b88cf0db6) (w 0x1f340a7836b04ca 0x1d541208749025a 0x150c3a7828d0326 0x250624288f482e3))) (q (q (w 0x5c439c85430e9e 0x2db42e14171957a 0xfcc2b485370e8a 0x29b410082150e0e) (w 0x1d5409a81310cba 0x31bc0b887410326 0x5c4592872482e3 0x64e438843682e3)) (q (w 0x21c609981311159 0x296a536c1710e5a 0x2ebc3ac82e10996 0x2af60998131115a) (w 0x2c96099813104f1 0x4cc098865318c1 0x1cf25d4c1710e5a 0x4c455e827901c6))))) (q (q (q (q (w 0x5c43968ba90266 0x4cc0988984957b 0x29e24c2c1710e5a 0x25d25d4cbaf05c2) (w 0x2ea439e4c5f8b26 0x22b413c875901c6 0x5c439681330262 0x318615b86289753)) (q (w 0x16ec18784730aba 0xf8e10c83e309da 0x9b4133814b11b9 0xad246ec749025a) (w 0x96c36d81bb0152 0x1d24096814d0296 0x1774295844c84b7 0x237412d826518d3))) (q (q (w 0x5de03a817684b7 0x167c0bb88cf04b5 0x19342be85230e8a 0x4c4071873d09be) (w 0x36409a8749025a 0x31b439282e1164a 0x1cb41f18707175e 0x17dc328874f02e2)) (q (w 0x96e55e87411752 0x14c62ef85310899 0xfe4202866b0e71 0x1d0405a82590a62) (w 0x103436d4739957a 0x31a41358531029a 0x167c0bb88cf0e72 0x19342be85230e8a)))) (q (q (q (w 0x96c071873d09be 0xb8439283e30e0e 0x2c9406c8baf18da 0x4c432885f70e9e) (w 0x1cb409a8749025a 0x2ea455e874102e2 0x4b45368758825b 0x5de1c8835e825b)) (q (w 0x15f412dc4ad0c95 0x1b6e2a08c6e8a63 0x1b6e36d85450e49 0xce432685d50899) (w 0x1ce62298b768e0f 0x1d123a4c0e318c5 0x192c2be85930a46 0x4c4636874f0cb2))) (q (q (w 0x2cbc29448dd826a 0x1c1a536c57d0baa 0x4c429185250afa 0x1d12383c4df026a) (w 0x237439287070a76 0x1c1e4c2873d09be 0x1d5429b89970e9d 0xb843838741025a)) (q (w 0x4c413c80d9175e 0x1cb443887590266 0x2db4325472582e2 0x4b409a81310cce) (w 0x29b4324412d8db6 0x1b6e09a81310c96 0x175422683390a49 0x4b436d85bd0c9a)))))) (q (q (q (q (q (w 0x261439e84df026a 0x3645d782e10e0e 0x1d64099813104f2 0x4b60b8872d10e2) (w 0x4b609687250e89 0x2a42098c0c104a5 0x194414041358902 0x4bc099813082e3)) (q (w 0x2422096c12d0e52 0xcfc482412f867e 0x4ce2ea842a8263 0x17422dec3bd0a11) (w 0x171c45b46db8be2 0x290a383cad50752 0x22e2392c405089e 0xc643674729895a))) (q (q (w 0x1b4e18c86d28d9f 0x2902286c3190a19 0x1014603472d851e 0x1d063288c5e8e7b) (w 0x2f1a3a2c28d0fa1 0x153436b474f872e 0x1d562fb87b08daf 0x29ba3acc5f71505)) (q (w 0xa3c5cb47b18a9a 0x21c62e98c5a8fa3 0x2cda46ec3731615 0x12ec1d949098426) (w 0x8bc0d482308767 0x8c63278758845f 0xeca3acc48d15ed 0x12041b843b387a2)))) (q (q (q (w 0x2fc544498588ea 0x175428b4a41825a 0x145e313862b159a 0x29b60b180610319) (w 0x2f52537c6531191 0xe743154a838cb2 0x179e14785e6873b 0x38c544c07301f9)) (q (w 0x100c06e84389523 0x1ab257bc33f157b 0x1ab6096821b1556 0x2aae14e829f04e9) (w 0x77c49cc9390a45 0xcfc2904b0b83c2 0x2cbe2fb85de964b 0x2db62b882d70c55))) (q (q (w 0x5a25cbc5cb082d 0x37421b4ba9808a 0x3741a288ca975f 0x232e0968833086a) (w 0x2f1e35986df097d 0x9e259ac0d31669 0x10525eac0e5047a 0x164248ec48d123a)) (q (w 0x6fc0a44c0783ce 0x317e345814898b7 0x2782631c59f0c99 0x140a4f0c5350aae) (w 0x193c46445bd8b7a 0x106c1948a5298d3 0x4b4304855f082e 0x31be265844c98db))))) (q (q (q (q (w 0x31c60ee81e70b71 0x313a5cec5c71739 0x70c3d84c73889e 0x51263ac5b50b72) (w 0x4b4346866f00c2 0xbc612082f098ef 0x112a63cc2cb0c1d 0x18da02bc05700b6)) (q (w 0x18e263dc5f10972 0x12ec3414c7d9096 0x20e263fc12d0972 0x194c5574839846e) (w 0x320e2ba86229903 0x13a2642c5d90855 0x2462643c4eb0716 0x4b44c64919825a))) (q (q (w 0x1df6096877c931b 0x19a2466c12d1199 0x4b40054669825a 0x19b6096866c8017) (w 0xab2529c12d14a5 0x4b433742ad825a 0x19d609686748cdf 0x1a9a352c12d0d49)) (q (w 0x4b435046a7825a 0x19ce09686728d43 0x69a34ec12d0d39 0x4b434041a7825a) (w 0x1a0e09686828d03 0x2b2a57dc12d15f5 0x4b452e4acb825a 0x2d7e0968b5e94bb)))) (q (q (q (w 0x1cc23dfc12d0f7d 0x4b43b14731825a 0x19d434c816a825b 0x1b7635a86dc8ec7) (w 0x1492644c6750d49 0x19bc37c4c8b8686 0x22dc1d883410b1a 0x19d43474c8d9056)) (q (w 0x1a540b44c8f828a 0x114c5ba4c918d42 0x32561ee85b89927 0x7400980190e25) (w 0xab41b84c978ff2 0xc3c1718afa9933 0x17342914c9b8612 0x327e0b08c9d84f2))) (q (q (w 0x328620680ef088d 0x188a1cdc39b0739 0xeac2da439d8bae 0x10d2651c5850c6e) (w 0xb62652c4bb0676 0x4b2653c1a90366 0x9540708027037e 0x1ae2654c0fb0202)) (q (w 0xa3449141a7834e 0x12cc25786d08d73 0x32b60f0858c9957 0x32be24880cd1329) (w 0x1f32658c3251931 0x56450347cd851a 0x30a611a8c28940f 0x1892659c1750a69))))))))) (q (q (q (q (q (q (q (q (w 0x14d265ac5550ab6 0x281c4dd4cb782b2 0x281e2ac8557124e 0x206265cc483082d) (w 0x155423984830c56 0x177c05686bc9977 0x15642ad89f704ce 0x1b3e36786d0815b)) (q (w 0x63a65ec16104e9 0x8d465e4cbf82c2 0x33060b089ba997b 0x330e61184050f25) (w 0x214a662c55717e1 0x15843414cc7893e 0x38c0b0890a9993 0x332e2bf85269217))) (q (q (w 0xa12666c1810505 0x33325ccc2831732 0xd7a666c72d0482 0x10142ef4ccf867e) (w 0x904668c5590ab6 0x335615686d699a7 0xa2a66bc5371009 0x10da4b1c53512c6)) (q (w 0x129c3144cd981ca 0x155c2ad899299b7 0x12d407188c09327 0xb3465a881899bb) (w 0x337e100830f056e 0x8aa670c3ab1931 0x14ec0da81af0a6e 0x15542ad862299c7)))) (q (q (q (w 0x339e45487a099cb 0x19c2674c95904e9 0x33ae0718a7b94f6 0xba4676c64d1039) (w 0x33be2ab855b05c2 0x31ca678c2c50f11 0x10145dd4c73880a 0x224c2234cf3893e)) (q (w 0x15642ab8cb299eb 0x33de10088a89967 0x15fc42285c51649 0x1c74114881119f3) (w 0x274a67dcce3100a 0x338c402857f067e 0x2d565aa881c99fb 0x155c2ad84cb0c99))) (q (q (w 0x3406219827a99ff 0x156c17082e916a9 0x156c62b4b558aae 0xb1c1834c578aae) (w 0x341626986449a07 0x2c612080b1050d 0x20aa683c0f50511 0x3d42254d09906e)) (q (w 0x343616382549a17 0x2ade0b08ab71159 0x58c050802b0d01 0x63c0c880ff0202) (w 0x27e2687c073197e 0x39c50549f9867e 0x5844fc4d11868e 0x155c2ad86469a27))))) (q (q (q (q (w 0xc32442c201110a 0x1ca43264d158402 0xb8440885570ab6 0x221644285c11a2a) (w 0x182a68ac68d0d41 0x193268bc5ed08f6 0x8044df4d1989a6 0x346268dc6531032)) (q (w 0x1fe268ec5570ab6 0x3472442c8851a36 0x221466f4d1b85c2 0x347617e89ec910b) (w 0x155c68fc2e117e1 0x6bc2a0822a9a43 0x341c3d04d23836a 0x1132683c2e105d2))) (q (q (w 0x348a449c0f51126 0x33dc40e4d238a8a 0x150c3b74cf7910a 0x9ac05a84629a4b) (w 0x291448e8789131a 0x20642f582c7057a 0xfe420286250fb6 0x1ef42aa855b0bba)) (q (w 0x221440e8ce3100a 0x349e0e2813f056e 0x349c694c0730321 0xb1c3c482410bbe) (w 0x156c14088191062 0x1dbc67b87a10ab2 0x6d40d7822b0b82 0x20741008307056e)))) (q (q (q (w 0xb1c5094d27910a 0x284e2aa855b056e 0xa2c695c2410531 0x349c1708d0701ea) (w 0x1e84442881d1a46 0x9046784d2399ee 0x349c07a82869a4f 0x348c0ce8d07060e)) (q (w 0x1e84442881d0402 0x170466f4cf799ee 0x2dce1708b728b83 0x2340ce8cfb19fa) (w 0x1704408822d0456 0x221440e81b5035e 0x1faa0ceccf70fd6 0x2341158cf719f6))) (q (q (w 0x20740d781b5045a 0x6743d082e9110a 0x2362a18885103a 0xba455b8d0119d1) (w 0x2343b7822d82c2 0x338c402819d0f42 0x33dc3f58885103a 0x67602d8c24811b)) (q (w 0xd520cbc1970119 0x160c34145c180b6 0x56410089ba910b 0x2360cb876f011a) (w 0x65e2ab855b1a09 0x274a612c5eb0c19 0x337e19f857f01c6 0x338e55986750d31)))))) (q (q (q (q (q (w 0x30da660c2171981 0x27343c44cf785c2 0x33f60b08a2299f7 0x177c0c08015081d) (w 0x6d42ad82410162 0x14e42a285590706 0x103e2a088108163 0x1092680c0c91131)) (q (w 0x15143b744a98952 0x348e09f81909a0b 0x3102693c8b9081d 0x155c2ad8d27095a) (w 0x31062078d05042e 0x2014693c57f1929 0x20742078d05042e 0x1fe2620c5391882))) (q (q (w 0x2062696cc41032e 0x33345ba878911f6 0xc3417082e90f42 0x85c0da8b77103a) (w 0x60c62087f9081e 0x28bc1864b759a0a 0x20743d080d91996 0xcfc69688d301fe)) (q (w 0x115422987db0fd6 0x103c10b8b750bc6 0x14e44028c410ff2 0x2cfa5bacd0500e6) (w 0x16ac1bf855b0cae 0xdfe62087f9081e 0xc3417089130511 0x332c0ac81610f42)))) (q (q (q (w 0x34140398217067e 0x2014207837f103a 0x332e5ba84ad0a72 0xc3468380570301) (w 0x85c0da8ccb0fd6 0x20746828183081e 0x2dd4256853906fe 0x1e24509830e80af)) (q (w 0x1fac67e87a10162 0x15c2f1845508a6 0x14e4402837f103a 0x103c10b8b75095a) (w 0x15e6828c410ff2 0x2caa058c657032d 0x103c02b85e50e52 0x65c05887f8832f))) (q (q (w 0xa3c67340b1903a 0x15143b7821705b2 0x17940dc81af196a 0x65e20780b100ae) (w 0x1e8414788fb0f11 0x85c29c88051832 0x65c40c85450ede 0x15e0588057081e)) (q (w 0x215a058c05506a9 0xe40ab4197856e 0x6be06d80fa8073 0x9d21bfc33906c9) (w 0x162431b440f8476 0xb8432645e3896e 0x215e2a188108bcb 0x1a9c2f686f315c1))))) (q (q (q (q (w 0xb8418682030d06 0x2afc16084ad0c9a 0x155c2ad848b09d2 0xf541e787bd0a96) (w 0x198c42b876f11ae 0x23ee02b860509c6 0x284e266844f0a01 0x3222595c47b1609)) (q (w 0x134175802b0142 0x2b5c07f81010596 0xc3c4dd830d0322 0xfcc493871d042a) (w 0x1cc3de854b079a 0x310633986ec96eb 0xe4c0e185651542 0x152c453860d061e))) (q (q (w 0xd8a665cad70bd6 0xc0c0168a450a3e 0x4fc0c68191119a 0xb1c16587891552) (w 0x28405a8ccb056e 0x152c56b80ff0202 0x1dbc03980570f7a 0x333611c86809997)) (q (w 0xf92665cccb1039 0x332c66b43e58db2 0x23ec3fc865910ae 0x12ec1b846d99022) (w 0x854690830c90af 0xfcc5ba871d103a 0x2342aa85570b86 0x121c1d786d091f7)))) (q (q (q (w 0x1fe427684eb08ee 0x284016866f11f6 0xd9c07f81010096 0x1ef42a5892700e6) (w 0x15542ab85c3079a 0x204436c8d25011a 0xfe447187da8db3 0x20ac46d836308e6)) (q (w 0x236e25a833f131e 0xc2247dc94f0edd 0x13b25bac2e50576 0x332e1ea8367071e) (w 0x152c58d8afb1a1d 0x19dc0744ce78f7a 0xd8c57d82e90686 0xadc191830f0612))) (q (q (w 0x13a423986290856 0x1f6c2028b7519ce 0x156c46d87eb11f6 0x194440e85550a96) (w 0x3fc08080a1016a 0x1fe43b780731996 0x204436c88190cba 0x24a074c81119ae)) (q (w 0x85418781010216 0x1dbc1f9871d00e6 0x155c07485c3079a 0x24e408808d0aaa) (w 0x24c3fc8bf709d9 0x156c07485c3079a 0x204404685550aae 0x1aaa049c6d91032))))))) (q (q (q (q (q (q (w 0x86c03580630cda 0x20442a1809281d3 0x42e1728aec8127 0x19de1d48b9d0869) (w 0x29602180a50d01 0x30c5de810110aa 0x11cc24f87db158a 0x1ef42aa855b0c52)) (q (w 0xc3c18682b705d2 0x24c3b782170ff2 0x1aac4df88188d57 0x1aae049876f042e) (w 0x1b6608080690ce9 0x63a408c07306cd 0x57c33748db83c6 0x281c40248fb8d42))) (q (q (w 0xf7404985b90afe 0x1dbc35582170126 0xbf468c46ab8126 0x20cc07187a1140f) (w 0x20725cec5570ab6 0x1fe43558cd79a36 0x24c3b78217061a 0x155c2ad85e499cf)) (q (w 0x179625686ab103a 0x33f62f6845f0c15 0x13a4187847318c1 0x341667385550ab6) (w 0x155c2ad86670c8d 0x138c355881d0b56 0xb84049805719ce 0x38415646ab9a0a)))) (q (q (q (w 0x1aac1864ce781ba 0x18322f2c30d0bca 0x1792355c5ef057e 0x1796049876f042e) (w 0x15fc3b7c53b1009 0x179404985b91a0b 0x201419c8cb29a1f 0x10044ee8cb3886a)) (q (w 0x34662f280930be2 0x19dc16483d70d05 0x152c68c830f1a1e 0xb9417580930f7a) (w 0x348233bc2e90f42 0x19dc40e8d198ca6 0x15fc65946778ff2 0x213431e88370f42))) (q (q (w 0x1f6a68dc5e50126 0x20743298cc7173a 0x1fe42aa86771a36 0x331e24f8ce48cef) (w 0x33c233bc6771031 0x33fc40e8d07051a 0x33965aa87a105c2 0x2014518838d0acd)) (q (w 0x1bcc6878ce502ea 0x152c18782c90d4e 0xb9417585e50126 0x2d543d08cff103a) (w 0x161c3504ce585c2 0x1fac672830c9a0f 0x148a33bc7f90cee 0x64c2e280e11922))))) (q (q (q (q (w 0x1dbc0c9c57f13ba 0x60c049854b05ca 0x346e1378d0f8bca 0x346440e82e91a1d) (w 0x20dc0c98cb29a1f 0x60c049854b15a2 0x64e2f2884d0f42 0x194c5ce8cc70fb5)) (q (w 0x8246878193103a 0x64e40c80930426 0x31da5cec28d105d 0x94412a80290472) (w 0x1ef40648d010202 0x2e743c48a0f0fb6 0xb9435080f5099a 0x2d5468c87a1103a))) (q (q (w 0x17942a582e10606 0x31de04982090426 0x24c2f28d050c79 0x315e3298c569967) (w 0x315c40e8c771965 0x32ce0e0868298ef 0x19dc0c98c770fd5 0x346a0c9c8190ff2)) (q (w 0x17ac17587a1121a 0x64c66b80931822 0x156c50346778ff2 0x20743d08a078aae) (w 0x1fe433b8831109a 0x27743b746778326 0x20742f580930bca 0x1fac3fc82e119fe)))) (q (q (q (w 0x64a33bc1930cee 0x17920c9c677186a 0x70c2da46778a76 0x3184187476f8b72) (w 0x21362aa855b0426 0x64e04988b90325 0x37407080290559 0x31861b880fb0202)) (q (w 0x1ef42a584bb0972 0x331263bc38f0326 0x30c63b881d0ca6 0x31fa63bc8190ff2) (w 0xc3416482bb0412 0x24c3de854b0612 0x1912662c2e10326 0x335e2ab855b0ca6))) (q (q (w 0x21541c78cc518ed 0x335c40e80c3111e 0x64c25688190ff2 0x33161c985b498ef) (w 0xc3c1098c7f0716 0x152c31a82eb05ca 0x34060c980930f7a 0x12b466b881d0612)) (q (w 0x155431482b70326 0x31dc3ed855b093e 0x2d42682c7f91032 0x2e43378b5181c2) (w 0x1ef42a58ca9018a 0x127c2aa8629056e 0x28c0824d0f8ab6 0xdac05a811301f6)))))) (q (q (q (q (q (w 0x1a843448d0f0f12 0xb9418782130d4a 0x1794049854b05d6 0x12b466b881d0972) (w 0x155431482b70326 0x3414184855b093e 0x1f6c24f8629056e 0x20642aa855b18ee)) (q (w 0x303440e46898ff2 0x331c3148653056e 0x1e8463b87db093e 0x20642aa855b0d12) (w 0x82435246898ff2 0x954017812c98ef 0xc0c10987891132 0xb8467282eb173a))) (q (q (w 0x179404987bd0a96 0x20640618c57103a 0x90444180ac998f 0xc2415b8cf1051a) (w 0x10c06c85e5198e 0x1fac06180fb0202 0x272056c7f90d12 0x11cc27a811100f6)) (q (w 0x15542ad8cb50c52 0x4a40908103011a 0xc243e282b70e3a 0x6e40da82e90602) (w 0x3640c984ad0126 0x30c07d810100be 0x315c05687a1103a 0x1fe440c86890fd6)))) (q (q (q (w 0x328461086bc811b 0x2b460687a0815b 0x10143148cf3056e 0x2343ed849f089e) (w 0x1a243f58c57103a 0x64c25685550ab6 0x2072046c7f91032 0x25ca056c4b51326)) (q (w 0x156c12085df07f2 0x20e435241b58ab2 0x16e458d82b70412 0x13942408cbb109a) (w 0x64c3de854b08e6 0x16ac02b862d0cca 0x294a02bc4e30126 0x106c47983d9005e))) (q (q (w 0x15fc02b84ed082e 0x20143de854b096e 0x40402181930cee 0x6d43c480c901f6) (w 0x120427640578126 0x15c4c8881c836b 0x64c25685570ab6 0x31c023866e80af)) (q (w 0x210c33880ff0176 0x152c1fd8cab01c6 0x336a0dcc1930f7a 0x15541c183790ab6) (w 0x2d5418482b709c6 0x1e840dc87eb0f42 0x1044049813500ae 0x262202bc08d1032))))) (q (q (q (q (w 0x6e60718047008a 0x12cc3de854b1595 0xc060128193095e 0xf641bcc48909d9) (w 0x3fc0dc83008707 0x2b43d080e301f6 0x24c04683830326 0x152e23988f48603)) (q (w 0xc2415b85598c52 0x24c2aa855b16aa 0xc043f58cd30f42 0x23440c80570fb6) (w 0x19de0718bc28603 0x64c3f580ad0f42 0x65c2ac40ad8f12 0x15542ad8cd10466))) (q (q (w 0xc043c480ad0126 0x206404680570fb6 0x2363f589d500af 0x1a4a056c36b0bc9) (w 0xb8418441978d3a 0xb340b982890603 0x34407d86bd01b2 0x90405687cd016a)) (q (w 0x2b602b85e5051a 0x1e8461a84ad19dd 0x1f6c02b8193015a 0x16d2046c08d0f12) (w 0x2b62af860b0716 0x33b402b8d01114d 0x156c163830905c2 0x1fac0c984ad0aae)))) (q (q (q (w 0x2012046c08d00ae 0x31545ce881d19ee 0xa3412080f5140e 0x155602b85e50126) (w 0x15543d08b551869 0x155604687f900ae 0x155e1d583af06bd 0x3d450745598646)) (q (w 0x65e0cb816a8ab7 0x15c307897f04a1 0x17ac2aa8cfa8bcb 0x12b42ad468980ae) (w 0x64e3ed87f90326 0x1e8411a82d10bc9 0x1f6c22784050326 0x1fe402b85eb0d12))) (q (q (w 0x64e2aa8789011a 0x33fc2aac2e11869 0x1fe40468193103a 0x24c02b899700ae) (w 0xbac17286a480af 0x15fc5008844811b 0x64e1fd891c8127 0x148a2f2c1590a4d)) (q (w 0x15fc4ee86898b8a 0xf6e24383da8d7b 0x19ba12dc2e104b5 0x59c68840e781ce) (w 0x78c0f585228e3b 0x6160c2824e8f13 0x23a23d0c4830c1d 0x3f23decbe70b9e)))))))) (q (q (q (q (q (q (q (w 0x16e23edc06101c2 0x2323f5c3b50756 0x32023fcc30f0592 0x194c52d480589a6) (w 0xab41a384389033 0x117c582481d99ce 0x69435185d0909b 0xec450141a58aa6)) (q (w 0x23ce2698a828d47 0x192a48ec6590eed 0x1d024b9c2fd0cb2 0x15440d2498985fa) (w 0x264e22f8aca834b 0x6340c881dd02d9 0x3ec6738984940f 0x2a0e1fd84170966))) (q (q (w 0x17440a481a3047d 0x1a4c3478461140e 0x1b4c039833b0f7e 0x38c673866d0cea) (w 0x10d418a80e101ba 0x38c00581a5071e 0x10d418a80e101ba 0x9046214461958a)) (q (w 0x1832582c7a71052 0xcfc2304b558bde 0x10d412684170832 0x5b2230c83307f6) (w 0x30c2304c578342 0x249c1d5837088c3 0xc4c673800b034a 0x2b1421980dd01c6)))) (q (q (q (w 0x118c3ed8417071e 0xfec20c824d08c2 0x6962da880e8017 0x13b2005c00b1511) (w 0x30c00544618712 0xa7e14f85d08017 0x63a640c2e90c71 0x402650c18d18b6)) (q (w 0x32ee21a8cb586b2 0x33461fd8cc78832 0x334e21c835901f9 0x2a0c66bc0290201) (w 0x1dda541c3fb0832 0xa44028ce710ae 0x1da44ec81010eea 0x334c071875f1506))) (q (q (w 0x1db43b08cd108c6 0xfec20b8419071e 0x334c20c400b8016 0x30c0054cd187f6) (w 0x15342a98b6e8017 0x2bec3fc830c99a7 0x1e0c40287908ff3 0x215c66dc7790f1e)) (q (w 0x8fa42bc78719ce 0x32d420c423f8cea 0x1dd4119899899cb 0x331a4ccc80510de) (w 0x2c1fd875d0192 0xa44bd4cc7929e 0x12ec1b88ced99ce 0x38c3af89990eee))))) (q (q (q (q (w 0x1d8414c8cd101b2 0x105c20c838f0eda 0x331c231876907f6 0x2c4a7875d0192) (w 0x2a0c65d49998bc2 0x1db406484191332 0x2c4a7875d0ec2 0xbfc4ba400b87f6)) (q (w 0xaf45aa49998b3e 0xca419d8c989977 0x33be2b385b4998f 0x1a82678c21714d5) (w 0x15c5144c5998b2 0x17a457482849453 0x11f42478c9895d3 0x9456f40cb8196))) (q (q (w 0x94015819095bf 0xea41d885b499ef 0x33fe3478ca099f7 0x34062a688e5102d) (w 0x34160a082c304a9 0x1462687c5870c79 0x21c02e4d118aea 0x17cc14e863a9a33)) (q (w 0xcec19f86ce9a37 0x83c10286a08d9f 0x349631085189a43 0x1e8c2ba888d14b5) (w 0x17dc42486230ea2 0x19443fd4d2d80ae 0x19445574d2f8ca6 0xadc16f8a4e9a63)))) (q (q (q (w 0x331a16fc5691102 0x1e6a663c3250682 0xa0a699c801155e 0xd8a69ac13b0272) (w 0x64269bc34100ca 0x1b0c3474d398392 0x2f605e80ca9a77 0x29ba69ec57d13f9)) (q (w 0x3945384d3f8b3e 0x1e1429b878a94e3 0x350e01283669a83 0x192a6a2c2170b75) (w 0x14942be85cd11aa 0x6ea46ac16113fa 0x15c38441bb80ae 0x19ee02b867a8e13))) (q (q (w 0x233a446c0571119 0x15c52848cf80ae 0x28f602b8a3c93fb 0x1ed251cc0571471) (w 0x15c00947b580ae 0x6602b80188027 0x2c0200ec0570039 0x15c5794a5180ae)) (q (w 0x2c0602b8b0e95e7 0x2e823e8c0570fa1 0x15c5f74b0f80ae 0x15e02b8b649743) (w 0x16d42dd81e10b21 0x9c613885d096cb 0x5225f7ca9b102d 0x8142dd4d478392)))))) (q (q (q (q (q (w 0x2a726a4c5b50b22 0x4c3994a9d8bde 0x353607882889a97 0xb0463c81930d05) (w 0x35461d78bc69a9f 0x10626a9c2e70d49 0x646a540bd817a 0xadc3a64d4b803a)) (q (w 0xda41b684be8e9b 0x4c00e86e686db 0x2f2e17f8bca9aab 0xbfc0dd4d57919e) (w 0xe661cc86229ab3 0x2aca6adc57510e9 0xb1c3084ab39586 0xab402384389587))) (q (q (w 0xfec05d8ce701fe 0x357e2e4824e9abb 0x1a926b0c28d0015 0x1e0a6b1c2b90586) (w 0x1b941b64d658192 0x357e6af860e9acf 0x259a6b4c1db119d 0x4dc1344d6b87f6)) (q (w 0xbfc6314d6d8276 0x35be2be864a98c7 0x2bd26aec0c71ab9 0x1ae26abc6511aae) (w 0x12146b54d71829e 0x245e6a889169ae7 0x117c248848f0f4e 0x2a3a6a8c7111ad6)))) (q (q (q (w 0x188c3d183ab076a 0x123c3298d57178e 0x117c256879b0e5e 0x11cc6a885f70e22) (w 0x123c48b4a8f9ad6 0x1c446b5845f151e 0xaf418449179ae6 0x35464468b68951f)) (q (w 0x3ec6abc0d910dd 0x245c6b082410186 0x35d622f8bc6922f 0x35aa6bbcd5d1505) (w 0x14ec3dc4d799aea 0x192417d8ba09af7 0x27543c785f70ca6 0x27143bc8d730f06))) (q (q (w 0x11cc25689170e56 0x8940dd49179ad6 0x84c0a24225843e 0x35f606489169ae7) (w 0x245c6be8bb51505 0x35f60718cd09507 0xb1446282091951 0x1ecc2568d331a5e)) (q (w 0x2a0c6b28d7d0ffe 0x2a0e4ea8917049a 0x4b403e82071189 0x1a14082810f038e) (w 0x954017866f0cfe 0x38406e82c51072 0x10645e383af0872 0x138c22f83fb176a))))) (q (q (q (q (w 0x123c48b80cd1506 0x8cc43742079ad6 0x20143af483984a2 0xbcc0dd49178eea) (w 0x14ec4064a8385f2 0x12cc6bb89849953 0x35961c784189a67 0x149c0b48d691ae1)) (q (w 0x3154336880d0d26 0x36407080dd0052 0x3ec08083af076a 0x123c0618d790832) (w 0x1ddc1fd82411ac2 0x2754414875b129e 0x81c3e78d330f52 0x23c03e4d699ad6))) (q (q (w 0xb840878305038e 0x19fc342828b020a 0xa4406866f02ea 0x8dc08082550a42) (w 0x2f9c16282330b9a 0x10e406c80e101ba 0xe3c6bc83af076a 0x35a43c880c90832)) (q (w 0x35ac22f83fb1a66 0x1ea43e7894f0eee 0x1062047c9c5040e 0xfec6ae8ce719ae) (w 0x13ac1d48984838f 0x20cc21a8315038e 0x71e04783fb09d2 0x1e6a103c8cf0c4d)))) (q (q (q (w 0xc1641980d910ee 0xa469f88cb0f39 0x134c20c8101119e 0x123c23e80c30c4e) (w 0x11cc3d385f70ca6 0xfec21a804b062a 0x227c24888770cff 0x35ac182883301b2)) (q (w 0x1ee2182c1c7011e 0x36421a886d02ea 0xfec18287791066 0x259a182c00b011e) (w 0x1cbc3cd83fb0cfe 0x19fe4198d6113aa 0xc1433f89d519b5 0x23c46981c7011e))) (q (q (w 0xcec66380bc838f 0x212205ec47d07f6 0xc162fb87fb1a5e 0x10d467280c9038d) (w 0x35520e3c08f07f6 0xb0c647467f8032 0xcfc6544685805e 0xfec21a894f0eee)) (q (w 0x3152047c08f038e 0x82418641c78482 0x78c0b5487785ce 0x234e5ea8a711197) (w 0x321c67383a906e1 0x12d406384eb14ee 0x5cc6a64bd5862a 0x323e15a81ba98ab))))))) (q (q (q (q (q (q (w 0xb5c4678a831115 0xcac05e84149953 0x5ac34986b30cda 0x9ec28f81e7009a) (w 0x2f61fd843918fa 0x350a658c3291961 0xcac2c6841907ae 0x1a6c359866d0dfe)) (q (w 0x147c0f3816b0d26 0x18f467485f10762 0x253c174887901ca 0x20cc1fd84350096) (w 0x3c4389416b811e 0x31c156432b81d6 0xe3c63043b18176 0x30c42a84190b1b))) (q (q (w 0x12ec25c83fb0e22 0x2e005836b011e 0x12ec25c894f0179 0x23c1748a711762) (w 0x163442a40bd81c6 0x106418984bb0972 0x2c04783fb016a 0x16362c386388017)) (q (w 0x353c472808d0aca 0x1b34378841318f2 0xd8a0c9c5eb0326 0x1bc61a084390086) (w 0x2a0a538c2f91115 0x67a630c6b90296 0x3182672c8cf03e2 0xb242b34c61919e)))) (q (q (q (w 0x105405080ca9a5f 0xc54419804b0832 0x23c1fd8ca5086a 0x8fc36986da8197) (w 0x3741948cc719ce 0xc54568833f0196 0x20cc1fd84350096 0x2eda065c08f0016)) (q (w 0x222c467423f87f6 0xc540b580ca8da7 0x2e1fd800b086a 0x273a065c53b0f81) (w 0x12ec11f877b0326 0x64e005808f0972 0x33441c78cd710ad 0x8fc0c980c310aa))) (q (q (w 0x1dec04784b50972 0x35ec21a41938016 0x2c3ae83fb0326 0x2f40b54193929e) (w 0x2e005877b0326 0x72412740bd937a 0x64e0468a4482d7 0x8fe32e83e70a09)) (q (w 0x16da36dcaa1060d 0x33b466848558b0e 0xe3c1b884130016 0xc4c04784bb0972) (w 0x23e0058965017a 0xfec21a84131969 0x18f2047c0bd011e 0x23c4b240bd931a))))) (q (q (q (q (w 0xe2c1af400b8016 0x5d42918802811f 0xe2e2a8854f02b2 0x153c592853b1005) (w 0x253c005876d0aa2 0x3c407587c88017 0x20cc5ea843490af 0x98c672496587f6)) (q (w 0x207c5158720937b 0x20241008225043a 0xb540b78a0917f2 0x90442b89f7119e) (w 0xfec4ec88250ea6 0x222c647421d8016 0x52c0548a831452 0x32a44fb86b901ae))) (q (q (w 0x1d4c1208411043a 0x2c1fd89d9104a 0x209210ec0c306d6 0x1d4c1fd88cf13b2) (w 0xa0c0b78d710016 0x874413824105fa 0x8762a280c30016 0x1e32112c64f10cd)) (q (w 0x87610e800b0a8a 0x874148828d0f19 0xfbc3ca421d8016 0x2d4c276486787d2) (w 0x1e524e7c0e30ce2 0x134411f49d989a2 0x87c2cd85c29413 0x1e5210fc8cf0c42)))) (q (q (q (w 0x15fc500462189b2 0x2c4e287a49453 0x6ea10ec545043a 0x99c13682430296) (w 0x2ede0dc80fe96a7 0x2f5625983450875 0x28825fcc55f1991 0x168c3264c8f87f6)) (q (w 0x2c5658a89fc8b47 0x1e52654c59d14dd 0x188265ac4c5099e 0x12846a5462189c2) (w 0xbac36d4cc78932 0xb1c4958b6e8db7 0x215610488549257 0x872664c06301f9))) (q (q (w 0x3346005882513a2 0x335e09281fd0c99 0x226664c802f1131 0xc72672ccb10831) (w 0x3c43754ced93e2 0x11ec3414d3381d6 0x31042b24d43891a 0x35362b685c29883)) (q (w 0x207c6a7c9b50e41 0x131c3ca83ed07de 0x115c28485030b7a 0x355617c828a8b7b) (w 0x33426aec3ed0a11 0x257c3ff4cd18a8a 0xd1c1a28c989ac3 0x12e42f889dc868b)))))) (q (q (q (q (q (w 0x18a42b987949ad3 0x94c16181449aef 0x2240dd425384a2 0x8e424788989af3) (w 0xb145f3896704aa 0x8741fd80c90f8e 0x194c41384b90976 0x22660058cd10ffa)) (q (w 0x252a4b3c3fb19c9 0x1a1606482510d0a 0xc3a4a5c0dd12cd 0xb1434882551ae6) (w 0x106420b838f06e2 0x12ec25c88990002 0x194c32e8827103e 0x1f1c0c183fb0ffa))) (q (q (w 0x8740058cd10192 0x2266416821c8003 0x22644a5c0e11295 0x1f1c00084b3095e) (w 0x610e80c90016 0x60c1fd86850831 0x3743e3821d0192 0x2022342c00b01c2)) (q (w 0x1a142e4853b13ba 0x209c32e881f1066 0x466887fd0ca6 0x8741fd88e90016) (w 0xb8c1738c888003 0x20ce1718d528d0b 0x22664da81290e41 0x9c12a45bd8b7a)))) (q (q (q (w 0x150c2de881e92cf 0x1ff4162842f0822 0x32400083fb151a 0xfec474800b043a) (w 0x8645154001843a 0x3841a389d28b7b 0x23a62a18750868f 0x296a546c4e11191)) (q (w 0x33462fb86470792 0x1df2658c3131961 0x15042d2477d9a0a 0x233c6ad89fc99cb) (w 0x25c2682ca5b05fe 0x255c0fa8a83119e 0x74c0ab4971851e 0x354e2b9887482af))) (q (q (w 0xb7a3bec0e10ef9 0x8844ed4d5b88e6 0x18863108aae93b7 0x18ec31b82e51319) (w 0x356617b8d58931b 0x25d26b9c59f00ad 0x12b455749758b4a 0x1c2654187089af7)) (q (w 0x2abc26c84e11665 0x35fe26c867e9afb 0x27b26c0c38d0f61 0x18407f4d8385c2) (w 0x259625a896480c3 0x1a0a6c2c2e11979 0x33456d4d87846e 0x25d666889749b13))))) (q (q (q (q (w 0x245a6c5c2a705b1 0x257c3b486051076 0x35524afcd890eee 0x74c28c4d8982f6) (w 0x363631a85b883a7 0x12ec25c894b191d 0xfec29c876b1056 0x257c4a787610eda)) (q (w 0x8246b1494b819a 0x323e56d875c92bf 0x22124a5c0c31296 0x50412748858b02) (w 0x196032818e849f 0x1f3253fc03714fd 0x113c67947cd8482 0x71e14681c699e7))) (q (q (w 0x23ca578c65315e1 0xc5c52948f38252 0x2bce26f8af294a7 0x2d4a661c4511985) (w 0x35b433d4b53965a 0x1b3e18c86ce8cf7 0xd125fcc54d17f1 0x153c4424345862a)) (q (w 0x2c2e0b28b0a910b 0x26f2574c5d715d1 0x1446949bd84be 0x234e5678918800b) (w 0x32ba48cc65b13bd 0x154436749df85a2 0x31b62a68c6c8d9f 0x32be52d8d3f1741)))) (q (q (q (w 0x35c54180a70509 0x248c4a2826702a2 0x2e626c7c241051e 0xa3c3278a2705fa) (w 0x233c6c74a278482 0x1d6c51080d903ea 0x1044513880d051e 0x289e29c894b07f6)) (q (w 0x34126c8c8430f51 0xbdc5804d93895a 0x2c062698d0485ef 0x1cbc6c9cd931055) (w 0x2a4432783fb0f3a 0x1c9c6c94a919b22 0x36443278a910ed6 0x252c1fd8539144e))) (q (q (w 0x2a460a88a82944f 0x1d7a6c8c3cd1811 0x4e44674d939086 0xa0c0ac8a229b2b) (w 0x16e2511c2d71506 0x288c3b84d819b02 0x14e43b585411b1e 0x10443af828f0482)) (q (w 0x289c4e28adb0e4e 0xa2a4a5c5451296 0x131c4ec49c58bae 0x288e56d877293b3) (w 0x288a513c1cd0b6d 0x64a588130002 0x17dc4cc82f70e81 0x11cc625494b8ca2)))))))))) (q (q (q (q (q (q (w 0x21a46b988ce9447 0x30c000486990f6 0x35ce3278d048003 0x168a6c7c8b9100d) (w 0x14122d1c4e105fe 0x8243534d9787d2 0x233c5a94d998426 0x6005800096a7)) (q (w 0x1bd26cdc10708e1 0x1cbc4a54d9d81e2 0x273e1fd89ce9297 0x223c0808359116d) (w 0x29f40dd488f87f6 0x13145994a7d919e 0x368606e80fa9b3f 0x19fa6d1c3e90a01))) (q (q (w 0x1dca6d2c49b0946 0x1f8a6d3cadb0a72 0x208a4c4c7dd1312 0x62412a4da99af6) (w 0x12d45744189861e 0x36ae162818895d3 0x35ec3bb4dad8202 0x214a6bdc98f09d2)) (q (w 0x320a3d6c5f70f5a 0x11cc3d6877715d2 0x3ec06c87091af6 0xa6456d87270ebe) (w 0x297a6bdcda70bc2 0x100445b4daf855a 0x1ac1e7835b0f7e 0x26242578dae916f)))) (q (q (q (w 0x13a4276806901ba 0x1f6c08080fb131e 0x1f6e00087ab0fb2 0x12b4142885d0241) (w 0x217607d84e901b2 0x22c545852d0c99 0x2174144812b11a2 0x12b407d80d909c6)) (q (w 0x30fc3c8485d89d2 0x12d442e82e105fa 0x1f6c27484a30936 0x178414c84730c26) (w 0x4ec09c82868fb7 0x944476878a90bb 0x15d431482b70a6e 0x234614282330bae))) (q (q (w 0x234417e85370cc9 0x35ec27187db0e12 0xa6407d80d910ba 0x268a3edcda70bc2) (w 0x2346184825105c2 0x1d7407d80d9058a 0x369c2f082990fb6 0x1de46d5875e8fb7)) (q (w 0x1f6e3ed81011313 0x2bf24d1c17b0375 0x15d45d24d7b8406 0xc241ce83b69b57) (w 0x127c6d582b703ae 0x36b43b287690e12 0xa6406c885d0002 0x194440043b78bc2))))) (q (q (q (q (w 0x257c1864dab8cba 0x19d24afc08d0612 0x1ddc3b8895f00d6 0x1c2448b865d037a) (w 0x36b43b0876d0ed2 0x1f6c3028101076e 0x36442e80e101ba 0x323c6d385e10532)) (q (w 0xede08080fb1312 0x492384c2eb0b19 0x245e26887db8116 0x262624c84a10d5d) (w 0x14626d3c4570a11 0x1e526d6c573065e 0xa2a6d7c49b0946 0x8cc6d8c91b0602))) (q (q (w 0x7c40dd4db384a2 0xede29d83b69b6b 0x352a6d9c2c51b65 0x84c0464db789b2) (w 0xb2463b830c9b73 0x36c41708c778576 0x36ee07d80d90516 0x36f615d82c90d49)) (q (w 0x36e61848db9061d 0x17dc32984d3195d 0x36e40d08d62995f 0x8dc128495f92be) (w 0xede42183b69b7f 0xb0c12a81bf061d 0x2f5e0948bd69b83 0xe1400c801d0635)))) (q (q (q (w 0xeda6e1c335065e 0x3e45ee4dc58182 0x22441758c8c9b8f 0xf3c3df840118f6) (w 0x3645174c8d896a 0x1cc07f830d1376 0x14ec14c875d042e 0x28be6e287790f16)) (q (w 0x28ba6e4c38906c5 0x3840304a2f8a6e 0x14ec451875c80c3 0x2f8429b82e90f16) (w 0x323427548a3945e 0x28be25a8acf1996 0xc245f0c2e515f5 0x14e44514c8d861e))) (q (q (w 0x372e402875a9147 0xd8a657c49f195d 0x7ac4e148e391c6 0x1bdc36b8b649387) (w 0xfe4378866d055a 0x12cc21684270646 0xf7447a88b908b2 0x370a378c4e3085e)) (q (w 0x13846344b658b3a 0x146c3784dcd8b3a 0x2fc05b877b016a 0x1e446578783076e) (w 0x43bf872b1146 0x1e2c2a58dc50f16 0x228c3c88caf0f06 0x3714000877f0e56)))))) (q (q (w 0x1bc62518d4a876f 0x2d2c5d084d909c2 0x1cac328874117b2 0x43bf83b70bee) (w 0xede6e288a30f22 0x27f426c85731a95 0x1cac30288610f5a 0x126c37844d98f22)) (q (w 0x37344cc84d90de3 0xedc3c8864f0bc2 0x44518dc50efe 0x13662008436876f) (w 0x16ec2dc85631a0d 0x228e3688d2107ae 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16979255381),(2,10847144930335655264275),(4,14563614787),(5,8120885333),(6,12080816263),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(24,62871669684270893737582734),(28,810742502202318997),(30,108312969494662),(43,77380661434355418943291554),(48,5838807047),(50,26391030841351),(55,5704589329),(70,1819524075560099884),(71,51132458647620),(73,572019281995808830),(74,6493974569610130817159),(82,227806962269875444903082795012),(86,563017031214809165),(88,126457663250575),(94,2576121063724932449364843182899244),(101,8855247896230767747124),(115,119989097627488584571437060),(116,2271793298505211346592742542278665),(133,8523726907),(143,76774980719648480066453646),(150,2150098844208105591415719610859524),(151,56631157776439),(152,508963389251969065),(153,1130524467044843668),(154,62128917225549),(162,1315075283132653572),(163,1315079681179164676),(164,1315079681447600132),(171,851279296895164548),(180,10846928735012546469894),(181,490925348289396781),(182,10847144912193109417990),(184,1148557009979580604),(187,59928753053766),(191,105014636109975),(192,1035923583082487942),(194,2213848007116476194855),(195,26940786663446),(196,270245117451993097),(201,14905541237436853338156),(203,262474118076930293647676858374),(206,972895731106242695),(210,1080924390957080656),(211,38085074311363111413989420),(215,3691151379),(218,53332018856013),(220,47832446869511),(221,102266259734690),(227,1040432131384615062),(233,1062973770028261549),(242,30239925592079),(244,30240126828564),(250,828762948898250902),(254,131957436235919),(259,77380587633858429484122274),(264,4026900497),(270,92914571714612),(271,42540427911500931567403969048862859426),(274,1148557009912299708),(278,572013783363805225),(279,131953274978448),(280,1148557009912176828),(287,76473450434700800018735264),(293,837769598330101906),(295,270245118056177705),(297,10773137257317103992836),(301,1153061708312076351),(312,4501446951832817950759),(320,1153060609606951100),(335,549493036112388155),(342,1842008532686258180),(344,124258908332187),(345,4026867729),(352,8389361723),(365,16912982196),(367,77380587593326033843429396),(376,846777347407683732),(378,77077802650513628523192454),(379,5192928284428645720605370663420066),(384,1564732),(386,9408979011457663238240),(389,62126568210473),(392,80273342496835),(397,887298196832829572),(398,896305396087570564),(399,950348591616016516),(400,124804368744580),(405,1008906931979452512),(406,1459212463857246212),(411,116561924366468),(418,262474421489161483201370275844),(419,60480052453383),(420,12027736550504854511622),(425,117661570228358),(426,126457663250566),(437,100617462030484),(438,1576329145255452749),(440,15053020595190753755202),(442,923326993851793540),(444,6510215245),(445,932334193106534532),(447,13355319304),(448,986377388634980484),(449,7584096333),(450,119860593524899),(453,100616656707691),(460,9445872513898734297293),(461,1153060606586691772),(462,1153060608667254963),(472,1842018981268070406),(473,69826572378191),(475,139103724535895),(476,1008927827197329615),(493,68725986926609),(496,7584202769),(497,1139548152262303761),(498,2271892347914856037619194541916176),(519,34088820334630),(529,66801010733996155004666020),(545,14966907031),(560,53332488593477),(561,52232909922324),(596,623989487689483388551901577412),(608,12913288357382778961998),(620,51683154124822),(646,26106183779),(651,77380587498746592842129556),(664,1153061705090981983),(677,14831984737),(682,1564797),(683,6375989316),(684,13221224527),(685,1013431976379195575),(690,1639371844329504812),(691,1639378441399271468),(701,1135039063399170237),(710,572024230469156911),(711,13503584177088541343790),(712,13503584176538181550126),(721,140204511453359),(722,1080995317645164718),(723,1144046262788145326),(724,1144045712428351662),(734,69826572509201),(736,126457663250599),(753,572024229798355023),(754,91816603738182),(755,1153058408301519029),(769,1144052860663316666),(780,16846266557),(784,77380661434360917910806648),(791,631416522429119541329473060934),(799,1157563659545428159),(820,1751936540138848260),(821,53332018872340),(822,1769950938648330244),(823,1787965337157812228),(824,47834259308599),(825,1751958533056086060),(826,1823994134176776196),(827,5838921781),(828,959366236768223379),(829,828762948898046100),(831,981897982156013608),(832,25994340335139282386731012),(833,262470492037476332793191841836),(834,262463237929061735117369688068),(836,67627347927078),(838,3252517),(840,3350821),(842,3252519),(843,3285287),(845,3350823),(846,1769972931565568044),(847,423386197419933718),(848,1783483730447679532),(849,572025878461669447),(850,1819512527466643500),(851,1842030525603495980),(853,68726724976693),(854,18610368442077862137924355328336510980),(855,981901280825409620),(856,14352044320389790793794),(857,14499618272979467206722),(858,14794766178158820032578),(859,69823657410009289765077124),(860,846777347407683748),(861,3350847),(862,572019281996005414),(864,3252549),(865,3318085),(868,3318087),(870,14942340130748496445506),(871,445905846972022855),(872,14610298737421724516418),(873,5131920104067335264631718816268438),(874,3187055),(875,15053034108739421585474),(876,14942159959821473955846),(877,69827176136751),(878,12876304794493026664514),(881,80273342496875),(883,756685010740740136),(884,954843394345042004),(885,1134987379439861884),(888,9335047913926496256052),(890,1143994578694602878),(893,1080944183911415920),(896,963850593599782998),(897,819735405523927094),(898,1035908187637710950),(899,572010484829134927),(900,69827176570927),(904,1491011),(905,1008886589873487968),(910,56630687752199),(914,1139534415213011092),(916,14966202465),(918,1121500773102297223),(920,2576128490155799620174094440783916),(921,810728206269186100),(923,54429382639636),(924,1148554809278390456),(926,1121518367436087446),(928,1148557009375518910),(930,824258248953725061),(932,572010484829167671),(934,8338811130758537650268),(935,9445872495206566863053),(938,1148555906038276244),(940,68725181653069),(945,252559716987521837668862312452),(951,62129789599789),(958,2150150839503402592752539382505492),(964,56631426015279),(969,69521425955105635693084806),(970,1117012568181407864),(976,563017030140862524),(982,1153061709319733421),(984,37480722203628425615786028),(986,77075810226508334890238102),(988,1035926876180766772),(990,6510256181),(991,262471701406067351385574752260),(992,8855473082259450224692),(994,7583809553),(996,1116972980930379896),(998,959367338091946117),(1000,77078356174451172697350306),(1005,8191286718314249896081),(1013,62128782958640),(1020,1819524075560058921),(1026,140204712927415),(1032,5369266217),(1034,77380144799411771899838671),(1036,1148557008301703358),(1038,123616465476733269268643844),(1045,56631157776466),(1046,5704687638),(1047,855785096552554646),(1048,69827377741886),(1049,1819512527802261548),(1050,563009333223923780),(1051,69825297276990),(1052,77075810226492934210363412),(1053,5704704053),(1054,9408812373322977894598),(1055,463909248217432086),(1056,56631157776406),(1057,5838921748),(1058,572024230469492798),(1059,1153061708313116883),(1060,1153060609606951132),(1061,67624126308374),(1062,52232909922372),(1063,77380587521268441148989588),(1064,34088551882774),(1065,1153061709319864540),(1066,69826572550191),(1067,1116993323036344440),(1068,434226),(1069,679989),(1070,101167352012950),(1071,1148557009912430812),(1072,71334740735372763992096820),(1073,77379369779402714337116200),(1074,12950091770787864870978),(1075,9150598490336890331256),(1076,5192928284427944672288918715408546),(1077,65288635762665729982890036),(1078,1148519072331514006),(1079,1148519072331612310),(1080,77078282346934784027041904),(1081,1153060609606778941),(1082,1153061709319864508),(1083,7583752239),(1084,69827176415287),(1085,1148557008301686972),(1086,76473782309401008938811440),(1087,96113661366432238636785710),(1088,1153060609002799292),(1089,7932928714643804070023),(1090,279808000370424893023302664236),(1091,846777897297813652),(1092,9445872508950931939516),(1093,7010591510958125162646),(1094,1148522920622260386),(1095,572010484829167636),(1096,69825498669118),(1097,8191322751510926254246),(1098,1139534415481462938),(1099,77380587521269540660576461),(1100,9150598458994835988540),(1101,1148557008301629628),(1102,1144045712428294318),(1103,101166009729078),(1104,68725986992181),(1105,8032148673972105493696688343695401),(1106,69826572116009),(1107,69827377725500),(1108,8523276336),(1109,990910679573217485),(1110,69822679760934),(1111,954842291477291049),(1112,32989040255012),(1113,68725651243061),(1114,45633759518740),(1115,2576128492272010149857897312960521),(1116,7584096350),(1117,69826572460119),(1118,13540387581146570522690),(1119,2271904730338006202848682145497134),(1120,69825297047574),(1121,69825297047590),(1122,434224),(1123,34088551882790),(1124,1153061709319880926),(1125,10847144917140509089798),(1126,2150190453584585897409895756611588),(1127,1139514621721690274),(1128,6789226060324322844692),(1129,38387896282777701094899756),(1130,77380661294669605875671081),(1131,8389402704),(1132,828762948898160788),(1133,283753167957860360),(1134,138553499295951),(1135,1126024165750956215),(1136,1017933926738911415),(1137,8117526774611486228488),(1138,69827377856604),(1139,1139534965237235890),(1140,11342733424),(1141,69822679752751),(1142,7583793193),(1143,1450044),(1144,68725987065941),(1145,1148550411231920273),(1146,7584096348),(1147,8389115957),(1148,122601385541654),(1149,17613609726801645310645872814238875652),(1150,1148555905367113890),(1151,62125158744072),(1152,1080981564084789286),(1153,62128917102600),(1154,62128917102633),(1155,109408991060009),(1156,8389533741),(1157,463918594066391081),(1158,68727664943149),(1159,434184),(1160,38388007008284184792236081),(1161,1237000),(1162,14026547292),(1163,8301967182756507205777),(1164,1139547610023633080),(1165,1237012),(1166,9482711945103239266344),(1167,69827176153135),(1168,277331515939624790701357154348),(1169,846777897297813668),(1170,105011884277870),(1171,5369282601),(1172,1080956276055965736),(1173,68726724927508),(1174,6641584539998488272936),(1175,32989040254996),(1176,68723168157716),(1177,68725986992208),(1178,68727060832341),(1179,62128917102660),(1180,495452588020785190),(1181,563009333223923732),(1182,4698177577),(1183,68725651431484),(1184,7584096341),(1185,1080956276055875593),(1186,1121499673590669445),(1187,6510256196),(1188,828761849185280148),(1189,77078356138428422925230134),(1190,696328),(1191,696361),(1192,1121499673590669476),(1193,1139548159443697837),(1194,11275468809),(1195,1121500773102297238),(1196,69825297104947),(1197,436895898602676292),(1198,53332153114644),(1199,1819524076030214197),(1200,6510329941),(1201,4827785482278566801817606686490711),(1202,4685950429614880497685),(1203,270245116042616837),(1204,14966071388),(1205,8389492828),(1206,3691053063),(1207,1220630),(1208,9335173998221710344342),(1209,9408924975959052632247),(1210,77380661434356521609183406),(1211,7583735849),(1212,130304812941467),(1213,3556835333),(1214,163845),(1215,972894631594008597),(1216,999917878962200726),(1217,508967787298537521),(1218,123314344747336099095494722),(1219,14831853662),(1220,9335065932723455115348),(1221,47833453879334),(1222,314473646016437503046470615084),(1223,69825498677335),(1224,1148555359906676919),(1225,2150170654704944627616123445100548),(1226,563000534983155732),(1227,8389533793),(1228,1153061709319823535),(1229,8389042226),(1230,68725986787381),(1231,8389402677),(1232,8389058613),(1233,8523233532201361793186),(1234,67707520536675951590867080),(1235,434217),(1236,990909030103941253),(1237,9371909852130196578344),(1238,1126024165952250003),(1239,69827377766487),(1240,83018967040070),(1241,311992929939422362203222278210),(1242,7583793169),(1243,828761849185075333),(1244,16912982191),(1245,3221561382),(1246,5131922579947303091869184766943368),(1247,1024048),(1248,11207573545),(1249,1067415238322028591),(1250,1130507972356915350),(1251,1548336),(1252,450613),(1253,972895731307806868),(1254,68727664713781),(1255,436899747228983351),(1256,68725315903541),(1257,495452589698629654),(1258,8389320789),(1259,62127104729096),(1260,1117016417612955768),(1261,8892267488468502978696),(1262,572024230469492830),(1263,8389304373),(1264,631419243840446821342454792354),(1265,623979512796944334466520883333),(1266,8302007728900404797638),(1267,1013430327178879174),(1268,972895730301067411),(1269,9150553435095270719608),(1270,1153061709118447806),(1271,136901278171188),(1272,896317493198864519),(1273,5192920848324896149784143857320140),(1274,614075085788296581294037450872),(1275,846777897163571333),(1276,56631157776422),(1277,569516195697485668369336287366),(1278,9445881505701738938530),(1279,131398552305702),(1280,67627347927110),(1281,69827377872990),(1282,77380144799408473029337248),(1283,88859811120683203371794438),(1284,9335137992517053178016),(1285,463918595072901142),(1286,69827377668156),(1287,1013431976379195542),(1288,124257968619629),(1289,8302025743299115614368),(1290,8855473099851636269140),(1291,572025879736934494),(1292,130857387475110),(1293,130303671771268),(1294,9408852906269715513494),(1295,8523224525002509566087),(1296,56630687973398),(1297,140204713058397),(1298,1076461478293684399),(1299,508967235126427693),(1300,572024780225306694),(1301,572019281995628561),(1302,9408852906269715611798),(1303,314470623480495999193595314180),(1304,572019282331623472),(1305,1148555358832672879),(1306,131951059410985),(1307,8191183131675536392342),(1308,77075810226509984157679766),(1309,56630687858696),(1310,633902378470018916152197423266),(1311,14228299911),(1312,222655533981702),(1313,9335065929974743187604),(1314,69827377872958),(1315,138550679412790),(1316,77380661380303427791585442),(1317,138553900974141),(1318,138004548583588),(1319,9445872506202152796324),(1320,77078356138423475190014114),(1321,32039670540121858879045636),(1322,62128917086216),(1323,968389381894357087),(1324,1153058408234655928),(1325,1153061709319749822),(1326,1787965339640979460),(1327,123314603042287727034376258),(1328,1139540462862303411),(1329,1130522268155822230),(1330,65541),(1331,283757016315666440),(1332,1153061709117513823),(1333,7584178224),(1334,56627600588807),(1335,1148557009174143198),(1336,828762948495548566),(1337,4161200147),(1338,8523620443),(1339,69825498669141),(1340,1153061709319692478),(1341,391851654649405462),(1342,77380587498728999716487330),(1343,13221855373),(1344,463924642386993193),(1345,105015642783906),(1346,8117540287063797440645),(1347,1117015317564457080),(1348,2751643668),(1349,1144034165945630846),(1350,1153061709319880911),(1351,8389115963),(1352,860288146289762466),(1353,62871706577752443080212613),(1354,7584178256),(1355,335894),(1356,16912310332),(1357,8389484636),(1358,563003834994483255),(1359,1117010915222388856),(1360,69827176046639),(1361,69823015346224),(1362,69825296998447),(1363,1220616),(1364,9150431836806961201300),(1365,33539064520742),(1366,1148557009375576286),(1367,1153061709319749815),(1368,1148557009375445182),(1369,88859848212345678522023959),(1370,1139542110049312935),(1371,572013782222954537),(1372,9298127387684947132540),(1373,30239858483222),(1374,5839044627),(1375,8389361709),(1376,9150431836806961070117),(1377,68726725247029),(1378,5704589317),(1379,56631426277455),(1380,119687567288490562035482690),(1381,262470492037476332790708486148),(1382,77380587498732848476881044),(1383,8523702366),(1384,8523595835),(1385,990910129817288852),(1386,69827176439887),(1387,8523849787),(1388,53331616120840),(1389,335892),(1390,3691323399),(1391,22542538678277),(1392,110016861820450415651160108),(1393,990910129816895557),(1394,76170185763930494244798588),(1395,8523251546600273789063),(1396,75866884406878309532311639),(1397,968378385771675814),(1398,69826370846779),(1399,76170591758970140204089492),(1400,1148557009375469775),(1401,9408979020803177095330),(1402,1148557009375428796),(1403,6912925715),(1404,15053047628335000698926),(1405,1819512527466668073),(1406,8523218991),(1407,981902380337037398),(1408,9445881522747591794850),(1409,999917329072046230),(1410,76169005104756330836492342),(1411,463901000940683272),(1412,999917878961684551),(1413,56628540219439),(1414,1153060609002537147),(1415,633902377326298265033976938658),(1416,13221019656),(1417,8389402718),(1418,9445881516150320627874),(1419,8389607516),(1420,8389607521),(1421,122408425186410819356295234),(1422,119688342092277903713206338),(1423,1004420928631717972),(1424,1121517267924459668),(1425,77380144857966262831538351),(1426,60480052543575),(1427,1148557009912430780),(1428,1080987069898653895),(1429,68725584339012),(1430,103366442524835),(1431,1148557008368713906),(1432,999917328869679127),(1433,1080983771162443888),(1434,7859209291242790887558),(1435,8389001261),(1436,972895731106570438),(1437,14966071376),(1438,569517405619501529370367164550),(1439,77380661420845722727334094),(1440,77380661434356521609445582),(1441,1144052860663341242),(1442,563017031214538822),(1443,1148536114828992693),(1444,9445881522748665798861),(1446,906210194015744717419274641447),(1447,6510207044),(1448,712711),(1449,76471347307691621823561876),(1450,68726724984891),(1451,12027736550504988786756),(1452,56631426293839),(1453,2990405),(1454,56628540227631),(1455,17614360195764928077450771906454241284),(1456,56631426162767),(1457,5436383252),(1458,9408915964911037358277),(1459,7674638256168252850309),(1460,7010591510958326538409),(1461,1148538315999994054),(1462,9445872508950931742893),(1463,68727664902197),(1464,16040648838),(1465,828762947890700311),(1466,1040443),(1467,1148554809278398648),(1468,9335178533710866424028),(1469,1139548160853287132),(1470,180241),(1471,131404995559591),(1472,124255820685381),(1473,69521204589670402033369222),(1474,8486475169637499846790),(1475,62129319985231),(1476,572019281996005438),(1477,55617339674526364237086783),(1478,626464158657640977000998150292),(1479,824251100920053800),(1480,959367887847833733),(1481,972895731307823254),(1482,7859128219301800099880),(1483,54432000286740),(1484,69520245219352135872135336),(1485,855785096552300583),(1486,855784546662424726),(1487,56630687957000),(1488,77380587633858430155210914),(1489,1035925232349929606),(1490,9445872506202488479932),(1491,7969961830873688367239),(1492,10846928735012546469897),(1493,68725987041367),(1494,68727060832333),(1495,51682885648403),(1496,5839020087),(1497,131404458352765),(1498,5704802357),(1499,47832446976007),(1500,1153061706366836926),(1501,990910679573217413),(1502,696342),(1503,8523849813),(1504,1237077),(1505,434198),(1506,1153060608667254995),(1507,311992929976338370547801489474),(1508,8523849820),(1509,1153061708514443439),(1510,69822679760918),(1511,7584096323),(1512,633902378027517763353822347440),(1513,8302034753247350751377),(1514,463924093772226582),(1515,9335137992517187502225),(1516,9445881521099398504670),(1517,69825498636355),(1518,5839020054),(1519,9445881516150522241214),(1520,14905541226988338290729),(1521,9445881507353825247377),(1522,3691421716),(1523,5704687666),(1524,548872),(1525,999919528296767623),(1526,548905),(1527,16912310364),(1528,1153061708313141438),(1529,1153061708514320574),(1530,9335133469123128721429),(1531,1153060609606951005),(1532,309519165997544756919495245870),(1533,120411020517526),(1534,9445872513900143550557),(1535,69826572509251),(1536,163857),(1537,696337),(1538,972895731106570390),(1539,13503584176538181550119),(1540,62129789599785),(1541,1148557009912316094),(1542,8523317303),(1543,972894631594926228),(1544,69827377741879),(1545,101717040758837),(1546,14831853648),(1547,14832099453),(1548,572025879736934455),(1549,8302007727800557535380),(1550,999917878962151559),(1551,8523849783),(1552,999917878962176135),(1553,1121518367436087431),(1554,69827377856572),(1555,6308945987),(1556,47832917008437),(1557,5838921736),(1558,572025878663061559),(1559,8191322758109539254407),(1560,563017029805056045),(1561,1130525566757953671),(1562,1024062),(1563,572025879736934462),(1564,1153060609606950973),(1565,1548350),(1566,999919528296767638),(1567,507957),(1568,33853944816841031409844268),(1569,1148518522240155798),(1570,1148533915738488982),(1571,1139543211977179324),(1572,1017926228882333860),(1573,140204713058524),(1574,13503584177088541343783),(1575,9335065929974743187652),(1576,1148557009039925468),(1577,1148557009039925461),(1578,855785096552456327),(1579,10847144912193042309126),(1580,262474118076966323544475885574),(1581,1315079681783144452),(1582,563000534513369133),(1583,1747425245675167748),(1584,76471605571119701638324386),(1585,1148555359436914863),(1586,1237033),(1587,1564861),(1588,1148557009912447198),(1589,121504558719036),(1590,2535581007851702181243768159764486),(1591,9408852905719624155286),(1592,62127776063527),(1593,1139534415213011140),(1594,307043285955867485617433182274),(1595,1819516378978697277),(1596,68727664771117),(1597,69826371084375),(1598,572017629976780822),(1599,2576128491667288936085707345477676),(1600,69827176546359),(1601,1153060609606779053),(1602,1022438075987951764),(1603,6510329933),(1604,262463237744553761983627837444),(1605,56631425810439),(1606,1819524075560075305),(1607,98967321214996),(1608,262460819745340580137078677510),(1609,1139547610023649464),(1610,62129789739056),(1611,1008926177124515936),(1612,262470492037476332790507159556),(1613,1819512527600934953),(1614,495452587550883862),(1615,495452587550908438),(1616,10773132748769539981316),(1617,572024230469533775),(1618,69824827506767),(1619,12685050031),(1620,9408979015306290381007),(1621,119687567288493311217205314),(1622,13503521126143398363185),(1623,9408979015306290307234),(1624,32039855016569794759639046),(1625,2150158270771006118243477641109550),(1626,9408956494009484279928),(1627,1071983720075411495),(1628,563003285440184340),(1629,8389492795),(1630,463904850171043881),(1631,463901001410486280),(1632,62129319632937),(1633,9187514498681872752846),(1634,508967237274173517),(1635,9335065932723052249140),(1636,1476558855),(1637,6510190600),(1638,212945636025596127444004290564),(1639,56630687957060),(1640,1153061709319626942),(1641,8389484597),(1642,269899643983874462136911577092),(1643,631424986754742959875395158166),(1644,423386199232012307),(1645,6641395388264651079732),(1646,69825498636343),(1647,572019281995948087),(1648,2150170653798360943369593620054020),(1649,2089330846582459044890558647549956),(1650,1121527714291499182),(1651,1842020080779714564),(1652,572008833883758630),(1653,47833453936695),(1654,60150848751903525773131908),(1655,110016824886428771268788268),(1656,7584178217),(1657,1139534415213011077),(1658,67103352950426848959185046),(1659,26391030702085),(1660,572019281995948094),(1661,62129655373895),(1662,68726725271643),(1663,14905203421280479543300),(1664,138546988802140),(1665,68723637919792),(1666,9445881522747390468258),(1668,572013783833829438),(1669,999917878962077879),(1670,68723033800724),(1671,572019281391763503),(1672,1139534963693428900),(1673,463922444504588329),(1674,1319612968828518444),(1675,68726725238869),(1676,7305658333200229924999),(1677,69825297096763),(1678,1153061709118447799),(1679,1153061708313141311),(1681,90712930852872),(1682,9335070436322008604836),(1683,572019281996030000),(1684,3221561380),(1685,1116994424695840936),(1686,77380661434346625332805686),(1687,1639378441399271485),(1688,1148557009375445175),(1689,1135007721545826428),(1690,104465954168995),(1691,47833319546887),(1692,490918750682685448),(1693,2662693),(1694,1076416940488450089),(1695,9408979015306290380975),(1696,98963563528244),(1697,2535563671855448907461402672087084),(1698,62129655382057),(1699,1315111018065862660),(1700,906210194089666827543739220009),(1701,981897982156111924),(1702,9445818464105330507949),(1703,1116971880479072316),(1704,631405037375556281070769217698),(1705,1153061709319610556),(1706,824256600089084054),(1707,1148519072331612183),(1708,140200551743650),(1709,77380587593312832791683092),(1710,77380144799410672119685280),(1711,563000534983155748),(1712,9298167887641705095221),(1713,1819512527668027438),(1714,418881500093194260),(1715,1837537923642941517),(1716,572019281995980887),(1717,6174728277),(1718,101167217795220),(1719,1153061707239112815),(1720,103366375415977),(1721,9408979025201693368482),(1722,311992929976338372197068931138),(1723,626473226892704305760928497784),(1724,837764099563724943),(1725,8523210793),(1726,77380661434356519864295536),(1727,9408843893572164190248),(1728,2515298598551167463488809194618924),(1729,1153061709118447679),(1730,860244157368016937),(1731,2150158270771006118239079124811820),(1732,1040432131183337622),(1733,105016045502636),(1734,4685981953712290521136),(1735,1080990361252012126),(1736,114906549305385),(1737,819747496996962324),(1738,1139514621721690279),(1739,77379554490089513927573649),(1740,1842034377115516977),(1741,9224371956933029675195),(1742,9371770231199187894398),(1743,77077876451020516003250288),(1744,5838635027),(1745,68010268698602297288294545),(1746,9335047913926496157736),(1747,633900261816956550506476077216),(1748,77380587588802088553807967),(1749,1157564208629399648),(1750,1139534964834541732),(1751,9335169515514951745656),(1752,824256599484235796),(1753,100616454447124),(1754,860289795288826018),(1755,9408843893572164288564),(1756,1819524076030214204),(1757,122108260091140525062438932),(1758,222108462850094),(1759,32989308690452),(1760,3557138452),(1761,119861063303365),(1762,1139537711398051893),(1763,47833252274185),(1764,44535388880904),(1765,1139534413065117822)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2610896,get4 s2610896 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2610896 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b225a5c40319b1 0x2b2664384eb14ea 0x336610b82190e15 0xd3c29a83cb00b9) (w 0xd3e3538af880bb 0x1df21e5c5cb0869 0xfac2e1477d8182 0x1df407d4af98e46)) (q (w 0x108c28c477d8182 0x341e29b88088847 0x177a690c0710e41 0x7442e14dcd880e) (w 0x10aa2b8c3bd0ae2 0x6418f8dcf81aa 0x370c1c2801d0026 0xbfc5d04dd18ae6))) (q (q (w 0x36143fa4dd38bee 0x10ac05a82de9b0b 0x37561e485c285bf 0xe628c80390855) (w 0x165c02b85711191 0x15c62628bd880af 0xcfc16f83231279 0x1e443bb880d17b3)) (q (w 0x21242ea85371896 0x13845e54dd7893e 0x170c1f587189bb3 0x20321f5c201042a) (w 0x10ac19185371476 0x218c0398aa70baa 0x212462585ab0c0a 0x128c64b4719893e)))) (q (q (q (w 0x242c4034a3b8936 0x58419f898a9217 0x37761468a3c9bb7 0x33ac4e982e11add) (w 0x3526efc0e31adf 0x17546274de1814e 0x115424f884e9bc7 0x189c2888de2909f)) (q (w 0x313a6f1c49f174a 0x127c6e18dd1178a 0x37461c2831e978b 0x32a26f2c4551bc5) (w 0x2db453e4ca9899e 0x38c47c8dde94fb 0x377e0f3868291f3 0x379e0d482210061))) (q (q (w 0xde26f4cdbd1935 0x80c1864deb87aa 0x1fe26f4cde905ce 0x234a3fcca750d9a) (w 0x37b620085f11056 0x17dc5f98dd905ed 0x29046d086d885ef 0x2640ea80308db3)) (q (w 0x37be0ac89c48063 0x27e4170875f01b2 0x1dac31d88791082 0x17a421788631356) (w 0x37c619f893c93f3 0x8042e14df3901a 0x37d6275830f079a 0x37de25a86370afa))))) (q (q (q (q (w 0xb7c19189f91be6 0x312c2d586050a6e 0x21242f485d50ad2 0x10aa4fcc881056e) (w 0x2be2131ca4f04c6 0x166c1878201042a 0x1d6c53e82631b86 0x16ac30288630f22)) (q (w 0x17e42ea8c4b0ad2 0x37dc44082b71092 0x22042f482b713f2 0x2fca431c5691092) (w 0x27e63bb8da50602 0x1df2527c6491515 0x293c2cb881b0f9e 0xb8425683cd0b86))) (q (q (w 0x13a427682010406 0x27e415b830f0612 0x126c2b482b70c36 0x186e43184730946) (w 0xb1418782030ef9 0x21d43bb881b0f9e 0x11cc4c785690c36 0xb845e8461b90c6)) (q (w 0x165c18783090402 0xadc2b487911a96 0xc2412d8df493f3 0x2a2c1c288cf0b32) (w 0x233a12dc2b70ad2 0x293e2cd85970eb6 0xc3c10089150b85 0x27e412d8a4f15f3)))) (q (q (q (w 0x128c24d84730ad2 0x96e431861b056e 0x13b425783d50d05 0x2be416482bb09d2) (w 0x76c2cd87cf1036 0x108c1d381510376 0x175c3ad8a8b0f22 0xa0458688750ba6)) (q (w 0x126c239856904b6 0x263c30d88630946 0xbda12dc86308e6 0x36145f942f78e86) (w 0x1e6c17b87830a6e 0xc1443a8a3b00ae 0x1da43a185690b56 0x8840dd405784b6))) (q (q (w 0xc161918df085ef 0x1da429b8bd90fe9 0x186e42485d504b6 0x218e2cd83eb061d) (w 0x1e0c46782631b86 0x21242ea85f90c36 0x96c3b487430ad2 0x35ec3be461b856e)) (q (w 0x1e0c15b87f70f66 0x218c467477d8ed2 0xadc30d8a3b0efa 0x20043b487430ad2) (w 0x61230dc25b00ae 0xcfc59285270b9a 0xfac2be85950fea 0x6162b482c5061e)))))) (q (q (q (q (q (w 0xba43cd832b0515 0x62c0ac830d05c2 0x5440dd859b07d6 0x1e0c211813f02aa) (w 0x174c2eb8a3b030a 0x186c1408b0d1102 0x1d0c3b480571002 0x1d7a02bc56904b6)) (q (w 0xf64557868305c6 0x1db43b887770426 0x16da0c2c1df0ec2 0x1ec4341825b83d6) (w 0x741908d2487d7 0x126c00c80131b86 0x22e43c544238946 0x27742e3882a8b2b))) (q (q (w 0x1df60be82828c37 0x1e8a431cb2d0e55 0x61c18749f99afa 0x15cc4fc80e30d3e) (w 0xadc411877110a6 0x242a0c3c98700ae 0x327a34fc78b076e 0x266432588070afa)) (q (w 0x38c34f88cf05fe 0x61c2568da90f46 0x15c3b887511046 0x1c1c6f686cc830f) (w 0xc242758c87011a 0xadc25a830f0416 0x61c3b8880f0f86 0x84c5af418780ae)))) (q (q (q (w 0x31405c82e705c6 0x8d4614876b061e 0x1d843ae83b701f6 0x1a0a429c0e30eda) (w 0x84c0c282e306f2 0x233c0ed830f0612 0x12bc557875f10a6 0x1ddc45c84ad0966)) (q (w 0x15c3b087270eda 0x23b445d8187056e 0x1a7a0c2c187056e 0x12b46d487a31a0a) (w 0x11cc3b8875109d2 0x61e41185f70c4e 0x2b4440787c30ff1 0x12d42758707190e))) (q (q (w 0x15c0c281870ee2 0x17dc2a58626830f 0x14c4274469f8eee 0x189c2ae84730b6e) (w 0xfaa298c5f710ea 0x13b425984af07b2 0x69a1f5c47309d2 0x2d42db884303d6)) (q (w 0xfac31585170aba 0x18144bb82c90f22 0x23b43e7829d19e2 0x85c18682e10a62) (w 0x22ec0c381850d3e 0x85c4e34185830e 0x1da402b87fb030f 0x15f454643eb830a))))) (q (q (q (q (w 0x1fec3b482170b6e 0x28ec43a855d00ae 0xfac40085f70c4e 0x18436c43eb830a) (w 0x1ecc6bd830f1b7a 0x1fec1f582170fee 0x15e0c2876900ae 0xc3c18482131065)) (q (w 0x22dc53287be830b 0x145e552830c87d7 0x321c275870707d5 0x1ddc4d583eb94ea) (w 0x1db43b0842f0ca2 0x36f44e186288a63 0x1a7e187830d056e 0x2fc0808023021d))) (q (q (w 0x1b341ec887c8db3 0x1c1e187869f056e 0xa9408a86d900f9 0x4560348a6480fb) (w 0x206a3fcc06912f5 0x33c44074853959e 0x261e0448de69217 0x2666164820b061d)) (q (w 0x1c1e23984790e0d 0x240c1af806d0659 0x6843d8490387ba 0x240c19f8d490b22) (w 0x1ac435986bf0dee 0x2fb41ee8c750a9e 0x270e33486be9207 0xcfc2e58ab30875)))) (q (q (q (w 0x11e427449f99056 0x1ec412d4a3b895e 0xb2415d86a704b7 0x23b452f83d3061a) (w 0x293e64384eb042e 0x96e164825b1b79 0x2a2e1e781150f7d 0x2a366138771101e)) (q (w 0x19444298a8b0a61 0x321c2758a3b151a 0x2a2e2718057184e 0x4541b88ce701fd) (w 0x2be66f58a8d80e6 0x194429887cf1036 0x14c625984b51476 0x1f0c3b8880f15f1))) (q (q (w 0x2a2c2598a3b0a62 0x2b2a298c4e300ae 0x3ec07f843b008e 0xc2415286d919ce) (w 0x8241098dbd0d06 0x1db452f86cd0d3e 0x11cc61383831476 0x1a7e27583d309d2)) (q (w 0x309c34f890b149d 0x1a7e2d58a3b0c0a 0x26446de81850ebd 0x31d4383857d0412) (w 0x1b342fb860509da 0x1c1e1c187610eda 0x36f4341807d0611 0x19f436682090426))))))) (q (q (q (q (q (q (w 0xc3203ec3830d62 0x139403e830f04b6 0x1d843b686cd0e0e 0x17dc1f183830c0a) (w 0x1a7c2598903095a 0xe0c332862d0bee 0x181451d85310b56 0x138c02b85e10002)) (q (w 0x14c600c831e84b7 0x13ac274847914bd 0x1a7e1ea83708cfb 0x100434a85e30da1) (w 0x2b3c41589f90b8e 0x240e5528dbc8e0f 0x27e640d87411005 0x1b340c288771b79))) (q (q (w 0x39607280e6949f 0x39e2a6854f0349 0x192a0d2cdbd0309 0xa41964a8b9ba6) (w 0x32aa552c36506be 0xd7c1c78aa50d82 0x150c12d4af989da 0x1b346b1818496bf)) (q (w 0x30a61c18a4e97a3 0x10ea678c33f11f1 0x37ac65584eb06b6 0x341601280b70cde) (w 0x96c6828543101d 0x3fc0dc871101fe 0x352613780e301f6 0x352468283dd1529)))) (q (q (q (w 0x38c07d80ff0372 0x233a54ac26f0e22 0x90414682d71aa2 0x2be26a8cd711a93) (w 0x148257cc3dd067e 0xc326bec5cb0862 0x36160b4820903c6 0x34126d4c85b1055)) (q (w 0x3fc07d843b008e 0x312c2ca4047984e 0x165627484731b52 0xc2412886bb10fd) (w 0x30433e85b10412 0x1aee27588c5058a 0x60c6138c870e0d 0x96c2ca8da90f22))) (q (q (w 0x1aec4034595952a 0x13a42398c271896 0xedc2ca87851006 0x25ec05c8a2e8d77) (w 0x13ac61388b70202 0x1aec40688bb190e 0xedc2ca88030f0a 0x9c39b8ab28b2b)) (q (w 0x3ec080843319ce 0xdc434a80c10d77 0x1cde25784b31956 0x1a6c35d487f8706) (w 0x31405c881c8d77 0x122439b46bb8d76 0x165454a825b0306 0x24401386ac8e6f))))) (q (q (q (q (w 0x77c151823901c2 0x94407d81011b82 0xb14060830904aa 0x31342924091918a) (w 0x172c21886ad9afa 0x1acc1b886f70d76 0x1cdc04884ec8d77 0x203a39bc25b0306)) (q (w 0x1f0a40ec79f1a62 0x207439b87111a62 0x1cde2ca84ad152a 0x1f3c35d809106f1) (w 0x96c0c187371036 0x12bc25984b5152a 0x2a542ca887f0b2a 0x2c92048c25b0306))) (q (q (w 0x246048854f0aa2 0xbf429085f71465 0xc5438883190f9e 0x12cc1c18c7486f3) (w 0x34bc2db46bb895e 0x1ac4376807d061e 0xf8c35d84e507b2 0x1934328857d0f16)) (q (w 0x1e1c17e8aaf0bee 0xde404887790f22 0x12d42568a950c0a 0x2462ca84af0966) (w 0x84c1048d8704a1 0x16e416280c10706 0x139403e88c487b3 0x15f440383e307b2)))) (q (q (q (w 0x2abc2fb864d0ca2 0x1e143db880d05fa 0x12bc048879d1006 0x165425684b50966) (w 0x2e7203eca95076e 0x3645af87a305fa 0x96c54a807d008e 0x203c6a48af48123)) (q (w 0x11cc048874b0f3e 0x1f454a825b09d2 0x1c1c3d440919172 0x60c0488c87152a) (w 0x365414443d984b6 0xadc18482e11116 0x1aee6b88595851a 0x214c02380d907b2))) (q (q (w 0xf6603e825b0122 0x1e7c5af8af90f45 0x1bb654a83d90002 0x352418482e11a69) (w 0x1ed2383c28d056e 0x2cb405a814b1236 0x90438382f11246 0x1f43768737851a)) (q (w 0x3ac6ce46ed84b6 0x21fe5418c54903b 0x1ea43e6881d0d75 0x96c1ec84b50dda) (w 0xde21ecc07d152a 0xf646138bdb095a 0x1ea43cf83ea86f3 0x22f2048ca950122)))))) (q (q (q (q (q (w 0x15742da85910706 0x21f423982090c52 0x12cc3cf83dd11ea 0x233c4a587a3095e) (w 0x1ea42fb84ad18c6 0xde43ce807d0e5e 0x24654a8091096a 0x203c0e380d9008d)) (q (w 0x1c1c57a43d9900e 0x71c1f5880c8d77 0x1aec429804701b2 0xf66274847307b2) (w 0x16544068ae90c4d 0x214c02380d9038e 0xf642d587370cca 0x138c2f084e908e6))) (q (q (w 0x1f4048828d06f2 0x20740e3404784b6 0x11c25a8737101a 0x1f412d80910f9a) (w 0x26c40e3404786f2 0xc5438883170f6e 0x96c03e8379008e 0x1f651184e8808f)) (q (w 0x87c2cb83bd1191 0x23a462582810846 0x19442fb85ab029e 0x87e0608db28123) (w 0x1a2c33487bb0ce5 0x8dc11c80e1028a 0x3ec6e0825503be 0x304187830904a2)))) (q (q (q (w 0x259c080425b858a 0xb14060825b06f3 0xf66078831e84b7 0xfae19f82e919d5) (w 0x1da43cd822d1b55 0x8b602387f500ae 0x3032211ca091b85 0x19745d28595856e)) (q (w 0x2f643bc46bb8ad2 0x375c35d875f0f3a 0x15a45bc85d50cba 0x1e7235dc22d093e) (w 0xc8c606875f1be2 0x175435d871904c6 0x19745d28b79056e 0x8b62b4822d093e))) (q (q (w 0x326235dc0b515b5 0x288425c80e1022a 0x10a41fc8ca51056 0xd8c1c483230d76) (w 0x11640398af7124e 0x1ecc2f0842f067e 0x15c6d587690fee 0x29045f04057808e)) (q (w 0x1bb60808309061e 0x2bec5208da10ce9 0x1c1e184830f05ca 0x15e02380570fe9) (w 0x282403881290e15 0xb7c1918dc306c6 0x19743b5875d067e 0x127c5bd85f90baa))))) (q (q (q (q (w 0xe60e9803885bf 0x200c0398d370dd9 0xc8c0e9c3050f6e 0x174c2ea82df0072) (w 0x311c5bd8dd7056e 0x15c32e849f0ad2 0x166c0f785c28073 0x2e3c53e8a83138a)) (q (w 0xf9c0e98b6d0e4e 0x98c19183351b86 0x1c6415b85d50bf2 0xe42b48c4716f6) (w 0x15c32e849f045a 0x15e2be8d1e8073 0x3fc1968ce70d89 0x271c43d41d3822a))) (q (q (w 0x36f2116c217093e 0x17842a442df9482 0x17343c440398072 0x1c66078828a860b) (w 0x9c663e863304e1 0x1c4c44580d116a5 0xa343e68c550656 0xbe463046338e86)) (q (w 0x1cba319c7430c66 0x100c5d747899b96 0x3ec52081a4903b 0xcfc57b8ce29117) (w 0x22f65ff87c2916f 0x3440a5887f0df5 0xc2415b82f10d72 0x1e8c3c5828d0f9a)))) (q (q (q (w 0x9cc29342f18ea2 0x158c51848c593a6 0x324434982130d66 0x274c293804902d2) (w 0x15fc63d833f0766 0x2c942a882eb05ca 0x96a2b1ccf90afe 0x59444548e98306)) (q (w 0x1ecc071871d1316 0x1e6c19f80470fee 0x1d0c04887fb1aa2 0x24602388e90f06) (w 0x20041f586330f35 0x11c47487830122 0x274c31a843a8123 0x367a319c0e319d6))) (q (q (w 0x194c6968573099e 0x252e24f882318a6 0x1b841b286971751 0x14945e384bf07ae) (w 0x210451085cb0802 0x1ac1b14697867e 0x5ac5184327864e 0x21520b5c2130586)) (q (w 0x6860d082091b02 0x19b2370c8e90071 0x12fc5e386df064e 0x10ec200854f076a) (w 0x1c74338871113a6 0x2bdc19f826f01c6 0x160c2c08696864f 0x28844e983170a9e)))))))) (q (q (q (q (q (q (q (w 0x29044be4317867e 0x12fe34986990cda 0x1e2436946979b0a 0xa3415b830905c2) (w 0x27fc54546d39ae2 0x1ea434b865309a6 0x38436987110e5e 0x252c66d831701b2)) (q (w 0x181419f8af7064e 0x150c24f8183008e 0x315437d40918122 0x1f34146836b01a2) (w 0xbc43d1878b05c2 0x2441f588bd0ac6 0xe42a181830dc2 0x52c43f87048123))) (q (q (w 0x233c5a986b901a2 0x1e743e6828d14e2 0xbc63a380d901c6 0x38c2b1cbb71115) (w 0x3774467879d03b6 0x194c43d86e10f0a 0x1d1c40187b7101a 0x1fd42a18807093e)) (q (w 0x1a5e0488039008e 0xba4445884b0b19 0x2d4031836b0f3a 0x200c3db80fb01fe) (w 0x1a5c370878505e2 0x24401c8543100e 0x1bb407080fe8073 0xbc65c78d888123)))) (q (q (q (w 0x326a34bccaf0eed 0x2dc05f8add0cea 0x1a5e34b890b01f6 0x1b4e09f82171a51) (w 0x21ec13688230eee 0x35b424f8697056e 0x1ddc32988688d2f 0x2fd2370c7270ebe)) (q (w 0x3fc10b80d91b12 0xadc039830f15b6 0x29044be86748ddb 0x9040be8dba8e5f) (w 0x210c06e875f0e5e 0x2e543b8804101f6 0x1c623c4c0b50eda 0x1cbc352471982fa))) (q (q (w 0x212e1db80388f9b 0x362450388cf1581 0x2dc06c80e1097e 0x146c2f08adb01fe) (w 0x1e6c42ac24100e6 0x1ecc01c80731856 0x11c3b4884b0e86 0x14ec02387690d76)) (q (w 0x2e3455440478072 0x21fe19a851890d3 0x9bc3888c0d0d2d 0x1784137829701c6) (w 0x14dc023884b0072 0xa5c4348039056e 0x212c24f85e104de 0x2d445204697808e))))) (q (q (q (q (w 0x9040bd8db91b62 0x1d84370875f0ee2 0x2443d446e18eda 0x24615b8039195e) (w 0x1cc04882410dd9 0x14dc3708bed1216 0xadc34b8039093e 0x246023884b119e)) (q (w 0xbc2370c15510fd 0xc7a178c75f0482 0x237c5c789ad15ce 0x9040dd85fb05e6) (w 0xe4287875f05e2 0x85c42a87a285e3 0xbc45f680730322 0x2aa409f815102aa))) (q (q (w 0x178434b8091188e 0xe4023884b093e 0x1a5e05a88428123 0x2b6c17846ed8122) (w 0x212c06980b505ae 0x2b6c3b0878885e3 0x2d437682f1188e 0x11c425849f0122)) (q (w 0x316c18740478072 0x1cbc15b8a070d1e 0x384071826b097e 0x45407f80b5016e) (w 0x1cd4393807315b6 0x146c023813b026e 0x14ec01c884b049a 0x19cc35440398072)))) (q (q (q (w 0xba43af40478436 0x233c4fa40918eee 0x20bc141877d02f6 0x9043a9830d05c2) (w 0x14cc1e285a485e3 0x17544e2844d03f2 0x2a62299c6490c96 0x27e4376c817059a)) (q (w 0x39a3bec81b05fa 0x1df4073c80f07ba 0x164c53786ec8efb 0x242c40d84cb1006) (w 0x1e7c3f4877d0fee 0x1bb429d876c8ddb 0x56444946ed9006 0x153c29085230672))) (q (q (w 0x1df6265879f0aa2 0x1fa43c4c0f50f3d 0x2c6416b88169097 0x1d2c51c81511246) (w 0x56410f48558aa6 0x153c42a87870a46 0x1e7c425881b0aa2 0x206c376877d0fee)) (q (w 0x144c593477d8fd2 0x1b8a425ca3d12a2 0x215600c8013003a 0x21a640b848b17dd) (w 0xa3457a890b0ed9 0x21fc162878690ff 0x21fe15b879f08e6 0x21fc47a8171101d)))))) (q (q (q (q (q (w 0x206c43482b70bee 0x2fdc274477d8efa 0x39c3288ab1095a 0x17dc3be830905c2) (w 0x31ba3bec81b10d2 0x148c19c8159188a 0x1e7c2a8854f0a42 0x153c29048698fee)) (q (w 0x113c222487f8aa2 0x1e2443448df880a 0x1bb440d87e90efa 0x15442a785228ddb) (w 0x40405280fa8efb 0x1f6406184730f76 0x1f64061897d093e 0x1c6a3c4c49f014b))) (q (q (w 0x113c3ec81291806 0x19743f4878909fe 0x113c052478987ce 0x19743c48a05047e) (w 0x3d448b40a58fd2 0x18e41f082e10e36 0x1c6a11fc54f0aa6 0x8fc2a783e10252)) (q (w 0x1fa437680a5101e 0x148440140a58f3e 0x1f6446f83390696 0x15442a78d010922) (w 0x1fa437680a5102e 0x8fe492828a814b 0x564294852f1005 0x111c19c85dd0516)))) (q (q (q (w 0x14a62a8854f0896 0x5640398303031d 0x9045ce828b0eda 0x1e1c07a871b85c2) (w 0x1534522860d19a6 0x1e7c3f4854f0aa6 0x11323c4c8170dda 0x10340e387bb86aa)) (q (w 0xa34120888301de 0x5bc4de8282838f 0x27dc3a288cf0066 0xa3444181c70dc6) (w 0x21520e3c2410e96 0x29f23a2c4990942 0xa2c0bd890b0cba 0x154c3a5863905c2))) (q (q (w 0x8fa434c2410a9e 0x21a4401877d02b2 0x3d4120854f0aa6 0x71e3a281c70eda) (w 0x19742b4839d0509 0x17840c1890b0532 0x1f641198be6847f 0x71c3c380f5141e)) (q (w 0x1fa437680a50f12 0xe2c145477d8f3e 0xb8411f876d0efa 0x154c0e380f50c72) (w 0x1e7c3f486ed0a9e 0x71e05287890e8a 0x1754205839910a9 0x111419c8926847f))))) (q (q (q (q (w 0x13fc3b683cd047e 0x324c229865b0522 0x1e243a281c71026 0x2963f4879f014a) (w 0x2920e3cdc30849 0xa12052c7e9099a 0x200a11fc2e101ea 0x153c29080e70a6e)) (q (w 0x12b442943998aa2 0x10141cc8339089a 0xb8429443998c5a 0x116c4298639095a) (w 0xe64316854f0aa6 0x3d43a589710fee 0x1c6c54c43998fd2 0xe6440b80f5148a))) (q (q (w 0x17421ccc7e90a9e 0xe2c145823310b6 0x154c31c82e10aa2 0x116a1c5c0f50a9e) (w 0x14a6225844d080a 0x1e1c1c589a70ed9 0x1bb43f480a50732 0x22d420b40a58f3e)) (q (w 0xe662568d0a8717 0x23ea2a8cbf90c19 0x13446d145d182b6 0x1c6e1c885648ddb) (w 0xf2e5b083ab0795 0xfda3a2c6531681 0xfde1bb837d16f6 0x140c09484ff0bf2)))) (q (q (q (w 0x12641fb477d8932 0x2cc41b243f78bf2 0x8d4666478981fe 0x404128804300d6) (w 0x25e4238480381f6 0x1f4c20386270c46 0x96a429c4990bf2 0x62608082c50312)) (q (w 0x214c01c877f0182 0x9045418b6890a7 0xe422b4855851a 0x1e6242dc5e10efa) (w 0x7fc031816f1116 0x8042be876701fe 0xc3c2da8d4501b2 0x1fb418482e1024a))) (q (q (w 0xf341fb8bd70112 0x157431382b70a0a 0x76c3f487af0c46 0x1e621fbc5f90932) (w 0x2f2c42a87f305d2 0x86410a87ed0ece 0x1c5c39f8309061e 0xb5c15b83f70252)) (q (w 0x1264313873f119e 0xfde429885b0bf2 0x1702429c0c11005 0x904467828b1b12) (w 0x1134429877f0c4e 0x1f8c174879701ea 0x1cec21782e114b6 0x113c43983090f56))))))) (q (q (q (q (q (q (w 0x17e41be83f70816 0x177a1fbc77d0932 0xa2a42ac13b027a 0x43c0485b80b6) (w 0x437448698efe 0x5c39f88738072 0xfda441c01b0022 0x35452143f7898e)) (q (w 0x22d6202844f19e6 0x170a474c6890c71 0x4e44d148fb878a 0x402485c50f0a6a) (w 0x439d492592aa 0x4357494b8e7e 0x641aa46af95fe 0x130c3be49678776))) (q (q (w 0x12dc2c2863c92e3 0x3dc077831a92f3 0x3fc01280fa92fb 0x268e1058b36804b) (w 0x26c612088570515 0x26f655f82c10d41 0x20624faca6b101d 0x117c4d948198996)) (q (w 0x18a42fb866493f3 0xb3c12749ff8c56 0x10c0148a52849f 0x3ec080841b082e) (w 0x92407780b2940f 0x2aec18640b3881a 0x8ec0228c889447 0x9dc13d802501fe)))) (q (q (q (w 0x1112517ca731446 0x1bd2519c31d063e 0x28e617082e91032 0x17840618db1052d) (w 0x1e5a529c1390276 0x159a535c7990002 0x186a538c6a70de6 0x17b45fc4a8b896a)) (q (w 0x29a421d4a958bde 0x2d433d4a6993a6 0x2abe07f810101b2 0x2aee00080390fa9) (w 0x2b0626d84d51a95 0x2b9e3c0803910d1 0x252e48c8c931295 0x25d2574c54112e9))) (q (q (w 0x101442a4af58c9e 0x2cde1c7808e965b 0x2cb25a9c5b31549 0x219425e4b5f8bee) (w 0x2da62658a6e90cb 0x2d865b0833d06bd 0x14625b6c5e910a9 0x13741c24b8d8ae6)) (q (w 0x5c62fb8170973b 0x4f409b85690a31 0x59c1a18526975f 0x2ede1ff841682cf) (w 0x1c9a5cec4d71739 0x165c3dd4bcb8a8a 0x2f66324864b0baa 0x105a5edc3bb06a9))))) (q (q (q (q (w 0x2be42604be1927e 0x1acc63a86df0906 0x14ec38285a5074e 0x30242da87270726) (w 0x6c47a88b908be 0x1cd40d880170022 0x1d441ee857d0e96 0x4f409b8a108983)) (q (w 0x199c2fb864c95f3 0x18d43ad8bef8c96 0x2fd617084ad0afa 0x2fde3a587351365) (w 0x2fdc1d3853b0b49 0x16ac3ad85f70c9a 0x22e422f84ad0362 0xe4c604872705c2))) (q (q (w 0x21cc47a83dd0b6a 0x2fde00b801b0022 0x1d2c39a8b1b0119 0x199c260864a97ff) (w 0xe4c5ff875b17ee 0x2fd464a85b50426 0xf7427185ab05c2 0x1f2447a88b9095a)) (q (w 0x130600b801b0022 0x1cd45fac6cd1b79 0xc8c57c4bf78e96 0xf741da85570b6a) (w 0x2be42448bf695f3 0x23d422f830d0412 0x1b9a57cc3091172 0x2bac3814bf79bb6)))) (q (q (q (w 0x4409d801b05d2 0x2ffe1708139002e 0x2be426085390e8d 0xa4c5fb87028e8f) (w 0x5c008801b051e 0x309e16e886297ef 0x6dc0d5872b17ee 0x2eac5ea8bd097ef)) (q (w 0x1d2c39a82e701c6 0x2bd43ab8bf7175a 0xb842608a8b0eb6 0x1d1c28d85ab15f2) (w 0xa4469a4bad8362 0x24143938bad0e06 0x5c008801b067e 0x1d1c57c84c105c2))) (q (q (w 0xd940398bca975b 0x101426f84450672 0xf7445086e908a2 0x2ffc3ad8af50eae) (w 0x6c0088bad0e02 0x2be417084c1002e 0x6c43a3851b0b56 0x6ac1498c269797)) (q (w 0x16ac1708af5036e 0x1cac0d887470a36 0x13045ff875b1796 0x445d6870115f2) (w 0x299a0d8c0170036 0x6c43738073042e 0x2be400b801b0022 0x1c0c1478d348363)))))) (q (q (q (q (q (w 0x13045e5872b0362 0x4400d8af905c2 0xbb457641b1802e 0xc942af88348527) (w 0x1c0c146889e85db 0x130600b80110036 0x1b9a3a3c4cb141d 0x1d5c166854511da)) (q (w 0x20d600b80110036 0x196c427825f1bc9 0x6c06a884e913f 0x252c44f865b0022) (w 0x20d60d88743106a 0x1cec2a2894f0dcd 0x6c00b8011106a 0x1d6c5ff8308906b))) (q (q (w 0x28e4381489f96be 0x9a44a5c309051a 0x252c3a14a6781ae 0x1f2443987010362) (w 0x5c00d8011106a 0x1cec06b826914a6 0x20d43e481370276 0x227c008801b002e)) (q (w 0x20d43e488730e02 0x227e00b801b0022 0x9ac06b844f1bc5 0x4dc09d889f056e) (w 0x21cc38081b10e86 0x6c00888350f92 0x31dc184489f802e 0x1ac51c80db0cea)))) (q (q (q (w 0xa3408087030086 0x1cd456d80fb0e4e 0x1f2443987010e96 0x5c00d8011106a) (w 0x9ac05a81b10e86 0x93409b813b10c6 0x21cc59687008e6b 0x299c00b801b0022)) (q (w 0x185418782170e4e 0x1c0444f8735056e 0x1d0c09b813b10e6 0x5c41a87c90362) (w 0x2f8230ac0110036 0x125c28147358186 0x6dc30a82dc8e97 0x130439341ab8356))) (q (q (w 0xc3c06c80e3042e 0x9ac05a82cd01f6 0x1d5c0d581370276 0x2d413541b78c2a) (w 0x1d6a260c1370276 0x1ae4516870305d2 0x3ec61a872701b2 0x4dc227840515b6)) (q (w 0x18543ab81b10e86 0x6dc38081ab0982 0x6c6008801b002e 0x1cec0dbc49117c1) (w 0x6ac16684c10362 0x310a0d5c6150eae 0x4e409d81b181ea 0xba44888aa28983))))) (q (q (q (q (w 0x268438146158bd6 0x6c00b88730eae 0x4e410f46b98022 0x1f240d587330d72) (w 0x5c00d8011106a 0x24bc26087028d73 0x130600b80110036 0x1ccc39d80c9058a)) (q (w 0x4435c87010356 0x13023a1c0170036 0x2d7c3ab82c70182 0x1ccc35c87010e86) (w 0x6c00880170356 0x6ac61f87328983 0x2ffc00b801b0022 0x1ae438084c10eb6))) (q (q (w 0x6ae00d8011002e 0x1132260c4530889 0x2ef437446b989be 0x132c63788df01b2) (w 0x1d0e0d5831f063a 0x28bc39987370e05 0x1cde18886e3105a 0xc7439b80d90d71)) (q (w 0x85c3738213063e 0x295a35cc1ab061a 0x2d407d88b901b2 0xc7c18e831b15a6) (w 0x325c39bc54b0356 0xe041ba837b0e86 0x1ae635c86e90356 0xc7c18e87290899)))) (q (q (q (w 0x1d0c3adcc970356 0x6ac1c0837506f6 0x1ae447b86ea905b 0x85c6b886e6906b) (w 0x1ccc184830d056e 0x33f452f4835906a 0x122c27484ed0b66 0x84c18482bd0d4e)) (q (w 0xc443718877061a 0x1d0c64b88350e06 0x6ac1c0837506f6 0x325a35cc6b90dd6) (w 0xdd41bd8743132e 0x289a41ac1ab0702 0x1a940c288638426 0x3fc02280bb0cea))) (q (q (w 0x1b8c13c802501f6 0x1cdc37440458622 0x1934119857d008a 0x20d437585f70bbe) (w 0xb8c26f844d01b2 0xc7c18e832105ce 0xdd41bd8743192e 0x1ae417081ab0702)) (q (w 0x1c0c07a882c808b 0x9045974045808a 0x18f44c18c968d73 0x36422684ad099a) (w 0xba41868213145e 0xc741c083110dc6 0x6ac18f837506f6 0x1d6a022c0450dea))))))))) (q (q (q (q (q (q (q (q (w 0xe0407a844d099a 0xc7c1ba837b063a 0x11602287030356 0x1cde05d80c70ce9) (w 0x10a23adc44f0851 0x113c212482d88a2 0x130626584c0906b 0x18fc30181b31731)) (q (w 0x9042f38b770bbe 0x146c6ed8703051e 0x1c1231fc6e70642 0x1154627863f0a72) (w 0x2bfc18d831f0a8a 0xe041ba837b008a 0x2894485463f8356 0x14e45cf8704913f))) (q (q (w 0x1cc31f8c9707ba 0xdd41bd804515fe 0x151437381ab0702 0x1140988afe8c7f) (w 0x6ac1c0837506f6 0x6cc1578b9891ef 0x9042698b0e9223 0x252c06b89489297)) (q (w 0x325c48886030cae 0x1514373870511ee 0xe04022863f0d5e 0x177c147837b06ea) (w 0xc840d5831f0482 0x376c382463f8a72 0x1b9c31f87030a72 0xdec0228aff0a8a)))) (q (q (q (w 0x18fe0d5838106ea 0x1bac31f89d10e65 0xdec0228aff0002 0x23de0d5838106ea) (w 0x115431f80d50851 0xc6c18f88f70dd2 0x4c4382463f8356 0x2bfc31f8c970a72)) (q (w 0xdd42a286e7008a 0x18fe0d5838106f6 0xc7c18d84590951 0x2bfc439800b0dd2) (w 0xe041ba837b008a 0x12a631f87c90356 0x22ce23982d11165 0xc6c12688f79b9e))) (q (q (w 0x1bac00586e9063e 0xdec0228aff10e6 0x1f240d5838106ea 0xa3414449118c7e) (w 0x3640ac82e10e06 0x28842938c370c66 0xcfc2bf89dd1afa 0x1f2443986eb0bd6)) (q (w 0xdec0228aff0c7e 0x252e0d5838106ea 0x252c4c1c53b0e09 0x260e4c186e69297) (w 0xc5a513c4e3064d 0xdec0228aff1aae 0x1bd40d5838106ea 0x1c0c120828d0e06))))) (q (q (q (q (w 0x1ccc4a58983144e 0x11457f86e71222 0x6ac1c0837506f6 0xa2a18bc4a909c6) (w 0x26ec0ac82fd1226 0xc5c1208073042e 0x24460398c2a8953 0x1c0c25488f70e65)) (q (w 0x1ba418f831b1222 0x2bfc43986eb0016 0xe041ba837b008a 0xc5c31f87c90356) (w 0x1aec60b842a8953 0x2c374831f0636 0x1bac25486f5062e 0x2bfc31f87c910e6))) (q (q (w 0xe041ba837b008a 0x132461043178356 0x18fe2618c208953 0x7247bc5c70871) (w 0x143c1a585df08de 0x2aa429b857a9297 0x143c1b581550dc2 0x97430c851886d7)) (q (w 0x17542038d768c33 0x98412e8daf0856 0x260e00083b70fbe 0x28e633c84090561) (w 0x242c2d08dc31305 0x1d4c2fd85f90376 0x167424f866494a7 0x144c4c186290c4a)))) (q (q (q (w 0x5f429a85370a2a 0x143c52989ad0f92 0xa5c12e815102aa 0x2a0c4d84515829e) (w 0x26c60be89838ea6 0x3732529c1550f92 0x315c0a44a578bfa 0x19a433a868b0d32)) (q (w 0x12401580e301ba 0x26ec0c8810101fe 0x183252fc21700e6 0x299e3538bf905a6) (w 0xb4c1068d390c19 0x2bb62418828841b 0x36c57cc72f0349 0x1ac03188b6961f))) (q (q (w 0x2c662f48b18916f 0xf54596c48709d9 0x2e7e0608d0c96ef 0x10ea458c2c71161) (w 0x10144164bad8966 0x3b407986f4905b 0x125c24e89669797 0x370a5e8c5030a0e)) (q (w 0x1adc22484670786 0xf2422543c3880a 0x1cc5834bd5878a 0x1ac04f866e960f) (w 0x12407f4bf780c6 0x1cc3c44bff80c6 0x27961a589e4984f 0x30ae20284c3088d)))))) (q (q (q (q (q (w 0x1e22622c49d1ab9 0x31361ac83571676 0x313e0e681c3061d 0x18424b6c06312d9) (w 0x37a2629c2d30ac2 0x1a9c36b4c579482 0x318637985648daf 0x3782631c3890659)) (q (w 0x31d62028a4319e6 0x106420b83231ab5 0x31ee2618c3c98ef 0x31f61f3865f09fd) (w 0x109a644c4d71b85 0x30aa64bc40901a2 0x113c2138bbb1bc2 0x2872615c40b092e))) (q (q (w 0x1924322827d0a56 0x9f43254a1d8996 0x30cc51684c116e2 0x195c50e8c998baa) (w 0x287639c84cb08a6 0x132c22986571931 0x2f546724c998e72 0x192432282fb04fa)) (q (w 0x195c39c8a1d1932 0x13b239cc4cb08a6 0x352a3acc4830eb2 0xef623383bd072e) (w 0x352a50ec32f1835 0xfa46a54c1b892e 0x33644df4c9987de 0x1e143dc8a689937)))) (q (q (q (w 0x193c2fb83b701c6 0x128c2124a698f1e 0x334426a8dc31a96 0x11443c7864f1816) (w 0x241c2244ca5880a 0xa5439c827d0f06 0x15143c58ca50eba 0x296420284510a82)) (q (w 0x1e0214ac78f0c9e 0x334214ac29514d2 0x1ce632786f105fa 0x22346058cd11b6d) (w 0x1ce443087ad0ae6 0x1cac2f082950ef2 0xa563c7864f0c5a 0xc2e2a0830b0f15))) (q (q (w 0xb8418585450eb9 0xc2e3c78b27056e 0x329c185853915d1 0xc2e3c78b270c9e) (w 0x302c63481fb13f9 0x1cac2b985751582 0x1e3c14a88690c9e 0xedc3c242958616)) (q (w 0x1e442a0878b1516 0x2eea185c78f052a 0x1114076831d0a96 0x18f42568c210e7a) (w 0x114414a87910e56 0x1f041858781080a 0x1e2c28d82950f22 0x31545c247398a8e))))) (q (q (q (q (w 0xba43bc829101ea 0x1144202873905c2 0xc2c3c082950f22 0x25043bf47398a36) (w 0x151c3c547398e72 0xd2c59c47398e72 0x3cc0768a328f5b 0x1d8c55546b78d6e)) (q (w 0x1ce429f878490c3 0x1ce60618c8f0a7f 0x1014228837f0889 0x1cc3c583dd1676) (w 0xc2c3c0853f0eba 0xc2e39c877f0a82 0xdfe1f383ed1a95 0x13fc64c85bd0e19))) (q (q (w 0x1e2c30d84ad0efa 0x21a422a849f0a82 0x196c14a87910f02 0xa5618587830f1e) (w 0x10145e28c751809 0x253c3ae453f92e2 0x114c2a2853f0efe 0xc2c3c1865b052a)) (q (w 0x14e43c242958f1e 0x12444b54295852a 0x14fe10b89be8617 0x140c28484c306fd) (w 0x85c4df82948e73 0x2dc426048698eba 0x9c2260c5d51866 0x9c664e84310a3a)))) (q (q (q (w 0x306a058c3c70161 0x113c39c8a05188a 0x1ce607a87788a3b 0x3222483cd6b0efd) (w 0x83c2dd49fd89ba 0x111c23685de841f 0x177a055c0a70156 0x10a423583c3015e)) (q (w 0x143c20280ab084e 0x6cc12540ab801e 0x14d45d385df0b4e 0x30841a8846d1582) (w 0x2be1bb8405033a 0x67605a853b191d 0x2bc39983350852 0x143c202872b0156))) (q (q (w 0x352c0ce8c0e8157 0x10143d684050156 0x24146268a548157 0x1e0c202875d00e6) (w 0x14ec3c580ab089e 0x3b439940ab8a6e 0xce4489844a815f 0x676039832306c6)) (q (w 0x19ba125c0f50899 0x24521e1c06b00c6 0x2f043bf47ad88e6 0x1e0c278849f0896) (w 0x2b9c1dd83bd0f5a 0x29562768782940b 0x11cc1e68a05198e 0x86610c89be940b))))))) (q (q (q (q (q (q (w 0x129252cc0d916f9 0xe5c1fa837d0156 0x1a4c46544a5940a 0xffc336827904ee) (w 0x105c49380630b9e 0x1de43bf80c301fa 0xce406c80f5092e 0x279422284471a96)) (q (w 0x8428d84730ef6 0x112a35bc72b0d6e 0x32641dd870d14b2 0x13c435b840b1a96) (w 0xe5c1de83cd094a 0x49417087c4894b 0xf043868b7d01b2 0x13dc24b8d4b1932))) (q (q (w 0x2c3bf8397077a 0xf063c584a50f02 0xf04252c8dd07e9 0xd921e0ca05072e) (w 0x1e04222833900e2 0x125c234877f0016 0x13c41f9837f0e1a 0xf061e083bd079a)) (q (w 0xf061e087ad0f05 0xffc1a1833d1961 0x1c420b841b06ca 0x1c3422e877f0186) (w 0x13dc1f9837f0a3a 0x1e1c3d6878309ea 0xf043c28473079a 0x14840618b9688d3)))) (q (q (q (w 0x2f243c844f78672 0x314c44284f716d6 0x125c3bf82ed0582 0x1e2c239877b08ba) (w 0x1e3c1e0878508d2 0x211c41e42ed940a 0x1e443e083e089ef 0x259c1df870d09ee)) (q (w 0x13d41768d4b1932 0x11a43c58397077a 0x11a41cb84a50782 0x13c425242ed940a) (w 0x28141cb846905da 0xf0610c870c85db 0x1eb43c184971932 0x2c3bf8a050f1e))) (q (q (w 0xdfa234c2ed0f02 0x11a43c58a55092e 0x2c3bf8473079a 0x241a176c2ed0f02) (w 0x305c14a4469892e 0x1de2252c2ed0f1a 0x11cc234451d85fa 0x38c28e44698f06)) (q (w 0x2ee43868b7d0a3b 0xe5c2348d4b1932 0x1e0c252879109ea 0xefc1dd84f688d3) (w 0x2dac29c8bda89ef 0x1e0427b8d4b17d6 0x13c4252879108d2 0xe5c1de878309ea))))) (q (q (q (q (w 0xbb63d682ed0f1a 0xef622884050889 0x82435086c11549 0x1dec16088850b72) (w 0x158422e83cd0f0e 0x15fc0c944698abe 0x1b342278b6b0f22 0xce43dc833d0f02)) (q (w 0x157c48a878308d2 0x11743c3877b0ac2 0x64e4b5851b0efe 0x11a61bb837d07e9) (w 0xc8c6678c2b0f01 0x270a252c77f079a 0xd94552802900c6 0x1ee457b8ccf166e))) (q (q (w 0x1294212844f0f02 0x101c17683cd0ef6 0xbb63bf81930a36 0xbb4252c48b0f05) (w 0x2a445a41938326 0x113c5218ae7112a 0x2b9c2d5840708d2 0x64c3c782950f1a)) (q (w 0x2ac57341938efe 0x14ec3ae42ed8efe 0xbb43c782cd11da 0x1cd20c9c1930f0a) (w 0x281a176c491059a 0x13746a544698186 0x319c31444f189ae 0x13b425684730c9a)))) (q (q (q (w 0x25a235bc5f709d6 0x132c3a2473588e6 0x165c26d8aac8e8b 0xca401584188f5b) (w 0x2b4405e47c58292 0x2256192895a817b 0x139a45ac37f09fd 0x1e2a483c4b7079e)) (q (w 0x3bc14349158a86 0x2cec223495b8492 0x21a62a2886892d7 0x308c39e80a70639) (w 0x12746a549e5877a 0x1cd43c184c9140b 0x3cc057473588ce 0x101439a8426815f))) (q (q (w 0x13b41ee89148e6b 0x1e0c0ce875d08e6 0x67620284270e6a 0x9dc13d823b1bbd) (w 0x30442588731148a 0x10140ce84288e63 0x290c5e4878e833b 0x109c0ce8473080a)) (q (w 0x1cc439c419d880a 0x111c3c3877b01b2 0xb4c2748ad5095a 0x1e0c3c785eb114e) (w 0x1014239849d0946 0xb2c3414429870e 0x18ec50181eb1a36 0x101445547318bd6)))))) (q (q (q (q (q (w 0x297436844298852 0x3ec06c89808e6b 0x10a4278819d016a 0x37ac5a78734833b) (w 0x92c3bc8a7501f6 0xd9c1af806b0672 0x1e0c20287870ef6 0xcb2214c19d089e)) (q (w 0x13ac58e806b0d82 0x1e1c3bd8deb0202 0x67422787830822 0x14f41aa44298852) (w 0x145a39ac0870116 0x13941648dbd011a 0x25c03d8111021e 0x28c3bc824b0e6a))) (q (q (w 0x1ac114866f14ba 0x1b343ae804300be 0x2b6c07d81010da2 0x10143c3877b14ea) (w 0x1e2c1e783d5079a 0x10a41ef870d07ba 0x1ee0ce844f0f06 0x3034087c1c10619)) (q (w 0x2b22214c2e9145e 0x37ac33784e5963a 0x9407f8063016e 0x1e0c03d87870ef6) (w 0xd8a28bc19d089e 0x12c39ac36518c6 0x1dec58e86c10cde 0x332c05084110f0e)))) (q (q (q (w 0x1e0c03d851701f2 0x2b4a39cc19d089e 0x11cc337804b1622 0x1e1c3bd84e91592) (w 0x1ce40ce844f0f06 0x3e405080b5017e 0x240a03dc07b0a2e 0x224418683090d9a)) (q (w 0x1ce62a1875c8a2f 0x1b345fa830f15f6 0xbac56883dd0f16 0x13c41c383cf0a2e) (w 0x113c3c1807b095a 0x29d43bd8787033a 0x13ac0ce844f0f06 0x113c3c1807b095a))) (q (q (w 0x17f459f407b833a 0x13c619a8ad2833b 0x1ec3c884cb0949 0x22ae3288b488a2f) (w 0x145c3c788b90f16 0x12b42658ac10f06 0x232228bc07b0f22 0x17dc3248ba103f6)) (q (w 0xed461487789207 0x15742bc85b5111a 0xb8418482b70c52 0x11cc39587870ef6) (w 0x22e422f83dd0bee 0x345b849158f1e 0x2d407d80d9089a 0x27e42ab832315a6))))) (q (q (q (q (w 0x1dec45c89150c9a 0x11cc202842f0f0e 0x1e2c2fb83870a2e 0x1e3c03d87911156) (w 0x1e3c48186530f06 0x11cc03d87910e56 0x245625285578a2e 0x2eec21380a70e85)) (q (w 0x10142278a2d1842 0x2eec4f28b208e87 0x24524c0c40508a2 0x1ec3c8878b0e86) (w 0x22d23a1c4730a2e 0x1ec3c8844f0cb2 0xddc252851708e6 0x240a252c7430aae))) (q (q (w 0x3cc61745578ca2 0x22d621789b28e87 0x75404b81190139 0x157408389ff05b2) (w 0xfd42da820108e2 0xe9c1da87eb1a96 0x1e24386805f116a 0x1e2c1ee88b907c6)) (q (w 0x12243c785f70aae 0x1dec3c1848b08f2 0x1ec3c884050f0e 0x1cac23985171302) (w 0xf8e6158119894a 0x11fc05b83c30da1 0x1e3c07d80ff0926 0x352c1d383c516d2)))) (q (q (q (w 0x12943c3877b07c6 0x28b406c851711be 0x113c202807b0f22 0x125c50241198232) (w 0x10f621e864c87c7 0x169a238c57f11d1 0xe7c19b44a583f6 0xea41e54037806e)) (q (w 0xa9c0e88db4873f 0x31401381e8854f 0x56450c402792f6 0xd8c2d88339031e) (w 0x32da1e5c0731022 0x85c604818f0afa 0x1c6c5ad8c628a2f 0x2baa2d8c02f0392))) (q (q (w 0x112c2ee83390bca 0x2aca45ac0f5088e 0x245621d84350b96 0x20619880810749) (w 0xcc63e580390f55 0x1f7a4bdc1fb0515 0x14dc3a8430b8616 0xc5c37d49e58356)) (q (w 0x1d42502c15513f3 0x124449d4a198356 0x17e405a855d1042 0xcdc59980b30a32) (w 0x177c3ee834b1296 0x28641a8831d081a 0x24ee28782410a6e 0x15dc2b9888d0c05)))))))) (q (q (q (q (q (q (w 0x146252ac377055e 0x7452a8a599522 0x2ca534ca190bf2 0x11bc49d826184c2) (w 0x177c297895b06ee 0x28641a8831d081a 0x24ee28782410a6e 0xbec47e81510a31)) (q (w 0x24ec00e860314aa 0xabc49e832314d2 0x3bc206828b0bbe 0x2864120850f063a) (w 0xd2c1a8852f0672 0x23f629b853b0ee2 0x15dc2ef840b0025 0x2bac17d888d10e2))) (q (q (w 0x143c49e83230a32 0x14bc19c8a190482 0x14dc3b881550696 0x124447242fb8a76) (w 0x24f419185190aba 0x143c41082fb1046 0x14dc3b881550672 0x102c47342fb8a76)) (q (w 0x4c1998b8c90e3 0x55417d887111cf 0x90428787dd11fa 0x239a17dc34b0a6e) (w 0x213436848e782aa 0x1d843bb83c30c76 0xd8c1af83d1127a 0x296404f8323109b)))) (q (q (q (w 0xe1c2b982e10bd2 0x7414585df165e 0x239c02280ef081a 0x14ec120850f10e2) (w 0x14bc19c85371432 0x10bc052834b06a2 0x209247ec2fb04de 0x25bc135430b8616)) (q (w 0x177c0aa83330c32 0x3640778441063a 0x90428782830516 0xd4429785371432) (w 0x28642bb8a828883 0x146249dc4410a6e 0x310a4b7c1550666 0x180c4ad824104fa))) (q (q (w 0x11420685df055e 0x904287893b12de 0x23f41bb83510a5e 0x1462220c44105f6) (w 0x26dc4fb803b0af6 0x143c4ad8ced02aa 0x14bc29b8a190482 0x25be0618db09277)) (q (w 0x25ba52cc8ed0ee5 0xec13582b70482 0x90428781550a32 0x98428c496f8a5e) (w 0x11419b840d1296 0xd44120850f12de 0x23f4220893b05f6 0x2134047841a84c3))))) (q (q (q (q (w 0x1dd4248860a811f 0x23c5b18926909b 0xb842f485fd109a 0x103400e828b0bbe) (w 0x294120809f01de 0x23e05a826f085e 0x177c2f48adb1099 0x23c18e80130816)) (q (w 0x144c2bd826b016a 0x143c22082610aba 0x14dc50c853b0482 0xd2c1a8852f0672) (w 0x318a047c8fd05f6 0xbc0e281491a76 0x24f41838d29124e 0x3bc14582e1042e))) (q (q (w 0x1f82130c241049a 0x52447381c5184a 0x1ac43488c0708ba 0xf4435f86c50daa) (w 0x249c2db8c6307ae 0x14642ae89bb1a52 0x146c10b893d0646 0x843d5824d0a1e)) (q (w 0x1d94130831d02aa 0xd2c05282fb011e 0x14ec137842f06a2 0x14bc19c85371432) (w 0x339c2008438811f 0xf4435f86c50d62 0x249c0178c6307ae 0x98610b893d1a52)))) (q (q (q (w 0x1f4c3d587d90672 0xbee047853b0eca 0x11060058adb0ecd 0x11043f780010615) (w 0xec28c855d0617 0x1102426c155016a 0x23f652c84418186 0x554426826b056e)) (q (w 0x24ee02c8a19063a 0x25be0058d290ecd 0x90428780eb1275 0x23c29b853b0a72) (w 0x2d4185493b85f6 0x157447e82b704d6 0xd4c1b983370a32 0x35a185c00f002a))) (q (q (w 0x23f415b826b109a 0x29a649e8766909b 0x14e4287830b1099 0x90417d808f0a76) (w 0x90449d828b1522 0xbee29b8a190a5e 0x1f743f6800b103d 0x14e429b808f05f6)) (q (w 0xbee075831c811f 0x544541828b00b2 0x74a185c24102aa 0x249c1c487c30822) (w 0x1cc19c808f06c6 0x1fb429b853b0ee2 0x4a422c493b8a6e 0x3494084842d0246)))))) (q (q (q (w 0x3ac18e833506d6 0xdf41e381ff045e 0x110c02c835306e6 0xa0c145825f04ba) (w 0x90428781b305f2 0x23c295853b0a72 0x48e29b8a190a5e 0xd4c1b9836b05f5)) (q (w 0xa0c145825f00b2 0x14bc04785390482 0x14dc50c8123119e 0x8be61a877483ff) (w 0x7fc1708307042e 0x14ec15b8123119e 0x48e49d85371432 0x33520ffc039045d))) (q (w 0x18340318403074e 0x10e401283530c1e 0x36402c88f701fe 0xb84181828b12c6) (w 0x1dcc01c877503fe 0x90428782170ec2 0x14ac19c853b0a72 0x7fe49d808f0a5e))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(2,10847144930335655264275),(4,14563614787),(5,8120885333),(6,12080816263),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(18,180229),(19,3691421701),(24,62871669742819887916654734),(27,14228693133),(28,139102516093015),(30,108312969494662),(34,968354193227153521),(35,277330607474187983474303238160),(43,1153061707439792191),(46,69823804943402543954854023),(48,5838807047),(50,26391030841351),(55,5704589329),(61,968391029953650740),(62,1148557009374421086),(64,71334740884036637108084869),(70,1819524075560099884),(71,1040448075511292085),(72,1144014372185038888),(73,572019281995808830),(74,6493974569610130817159),(82,7181353014),(85,1040449725718233140),(86,563017031214809165),(87,968372886065676340),(88,15436669071),(89,968374535534575763),(94,314467903286734918135356833836),(101,8855247896230767747124),(114,14647106643980540108804),(115,16107004001),(116,2271793298505211346592742542278665),(133,8523726907),(135,4161249325),(138,335877),(140,968391029953372212),(143,76774980719648480066453646),(145,8523359641788162171061),(150,2150098844208105591415719610859524),(151,56631157776439),(152,508963389251969065),(153,1130524467044843668),(154,62128917225549),(162,1315075283132653572),(163,1315079681179164676),(164,1315079681447600132),(171,851279296895164548),(179,60480052191239),(180,10846928735012546469894),(181,4685981958108524986413),(182,10847144912193109417990),(184,140204713058492),(187,59928753053766),(191,105014636109975),(192,1035923583082487942),(194,1819516378978680887),(195,12684501033),(196,5838905364),(201,66196400173638218871898164),(203,262474118076930293647676858374),(206,77380661375804228358594766),(208,314474250848354249429421146159),(210,1819516378978639918),(211,38085074311363111413989420),(213,1335409),(215,3691151379),(216,1148536114761842854),(218,53332018856013),(219,68725181480980),(220,47832446869511),(221,102266259734690),(227,8117549295912521187534),(233,26297235971934077015367688),(242,30239925592079),(244,30240126828564),(250,828762948898250902),(254,131957436235919),(255,69823362185525325835460657),(259,77380587633858429484122274),(262,4612235482323690332168),(263,508966136889843753),(264,4026900497),(268,8389533713),(270,92914571714612),(271,12282282037),(274,1148557009912299708),(278,9408979012006949298217),(280,1148557009912176828),(287,968375087236792383),(293,999917328870719671),(295,562979093835259945),(297,10773137257317103992836),(301,5838905384),(304,34156065505716252378153001),(305,5192923327529446914987331302170805),(312,314470019238983161108970790934),(320,1153060609606951100),(329,69826370822199),(330,136901278269492),(335,549493036112388155),(339,105016045478050),(342,1842008532686258180),(344,124258908332187),(345,4026867729),(352,8389361723),(365,16912982196),(367,3911007014740023222278),(374,1024085),(376,626472621802443051110499287088),(378,77077802650513628523192454),(379,8892168410377017901201),(384,1564732),(386,56629077106735),(389,7342628399585154080930),(392,80273342496835),(395,80273342496881),(397,887298196832829572),(398,896305396087570564),(399,950348591616016516),(400,124804368744580),(403,567510184340676663),(405,1008906931979452512),(406,1459212463857246212),(408,558512880086581315),(411,116561924366468),(418,262474421489161483201370275844),(419,60480052453383),(420,12027736550504854511622),(423,277332120402588641210264829996),(426,126457663250566),(437,5111781308203031810006233843400837),(438,1576329145255452749),(440,15053020595190753755202),(442,923326993851793540),(444,32988905766917),(445,932334193106534532),(447,8892344073304956895284),(448,986377388634980484),(449,7584096333),(450,119860593524899),(453,414377898989232148),(460,972895730301067359),(461,1153060606586691772),(462,1153060608667254963),(463,56630687965263),(472,1842018981268070406),(473,69826572378191),(475,139103724535895),(476,1008927827197329615),(478,1121518367436087494),(480,810727106153422900),(481,218257487446025),(485,8781690572729525764137),(492,7785350246907816067204),(493,68725986926609),(496,7584202769),(497,8302030245798761365556),(498,2271892347914856037619194541916176),(501,69825901289527),(507,9445872500154771120212),(519,34088820334630),(529,626470505961059945455115870368),(532,572015431221960726),(542,77078245444445487419154622),(544,117659019452501),(560,53332488593477),(561,52232909922324),(564,477432143741042764),(568,572019281995743270),(594,1144046262788145343),(596,8302007728900404797575),(607,162182394429446),(608,631425289318279790907522482391),(620,51683154124822),(626,14610393321811267387458),(632,990910129816895621),(635,77380661294731738014687439),(646,26106183779),(650,42041865976272350850332121843555565655),(651,69823804902841005551984648),(654,9408699764082584485911),(660,9150593988936689303702),(664,65894242622850079749456004),(665,633902377990552206066352316566),(671,8389533737),(677,14831984737),(680,2535603291981519605144082547425326),(682,1564797),(683,9408979020803647176866),(684,13221224527),(685,1013431976379195575),(689,34156065505706355766706198),(690,1639371844329504812),(691,1639378441399271468),(696,77380661420846272550281435),(701,1135039063399170237),(710,572024230469156911),(711,13503584177088541343790),(712,13503584176538181550126),(714,12684615735),(721,140204511453359),(722,1080995317645164718),(723,1144046262788145326),(724,1144045712428351662),(728,4132561611055247695909),(734,69826572509201),(736,126457663250599),(744,2150098843603716459575852614696964),(753,572024229798355023),(754,91816603738182),(755,1153058408301519029),(769,1144052860663316666),(778,572025879736582199),(780,9261283446282805256373),(781,572019281996005463),(784,77380661434360917910806648),(791,631416522429119541329473060934),(793,572013783363928119),(799,8302021240249378291847),(820,1751936540138848260),(821,53332018872340),(822,1769950938648330244),(823,1787965337157812228),(824,47834259308599),(825,1751958533056086060),(826,1823994134176776196),(827,5838921781),(828,959366236768223379),(829,828762948898046100),(830,15053052129185513586754),(831,981897982156013608),(832,25994340335139282386731012),(833,262470492037476332793191841836),(834,262463237929061735117369688068),(836,67627347927078),(838,3252517),(840,3350821),(842,3252519),(843,9999933495),(845,3350823),(846,1769972931565568044),(847,123314344747334449559617602),(848,1783483730447679532),(849,572025878461669447),(850,1819512527466643500),(851,1842030525603495980),(853,68726724976693),(854,60814736668099663551592576886139109446),(855,9335034403677772824780),(856,14352044320389790793794),(857,14499618272979467206722),(858,14794766178158820032578),(859,9408979019155318251600),(860,9408979012556504359093),(861,1220649),(862,572019281996005414),(864,3252549),(865,3318085),(868,3318087),(870,14942340130748496445506),(871,445905846972022855),(872,14610298737421724516418),(873,11073888297),(874,3187055),(875,2211045118801780238390740591689772),(876,4026744837),(877,69827176136751),(878,12876304794493026664514),(880,1062973771169046661),(881,80273342496875),(883,756685010740740136),(884,954843394345042004),(885,1134987379439861884),(886,8302025743848468381841),(888,9335047913926496256052),(890,1143994578694602878),(893,1080944183911415920),(896,963850593599782998),(897,819735405523927094),(898,1035908187637710950),(899,314468809722737116886476046340),(900,69827176570927),(904,1491011),(905,1008886589873487968),(908,1040435979809603719),(909,1639371844329447468),(910,56630687752199),(914,1139534415213011092),(916,14966202465),(918,1121500773102297223),(919,222655533957126),(920,2576175536713586101950408737439805),(921,810728206269186100),(922,1459212463454093316),(923,1824004582758588422),(924,132503231168552),(926,1121518367436087446),(928,1148557009375518910),(929,999917328870793351),(930,77078356133924276428005582),(931,1148541614467752086),(932,572010484829167671),(933,77379554490088964776173728),(934,8338811130758537650268),(935,9445872495206566863053),(938,1148555906038276244),(940,68725986992205),(941,8302003224201265709204),(945,252559716987521837668862312452),(951,62129789599789),(958,9445872500154973249752),(964,999917328869752840),(969,69521425955105635693084806),(970,1117012568181407864),(976,563017030140862524),(982,1148557009375387855),(984,37480722203628425615786028),(986,77075810226508334890238102),(988,1035926876180766772),(989,69521425950599287017750662),(990,6510256181),(991,262471701406067351385574752260),(992,8855473082259450224692),(994,10773281390098171396133),(996,1116972980930379896),(998,32038969451239472898392070),(1000,77078356174451172697350306),(1005,8191286718314249896081),(1013,62128782958640),(1020,3557105669),(1025,387345855864545300),(1026,140204712927415),(1032,5369266217),(1034,77380144799411771899838671),(1036,1148557008301646014),(1038,6308945939),(1045,56631157776466),(1046,1121514519011033236),(1047,855785096552554646),(1048,69827377741886),(1049,1819512527802261548),(1050,8302025743299115630788),(1051,69825297276990),(1052,77075810226492934210363412),(1053,5704704053),(1054,9408812373322977894598),(1055,463909248217432086),(1056,56631157776406),(1057,5838921748),(1058,572024230469492798),(1059,1153061708313116883),(1060,1153060609606951132),(1061,633902378470289132129839653026),(1062,337597663017412476097652750230153895747669),(1063,9445872513349314060436),(1064,34088551882774),(1065,47283429670965),(1066,16778936483),(1067,1116993323036344440),(1068,434226),(1069,7342659925882862485639),(1070,101167352012950),(1071,1148557009912430812),(1072,16948995736338036867776265537529626628),(1073,62129789444141),(1074,262472306053458114634320543810),(1075,9150598490336890331256),(1076,136901278179380),(1077,65288635762665729982890036),(1078,1148519072331514006),(1079,1148519072331612310),(1080,1139534965237276850),(1081,9334710100518767632471),(1082,1153061709319864508),(1083,7583752239),(1084,69827176415287),(1085,1148557008301686972),(1086,76473782309401008938811440),(1087,7181492294),(1088,1153060609002799292),(1089,139102583545977),(1090,279808000370424893023302664236),(1091,846777897297813652),(1092,9445872508950931939516),(1093,34156065411124715673796614),(1094,1148522920622260386),(1095,572010484829167636),(1096,69825498669118),(1097,8191322751510926254246),(1098,53332018872397),(1099,77380587521269540660576461),(1100,9150598458994835988540),(1101,1148557008301629628),(1102,1144045712428294318),(1103,571988146840934169516193472684),(1104,68725986992181),(1105,8032148673972105493696688343695401),(1106,69826572116009),(1107,69827377725500),(1108,8523276336),(1109,1148557009375371469),(1110,69822679760934),(1111,954842291477291049),(1112,68723168157732),(1113,14832082997),(1114,67103352950430147493609575),(1115,31133455808764603409956873),(1116,7584096350),(1117,69826572460119),(1118,131949919002691),(1119,2271904730338006202848682145497134),(1120,69825297047574),(1121,69825297047590),(1122,4058747614811174461495),(1123,34088551882790),(1124,1153061709319880926),(1125,10847144917140509089798),(1126,2150190453584585897409895756611588),(1127,1139514621721690274),(1128,6789226060324322844692),(1129,38387896282777701094899756),(1130,77380661294669605875671081),(1131,8389402704),(1132,828762948898160788),(1133,283753167957860360),(1134,138553499295951),(1135,1013431976379195590),(1136,1017933926738911415),(1137,8117526774611486228488),(1138,69827377856604),(1139,9335070434673412186245),(1140,572017632728301606),(1141,69822679752751),(1142,7583793193),(1143,1450044),(1144,68725987065941),(1145,1148550411231920273),(1146,7584096348),(1147,67625804152854),(1148,9445881440274957778999),(1149,77380144848943670346965168),(1150,9150548923246755618876),(1151,62125158744072),(1152,1080981564084789286),(1153,9445881522747390787746),(1154,62128917102633),(1155,69825498677327),(1156,8389533741),(1157,8781690619463804051628),(1158,68727664943149),(1159,434184),(1160,5838921769),(1161,1237000),(1162,88859848194340626935234600),(1163,8301967182756507205777),(1164,1139547610023633080),(1165,1237012),(1166,9482711945103239266344),(1167,69827176153135),(1168,277331515939624790701357154348),(1169,846777897297813668),(1170,11275468820),(1171,5369282601),(1172,1080956276055965736),(1173,68726724927508),(1174,6641584539998488272936),(1175,32989040254996),(1176,68723168157716),(1177,68725986992208),(1178,68727060832341),(1179,62128917102660),(1180,495452588020785190),(1181,8523359641787759501424),(1182,4698177577),(1183,68725651431484),(1184,7584096341),(1185,1080956276055875593),(1186,1121499673590669445),(1187,6510256196),(1188,828761849185280148),(1189,571993285661201328016884719763),(1190,696328),(1191,696361),(1192,1121499673590669476),(1193,1139548159443697837),(1194,11275468809),(1195,1121500773102297238),(1196,69825297104947),(1197,968375087236694163),(1198,53332153114644),(1199,1819524076030214197),(1200,6510329941),(1202,4685950429614880497685),(1203,1035947775090065607),(1204,14966071388),(1205,7969961829221198995536),(1206,450567),(1207,7895963134811244462116),(1208,9445872500154771898583),(1209,9408924975959052632247),(1210,77380661434356521609183406),(1211,7583735849),(1212,572019281593229374),(1213,8818367923833254756502),(1214,7932987261437885997188),(1215,972894631594008597),(1216,9187478468785342161058),(1217,74960153139684088222875768),(1218,123314344747336099095494722),(1219,8892267504412428337297),(1220,9335065932723455115348),(1221,47833453879334),(1222,314473646016437503046470615084),(1223,69825498677335),(1224,1148555359906676919),(1225,2150170654704944627616123445100548),(1226,563000534983155732),(1227,8389533793),(1228,368681),(1229,8389042226),(1230,68725986787381),(1231,8389402677),(1232,8389058613),(1233,8388976681),(1234,67707520536675951590867080),(1235,434217),(1236,990909030103941253),(1237,9371909852130196578344),(1238,1126024165952250003),(1239,69827377766487),(1240,614088081703954938262115614840),(1241,311992929939422362203222278210),(1242,7583793169),(1243,828761849185075333),(1244,16912982191),(1245,3221561382),(1246,1783494179029745710),(1247,1024048),(1248,11207573545),(1249,1463706163987136516),(1250,1130507972356915350),(1251,1548336),(1252,450613),(1253,972895731307806868),(1254,68727664713781),(1255,436899747228983351),(1256,68725315903541),(1257,495452589698629654),(1258,8389320789),(1259,62127104729096),(1260,1117016417612955768),(1261,8892267488468502978696),(1262,572024230469492830),(1263,8389304373),(1264,631419243840446821342454792354),(1265,623979512796944334466520883333),(1266,1892515),(1267,1013430327178879174),(1268,972895730301067411),(1269,9150553435095270719608),(1270,1153061709118447806),(1271,136901278171188),(1272,896317493198864519),(1273,5192920848324896149784143857320140),(1274,16107003952),(1275,846777897163571333),(1276,131951194325124),(1277,569516195697485668369336287366),(1278,122609976647877),(1279,76473708756679523212951740),(1280,67627347927110),(1281,69827377872990),(1282,1080963427445391494),(1283,3911124121526622322708),(1284,9335137992517053178016),(1285,463918595072901142),(1286,69827377668156),(1287,1013431976379195542),(1288,124257968619629),(1289,8302025743299115614368),(1290,8855473099851636269140),(1291,572025879736934494),(1292,1966243),(1293,130303671771268),(1294,1013428677710028948),(1295,8523224525002509566087),(1296,56630687973398),(1297,34088551833622),(1298,1076461478293684399),(1299,1013379192303837239),(1300,572024780225306694),(1301,572019281995628561),(1302,9408852906269715611798),(1303,3911007015290383204374),(1304,572019282331623472),(1305,67103352950414751847989380),(1306,131951059410985),(1307,8191183131675536392342),(1308,8338887690853832376467),(1309,6510305367),(1310,633902378470018916152197423266),(1311,14228299911),(1312,222655533981702),(1313,9335065929974743187604),(1314,69827377872958),(1315,138550679412790),(1316,77380661380303427791585442),(1317,138553900974141),(1318,138004548583588),(1319,34156065519223753128034359),(1320,77078356138423475190014114),(1321,614088081703954938264128995448),(1322,9261332990826642858146),(1323,1148542164492001458),(1324,1116985074618605628),(1325,1153061709319749822),(1326,1787965339640979460),(1327,4169423575653535875113),(1328,1139540462862303411),(1329,1130522268155822230),(1330,65541),(1331,67959316887795806112162140191086559278),(1332,963862685005955140),(1333,1139528367697477686),(1334,56627600588807),(1335,1148557009174143198),(1336,37480722275684918933962796),(1337,4161200147),(1338,8523620443),(1339,69825498669141),(1340,1153061709319692478),(1341,391851654649405462),(1342,77380587593326032837787810),(1343,13221855373),(1344,463924642386993193),(1345,105015642783906),(1346,8117540287063797440645),(1347,1117015317564457080),(1348,2751643668),(1349,572019281996030039),(1350,32039855025576994484535337),(1351,8389115963),(1353,62871706577752443080212613),(1354,37783470270965980770877486),(1355,335894),(1356,16912310332),(1357,8389484636),(1358,563003834994483255),(1359,1117010915222388856),(1360,69827176046639),(1361,69823015346224),(1362,1459212464125739078),(1363,1220616),(1364,9150431836806961201300),(1365,33539064520742),(1366,1148557009375576286),(1367,101167352160264),(1368,1148557009375445182),(1369,88859848212345678522023959),(1370,1139542110049312935),(1371,572013782222954537),(1372,9298127387684947132540),(1373,1139533859148005463),(1374,5839044627),(1375,8389361709),(1376,9408843898519966613556),(1377,68726725247029),(1378,5704589317),(1379,56631426277455),(1380,14610393321811267534914),(1381,262470492037476332790708486148),(1382,77380587498732848476881044),(1383,8523702366),(1384,8523595835),(1385,990910129817288852),(1386,69827176439887),(1387,8523849787),(1388,53331616120840),(1389,335892),(1390,3691323399),(1391,22542538678277),(1392,110016861820450415651160108),(1393,990910129816895557),(1394,76170185763930494244798588),(1395,1139528365549494324),(1397,968378385771675814),(1398,9372080965826292457557),(1399,76170591758970140204089492),(1400,1148557009375469775),(1401,9408979020803177095330),(1402,77078356174462170967818414),(1403,6912925715),(1404,34156065411124715673763846),(1405,1819512527466668073),(1406,8523218991),(1407,981902380337037398),(1408,9445881522747591794850),(1409,999917329072046230),(1410,76169005104756330836492342),(1411,56628540153892),(1412,999917878961684551),(1413,56628540219439),(1414,1153060609002537147),(1415,34156065411124715673804806),(1417,8389402718),(1418,9445881516150320627874),(1419,8389607516),(1420,16845348961),(1421,122408425186410819356295234),(1422,119688342092277903713206338),(1423,1004420928631717972),(1424,1121517267924459668),(1425,77380144857966262831538351),(1426,60480052543575),(1428,1080987069898653895),(1429,68725584339012),(1430,68725986951245),(1432,999917328869679127),(1434,7859209291242790887558),(1435,6241755206),(1438,569517405619501529370367164550),(1439,77380661420845722727334094),(1440,77380661434356521609445582),(1441,1144052860663341242),(1442,563017031214538822),(1443,1148536114828992693),(1445,51682885427219),(1446,906210194015744717419274641447),(1447,6510207044),(1448,712711),(1449,97927160843884165482463281),(1450,68726724984891),(1451,12027736550504988786756),(1452,56631426293839),(1454,56628540227631),(1455,1148557007630540963),(1456,56631426146372),(1457,5436383252),(1458,9408915964911037358277),(1459,7674638256168252850309),(1460,1148557009174143191),(1462,14094196859),(1463,68727664902197),(1465,828762947890700311),(1466,1040443),(1467,8389402701),(1468,9335178533710866424028),(1469,1139548160853287132),(1470,180241),(1471,131404995559591),(1472,124255820685381),(1473,69521204589670402033369222),(1475,62129319985231),(1476,572019281996005438),(1477,55617339674526364237086783),(1479,824251100920053800),(1480,959367887847833733),(1481,972895731307823254),(1482,7859128219301800099880),(1484,69520245219352135872135336),(1485,855785096552300583),(1486,122609976574115),(1487,8389042212),(1488,77380587633858430155210914),(1489,1035925232349929606),(1490,9445872506202488479932),(1492,10846928735012546469897),(1493,68725987041367),(1494,436896997912920086),(1495,139104395755683),(1496,5839020087),(1497,131404458352765),(1498,5704802357),(1499,50583239294995),(1501,990910679573217413),(1502,696342),(1503,8523849813),(1504,1237077),(1505,434198),(1507,311992929976338370547801489474),(1508,8523849820),(1509,1144032512986611838),(1510,69822679760918),(1511,7584096323),(1512,633894821650777292974023303328),(1513,8302034753247350751377),(1514,1076479072627450006),(1515,9335137992517187502225),(1516,5192928280801130306443336580513926),(1517,126457864577158),(1518,5839020054),(1519,9445881516150522241214),(1520,563000536660934676),(1521,9445881507353825247377),(1522,3691421716),(1523,5704687666),(1524,548872),(1526,548905),(1527,77078171666487937311948990),(1528,1153061708313141438),(1529,1153061708514320574),(1531,218262923657225),(1532,309519165997544756919495245870),(1533,120411020517526),(1534,9445872513900143550557),(1535,319495),(1536,163857),(1537,696337),(1538,972895731106570390),(1540,62129789599785),(1541,1148557009912316094),(1542,8523317303),(1543,972894631594926228),(1545,101717040758837),(1546,14831853648),(1548,572025879736934455),(1550,999917878962151559),(1551,8523849783),(1552,999917878962176135),(1553,1121518367436087431),(1554,69827377856572),(1555,999917328869752873),(1556,34156065550755547723612215),(1558,572025878663061559),(1560,563017029805056045),(1561,1130525566757953671),(1562,1024062),(1563,572025879736934462),(1564,1153060609606950973),(1565,1548350),(1566,999919528296767638),(1567,507957),(1568,33853944816841031409844268),(1569,1148518522240155798),(1570,77380144799408472895103136),(1571,1139543211977179324),(1572,1017926228882333860),(1573,140204713058524),(1575,892973),(1576,1148557009039925468),(1577,68727060791341),(1579,3911007011441152794630),(1580,262474118076966323544475885574),(1581,1315079681783144452),(1582,563000534513369133),(1583,1747425245675167748),(1584,1837530227933806636),(1585,1459212464192790532),(1586,1237033),(1588,1148557009912447198),(1589,121504558719036),(1590,2535581007851702181243768159764486),(1591,9408852905719624155286),(1592,62127776063527),(1593,1139534415213011140),(1595,77380587593251809158144020),(1596,68727664771117),(1597,1013430327178879126),(1598,75264524615086170844102863),(1599,2576128491667288936085707345477676),(1600,69827176546359),(1601,1153060609606779053),(1602,1022438075987951764),(1603,6510329933),(1605,56631425810439),(1606,1819524075560075305),(1608,262460819745340580137078677510),(1609,1139547610023649464),(1610,62129789739056),(1611,990910679572979859),(1612,8302016732799110881332),(1613,92368641433713),(1614,495452587550883862),(1615,495452587550908438),(1616,10773132748769539981316),(1617,572024230469533775),(1619,12685050031),(1620,1148557008704381135),(1621,119687567288493311217205314),(1622,13503521126143398363185),(1623,9408979015306290307234),(1624,32039855016569794759639046),(1625,2150158270771006118243477641109550),(1626,9408956494009484279928),(1628,563003285440184340),(1629,8389492795),(1630,463904850171043881),(1631,463901001410486280),(1632,62129319632937),(1633,9187514498681872752846),(1634,508967237274173517),(1635,9335065932723052249140),(1636,1476558855),(1637,6510190600),(1640,1153061709319626942),(1641,8389484597),(1643,631424986754742959875395158166),(1644,92368641335345),(1645,6641395388264651079732),(1646,69825498636343),(1647,572019281995948087),(1648,2150170653798360943369593620054020),(1651,1842020080779714564),(1652,572008833883758630),(1653,47833453936695),(1655,110016824886428771268788268),(1656,1153061699252314167),(1657,1139534415213011077),(1658,67103352950426848959185046),(1659,26391030702085),(1660,572019281995948094),(1661,62129655373895),(1662,68726725271643),(1663,14905203421280479543300),(1665,68723637919792),(1667,136355616063590),(1668,572013783833829438),(1671,572019281391763503),(1672,1139534963693428900),(1673,463922444504588329),(1674,1319612968828518444),(1675,68726725238869),(1676,7305658333200229924999),(1678,1153061709118447799),(1679,1153061708313141311),(1680,136349106503689),(1681,90712930852872),(1683,572019281996030000),(1684,3221561380),(1685,1116994424695840936),(1688,1148557009375445175),(1689,1135007721545826428),(1694,1076416940488450089),(1695,9408979015306290380975),(1696,98963563528244),(1697,2535563671855448907461402672087084),(1698,62129655382057),(1699,1315111018065862660),(1701,981897982156111924),(1702,9445818464105330507949),(1703,1116971880479072316),(1705,1153061709319610556),(1706,824256600089084054),(1708,140200551743650),(1711,563000534983155748),(1712,9298167887641705095221),(1713,1819512527668027438),(1714,418881500093194260),(1715,1837537923642941517),(1716,572019281995980887),(1719,633902377325933420680353079318),(1720,103366375415977),(1721,9408979025201693368482),(1722,311992929976338372197068931138),(1724,837764099563724943),(1725,8523210793),(1727,9408843893572164190248),(1728,2515298598551167463488809194618924),(1729,1153061709118447679),(1733,105016045502636),(1734,4685981953712290521136),(1735,1080990361252012126),(1736,114906549305385),(1737,819747496996962324),(1739,77379554490089513927573649),(1740,1842034377115516977),(1741,9224371956933029675195),(1744,5838635027),(1746,9335047913926496157736),(1747,633900261816956550506476077216),(1750,1139534964834541732),(1751,9335169515514951745656),(1756,1819524076030214204),(1758,222108462850094),(1759,32989308690452),(1760,3557138452),(1761,119861063303365),(1762,1139537711398051893),(1763,47833252274185),(1764,44535388880904),(1768,65894242622850078675615876),(1770,77380144848951916751347888),(1772,1153061708514320559),(1773,56630687752233),(1776,98966181159044),(1778,9445872513349314060476),(1780,222108462800937),(1781,794701),(1783,1130507972356784167),(1784,56630687858729)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2610896 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8be01c89bf0ee9 0x27d41178bed04c1 0x104429b83390a76 0x7fe0ff893b011e) (w 0x14dc50c852f0615 0x986553826a845f 0x7fc3b98073045e 0x14ec29c82410246)) (q (w 0x16440e28db88247 0x1a442db814903ce 0x1b14361855d0daa 0xf4463185190d7e) (w 0x34a4493813f005e 0x29a410b83231376 0x146c09187670fd2 0xce429d824d0a1e))) (q (q (w 0xbe49d808f0822 0x4a091c30b0a31 0x13c4370846b0742 0xcbc52a812283ff) (w 0x3bc33c828b1296 0x2cd42ef81ff063a 0xbc1a8834b080a 0x904287852f011e)) (q (w 0x180a017c5371432 0xcbc21584a309be 0x72047c46f080a 0x1134237808f09ba) (w 0xbc07786791472 0x143c12084050bbe 0x48e02286fa811f 0x9ac30b83a10af5)))) (q (q (q (w 0x7fe27881550dc2 0xa2c1e486410949 0x3dc0be844d0a6a 0x7fe06981fe845f) (w 0x7fc09180d1011d 0x143c20285df045e 0x23e01785370482 0x48e0a882d704d5)) (q (w 0x6ec485817b12f5 0xbc29b8a190482 0x8be66c830e83ff 0x274117860f1041) (w 0x199c23984f509f2 0x1dc4159871e85f7 0x13ec27e809d045e 0x192c33382fb192e))) (q (q (w 0x370c17e859d09c2 0x7440ea80790a32 0x9ac30182b703ae 0x11bc0ff81510246) (w 0x14dc12086791472 0x54007853b0a72 0x143c4d685e901a2 0xaac44f81ba801f)) (q (w 0x3e075800e83a3 0x169a117c5ff13c1 0x2d9217dc60306fa 0x5f429a82fb0bfa) (w 0x75c30c86e10636 0x6a40d6815104d6 0x14dc50c82410a1e 0xc6a0d6c00f005e))))) (q (q (q (q (w 0xddc215836b01e2 0x28640ff86031686 0x143c12085df001e 0xdea17dc5390a6e) (w 0x9ac145815501e2 0x6cc15582af0b4e 0x286429a822f05f6 0x177c007802f0a6e)) (q (w 0x9aa117c50f0482 0x5f448582ab140a 0x14dc0d6822f0a5a 0x9042ef800f005e) (w 0x128c215422f8a1e 0x6ec2d08dc315fe 0x17ec09180391216 0x14dc50c822f0bf2))) (q (q (w 0x9042ef808f005e 0x16843ca422f8a1e 0x145448581bb1b5a 0x143c2fc85fb0246) (w 0xbc29b8a190482 0xabe29c808f0fde 0x180c1bb836b1305 0x242c0dd852d0b3e)) (q (w 0x14e429b802f1432 0xaac529826a85f7 0x8bc15781ad05f6 0x9042ef800f0a72) (w 0x74413341ad8a1e 0x143c2ef81ad1292 0xbc29b8a190482 0x239c6d68530835b)))) (q (q (q (w 0x101c50c825d05ba 0x9ac0aa83d883a3 0x6ec51285a103a2 0x904287890b03fe) (w 0x3c01785371432 0x14fc3b941d1835a 0x14dc29c881f0a76 0x209428a8dac845f)) (q (w 0x14e428787ef045e 0x1dd2117c08f005e 0x69a12ec82114be 0x26fc61a89990406) (w 0x82410981a684cf 0x99c3b889bf186a 0x2412e8c251532 0xadc2ae83a1085a))) (q (q (w 0x143c28d826b0a32 0xe4197829b049a 0x1d9c47f87ec84cf 0xa2c0ac82670557) (w 0xe8c01f805f04de 0x1b84047853b02aa 0x3c1208719063e 0x143c29b8a19035a)) (q (w 0x5446244267865e 0x169c4468718855f 0x9040be853505f7 0xdcc01785371432) (w 0xcbc15781d10366 0x17c48943038a1e 0x8bc541803f04ce 0x55437089b70746)))))) (q (q (q (q (q (w 0x6b40e88303063e 0x3c29b8a190482 0xfe287832f055e 0x286412081b305f5) (w 0x6b407881fe835b 0x34c1ba817d0a6a 0xbc29b8a19007e 0xcbc1578373001e)) (q (w 0x2234252403f8a1e 0x6452b84a4835b 0x85c4df8828845f 0x1fcc3bb88230072) (w 0x1f2c12e87f084cf 0xaaa12ec267148a 0x1cc0d0869502da 0x1d9c3d787ed1146))) (q (q (w 0x154c2f8825d0072 0x99c522810b0c72 0x145446782608343 0x2864017824105e2) (w 0x85c039808f0fde 0x14ec3b98537103e 0x2914412425d8a72 0x16740d0882704ba)) (q (w 0xb840fd822f074e 0x904126851b04de 0x10401f85370a76 0x143c0be85350afa) (w 0x1c6429c808f005e 0xb540e8408f8482 0x1b841b5826b0aea 0x23c4fc80d302aa)))) (q (q (q (w 0x14dc120850f007e 0x1462007c00f0a72 0x55401d89f703ae 0x287c41789f913c6) (w 0x14dc120850f01ea 0x27e407b8a1e8077 0x14dc120803b136e 0x291462188228077)) (q (w 0x14d4145857d05c2 0x14dc01782410a1e 0x19cc24882c0807f 0x80c0108ca10d16) (w 0x6344dd89f9037e 0x203c126815902fa 0x9f401f408f80e6 0x1fb4120808f15d6))) (q (q (w 0x1dc400787dd0016 0x208401d85370a76 0x3c3ee800b0fda 0x132c22d403b8a6e) (w 0x1aec05982b10c06 0x27a42ef844d08da 0x1fb401d80ef081a 0x143c3ee87710016)) (q (w 0x14ec29c85370482 0x180a01dc00f005e 0x116c158846f18de 0x10344f480b30bbe) (w 0xfc4df87f0807f 0x3ac10b800b0482 0x3c01785390a1e 0x3dc4b7408f8076))))) (q (q (q (q (w 0x9a44db813f13f2 0x3d442640b38482 0x9f438c89f902aa 0x3c120850f0166) (w 0xec29b8539042e 0xa2a059c08f0a76 0xadc18382e11382 0x68610b824104d6)) (q (w 0x17429a81ad0515 0x62c4fc805f02b2 0x4fc0aa81510322 0x14dc50c82410a1e) (w 0x23c05981a1005e 0xfa02ec03b042e 0x14e4120850f01de 0x199a01fc00f005e))) (q (q (w 0x5f417a86470996 0x22342ff828b0a5a 0x14ec29c824103fe 0x6da047c5371432) (w 0x68615b80b38186 0x1ddc29a8bb30515 0x5444fc808f02fa 0x143c0d0826b02aa)) (q (w 0x1dd401785370482 0x2c29d8767007e 0x2c02e876701ea 0x14fc3f0405d8a76) (w 0x3c02e8765011f 0x1f8a02ec53b0076 0x310c2be82e1148a 0x26ec0ac85350516)))) (q (q (q (w 0x18f20d0c2170fc2 0x31b458287b108c6 0xb842db83070392 0xf5c29a828b0afa) (w 0x145c024815907a2 0x1cc07e89bb1a52 0x2fb410b824104de 0x6de1668be0835b)) (q (w 0x2d40d641d18922 0x1dd20d0c2410342 0x143c0d0876503a2 0x14ec01d800f005e) (w 0x1d9a01dc05d016a 0x6863b2800b01ea 0x6820d6c0d91511 0x2d401d80d91512))) (q (q (w 0xee007853b00ba 0x207c3ef82cd11f9 0x14ec412800f007e 0xfe29b85390076) (w 0x5540a889b113f1 0x296202ec5390a6e 0xfc02e826b056e 0x14ec29b881f0482)) (q (w 0x1cc55385390076 0x14ec29c803b0ee6 0x14ec35d87728077 0x103402e403f8a72) (w 0xb542fd826b0bbe 0x143c01f812303fe 0x1f7c00087ef0482 0x3d429c803b001e))))))) (q (q (q (q (q (q (w 0x14e43ef80010fde 0x1f4a01fc03b001e 0x1763d587dd14be 0x68612681ad0186) (w 0x6b63b280010ecd 0x14dc28d80f50342 0x68601d800f0a76 0x934220851b00b9)) (q (w 0xe6c157405d835a 0x13240ff801d05ae 0x113422d85fb09de 0x21c420689e90bbe) (w 0x3c01f81a100ba 0x14dc29c853b005e 0x74628782410076 0x5f429a84a50515))) (q (q (w 0x17443888e713f2 0xbc007803f0342 0x90401d85370a76 0x34420ebc1d10a1e) (w 0x13cc31441fb82a2 0x15d454141ff8c4a 0x168414588cf03fe 0x175450c82410a5a)) (q (w 0x75c264844b089a 0x3c01d81a100ba 0xfc29d802f0a6e 0x1cc51a818e845f) (w 0x22c1f48096831f 0x63c600870a84bb 0x2d401a803304ba 0x5542ba826b0456)))) (q (q (q (w 0x5f446789f903fe 0x8bc29a815902f6 0x1324226844b0baa 0xfc0d0805d1432) (w 0x14dc29d802f001e 0x74428782410076 0x129c103403383ae 0x298c5ea853502f6)) (q (w 0xdcc019866508b6 0x1744388a1903ae 0xbc007803f0342 0xec29b85390a76) (w 0xa2a019c50f0482 0x27e40be85350c86 0x17443884db11ce 0xbc007803f0342))) (q (q (w 0x90401d85370a76 0x5ee01981d10a1e 0x223447380d70245 0x112c22d88191952) (w 0x21c40e8803302f6 0xec01f81a100ba 0x14ec50c802f001e 0x143c12085370a72)) (q (w 0xbe379871a801f 0x1dfc3c6800b0f01 0x1f7c00087ee8067 0xfe32b85e68077) (w 0xa2202eccfd0d05 0x22fa06bc28b1a56 0x7842d783b508be 0x2a64183863b0c72))))) (q (q (q (q (w 0x17ac5b783930c0a 0x19fa0bdc2c7114e 0x26fa0c7c497093a 0xe3434141a1842a) (w 0xc3c184861103be 0x13b20e8cabf0582 0x18433741d786b6 0x37ac3414207822a)) (q (w 0x2ff420b422b96ea 0x215443883f9070a 0x6ac3a8813d0276 0x4400b80010e02) (w 0x1eb439d80c30036 0x21cc328870116be 0x5c008801b0bee 0x9aa0d5c1ab0ea2))) (q (q (w 0x324209872b0e9a 0x4f409b813b016a 0x15543ab413d8646 0x232c13c41ab8356) (w 0x194c481422f84ee 0x1e14287851684bb 0xd9460483390a3e 0x98610b89bb00e6)) (q (w 0x15f41e5851f0f09 0x32fc449877884cf 0x9f609f8a1084ef 0xb942fa829f060d) (w 0x1ac4339859107fa 0x52434586d50a1a 0x23b214fc77b0f0e 0x16dc0f3829f038a)))) (q (q (q (w 0x26ec3c2850f04fa 0xc9419182171a52 0xd941e883630652 0x146c2a4427d80e6) (w 0x60c2f085ab04fa 0x16ec1ab826684fb 0x16b413042678b6e 0xec41fe841884c3)) (q (w 0xa7e36386cb0d66 0xa7c1a484cd04ed 0x1e0c1eb83d106ae 0x99c1308c950b72) (w 0x56413e8339009a 0x1e1c10b82991376 0x1044019800b0ef6 0x98603985e10306))) (q (q (w 0x6ea0b4c1690a4d 0x6f404486290552 0x1ec40928121198e 0x133409480f5122e) (w 0x1e0c2ae83d707a2 0x32542db85b90e1a 0xc34170863107c2 0x17c42f4877b0e56)) (q (w 0x16d2133c5eb0f1e 0x9de1b483d114e2 0xc941eb8cc50829 0x1d7406582770d06) (w 0x99c10b82130412 0x171c2f985eb0be2 0x1dfc2d5877b0f0e 0x70c306426780f6)))))) (q (q (q (q (q (w 0x5da13bc2cb060e 0x5de59b88e5071a 0x9f624b849d0f29 0x262214fcbaf1431) (w 0x13342ad42a9893e 0xabe09489168557 0x3792158c65b109d 0x102c31f42d58cb6)) (q (w 0xbd6202875a85e3 0x212a17dc4db09ed 0x153453843038c9e 0xc2e2a7834e860f) (w 0x18aa1a4c33b1759 0xb9c511426384c6 0xd4e03988b6869f 0x74a1b4ca9b1379))) (q (q (w 0x2b3c39841d38626 0x74654d81d08627 0xdae32c85fd0ae1 0xe6e00089d50f4d) (w 0x2232108c2cb0421 0x4c4fc41ab8356 0xdc42f58a668743 0xb4e1698c248747)) (q (w 0x12e4612870917f1 0x183a1e4c5eb0976 0xec21e5c5ed08be 0xf6608080ff01be) (w 0x3ea0dac3d50369 0x18c220ca5d1596 0x1b441b883d900d6 0x6ba221c48108ea)))) (q (q (q (w 0x1ac03182ad0762 0x3bc3dd43d987b2 0x84c5174015802a 0x3082235c2e91152) (w 0x19745d2446d8996 0x89c58681ba88df 0xfcc2e182a703e2 0xe43eb41f18cba)) (q (w 0xc1c2da44978002 0x129e2318864894b 0x1402277c3c30d41 0x1e4a27ac3e90992) (w 0x13de2ea83731866 0x280a27cc3af0d45 0x1d9227ec3ad0756 0x149a286c7750072))) (q (q (w 0x264228ac1e303d6 0x145e2be85251bde 0x1dd2263c4c70e95 0x1504410452d8a8a) (w 0x58429c880a8a63 0x14b429882171376 0x60451f867a8aab 0x90406c81f5050e)) (q (w 0x3c4058a21001e 0x1e9c0c18295051e 0x1fc41fd852d0aaa 0xa5622a87e108a6) (w 0x1f840648adb0a59 0x1e9a14ac29508aa 0x15c62aa855b8556 0x34cc41782e119f1))))) (q (q (q (q (w 0x2e4440585710fe2 0xa3c120800f1052 0x15543d38295007e 0x1e3c4bb852c807f) (w 0x270c39a403f807e 0x15564f88b3c852b 0xfc3f0894f0a59 0x14b6147867a807f)) (q (w 0x20fa01fc03f0a61 0x2c412453182c2 0x35842bdc03f0ae3 0x169e2a085708b43) (w 0x15c429c81311015 0x1ffc2d388210eea 0x168410e45718af6 0x32ac33e421d8ae2))) (q (q (w 0x15ee33782ad0ae3 0xcfc25a8b8b1a11 0xff41ff8cb08b43 0xa1a2d3c41b082e) (w 0x266411545ad8482 0x8ae4b084b71af6 0x6ba2f3c4850fc1 0x37a433a85f39482)) (q (w 0x25e461445f5822a 0x1aa408080670436 0x36f433986751482 0x36c454889111d6) (w 0x10a415d82c901be 0x37c2fa82e9181a 0x1c4440b80678852 0x1c44033442984de)))) (q (q (q (w 0x12341f2406784de 0x17444dd447b88f6 0xaf402e45d195f6 0x2ab42d8878f0c22) (w 0x1e2c0c6820b0406 0x24f403989bb1996 0x113419c8b7f120a 0x13b427484ad0756)) (q (w 0x101403d81190f22 0x1e1c0ac894f0efe 0xa6443681830ef6 0x1ec3c880d90306) (w 0x19d42e8405d8efe 0x28402e877901be 0xce449e8adb005a 0xb0427484ad089a))) (q (q (w 0x3643bd8787157e 0x1763bf8119080a 0x114456086bb181d 0x1ec3c8805d0e7a) (w 0x17606c877f080a 0x26422e8c5cb0d59 0x39430587790bd2 0xd941af80290722)) (q (w 0x1be4359848707aa 0x12b43bd87870dee 0x12d43c884af0966 0xe462a1829881cb) (w 0x192c2eb865510de 0x19c43bc82fd1322 0x1e2c25a8791095a 0x17d651080d9067e)))))))) (q (q (q (q (q (q (q (w 0x15f4293815d0e71 0x17d619f878b0bea 0x149c0ac839110d9 0x288406c85e10afa) (w 0x1e4419f86710ef2 0x17944e24603896a 0x180c07289910b1e 0x1de406c82fd0bea)) (q (w 0x1e3c3c586711442 0x12b419f842f15ce 0x39625a87910966 0x1acc1e183d506c9) (w 0x3942e886f70df2 0x1e1c25a84b3095e 0x39657b833f0ef6 0x1a540168adb1229))) (q (q (w 0xd4c36887bf06c6 0x13ac071839f07aa 0x20ac21d85cb0802 0xcfc3bd878701ca) (w 0xf94106892081cb 0xc4c48a8365184a 0x162436886950786 0x1dec3c381770c66)) (q (w 0x171c2178ae70f1e 0xcfc29084030802 0x37241b2420d8b96 0x1bdc37c86b30786) (w 0x23e45d443138b1e 0xa4031866d0d26 0xeb45b08365124e 0x8343c886590626)))) (q (q (q (w 0x1e0c3c5877b0f0e 0x14840f384030802 0x8362e5833f0a4a 0x124c16686cd1b71) (w 0x574291435388fe 0x244c51643ad8b06 0x1ec202844f0f22 0x160e19d8ad88807)) (q (w 0xbda2e8ca251731 0x16fc27f42f7844e 0x17d643489ee8b7f 0x23d424389090d05) (w 0xba301c2e305ce 0xf3c275402f8d4e 0xdc42b28d168c2f 0x30b43c046198de6))) (q (q (w 0x18c66278c248c57 0xb3408a80610e0d 0xedc3c7877b0f0e 0xede29d875d0f22) (w 0x112204dc1290135 0x1e2a224c4cd08b6 0x1dfc29b826184c2 0x1e441db878100f6)) (q (w 0x17d429d875d0f1a 0x18fe16687a0876f 0x1e2a115ca750455 0x14ec3ae85370a7e) (w 0x17d43c68ae70f1e 0x1e0c02e8a968c83 0x17603984110806 0x190405582610efd))))) (q (q (q (q (w 0x1e34130c53b0eba 0x3d429944038bea 0x196431f87828a67 0x1904055877f0c96) (w 0x1e3c2c9864d0bd2 0x137c1db84030e82 0xedc17e8641076e 0xede0a48a6c8157)) (q (w 0x150c34883b10eba 0xeac50380c70c32 0x24cc2418759157e 0x1e143bd878711e2) (w 0x2ac43c785ab0156 0xcc3c884df05fa 0x11321d8c5f50822 0x2fcc2ea89c50b82))) (q (q (w 0xec43c1865913da 0x2ac3c882fd09be 0x17d4208803301ea 0x4a45498d4a8763) (w 0x1ccc601870d055e 0xa640b981950332 0x102c145828506fe 0xcc07a85dd081a)) (q (w 0x1c320cac5f50822 0x100e15781999806 0x15409281290331 0x654226840306aa) (w 0xcc26680f50156 0x1ce202ac5f50822 0x1a9a0cac30d042a 0x11ec0ccc6190582)))) (q (q (q (w 0x1e3c52284fd0b16 0x24f41c4856d03e2 0x1c342a1875d124e 0x113419c889d032a) (w 0x1e143bd87870e56 0x17d420880330b56 0x6f417087830c5a 0x177414c8554832b)) (q (w 0xcc05581f18a86 0x1c32201c5f50822 0x26ec10082150136 0x224c027805302b2) (w 0x150c3ae829913f6 0x654205837f0806 0x133402a82f91506 0x3d4055872b0f06))) (q (q (w 0xec42fa84110066 0x111c25680bc809f 0x10443bd845b036a 0x1562fa8a7709c6) (w 0x6d405e81f10731 0x2a0c0de845b00aa 0x3d43bd872b05c2 0x29dc27184110066)) (q (w 0x17d40558785009e 0xe4414240558762 0x12b44b0409b8bba 0x3d422d809b088e) (w 0x138c2fa84110066 0x1e2a027c055009e 0x179202ac04f1282 0x253420c828b06b2)))))) (q (q (q (q (q (w 0x99c42280c305c2 0x3d42ee83f90f82 0x13c3c584110066 0x1e14137805519b6) (w 0xd5204dc5f50156 0xb8409282af010e 0x2f609483390126 0x1c3405e809b0495)) (q (w 0x133407a87c107c2 0x15466d878b0f06 0x13c019878504de 0xbb42fa84110156) (w 0xf241728cf8809f 0x1e043bd82cd0c36 0x1dfc03d8ae70f1e 0x1e2c3c285f50f1a))) (q (q (w 0x26e0e189be80ab 0x1ee40bb8c7f05a6 0x42c501863905d6 0x17ac3c0877b0f0e) (w 0x1dfc03d8ae70f1e 0x2ac02785f50f1a 0x1e34106882a817b 0x18d461a41778bea)) (q (w 0x1e3c27185ab02ee 0x1e042fa878d15ce 0x1e14027877f00f6 0x30d43c741778156) (w 0x1ec2fa878d15ce 0x1540bb80bc832b 0x1e0202ac0ab009e 0x1ec573878f135e)))) (q (q (q (w 0x17d43c6804f0efe 0x2f402a8782817b 0x2f60e884ec80ab 0x1e020bbc48b059a) (w 0x13a445c811901ca 0x1e3a0e8c5f50f1a 0x26cc5588465162e 0x1e443bd878705fa)) (q (w 0x1e2c0e884ad00aa 0x13b41e783d511ea 0x13c3bf87810232 0x7c63c180ab0f0a) (w 0x8362ab87ad0de1 0xd9410ac3c31955 0x99e47a83dd090e 0xcfc0728af70f1e))) (q (q (w 0x1e0c0e881f10072 0x17d43c6877b0f0e 0x13c3bf80ab0f0a 0x18c4e18aa481cb) (w 0xe7c3bd836500d6 0x1dec3c38af71aea 0x2cdc07284e300aa 0x1dfc08c8781067e)) (q (w 0x7460558785009e 0x2a520f8c49f04b9 0x184410485c5170e 0x359a12ec30f0c1e) (w 0xb4e10486830d4e 0x16ec2db83d71109 0x17b43038b8705a6 0x1e1c0d342d38b8a))))) (q (q (q (q (w 0x1ee4155878085f3 0xb0413782f90a2a 0x12b40f8878f157e 0x1dfc02a879101ca) (w 0x2ac3c2872b009e 0x237c3c042f983a2 0xda21acc3390f72 0xc341048b530d82)) (q (w 0xb4c305855f05f2 0x138c3bd878704ba 0x7c43c78abf0582 0xd640e887850e56) (w 0x1543c880e5095a 0x976055804f0efe 0xb4e0ee81e10a4d 0x2a9467e83ab178d))) (q (q (w 0x2afc35386f30aca 0xdb41b486c10582 0x1dec3c386a70dca 0xbe655f82c109c6) (w 0xda628a82d30619 0x7c43c7825d05f2 0xd640e887850e56 0x1543c880e5095a)) (q (w 0x746055804f0efe 0x39402782ab0efd 0x147428b8b24809f 0x20ac42085cb01b2) (w 0x1e440558785067e 0x13c3c081d100aa 0x39402a879109a6 0xce2fa8032809f)))) (q (q (q (w 0x172c13c8b310a49 0x24ca02ac5cf07f2 0x31e401740ab86ae 0x17342e28b5d0c16) (w 0x15420a80ab0a4a 0x120c160878702c2 0xbe02787790efe 0x19ca02ac5ab1a81)) (q (w 0xbc02a40ab85ce 0xcc2d5879109be 0x1dfc2418bc90eba 0x1dec3c3822a805f) (w 0x29e2072c75d0efe 0x194461c86510602 0x3943c881d18bee 0x1e0c019802f0f1e))) (q (q (w 0x15f42ae86b6805f 0x85c1ee8c951a8a 0xcc176878e8067 0x3963c1878b0f22) (w 0xba44bc88911851 0x1de43bd878701ca 0x1e0c017878b0efe 0x83a017c04f0eba)) (q (w 0xcfc2c840e58ac2 0x1b3436086fd154a 0x7c625984af1956 0x2d5437e8b4d1555) (w 0x2412107c6830d9a 0x139c23b820f0676 0x16ec2da81e103e2 0x394208877b0f0e))))))) (q (q (q (q (q (q (w 0x396027877907ba 0x6e40368b4b1385 0xcec2c184b3154a 0xf7424584e680db) (w 0x32540f5827a83e3 0x2a745fc820502b6 0x2a9421886cf0866 0x7c42578cab0d82)) (q (w 0x1dec3c380e500da 0x13c3ae87790822 0x1b61ee8b2d07ba 0x1de2072c5370f71) (w 0x7ae3c0804f01c6 0x3940f585311a81 0xbc2d5805d0f02 0x176027875d0ef2))) (q (q (w 0x1b43c0811911e9 0xbc3c1805d0f16 0x17403d862a80bb 0xbc02787830ef2) (w 0x1b6106878a80bb 0x4643c888f509be 0x1e343958ae700f6 0x1743c740e58bea)) (q (w 0xbe3c1802f01ca 0x241c3bd87871241 0x17ac30788e5039a 0x1ec3bf85ab0eb2) (w 0xbc52280cb0f06 0x1ec202ec7831122 0x73455140e5836a 0x1743bd80e50386)))) (q (q (q (w 0x241c02787791122 0x1763c1807b0efe 0x16d2072c543005d 0x3943c583dd0196) (w 0xba43c1802f00ba 0x1dfc242804f0ef2 0x1e3a02ec78300f6 0x1743c08ae7185a)) (q (w 0x1e343c1804f0ef2 0xcec21d405d8bea 0x13c3bc84b301c6 0x75c55e40cb8f06) (w 0x3fc0dc8025055a 0x1dec3c3869f01c6 0x1de43c18bab0196 0x10bc573878f009e))) (q (q (w 0x1e0c27685f50f1a 0x10bc573878f0916 0x963c185f50f1a 0x13a2065c4af02ed) (w 0x1e0c4b0877f0232 0x1b20dcc0250f02 0x1e443c1872b11ea 0x4640dc84ad00ba)) (q (w 0xf2a036c0250f02 0xf544d981b9059a 0xeac02e877b0f0e 0x1b43c781b909da) (w 0x1e0c01287810232 0x2afc0cc40258efe 0xb9c585830c80bb 0x1e2c29e878500ba))))) (q (q (q (q (w 0x1d6449983ab11ea 0xbc3bd87870906 0x1e0c3bc80250372 0x84c677402f809e) (w 0xf7422187eb076a 0x1bcc072878b11ea 0x9401783d9036a 0x1e0c3bc877b0f0e)) (q (w 0x286a012c04f0372 0xba40ca402f83b2 0x1f1202ec04f0ef2 0x173c11d86730d16) (w 0x32fc45681bf0406 0x1cc02a8161160e 0x1743bf87790f0e 0x9202ac04f0eba))) (q (q (w 0xce4637405d9a3e 0x3640718a810f02 0x211c13a827b0b9a 0x1de40b084d300ba) (w 0x360a02ec025009e 0x1e0413a8c6f0baa 0x36407183390b9a 0x15f464e85270a46)) (q (w 0x1de40b0802500ba 0x196429b8785009e 0x943ae80550f22 0x1ac1b340558a86) (w 0x1b606f8cc880bb 0x25b4072c34f1115 0x1543c5877b0f0e 0x466027877901c6)))) (q (q (q (w 0x33ec21b83d7178d 0x171c2f688f70b76 0x65648685610426 0x16da08cc1190f01) (w 0x64a0ccc60d0382 0x2df43868c9905da 0x1542fa878d0f16 0xdf40ce4193804a)) (q (w 0x64c5f18024833b 0xbb43bf41b98f22 0x940dc844f037f 0x8045b341b98232) (w 0xf8c057808b137e 0x13cc5de877f10d6 0x6e40948119085e 0x1dfa057c193004a))) (q (q (w 0x4a40578a13177a 0xf040c980250232 0x28ba057c0550f16 0x1dec3c383090592) (w 0x2064170804f0ef2 0x9408c80af0f1e 0x1d1c0df40af8f22 0x464012879101b2)) (q (w 0x1cbc6de4193815e 0x2064170830910ee 0x37c06d81930f1e 0x13c3bc877b0f0e) (w 0x46405780550f16 0x159a057c0250f22 0x16142da85b90386 0x297465886ef07a2)))))) (q (q (q (q (q (w 0x105c1c7832908fa 0x46606d80df0832 0x133408c83f90899 0x943bd87870186) (w 0x2b9c03d877f0f16 0x1e3c0278779015e 0x36402a85f50f1a 0x46611e822e804b)) (q (w 0x1ec3bf80251779 0x1e343c780af15ce 0xb3430a40258bea 0x2bc0278779004a) (w 0x982012c0550f16 0x1ee2fa878d00aa 0x1f0429085c51901 0x9419c807b0f0a))) (q (q (w 0x13c3bc8055015e 0x12642508afe804b 0x13142678afe809f 0x1ee0688ae480ab) (w 0x2be17884a90031 0x2a5a0c9cccb09c9 0x64c56d80bf14ba 0x164c4b9419380e6)) (q (w 0x6fe32e88968373 0x70634182091241 0x92004c0090f8d 0x28a44ee41d7801e) (w 0x1fc410e87e083b3 0x7c626a819c83d7 0x162c0b28b0b03d9 0x29720f2c2ef03ca)))) (q (q (q (w 0x135461e4027804e 0xe2406f8ce083db 0x4041ff83fd0052 0x251c4b080fb09da) (w 0xa624280c30cd6 0x27e2106c4dd0495 0x1c5a077c0f701de 0x1be3e9876700de)) (q (w 0x83e3f9800b0fc5 0xb3c61281c904a9 0x1f9400587d48457 0x98624b87e684bb) (w 0x1c3a13acabb0fc9 0x16409242ef936a 0xcee4a7879685f3 0x19d46bd8d631919))) (q (q (w 0xd6647687dc86af 0xd9e41088a10fb9 0x1f921b6c03f0ffd 0x2c6c4af437f8002) (w 0xb2e16586a68723 0x25aa1ccc3ef0cfd 0x5da1cfc3dd18ca 0x34413543b18796)) (q (w 0x12bc26c43c1848a 0x101422884248793 0xf8e1718a8e87b3 0x1844160855f0381) (w 0xdfc3ea43f98426 0x7402286ae86ff 0x128424f80130032 0x100e3278902808b))))) (q (q (q (q (w 0x1dd220ac0131ba1 0x203c57d4431859a 0x1dc221bc30f11da 0x10dc3b68443830a) (w 0x7400c83a0886f 0x11962f888648743 0x3fa20ac0190829 0x1cba002c0050786)) (q (w 0x302a23dcdbd01be 0x15224bc4ad05c2 0x1cfc42f89030ae6 0x128c1d040558cb6) (w 0xb1c60644a98936 0x1924260864a895f 0x130626584530cae 0x19141b983bf13e5))) (q (q (w 0x1df226cc19d167e 0x3b422344f38cb6 0xbbc3d14515881a 0x2ae17180aa85df) (w 0x102e20584d71b35 0x1dd228bc4d50cfd 0x71a28ec00113aa 0x2f441de4531831e)) (q (w 0x6721dec4530a72 0x16e20cec539098a 0x27f44c045559542 0x160e19a89ca8acf) (w 0x1d922c8c48b0ee9 0x13846bf45bb890a 0x17964fb80248b8b 0x1dda270c4e10fb5)))) (q (q (q (w 0x133c0c745f589a6 0x140a267c5070a12 0xf9c0c7867f098a 0x281a267cc45099e) (w 0x30c4a3848508c2 0x9c431944618eda 0x9c6071857f13ba 0x36f2284c0bf14b9)) (q (w 0xb4e184830d05a6 0x6cc39a8bf70211 0x36f40c081030db2 0xb8417580d7024e) (w 0x1b3436886bf05a6 0x1d846f58a750d62 0xe9c1be85e10eda 0xd341e381038ed6))) (q (q (w 0x3d412583390696 0xf1e202841109ba 0x181e3b2800b0ecd 0x200a30ac6310119) (w 0x2d459a8025058a 0x27c27886e68c33 0x1ac0318371055a 0x2b4c1918363169e)) (q (w 0x1c9c3b687610c32 0x10bc19c8b3708e6 0x16ee2dd847906a2 0x1d9c005848b0a19) (w 0x16ee29c87730b76 0x242315c2c510a5 0xec43ba8af3001e 0x3e39387610612))))))))) (q (q (q (q (q (q (q (q (w 0xc8c01e8bf706c5 0x36943bb8ad3163a 0xadc2188aa915e6 0xce4393876d0ec2) (w 0xf5447a877109d2 0x11843b283510696 0x14e42dd84ed079e 0x18ac0128619001e)) (q (w 0x1c9c3b0842f06a2 0x1d9447a877109d2 0x16ec27683cf08c2 0x1d9c065850c801f) (w 0x13a43b08461001e 0x1dcc2dd84ed079e 0x22ac28b400f8a72 0x32e39387ad0aae))) (q (q (w 0x1b344d9863505a5 0x2c28644619bd6 0x251c5b184ec8a2f 0x110a2ddc4850186) (w 0x1ddc39785571b7a 0x1db43b0806701b6 0x2c6c16944438e4e 0x35c17e82e10eee)) (q (w 0x3ec02d84430ebe 0x10fc05a8b3506d2 0x13b4239842515a6 0x1c9c3b6806306ba) (w 0xce4007876b0bc2 0x18ac0128deb095a 0x1d9420287750ec2 0xc8c28b87670b76)))) (q (q (q (w 0x19c081875e887f 0x2bcc6d28777069a 0x2d406c877115a6 0xd9408080ff07ba) (w 0x1c9c3b68323087e 0x1d9c00780b10672 0x145c3158025095a 0x16ec3b287750ec2)) (q (w 0x1a641b481688207 0x12c458d806708c2 0x18c4a18af30eee 0x40c1b1835f169e) (w 0x1d846f5862b004a 0x3c3b587270eda 0x145c3b387750672 0x35c1e385c08207))) (q (q (w 0x1ddc170809101b2 0x2b2c06582d301f6 0x258423c87650d9a 0x178419c876d0ec2) (w 0x1d9c3ba800f0ed6 0x22e43b88c870a2e 0x13ac1e784e908e6 0x35e031806b0206)) (q (w 0x2d42098ad30ec9 0x35c1b181010646 0x1d9c08184e908e6 0x33f206bc3390a2e) (w 0xf5434186a718c2 0x13b41608abf079e 0x35c1b4848b11ea 0x1db419c800f0ed6))))) (q (q (q (q (w 0x3e06b8b130ec2 0x65435086950009 0x146c29c845909c6 0x38c3b8876d0ec2) (w 0xb9c17482e30ece 0x289c3018768800b 0x10ec2e58401158e 0x143b5833f1442)) (q (w 0x38c3b8876d0ec2 0x5da002c2e90ece 0x35e1e98bab0ec2 0x40e30284311419) (w 0x1b9a0cac431114d 0x63c2df434d866a 0x134c17e8bf30c96 0x6fe1f681be8827))) (q (q (w 0x10ee2cc8b230c8d 0x2c4a21fc4df1629 0x24d43b84443895a 0x11822ccc76508c3) (w 0x16ee3b287750a82 0xdcc29c87291985 0x16fe2a087710b76 0xb8439686970ebd)) (q (w 0x1d9c1668b950612 0x14b43af45cb804a 0x1d7a296c0d901c6 0x16940c289b9110e) (w 0x193432486550ee2 0x10c43aa830905c2 0x1b341b985390eda 0x2eac3b687610966)))) (q (q (q (w 0x172c58984ad1356 0x1d9c0128775070e 0x6f452443738b7e 0x10dc17088330caa) (w 0x1d7c1f184310612 0x12cc3668373051e 0x2eac58984ad1356 0x1d9c393876d0ec2)) (q (w 0x1dd41c385bf004a 0x10de259861686e7 0x180e163848b1329 0xdce3ba899f06e5) (w 0x31c05d83450871 0x24b429684171756 0x14e43b583870eda 0x1d943ba848307f6))) (q (q (w 0xd162df876706e6 0x2d41fdc95d0ecd 0x14b616389948873 0xdcc3b284390689) (w 0x135c33f43458b7e 0x19542304373980a 0x136c5ea8c05108e 0x7b648d81ed0cfe)) (q (w 0x1dd40f681030eed 0x1cf20f6c0b5068a 0x921b9c40506e6 0x3d45ca875f095e) (w 0x921b9c37301e6 0x308c2398b95132a 0x2d439384df1302 0xd141b98777059a)))))) (q (q (q (q (q (w 0x7b63ba81ed0eca 0x1d921b9c9570049 0x267405a83fb0b96 0x19545ec43fb859a) (w 0x40c184877705c2 0x36429c8431147e 0xfec0f684510eca 0x1d9424189690eea)) (q (w 0xfec0f684510b32 0x40e05a80fb0eea 0x19fa0f6c5410ee1 0x10e623383fb89ba) (w 0x1cf461180ed0699 0x2c8441683450872 0x92081c1030b76 0x11dc2744245848a))) (q (q (w 0x10e62218774869b 0x165c32a8b190c89 0x1922221c4e91356 0x11862fe86550602) (w 0x19fc230898f0eed 0x110e3b887670886 0x10c422180d709d9 0x40c3b384390b22)) (q (w 0x9206bc775068a 0x161c2aa4345928a 0x110e6c6830c8873 0x118640b80390fb1) (w 0x19d2233c0c11b81 0x45c06f80db0046 0x8e0c280fb0202 0xc2410482a5034d)))) (q (q (q (w 0x44c4848023137e 0x52c0124023859a 0x52e1328024822f 0x92132c2690049) (w 0xa3c0124269905e 0x9ae1358024851f 0x352136c26d0049 0x34401240d5849a)) (q (w 0x97e12f802481a3 0x92069c0d30049 0xa34012414d829a 0x9061208024851b) (w 0x9216cc24d05b1 0x964012425784ae 0x90e121802484b3 0x920a7c14f0049))) (q (q (w 0x554012415182a2 0xa66126829882ab 0x9216dc24d05b5 0x248c01242d785ae) (w 0x15564a88024895f 0x922c3c67b0049 0x28f40124591919e 0x7d60fa80248b2f)) (q (w 0x922ccca510049 0x2b3401245bb95e6 0x172e55a80248b7f 0x9230cc7d10049) (w 0x2a140124631968e 0x18fe46c80248c67 0x329a320cb350049 0x2c140124643849a))))) (q (q (q (q (w 0x191e6b880248c8b 0x9232acb010049 0x9346e2466d9ae6 0x19e61268d8a8ce3) (w 0x92131c2630049 0x2abc012467b94fa 0xc0e18180248cfb 0x92349c24d1bc1)) (q (w 0x9340ab4697992e 0x1a6635c802482af 0x32091c1230049 0x2e44012400d849a) (w 0x7ee0fd8024849b 0x922d6c5ad0049 0x1ec01243c18782 0x23ac6de8308804b))) (q (q (w 0x1f5a03dc2e91152 0xd9234fc7df0a72 0x95227cc4fd09f2 0x3ac38044fd8282) (w 0x147c39a46a381e2 0x1ab6038890e8a3f 0x32ca359c8f50fd9 0x16dc67e829d1542)) (q (w 0x280c5228c251946 0x1f9a35bc5eb015a 0x177a35cc69f0002 0x71a121c5ff0486) (w 0x28ca2ffc44f080a 0x33cc52180a71842 0x113c3a384cb080a 0xaf615e82ca814f)))) (q (q (q (w 0xb2e2b08d151a8d 0x3682360c8f5103d 0x1f1c10346c7816e 0x24443e946cb8d8e) (w 0x1b5624988e48d9f 0x1f5c29d89110ec9 0x9c63e985eb04e2 0x1d941f5853d0fad)) (q (w 0x1f4c13887dd0d9e 0x1ffc2ad87f084e3 0x410e453d8fc2 0x301463d8dc2843b) (w 0x156e202844f18e6 0x1b3e1ee857f1811 0x10c427484b30761 0x18321d8c7670ed2))) (q (q (w 0xeb409646e18b92 0x9440a081430b9a 0x127c13a414184aa 0x10242038414875b) (w 0x16602c885a882b 0x15ea301c6031049 0x81c2b8457b816e 0xe0c08a80dd19ce)) (q (w 0x81c2bd80fa840f 0x81e08a80610706 0xec63b083b10ee9 0xb8418482c50cd9) (w 0xe43b987271816 0x15ec66e87768af7 0xa3c181457b8ebe 0x8c416c86188607))))))) (q (q (q (q (q (q (w 0x17140d481b30946 0x14343b98c0b15ea 0x1c9c3028001035a 0xec2118c76705fa) (w 0xec627187750916 0x302c11888ab0b89 0x6b428687730a72 0x1d9c17e86050002)) (q (w 0x196422a84128463 0x104c4e687648827 0x17442f48775051e 0x196432586490bae) (w 0xec43b484d30372 0x5a2209c2fd0462 0x2dc0b4c347097e 0x23cc19f892506d2))) (q (q (w 0x1dcc0058765031e 0x2fcc325857d0826 0x1d840dc86590ed6 0x134c3b382fd04de) (w 0x6e611883b10ed2 0xcfc57b89c316a5 0x1b640eb876b068e 0x2d5415284930b5e)) (q (w 0x82418481a70582 0x1db414c830f0426 0x1d9c208826f0ec2 0x2e3a152c2cd0556) (w 0x266c1208269049a 0x82418481a70546 0xb34152830f0426 0x18b417e826f0eda)))) (q (q (q (w 0x6e440287750ee2 0x26c4c641b98556 0x183c61283930ec2 0x313c36b409b8bd6) (w 0x1db4218860f184a 0xbac2f586050ec2 0x280c25d82a385ca 0xb3404d42a58a2e)) (q (w 0x18d419f84350802 0x145c61a8517054a 0x26c29b876a8137 0xd1e30a8308854b) (w 0x100610888f30e15 0x100441981b90ebd 0x1ddc32c8bdf031e 0x2d44170872f068e))) (q (q (w 0x1d843b682cd0612 0x2c4c3b4881d0bc2 0x77c27744018a2e 0x30d44df8abf01fe) (w 0x2dc21384730582 0x290c3ba87610eda 0x3ec2278405016a 0xf345e9441381b2)) (q (w 0x13342098a0e886b 0x10d621a870a8827 0x26fc30785ed07f1 0x1dd43b0876d0862) (w 0x229c48e877087f3 0x141c239843107f2 0xfa409484d10dda 0x1d9c28b83a70072))))) (q (q (q (q (w 0xa8c46943f98826 0xa8e28b85eb0136 0xa8c3bb865917bd 0x30d4108877105c2) (w 0x1d9c28b83a70432 0xa8e1fc870b0826 0x1d9a1fcc1050db1 0x1092277c413054a)) (q (w 0x1dac19f835f0646 0xfb433f841506d6 0x1ddc151818f079a 0xd7e209876709de) (w 0x63c1af84d309fd 0x13bc3bb86590546 0xe5420a842686bf 0x6e46c9436b885a))) (q (q (w 0x4a41d084c70cc2 0x2d4600870b07de 0x63c01c85e106d6 0x104c3b3835f0546) (w 0x1cbc6dc85f486d7 0x1db4256881d16a2 0x8643858bd30ec2 0xd7c3b8836b0862)) (q (w 0x145c01c82a3031e 0x229a10cc4130ece 0x6e43bb83b306a6 0x1db43b880050ebe) (w 0x86418485e10ec2 0x1620987670a2e 0xcfc4628af702d1 0x192c2be85930ed6)))) (q (q (q (w 0x12b415287770cb2 0xb840ef80050802 0x1d8421889bf0612 0x104c3b385170072) (w 0xe421783b0800b 0xd320b4c0050ed2 0x135c1fd41b98962 0x5dc1d58b128433)) (q (w 0x122c30785ed09da 0x143b487610862 0x1eb46d241778c0a 0x1d8431540cb8196) (w 0x156421542a382d2 0x18c07d80b51596 0x2c0c3c480d900d6 0x11cc2448479095a))) (q (q (w 0xf7447a88b9001e 0x1d843b680cb0ee2 0x1dd40b48767080a 0x32e002876902ee) (w 0x3c256824b0ebd 0xa963b688b900ce 0x92c1e184ad1591 0x19c007875f01fe)) (q (w 0x238a1a9c7610eda 0xd4c07c86810096 0x369405a80bf016e 0x1014033875f078e) (w 0x32c3bb81690ece 0x1d8400287690eda 0x6ea1a9c1770eea 0x18a404685fb037a)))))) (q (q (q (q (q (w 0x5e43b5859105a6 0x1b343738d1902fa 0x27c1e7835b0102 0x1a0427583f10ade) (w 0x255403184ad0432 0x3d407d805f00d6 0xd4c0808deb0496 0x1d7c1e38a751b4a)) (q (w 0xa943b88067001e 0x1db415180cb0eee 0x1d9c20287610e4e 0x1da40bb877502d2) (w 0x36940e34005800a 0x114420284d709ba 0x7b204fc0050ee6 0x11cc24f876911ea))) (q (q (w 0x1dcc393809f1302 0x46c1de409f800a 0x132c32b87470982 0x27c08187690eee) (w 0x1dd2065c0050ee6 0x10c423980cb114e 0x143b987271302 0x130c29840cb813e)) (q (w 0x114420280cb0992 0x1dcc04f81030ed2 0xbac2a8409f800a 0x42c31c8d690976) (w 0x27c3b3876113ba 0x14e43b5857f0bd6 0xd82065c0050ee6 0x105419f84250646)))) (q (q (q (w 0x4a41e683ed12aa 0x1dac63e850309fe 0x115404f87670a72 0x40e00287730cbe) (w 0x10c4065877118d6 0x4a464d40cb8c0a 0x195c08185030ee2 0x1dcc065877708aa)) (q (w 0x326c0f6411b800a 0x5a600287730252 0x141c3b883e91935 0x46c0c78169099e) (w 0x115406587770cae 0x1dda065c0050ee6 0x19fc51583bf18d2 0x4a43a78cd90e16))) (q (q (w 0x40c28184ff0ee2 0xfc32d849f09e6 0x115429c876b0196 0x15ea01fc0050ee6) (w 0x143b980d70462 0xfc3b4809f0ece 0x1dac54581ec8197 0x143b987670a72)) (q (w 0x1da404f80cb0eee 0x8c43bb403f807e 0x1dcc29c876b0c36 0x1d9c01f84ad000a) (w 0x4bc3af40cb813e 0x1dcc29c876b0196 0x12b404f8767000a 0x143b981ed007e))))) (q (q (q (q (w 0x32e2a08772813f 0x285c3b84103800a 0x12b429c876b0206 0x1dcc04f8775007e) (w 0xfc2698777000a 0x1dcc04f80d70ed2 0x5ac1204005800a 0xba40268aeb1922)) (q (w 0x78c2e482e10122 0x277431e81d902b2 0x18b43b686bd15a2 0x22e43b4403f8afe) (w 0x87401f8766813f 0x324201fc0050eca 0x5442aa404d809a 0xa3c0fa85910376))) (q (q (w 0xfe50b803e81af 0x40e00289610ec9 0x26e3b3809b0195 0x1d843b68d430329) (w 0x32e3ba80050eca 0x17ac065849118f1 0x1d9417282eb0eea 0x20c45018589000a)) (q (w 0x2e8c2e140cb8eea 0xa2c226805b17b6 0x2442be84cd01ea 0x17a431d863705c2) (w 0x19745bc839d0baa 0x32c2b481030ed2 0x1dc4316851b0136 0x132c481403f807e)))) (q (q (q (w 0x1439381ad0ca6 0x1d9421880b280b7 0x16c04dc775000a 0x1da401f877700b7) (w 0xbac687403f8206 0x8cc11f89588167 0x32414c82c504a2 0x143b2860703ae)) (q (w 0x32e3b585390ee6 0x1d8c65880c70831 0x29cc2f880490b0a 0x230c460863d106e) (w 0x1db4059809110f2 0x1ddc00287650ec2 0x16c3bb80cb0ebe 0x1dc404f803f0ee2))) (q (q (w 0xfe01f876b0a6e 0x15cc0dd88e10cfd 0x27e28787270aea 0x112a059c3d10b69) (w 0x143b2845b1782 0xfc256852b00b6 0x14d2065c7770a72 0x116c007844b02fe)) (q (w 0x1402d876917de 0x1dcc287803f095a 0x32c3bb85370a72 0x112c2978cf48197) (w 0x19cc0ed809e8207 0xb0c15c868b03fe 0x9441298775056e 0x8cc2eb802102f6)))))))) (q (q (q (q (q (q (w 0xa2414386e705c2 0xd441a5852f12b6 0x75c28d87610eda 0x27e1708c3e8043) (w 0x8422685dd050a 0x12b406580c90206 0x143b2803f03ae 0x75c29c829901ea)) (q (w 0x843de87688043 0x860eb80050eca 0x1d7c3b0876d08d5 0x32c01085370ee2) (w 0x37c397807a8207 0x1d7c3b0876d14e6 0x32c31680210122 0x261447a40218206))) (q (q (w 0x1d943b0876d0d4e 0x84c64a407b800a 0x12dc3b5857f00f6 0xfc061846280f7) (w 0x1522065c0050eca 0xd52081c0210b56 0x46e22989e705e2 0x24c17088b50121)) (q (w 0x12b41d7857f0c5a 0xe62049c4530ed6 0x4a422e850109ea 0x1da421784ad097a) (w 0x1c2c0e1869d0dbe 0x1db41f085b90b6a 0xf8421a876908a6 0x1da408184530126)))) (q (q (q (w 0x15fc01f84ad00f6 0x42a03dc0210ed6 0x1a22049c76b0afe 0xf74081c43918e2) (w 0x40a097c76b0afe 0x32c43241038afe 0x1db408183ab07ae 0x4bc3b5842f0ec2)) (q (w 0xfc010809300f6 0x24e22d88b480f7 0x17a4065cc3b0c51 0x24c048412f8c72) (w 0x1dac316812f05c2 0xc22048c4e3000a 0x3c2224093821e 0x138c3b9800508b6))) (q (q (w 0x18d406584ad0baa 0x150401f84ad0122 0x1ec3b885690042 0x2f9c2e78c76801f) (w 0x13dc4b34091819a 0x32e2ea844509fe 0x1da40618bd71249 0x1dc401f84ad001e)) (q (w 0x26c002876500f6 0x2a840ee8688801f 0x11d424089b280f7 0x26cc21883ca8137) (w 0x1d643ba87610eda 0x3c217803f0eea 0x24a2087c0050eca 0x3c3bb810f1896))))) (q (q (q (q (w 0xfc3b0876d0136 0x143b2800f085e 0x312c20185488137 0x1ddc01084ad0e4e) (w 0x1dd2010c03f001e 0x26c1e780211266 0x1da2010c0050eca 0x3c3bb802100b6)) (q (w 0x1428e8764801f 0x872007c00f0ece 0xdf408d402193a2 0x275410e403f8a72) (w 0x140db876480b7 0x1d94061800f08e6 0x10c2d3409b800a 0x1db406180fb0202))) (q (q (w 0x19fc1d380050eca 0x26c3ba84a10932 0x2912087c00f08e6 0x8243f5411b8b16) (w 0x1bcc1e7856509ce 0x1a2c34886730d62 0x357c44a8ac3028a 0x1e842e385ed0bde)) (q (w 0x33e29680cf058e 0x1e8406785c918b9 0x10ec2c840cf858e 0x1dc432882810ad2) (w 0x1c9c27683cd07ba 0x43c3b4800f08e6 0x26e04d87750bee 0x1d9406682c50715)))) (q (q (q (w 0x3c239809b000a 0x23448f8dbc8137 0x41408840cd8eda 0x171c06681a30396) (w 0x1ad434386cd07fe 0x19ac1fe841b064a 0x3c23989070eda 0x143b2810f0ed2)) (q (w 0x3363b0809b0eee 0x4160d181050225 0x414088c08d0611 0x1ad43668687019a) (w 0x106c1ff83fd064a 0x241c3b0876d0cd6 0x43c3b4800f08e6 0x143b2809b0eee))) (q (q (w 0x1600287650186 0x3e20d8389140d 0x100a04dc0b504d5 0x193c0f88b410772) (w 0x126402240cd8a72 0x4162508888808b 0x1cba087c4d11b2d 0x76c08f412f81b6)) (q (w 0x5162b785c2823f 0x83c2be865317e1 0xe417082e9118a 0x14ec130833f19d6) (w 0x189a0b4c911000a 0x5ae2fb89750c86 0x31fa0bbc7f906ad 0x285c056810b05d6)))))) (q (w 0x17ac486857f186e 0x3dc0bc8d5482f7 0x5f64bf860e82f3 0x322a0bfc6470009) (w 0x8e40a18141119a 0x94412a85cd046e 0x36c06f86688283 0x65624585e6831f)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16979255381),(2,1376296),(4,16644776003),(5,8120885333),(6,10000326709),(7,3911124121526823665684),(9,119860593524869),(10,69521425950599287018021011),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(16,5839167541),(17,38085775512844284574842900),(18,9298118361792853803060),(19,1787965339641225239),(20,477434892520013879),(23,15905955972),(24,62871669742819887916654734),(25,1148557000784486441),(27,14228693133),(28,139102516093015),(29,1139547059529613432),(30,108312969494662),(31,136904298946775),(34,1139534415615606897),(35,277330607474187983474303238160),(38,262464748901864310168371920935),(39,9335065932723589333078),(42,77078356174453923959717974),(43,1153061707439792191),(44,896320791733747847),(45,712789),(46,5369266181),(48,5838807047),(50,26391030841351),(51,69826102698039),(54,3691151367),(55,963886879765299286),(61,572017632728195119),(62,1148557009374421086),(64,71334740884036637108084869),(70,1819524075560099884),(71,1135023661913899049),(72,1153060609001693237),(73,507949),(74,6493974569610130817159),(77,846774597486805013),(79,1564725),(82,7181353014),(83,9408979012007084335266),(85,1751958533391704108),(86,563017031214809165),(87,8302007728900404772999),(88,15436669071),(89,62129789829199),(94,37782510945688110338949180),(101,5192918373956085552022920720220375),(102,5172640921855542077620071496843426),(103,309517049934647584596955668520),(104,117107988783156),(105,117107988668468),(106,81923415244853),(107,76473745406944149534588980),(114,4169441578506434822150),(115,16107004001),(116,2271793298505211346592742542278665),(119,1080982120351064196),(129,572019281995890735),(130,9445872508951267483836),(133,8523726907),(135,9445746396615620690065),(136,1819524075560075308),(138,335877),(139,95119098552372),(140,88859811125186252303917062),(141,572025879065509935),(143,76774980719640782813904943),(145,1139508573870653492),(150,2150098844208105591415719610859524),(151,1823994136659943430),(152,508963389251969065),(153,1130524467044843668),(154,62128917225549),(158,734155464442945557),(160,2292174759633242354063866572644372),(162,77380587593335930254631088),(163,1315079681179164676),(164,1315079681447600132),(165,846777896962129972),(166,92919806599220),(167,11342749748),(168,11611185204),(170,11074052148),(171,851272699623800885),(179,60480052191239),(180,9335065928869056536631),(181,633902378470248625024443858997),(182,10847144912193109417990),(184,140204713058492),(187,38387305779774817938063366),(188,968374537145409671),(189,38388006967747942606889026),(190,65289853517990025115435029),(191,103366374359080),(192,1035923583082487942),(194,1819516378978680887),(195,12684501033),(196,5838905364),(199,1751936542622015492),(201,4685950429613470965801),(202,138552692973661),(203,262474118076930293647676858374),(204,4612235519711716933677),(206,9445881520549575532763),(208,8388943889),(210,1819516378978639918),(211,38085074311363111413989420),(213,1148522920622260345),(215,3691151379),(216,1148536114761842854),(218,6510256205),(220,69827377766491),(221,102266259734690),(223,9335137992517187469517),(224,2211045117290069552543043582042156),(227,8117549295912521187534),(232,140204713058519),(233,3210111812980233805832),(235,15503646772),(242,572013781216280623),(244,30240126828564),(245,138552828133500),(250,828762948495392820),(253,1139534963693428788),(254,131957436235919),(259,4169441595551012896809),(262,968389382498730167),(263,1144031967324389497),(264,8388976657),(266,262472608284899501994368188425),(270,8322211925),(271,12282282037),(274,1148557009912299708),(277,572025875709927444),(278,9408979012006949298217),(279,88859811125191751070040070),(288,12282388532),(289,1148542163887808564),(290,12013690932),(293,999917328870719671),(294,959367887646138420),(295,562979093835259945),(297,10773137257317103992836),(299,103916265431092),(300,101716839276596),(301,5838905384),(302,1008923978503233632),(303,103916265185332),(304,1139537163924217958),(305,633901773380059437864664465460),(306,828760198978109492),(307,2535581006945450614963304449720338),(308,855785096552300596),(309,846774597487591476),(310,846777896022474804),(312,7896161296496068296759),(314,1139533865389334624),(315,68727664525357),(318,9150598491986426708088),(320,1153060609606951100),(326,101717107875892),(327,136901614297140),(329,69826370822199),(330,25390025053325003554078724),(332,136351858360373),(335,16980148387),(339,105016045478050),(340,1139534415615606868),(341,123709488275639),(342,1842008532686258180),(343,1013423728363749521),(344,1139547610023633044),(345,4026867729),(350,1842040974185308206),(352,8389361723),(357,2535581007852476854415173825634308),(362,1139547610023633084),(363,139100905906228),(364,103916332482613),(365,16912982069),(367,3911007014740023222278),(374,1024085),(375,1080963975791214646),(378,1013428127954141332),(379,1085469776657268881),(380,8191250689517230866567),(381,9445881502405955821775),(384,1564732),(385,9408979025199075967028),(386,56629077106735),(387,4575283464424686731308),(389,33854018585804027250196524),(392,80273342496835),(393,20937612838342762561661904518285475858),(395,80273342496881),(397,887298196832829572),(398,896305396087570564),(399,950348591616016516),(400,124804368744580),(403,567510184340676663),(405,1008906931979452512),(406,1459212463857246212),(408,558512880086581315),(411,116561924366468),(413,116560446799913),(418,1121499673590276148),(419,1819524076835520572),(420,53332153065494),(422,68725987065947),(423,3691372566),(426,126457663250566),(428,1080980464439099433),(435,9298239993615932465205),(436,6912786479),(438,138555176222816),(440,15053020595190753755202),(441,1121500773102043188),(442,923326993851793540),(444,32988905766917),(445,932334193106534532),(447,1139533865390080096),(448,986377388634980484),(449,7584096333),(450,119860593524899),(453,414377898989232148),(456,314470926044037348120746016821),(461,100061397295158),(463,7969961829218715967529),(464,131956026753228),(465,21104030014092484674631916113218715694),(470,9335047914476721348704),(473,69826572378191),(475,88255385095358486551781380),(480,959370085729984564),(481,218257487446025),(484,53332421566486),(485,68725852823612),(492,1121517267924459716),(493,68725986926609),(497,8389091383),(498,2271892347914856037619194541916176),(501,69825901289527),(507,9445872500154771120212),(508,10404369014527891750917),(513,9408979025201693687970),(517,1126020867820282043),(519,34088820334630),(522,117112150016204),(529,626470505961059945455115870368),(532,1134976933408022583),(539,6510272591),(541,77380661420846272885686447),(542,77078245444445487419154622),(543,9445881516149850865826),(544,8052379083141750634639851750735876),(545,572019281459019824),(548,74961629032354365503488150),(560,558512881428783188),(561,52232909922324),(562,2576170584953502769928000296812610),(563,434221),(564,477432143741042764),(566,9408852906269715611783),(567,9335137998564702724284),(568,572019281995743270),(573,32038969464755219717087250),(587,1148557009911275583),(594,307043285955822447420793798700),(595,2150173131189781296628164591108116),(596,1139542661952872654),(599,846777897297674292),(607,162182394429446),(608,1148554809278390462),(620,42540468503563585627910612355464757460),(624,9408771827179080302737),(626,14610393321811267387458),(632,990910129816895621),(636,69827377618952),(638,270245117720600596),(644,1787965339640979477),(650,122060287959187),(655,97927087029886270396497924),(660,9150593988936689303702),(662,68725651185684),(665,77380661375799829842084023),(670,9297717512285738139702),(671,8389533737),(677,14831984737),(683,9408979020803647176866),(684,13221224527),(685,1139534415213011094),(689,34156065505706355766706198),(691,9187469458837174001826),(696,1010278759882453748156994256962),(705,972895731307413637),(707,828762946817654836),(710,572024230469156911),(711,13503584177088541343790),(712,1139514621251829812),(714,12684615735),(715,633902378470018916152197267508),(716,77078356138423475189858356),(720,6789226047682825166935),(721,140204511453359),(722,1080995317645164718),(724,1144045712428351662),(726,828762947891413044),(728,4132561611055247695909),(733,9408979020803176939572),(734,69826572509201),(735,77380587498732847335899188),(736,126457663250599),(741,1139542110049198132),(753,572024229798355023),(754,846777896961876020),(761,1823994136659910662),(767,8302025744948517314766),(769,9298275971834409558036),(779,6510329935),(781,572019281996005463),(784,77380661434360917910806648),(789,5771903029),(791,631416522429119541329473060934),(792,1148536114828992564),(793,8117540287063797047348),(799,828762947757178932),(800,7859209280796557885492),(802,76168451630363331237691444),(810,9445881522747591639092),(820,1751936540138848260),(823,1787965337157812228),(824,139103723774005),(826,1823994134176776196),(827,5838921781),(828,105016045436981),(829,77380587593326032367927348),(830,101167351103496),(832,25994340335139282386731012),(833,262470492037476332793191841836),(834,262463237929061735117369688068),(838,3252517),(840,3350821),(841,83023128199221),(842,3252519),(843,990910679572701236),(844,9408979012556504358964),(845,3350823),(847,116556286443604),(848,1783483730447679532),(849,963870935705747542),(850,1819512527466643500),(853,68726724976693),(854,434193),(855,9335034403677772824780),(857,1080981564823404630),(858,14794766178158820032578),(859,38388006967750141965844546),(860,9335088446873300566118),(861,1220649),(864,1117024657037074524),(865,3318085),(867,712723),(868,3318087),(869,1788065399561707561),(870,14942340130748496445506),(871,572019281996029993),(872,14610298737421724516418),(873,11073888297),(874,69827377856589),(877,69827176136751),(878,12876304794493026664514),(880,68726724984883),(881,80273342496875),(884,954843394345042004),(885,1134987379439861884),(886,8302025743848468381841),(890,1143994578694602878),(896,963850593599782998),(897,819735405523927094),(898,1035908187637710950),(900,69827176570927),(904,1491011),(905,1008886589873487968),(910,56630687752199),(914,1139534415213011092),(919,222655533957126),(922,1459212463454093316),(923,1824004582758588422),(929,999917328870793351),(930,77078356133924276428005582),(931,1148541614467752086),(932,572010484829167671),(951,62129789599789),(964,999917328869752840),(969,69521425955105635693084806),(970,1117012568181407864),(982,1148557009375387855),(986,77075810226508334890238102),(996,1116972980930379896),(998,32038969451239472898392070),(1013,62128782958640),(1025,387345855864545300),(1026,140204712927415),(1032,5369266217),(1034,77380144799411771899838671),(1036,1148557008301646014),(1049,1819512527802261548),(1050,8302025743299115630788),(1052,77075810226492934210363412),(1053,5704704053),(1054,9408812373322977894598),(1057,5838921748),(1059,1153061708313116883),(1060,1153060609606951132),(1064,34088551882774),(1067,1116993323036344440),(1068,434226),(1070,101167352012950),(1071,1148557009912430812),(1072,16948995736338036867776265537529626628),(1073,62129789444141),(1075,9150598490336890331256),(1078,1148519072331514006),(1079,1148519072331612310),(1082,1153061709319864508),(1083,7583752239),(1085,1148557008301686972),(1086,76473782309401008938811440),(1087,7181492294),(1088,1153060609002799292),(1089,139102583545977),(1090,279808000370424893023302664236),(1093,34156065411124715673796614),(1095,572010484829167636),(1100,9150598458994835988540),(1101,1148557008301629628),(1106,69826572116009),(1107,69827377725500),(1108,8523276336),(1109,1148557009375371469),(1110,69822679760934),(1111,954842291477291049),(1112,68723168157732),(1113,14832082997),(1116,7584096350),(1117,69826572460119),(1118,131949919002691),(1122,4058747614811174461495),(1123,34088551882790),(1124,1153061709319880926),(1126,2150190453584585897409895756611588),(1128,6789226060324322844692),(1130,77380661294669605875671081),(1131,8389402704),(1133,283753167957860360),(1134,138553499295951),(1135,1013431976379195590),(1140,572017632728301606),(1141,69822679752751),(1142,7583793193),(1143,1450044),(1145,1148550411231920273),(1146,7584096348),(1149,77380144848943670346965168),(1152,1080981564084789286),(1153,9445881522747390787746),(1154,62128917102633),(1158,68727664943149),(1159,434184),(1160,5838921769),(1161,1237000),(1164,1139547610023633080),(1165,1237012),(1173,68726724927508),(1175,32989040254996),(1176,68723168157716),(1178,68727060832341),(1179,62128917102660),(1180,495452588020785190),(1182,4698177577),(1183,68725651431484),(1184,7584096341),(1190,696328),(1191,696361),(1193,1139548159443697837),(1199,1819524076030214197),(1202,4685950429614880497685),(1206,450567),(1208,9445872500154771898583),(1211,7583735849),(1214,7932987261437885997188),(1219,8892267504412428337297),(1221,47833453879334),(1224,1148555359906676919),(1225,2150170654704944627616123445100548),(1226,563000534983155732),(1227,8389533793),(1228,368681),(1229,8389042226),(1231,8389402677),(1232,8389058613),(1233,8388976681),(1234,67707520536675951590867080),(1235,434217),(1236,990909030103941253),(1238,1126024165952250003),(1241,311992929939422362203222278210),(1242,7583793169),(1244,16912982191),(1245,3221561382),(1247,1024048),(1251,1548336),(1252,450613),(1253,972895731307806868),(1255,436899747228983351),(1257,495452589698629654),(1259,62127104729096),(1260,1117016417612955768),(1261,8892267488468502978696),(1262,572024230469492830),(1263,8389304373),(1266,1892515),(1269,9150553435095270719608),(1276,131951194325124),(1278,122609976647877),(1279,76473708756679523212951740),(1280,67627347927110),(1281,69827377872990),(1284,9335137992517053178016),(1285,463918595072901142),(1287,1013431976379195542),(1290,8855473099851636269140),(1291,572025879736934494),(1292,1966243),(1294,1013428677710028948),(1303,3911007015290383204374),(1304,572019282331623472),(1307,8191183131675536392342),(1309,6510305367),(1311,14228299911),(1312,222655533981702),(1314,69827377872958),(1315,138550679412790),(1317,138553900974141),(1318,138004548583588),(1319,34156065519223753128034359),(1325,1153061709319749822),(1326,1787965339640979460),(1328,1139540462862303411),(1330,65541),(1333,1139528367697477686),(1334,56627600588807),(1335,1148557009174143198),(1337,4161200147),(1338,8523620443),(1339,69825498669141),(1341,391851654649405462),(1343,13221855373),(1345,105015642783906),(1347,1117015317564457080),(1349,572019281996030039),(1350,32039855025576994484535337),(1351,8389115963),(1355,335894),(1356,16912310332),(1359,1117010915222388856),(1360,69827176046639),(1362,1459212464125739078),(1363,1220616),(1366,1148557009375576286),(1368,1148557009375445182),(1369,88859848212345678522023959),(1371,572013782222954537),(1372,9298127387684947132540),(1375,8389361709),(1378,5704589317),(1380,14610393321811267534914),(1384,8523595835),(1385,990910129817288852),(1386,69827176439887),(1387,8523849787),(1389,335892),(1390,3691323399),(1391,22542538678277),(1392,110016861820450415651160108),(1393,990910129816895557),(1397,968378385771675814),(1398,9372080965826292457557),(1399,76170591758970140204089492),(1400,1148557009375469775),(1403,6912925715),(1404,34156065411124715673763846),(1405,1819512527466668073),(1406,8523218991),(1407,981902380337037398),(1409,999917329072046230),(1411,56628540153892),(1412,999917878961684551),(1413,56628540219439),(1414,1153060609002537147),(1415,34156065411124715673804806),(1421,122408425186410819356295234),(1422,119688342092277903713206338),(1423,1004420928631717972),(1424,1121517267924459668),(1426,60480052543575),(1428,1080987069898653895),(1429,68725584339012),(1435,6241755206),(1439,77380661420845722727334094),(1442,563017031214538822),(1447,6510207044),(1449,97927160843884165482463281),(1450,68726724984891),(1451,12027736550504988786756),(1452,56631426293839),(1455,1148557007630540963),(1460,1148557009174143191),(1462,14094196859),(1465,828762947890700311),(1466,1040443),(1467,8389402701),(1469,1139548160853287132),(1470,180241),(1472,124255820685381),(1473,69521204589670402033369222),(1475,62129319985231),(1476,572019281996005438),(1481,972895731307823254),(1485,855785096552300583),(1486,122609976574115),(1487,8389042212),(1488,77380587633858430155210914),(1493,68725987041367),(1496,5839020087),(1498,5704802357),(1499,50583239294995),(1501,990910679573217413),(1503,8523849813),(1505,434198),(1509,1144032512986611838),(1510,69822679760918),(1511,7584096323),(1515,9335137992517187502225),(1516,5192928280801130306443336580513926),(1517,126457864577158),(1518,5839020054),(1521,9445881507353825247377),(1522,3691421716),(1524,548872),(1526,548905),(1527,77078171666487937311948990),(1528,1153061708313141438),(1532,309519165997544756919495245870),(1533,120411020517526),(1535,319495),(1536,163857),(1538,972895731106570390),(1542,8523317303),(1545,101717040758837),(1546,14831853648),(1548,572025879736934455),(1550,999917878962151559),(1551,8523849783),(1552,999917878962176135),(1553,1121518367436087431),(1554,69827377856572),(1555,999917328869752873),(1556,34156065550755547723612215),(1558,572025878663061559),(1560,563017029805056045),(1561,1130525566757953671),(1562,1024062),(1563,572025879736934462),(1568,33853944816841031409844268),(1571,1139543211977179324),(1573,140204713058524),(1575,892973),(1576,1148557009039925468),(1577,68727060791341),(1579,3911007011441152794630),(1580,262474118076966323544475885574),(1581,1315079681783144452),(1583,1747425245675167748),(1586,1237033),(1591,9408852905719624155286),(1593,1139534415213011140),(1597,1013430327178879126),(1598,75264524615086170844102863),(1599,2576128491667288936085707345477676),(1600,69827176546359),(1601,1153060609606779053),(1602,1022438075987951764),(1603,6510329933),(1608,262460819745340580137078677510),(1609,1139547610023649464),(1610,62129789739056),(1615,495452587550908438),(1616,10773132748769539981316),(1620,1148557008704381135),(1622,13503521126143398363185),(1623,9408979015306290307234),(1626,9408956494009484279928),(1628,563003285440184340),(1629,8389492795),(1630,463904850171043881),(1632,62129319632937),(1637,6510190600),(1640,1153061709319626942),(1641,8389484597),(1643,631424986754742959875395158166),(1646,69825498636343),(1647,572019281995948087),(1651,1842020080779714564),(1652,572008833883758630),(1653,47833453936695),(1656,1153061699252314167),(1657,1139534415213011077),(1659,26391030702085),(1663,14905203421280479543300),(1665,68723637919792),(1667,136355616063590),(1673,463922444504588329),(1674,1319612968828518444),(1675,68726725238869),(1678,1153061709118447799),(1680,136349106503689),(1681,90712930852872),(1683,572019281996030000),(1684,3221561380),(1688,1148557009375445175),(1689,1135007721545826428),(1694,1076416940488450089),(1695,9408979015306290380975),(1697,2535563671855448907461402672087084),(1702,9445818464105330507949),(1703,1116971880479072316),(1705,1153061709319610556),(1708,140200551743650),(1714,418881500093194260),(1719,633902377325933420680353079318),(1724,837764099563724943),(1725,8523210793),(1728,2515298598551167463488809194618924),(1735,1080990361252012126),(1736,114906549305385),(1740,1842034377115516977),(1747,633900261816956550506476077216),(1750,1139534964834541732),(1751,9335169515514951745656),(1756,1819524076030214204),(1758,222108462850094),(1759,32989308690452),(1760,3557138452),(1761,119861063303365),(1763,47833252274185),(1770,77380144848951916751347888),(1772,1153061708514320559),(1773,56630687752233),(1781,794701),(1784,56630687858729)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2610896 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa120d1c4850f2d 0xd140a886a31506 0xa3c39f8241095e 0x15043f68217138e) (w 0x1f9c23887ec835b 0x5da0dbc2e90a72 0x4fc58341cb94da 0x1ac52e84e483b3)) (q (w 0x76e08080fb1bd6 0x120a7c14f0009 0x150c00241dd8a8e 0x15044bb87ec83db) (w 0x6b400241f1800a 0x1543f941ad83e2 0x14e43f38161036e 0x6b43cc80050a82))) (q (q (w 0x1f4c41d865480ab 0x193c39f8055093e 0x1f9c0b081b70fe6 0x1e6400285410a72) (w 0x125c2754055835a 0x1fcc10b83dd061a 0x14e43f38161036e 0x1f940d68799000a)) (q (w 0x15142a087ed00aa 0x4a4159871680ab 0x197424f8881056e 0x2bfc1f68da6835b) (w 0x197442485f91412 0x166c2c841b780aa 0xc3c10085c30122 0x15a439f804f07ce)))) (q (q (q (w 0x1f4c0db82b70cba 0x2d42118132836f 0x212400285f915b6 0x19740db849f0a86) (w 0x150c0d680048267 0x4a42a1806e835b 0x1ba099c133035a 0xdc0fd41ad8252)) (q (w 0x22c17b81bb0132 0x6b4048806f130e 0x174c2508b0d0e7e 0x311c027854307ce) (w 0x11bc3e9865d0502 0x2bf201bc5690266 0xdc41a382bd1542 0x17ac1ed81b90d9a))) (q (q (w 0x1be09f814a809f 0x24ba048c5450009 0x291c177409982fa 0x52e01b87ec8267) (w 0x4b20bec38d060d 0x10c184846703be 0xb1408080fb061e 0x14e43f341ad8182)) (q (w 0xd9459b8214836f 0xf7445c88f50866 0x38c3cf871101ba 0x41632e81048373) (w 0x7c63cc803914d5 0x7ee26a84db0741 0x1fac1da82090949 0x200c1c889b30572))))) (q (q (q (q (w 0x2c1ee84eb1b82 0x68c47a41ff8192 0x8665268628842b 0x8c626184c90709) (w 0x8c449e833911bd 0x150c0028323065e 0xf92118c9f90636 0x30c600841907fa)) (q (w 0xe1c40883630752 0x1cc11886e9066e 0xc5c4fc8543000a 0x138c19183110dc6) (w 0x146f887048463 0xc8c4fc85430a6e 0x8fe2a089f88467 0x8c611882330e01))) (q (q (w 0x26a119c3cb0699 0x253c002409b856e 0x1ba4140c9f90a86 0xa9629b89f88547) (w 0xaf6118848b0e25 0xadc15e8b6d0c1d 0xc6c09d803d04d6 0x2b8215ec2a3080a)) (q (w 0xdc423b85ed1862 0x2e406282ad0de6 0xcf41a183d5057a 0x37c449e88110e02) (w 0xa943828543000a 0x1b8c18b89f9016a 0x8c438983230622 0x27e456d81ec818b)))) (q (q (q (w 0x92a062c0c50463 0x5dc1328297173a 0x2b6c54b80b50142 0x1bd449e83390686) (w 0x1c14002840516be 0x1d5c4f285431106 0xc4437189f9018a 0xcbc09d803d0646)) (q (w 0x8fc3e4831b0546 0x316375829f007b 0xe0401c85410f29 0x27e4062837506f6) (w 0xc74226413b8dd6 0x16ec37a4177863e 0x36407f83c3163a 0xf5427484ad02ee))) (q (q (w 0x27e418886e309da 0x1c0405b8c730e26 0x2d421584730276 0x31418f86eb0462) (w 0x72c37a413b807a 0x2b6c38281710172 0x1429b813f02ae 0x27e42a185690a32)) (q (w 0xf418883210dc6 0xcc205cc6eb0276 0x874230413b843a 0x31600d80c482af) (w 0x6720bbc6010815 0x137460e419d8cae 0x8c607a86a28397 0x1bb214fc2610d71)))))) (q (q (q (q (q (w 0x4a408742a38252 0xa9629c8b3e821f 0x310200ac40d0029 0x194c32a42bd8a9a) (w 0x1ee0f0807a8587 0xb2a0f0c53917dd 0x17ac36d42cb8a9a 0xbc62af8b5285a7)) (q (w 0x120e0c1c30381 0x45c00241c38446 0x88e29d8004822f 0x12148c2910009) (w 0x1dc00242298452 0x1d603a800480ef 0x120a6c14d0009 0x66c002428d851a))) (q (q (w 0x5be0b780048337 0x120bac1750009 0x67c002417382e6 0x6060c18180800b) (w 0x1e20cfc183052d 0x60c14c40798306 0x60e0c18c12852f 0x146214cc54f0625)) (q (w 0x14dc38281ed03b2 0xc8401e89f90ad2 0x1124125403d8dd6 0x150401e87030462) (w 0x418f831d13f2 0xdec1c086af0dd2 0x1bac06283750172 0x2e626f8b02807b)))) (q (q (q (w 0xaf2062c99f0079 0x8dc47986f505a6 0x9540e48393003e 0x14b44958c0104a2) (w 0xf44fc8317058e 0x7e01e88b30182 0x7e00f80c50e25 0x2f62062c23f0f91)) (q (w 0x1bd432c864b0b26 0x3fc06c84cd05d2 0xf20e4c9f905c2 0xc220e4c1c9186a) (w 0xa341708adb0136 0x4dc09c885d0516 0x904266844d063e 0x26e00f81c90e06))) (q (q (w 0x2174146813d1279 0x283c19c831d0dd2 0x3fc06c84cd0136 0xf40e487030202) (w 0x2a84023409b803e 0x27e403981ec826f 0xf2c05e409b8136 0x13a416684ed0756)) (q (w 0xf42458311017b 0x74a01ec09b0e26 0xd941c4813980e6 0x75c382833f1be2) (w 0x7c0f6828100e6 0x7e01e870113f2 0x1c0c6ed85370e09 0xf438081ed003e))))) (q (q (q (q (w 0x9c43f0401f93f2 0x10bc0b48274807b 0x72668a8252827b 0x1fc0e180770139) (w 0xb141bc81ac80ef 0x1f2c40b807f8182 0x204c0618022835b 0xbfc2cf81e08387)) (q (w 0x231c025868483a7 0x12440e1423184f2 0x13343e941c38f8e 0x94e2028834847f) (w 0x9563908d2113ad 0xcfc12a427190ce 0x21c0c042d39012 0xbfe362873485ef))) (q (q (w 0x40405f80b70529 0x10ac204831f0082 0x1f1c3a984110d76 0x1fbc4048073067e) (w 0x115424e832f04a6 0x2061f7849d0102 0x207c14ac53f1049 0x1154040856b0ae6)) (q (w 0xb4e16987ee8103 0xadc08281a11049 0x1c84169881f0566 0x127419782530102) (w 0x4160f6808188aa 0xb4e09f8b9f029d 0x38c3d2828d0509 0xb8407d85db01b2)))) (q (q (q (w 0xc4616680b50612 0x2a0c08e82b51af1 0x210c05487a50252 0xc4406a869305b6) (w 0xd460087210106 0x29342ed8c85016a 0x1fbc3a982d30a32 0x127419782530102)) (q (w 0x299201ac455104a 0x1b4406e8ce70786 0x204c25d84b906e2 0x274c30d83870f8e) (w 0xd462888270afe 0x41440f8271074a 0x94c3f78809067e 0xddc22a849d065e))) (q (q (w 0xb740bf87a4806b 0x209414d82e30d56 0x1a0c44280b28107 0xc2410982090106) (w 0xb343e38813137e 0x16040594083904a 0x184423f80828153 0x2a92041c825059a)) (q (w 0xab436886c507a2 0x2ce03580630786 0x15cc2bb84550105 0x20241c380350aba) (w 0x1154082881f0102 0x5cc42b8288806b 0x20e11180348103 0x64409f8dad0529))))))) (q (q (q (q (q (q (w 0x143c0418073042e 0x115401a8537103e 0xf6005803c806b 0x10bc3388039053d) (w 0x35605a82f48107 0x2e4a082c8ed0ff5 0x79c0cb411d9706 0x476202811c832f)) (q (w 0x21b412481730189 0x3604518424990de 0x53c31f42718afe 0xa5615f8dbe8513) (w 0x82c57d8833081d 0x25603a80948537 0x23ea08dc2eb0235 0x3754226429f8776))) (q (q (w 0x16441cb843a856b 0x17dc2b78d530c46 0xb4e1aa8528857f 0xcfc46a84ad1a25) (w 0xad614f82b485b7 0x26a16ec1611271 0x12640098019003a 0x132440a409b8942)) (q (w 0x132c236879285eb 0x54c1998a4c8623 0x376c3d341538aee 0x211c63743139016) (w 0x9ec19c857d01b2 0x132c0b088d505ba 0x64009801e862f 0x22417b4013803a)))) (q (q (q (w 0x7608b84ae8033 0x45e3cd82150f45 0xbde0b980750009 0xb4a0ffc46303fd) (w 0x112c2ee83c500b2 0x137c17e84471322 0x3d42f0845b0bee 0xc6e08b85e10cce)) (q (w 0x22e409a80c903fd 0x7fe3f687af0fa6 0x18140ff813b00fd 0xc6c13a81ff81ce) (w 0x16b213ac5e10cce 0x3de146817301ee 0x7614682d70039 0xa0c0b7859102fd))) (q (q (w 0xa34120801d0356 0x1784333811704ea 0x120c06742759432 0xc6e2cb817e819f) (w 0xc763cb800b0f31 0xc7e00584830d65 0xc8626f82fd0a65 0x1f4a192c11704ea)) (q (w 0x99a067c7af019e 0x1f5c19f88b915ee 0x7ac067800b0f56 0x97407381ff06ce) (w 0x286418d40cf864a 0x36641b841ff851a 0xc6e146863084cf 0xcfc198c1591415))))) (q (q (q (q (w 0x1f5c3e9828301b2 0x97418f82fd10de 0x9040ff832503d6 0x9d408b80cf051a) (w 0x45e0a78004819f 0x9bc07387110051 0xe4c183425d819e 0x19342be85b50ede)) (q (w 0x12b417082e305ce 0x2a459b89b284eb 0x18a4225855d0672 0x24c51782b701b2) (w 0x18b421782750612 0x11cc1ee826f0e22 0x17dc45c845f095a 0x39638e80e4863f))) (q (q (w 0x1f8418f87d30372 0x6120dcc26f0e22 0x2a417886090d86 0x33c44d987eb075e) (w 0x6e430284870cce 0x1f7447a88b908be 0x18b4073825d0fae 0x116c067826f0e22)) (q (w 0x2c3c07d41b98bc2 0x1fdc13787110186 0x1f543fd896d10ee 0x33e0f680cf0372) (w 0x1e9a0dcc2bf0025 0x122c05e425d8636 0x1f8415fc7ab017b 0x1e9c04f881885e3)))) (q (q (q (w 0x27c40281ac813f 0x1fa04fc83b019e 0x2ed4005809f0fd2 0xc0440c409f93be) (w 0x4ba12ec25d063f 0x3ec097c1a512da 0x9bc38882e70186 0x208212ec25d0612)) (q (w 0x16d212ec25d063e 0x11cc061855d001e 0x21ec1d3857d0c4a 0x194c2fb874516d2) (w 0xc940bf87a6864b 0xcce50c82c2864b 0x21dc4b680db0f99 0x30c07d82c90576))) (q (q (w 0xadc192826f0e22 0xccc41040db84ba 0xb0c40b40db81b6 0x4ba06dca1901b6) (w 0x4be06180fb10ee 0x7ac32981ff063a 0x36c3f687e90f5e 0x27e04f80cf0016)) (q (w 0x4942ea80b118dd 0x27a06dc4cb19ae 0xc04142409f85da 0x4a407a80da84bb) (w 0x1f744da871505c2 0x27243cb43018612 0x222a180c2c50602 0xb9c06d80d912da)))))) (q (q (q (q (q (w 0x1f743d587d905c2 0x1e5c61a87150252 0x26d418f87e10636 0x33c04f83010fba) (w 0xc6e10481a481b7 0x29cc0b385b70e5e 0xb842be855d0f2e 0x20645b4862503fe)) (q (w 0x1f643f086530bee 0xadc16687dd0f56 0x1f5c067830101b6 0x96c3e940db813e) (w 0xa0c06c833084b7 0x90418482e104d2 0x1e5a134c33f051a 0x18b41348301864e))) (q (q (w 0x33c12d87d709c6 0x9a604f80db0fa6 0x9a415b817f0601 0x1f5c06d87d304b6) (w 0x33c271862d013e 0x33e2b78012813f 0x240a04fc1ed013d 0xaa4625409b8136)) (q (w 0x9c07d40db95e2 0xc82013c26f0e22 0xc140d3425b8cce 0x1642134c29504a2) (w 0x3bc14185e502de 0xa3400e87b50356 0x5c140401d8482 0x32e2077c01b0022)))) (q (q (q (w 0x392140c483127e 0x3bc39d40e581c6 0x5d60ba821e81df 0x1a8204fc223013d) (w 0xfb40094027804e 0xaa600587e48507 0x132c3298ca90135 0x196457881b88137)) (q (w 0xf4c25984ea8373 0xc0651d8383149e 0x1a84182ca5d1115 0x30d41738562863b) (w 0x58c032431f81c6 0x7de0fb818080cb 0x27a192c57318a1 0x2e0468b4331929e))) (q (q (w 0xf7443e43339656 0x85c3ea88ed056e 0x1f842fb809f0fba 0x181412d43378662) (w 0xcc43cb85e1066e 0x116c5848904866f 0x201404743478faa 0x27c3ee8797066e)) (q (w 0x31941a3408f8662 0x27c3ee8b1f0bc2 0x328219bc62d0662 0x2b7c0c780f90d16) (w 0xb8416e87d6831f 0x2da440c809b0afa 0x23c19880ef0fc2 0x1f7429f8337013e))))) (q (q (q (q (w 0x81a047c331013e 0x23c3e987d90f56 0xcc43ea87dd013e 0x21ec6688044811f) (w 0x23b418682b705c2 0x23c3f082170ca6 0x11604f83310fba 0x112029c05303ed)) (q (w 0xcc43ee8217137e 0x2ac62f4045813e 0x8f40508278811f 0x7de11a824e8137) (w 0x1c4433a8737035d 0x34c417841af84de 0xcc43cb87d5008a 0xcc43168b1f040f))) (q (q (w 0x15f417082dc847b 0x1141788aad1562 0x23a127c331013e 0xae5838adb0056) (w 0xcc43168b1f049d 0xcc43eb87d5047a 0xcc403e87e0811f 0x81c15f84ad008a)) (q (w 0xb6a03ec3310faa 0x1f43eb80450ca2 0xcc404787d3013e 0x1f619887d505e2) (w 0x1f603e85370089 0x1f419880db0fc1 0x23cc457408f808a 0x36e3078473061e)))) (q (q (q (w 0x23c1638d1d0bd2 0x27c022807d0cb2 0x13142cc42078662 0xb3406d41b98372) (w 0x27c32c8d1d0bd2 0x1f410381b90fc2 0x1e5c19880ef008a 0x8c469e40db8662)) (q (w 0xb840a1809b17e2 0x32f445881f71262 0xcc43d587d9046a 0x23c022807d0cb2) (w 0x23e04f80db02c2 0xc5c21f81bd0055 0xcc404787d901de 0x36c022807d0cb2))) (q (q (w 0x15c13d402b813e 0xac3e980e3193e 0x1f432c833102c2 0xae06d809f008a) (w 0xcc401585370fad 0x29403f402b808a 0x15e4e48711085e 0x45c28582570bbd)) (q (w 0x27fc4d985cb170e 0x16d4100855d0726 0x1c442f0857d192a 0x1f622f847307ba) (w 0x19346ac82d712a5 0x12b43c4805f00fa 0xf7447a88b908e6 0x1e8c3cd80a50f3a)))))))) (q (q (q (q (q (q (q (w 0x2864202842f0c5a 0x1f602b802b0bee 0x27fc2ae80a91851 0x117c13a8309056e) (w 0x178445c84ed08e6 0x23e1ee85f70c0a 0x19d434a8a5d0231 0x15f43b788330d42)) (q (w 0xb8417182e70c9a 0x82443086a48137 0xc2418680930cea 0x18c035809b14e6) (w 0x10141ee808f0f12 0x45a047c5f70056 0x7e42ef8ad304b2 0x1694285832303e6))) (q (q (w 0x26cc1d38b59169e 0x11cc22f805f1bd6 0x18b427584ed0f12 0x17dc3888405085e) (w 0x26e40380e70056 0xfe204fc4410da1 0x1a1c164809f0006 0xe23c86b50d06)) (q (w 0x49c27880f313f1 0x3ec1228109016a 0x142c13985df0486 0x15f420285210a4e) (w 0x2c0a04fc2e10c9a 0x2a619c835b1226 0x14641e2841d1079 0x142c30e84a9029e)))) (q (q (q (w 0x11740548521013e 0xf3c00184e91366 0x7f40b3809b07aa 0xb8c173864d0afa) (w 0x1014217862d05c2 0x201c01585f70e22 0x1c4074400381ce 0x1c416f810080e3)) (q (w 0x24c5858a2f01be 0xc5398309061a 0x15c388808f100e 0x39c2f0866700fa) (w 0x1dbc18e400389be 0xb8c173864d0afa 0x1fec3fb85f705c2 0x19d418d409b89be))) (q (q (w 0x26c04fca73061a 0x10143c4806300d6 0x26e26f87fb0fee 0x36e29382731115) (w 0xb9c326857d02ce 0x1fec3fb85f705c2 0x37c57c40e989be 0x24c1868a2f0412)) (q (w 0x26c05480e914e6 0x1fdc26f87fb0056 0x1c4400187f50137 0xe2f0866700fa) (w 0x23d403e848b0f4d 0x1b0c19e8aa480fb 0x1dbc1c988331366 0xb84325857d0b6a))))) (q (q (q (q (w 0x37e256845f0c5a 0x27e0358063013d 0x20cc1d786c31549 0x17a45bb890d1366) (w 0xb8406f86491016 0x1e2403e808f013e 0xf7445c845f095a 0x10bc208862d11ea)) (q (w 0xc388802b080a 0x2c2c6de407d81ce 0xc2418681670e5e 0x2324170857d14e6) (w 0x704306408f94b6 0x9ac15b830f0466 0x9cc0a780fb016a 0x175c2f4857d0a4e))) (q (q (w 0xb8417186490c96 0x24c5478046813f 0x2a404f8369061a 0x2ddc46b83df079e) (w 0x137c02b808f1042 0xac03e88070f46 0x11e07380030e22 0x1fdc3c4806b0609)) (q (w 0x2a406d40578ff6 0x15f448686a100ae 0xb8c324864b0bd2 0x1fdc26f840505c2) (w 0x25b43fd88770056 0x1c443fa809b0ffe 0x26c3ff8c350f36 0x1e6c3fa80030e22)))) (q (q (q (w 0x170410f4003808e 0x10141258991078a 0x286400e802b0bee 0x11e3e1807e803b) (w 0x178412d801d0005 0x2b8a001c4df0006 0x7649b82d3001a 0x155c02bc49b0025)) (q (w 0x7a03ec8ab0f5a 0x4600d8011002e 0xa8a00bc9c90f4d 0x6e16382ef1166) (w 0x19342f482c70131 0x36400d885105c2 0xf1453780170e8e 0x113c202831111be))) (q (q (w 0xac155802b0006 0xcd44fc40178006 0x5c32089cb01da 0x1d1c227846d11be) (w 0x4401584050006 0x2c417c83548007 0xe1118002802f 0xa00dc5f30e5d)) (q (w 0x53455c400383da 0x904012858704ca 0x309a047c0f7051a 0x10143d1809387ba) (w 0x26e4d380028133 0x27e56d8add18ad 0x39c04c80db8006 0x26600187110056)))))) (q (q (q (q (q (w 0x1f440b80db0f4d 0x44388802b0132 0x48c0d5862e8133 0x3fc05a80a901b2) (w 0x1a642858adb184e 0x75c0498821100e 0x904015840500e6 0x316c53640938006)) (q (w 0x1b14334869100ca 0x24f4016832d0d7e 0xf5407f80a90142 0x75c4058adb184e) (w 0x24c03e87cb00e6 0xc01584050822 0x24e04d80990022 0x2f204cc7110179))) (q (q (w 0x24e049800317da 0x27a06dc96d0035 0xc3cd87b30fee 0x2ffc340409f8126) (w 0x3fc4dd8cf70142 0x16643fd821715b6 0x44039826f0f66 0x2d542d8818c81bf)) (q (w 0x1a040d3893d0092 0x23b410180a10152 0x2b6c61380ff022a 0xb3461a89bf1332) (w 0x1fdc20284110c5a 0x1ffc039826f0f66 0x26c04f802b01be 0x126049842f0006)))) (q (q (q (w 0x1cc19180d501f9 0x1d1c06c8003127a 0xac02488df0672 0x12600880a68007) (w 0x2b4a001c4df0005 0x233462c40939b86 0x33dc14e81c503c6 0x23b44dd8d29061a)) (q (w 0x1f8a04dcadb042e 0x3204052409f890a 0x2802053c5530a9e 0x2a62f18589067a) (w 0x217c201857303f5 0x8dc133830e81ab 0x7406c8bc281bf 0x13ac4d983af074e))) (q (q (w 0x137c3e3881309c6 0x209c217881f07ba 0x22e200ec22303da 0x1f1c40980e98722) (w 0x1f7c0f6881f003a 0x11cc242848908f2 0x100c26a80ce803b 0x33e00887ad10be)) (q (w 0x7ec0b585790cf1 0x217c20182250c9e 0x3a2076c0110a72 0x1f643d587dd0912) (w 0x774076809f090a 0x3b204fc01d08e6 0x3408e40cf819e 0x11445908bbb0d26))))) (q (q (q (q (w 0x14e404f800d880a 0xf6204fc473003a 0x65423980110ace 0xa1200ec09f003a) (w 0x4454181bb048e 0x764d3801c813f 0x207a074c4df03a5 0x14e400640ed9172)) (q (w 0x3be01f8282801b 0x13fc17d80cb0549 0x32e32b819d0996 0x4a079cd9109fd) (w 0x32a08bc3e907de 0x3ca065c4530a72 0x15043ee8a15047e 0x33c3f18539085e))) (q (q (w 0x33e229800d0cb6 0x33c1488be50f2d 0x343ea8c930182 0x15041ac40cf86da) (w 0x340678091058e 0xb142a08104801b 0x1e6c07a88d0819f 0x24bc3cd8291125e)) (q (w 0x32606482c5019e 0x2f6c02c81791741 0x111c22585d50bba 0x14e426680f509fe) (w 0x60c008865b08a6 0x324239836d1926 0x13fc63e80ee8193 0x114c32b84cb0196)))) (q (q (q (w 0x24424880c88197 0x3600e8473001a 0x6fc4b882f50025 0x269c0f640c98cba) (w 0x14044338d4e819f 0x1e9407a8c7b1132 0x133406082c5125e 0x207c239801d0ffa)) (q (w 0xb62077c00d019e 0x17e40bb86271906 0x3ce094850510ce 0x177404f819b15d5) (w 0x54062824b00ee 0xabc04480870162 0x4a418482e1024a 0x24bc3d280f50ffa))) (q (q (w 0x1ff407984fb0446 0x26d44128721058a 0x3bc22787df0922 0x1ff426680c1058a) (w 0x33c40f8473003a 0x13f2006c9a7001a 0x4406a4015859e 0x1de57687e2803b)) (q (w 0x17fa044c81303b5 0x17204fc4c30992 0x1b043fe405d8652 0xe2c3ef40c5801a) (w 0x137c03e8602819f 0x3041628c0d104e 0x20ec3ef407d8022 0x28c089407d80fa))))))) (q (q (q (q (q (q (w 0x1f1c006842f0d02 0x3ec080804300d6 0x1ff403e80c1058a 0x14c145407d818a) (w 0x14e058824b0bba 0x1642051c0110375 0x4432040c58022 0x3be0088a8281ab)) (q (w 0x32ba079c0110585 0x4433d41058022 0x46600883028227 0x356208ec01112f9) (w 0x4415341438022 0x35e00880d6829b 0x16ea066c0110199 0x1a4c2ad40118022))) (q (q (w 0x34067872519e6 0x1f616280c100fa 0x3403e89951049 0x322006c2c50182) (w 0x1f6227849f013e 0x30145fd84a9038d 0x14c09240c9880a 0x15d40a140cf81ea)) (q (w 0x36048800c82cf 0x132404f849d0025 0x364d3800c813f 0x5ae3fa82ab0f39) (w 0x6613f80190249 0x117c25d86dd0929 0x2a2c19f861b166e 0x1fbc10e88130f8e)))) (q (q (q (w 0x1fbc41286711012 0x266a092c827001a 0x124c23f82c701be 0x207c09288130f8e) (w 0x161425d8a0281bf 0x209c40f812501be 0x216206fc00d0fde 0xcfc2bf85210b9a)) (q (w 0x209c41286711012 0x49600687ef103e 0x4942f580df0c1d 0x56c4dd40df904e) (w 0xb440924177840a 0xd450e40df81be 0x1fbc33b87a4824b 0x339c2b84179801a))) (q (q (w 0x374080806b0786 0x1f1c0608bc30912 0x23d400687ef1026 0x2e6c4dd4183903e) (w 0x207c1118217052e 0x36406f817905fa 0x14020cac8091786 0x17f408b8795006a)) (q (w 0x4a41578cd704fa 0xbf45e180d909a6 0xcfc12a80df02f2 0x340ca851b0fde) (w 0xd60c187fd103e 0x1fbc01a80210fbd 0xf0c5644021801a 0x37406084b50202))))) (q (q (q (q (w 0x22ac31040359786 0xd441380df8ca2 0x8440987c70076 0x1fbc5e180e30f4a) (w 0x1ff40608603001a 0x16a40a289d8806b 0x43c1148bd713b6 0x1c8402f812907e6)) (q (w 0x1e9440286ad0202 0x127c0608bc301c6 0x8401a865d0076 0x343f788250ce2) (w 0x3704046405f934e 0x30436383090cea 0x18c16388130f8e 0x343f7890f00d6))) (q (q (w 0x9f422b405f80be 0x23cc5f182fd09c2 0x3ec3d280d90252 0x343f780c11086) (w 0x19644878d2107e6 0xd4010805f104e 0x202c5458828801b 0x8629c87f11042)) (q (w 0x374673866f0ae1 0x24201ac38301c2 0x3600680c115b6 0x7a02ac0550fe1) (w 0x277202fc24901e2 0x3862f5848d18fe 0x2d5a08bcce705fd 0xe4425b86c9071e)))) (q (q (q (w 0x23d445d88b912be 0x39c0238bcf07ba 0x1f0c407807e808f 0x20340ba87a8828b) (w 0x1fa023c9c9008e 0x60e0738179917a 0x60c0cac7cf00fd 0x1fa023c04701ce)) (q (w 0x11c0c1c7f70f66 0x236c2c64047934e 0x984405419b840a 0x2f3c073807e8357) (w 0x1fb401c88208373 0x11c00180450372 0x11e0c1899f001a 0x1fc38881750f6d))) (q (q (w 0x294640881a82eb 0x2e4a0c1c5530a9e 0x3f449e80d90672 0x1c9463980b50646) (w 0x5d20dcc073089e 0x2e220ddc18312ee 0x1c241e883d708ca 0x4b2081c10305d6)) (q (w 0x4b6080806300d6 0x148a0bcc1790375 0x1cd2026c521009a 0x5e40ca41bb8686) (w 0x2ce059836482f3 0x5600a82d10281 0x1fc20a0c18302f1 0x4160068003020a)))))) (q (q (q (q (q (w 0x1e6414b82c71071 0x1cc07e80d91342 0x41400185e10446 0x504023800d008a) (w 0x50400187e70182 0x20143cc40fd801a 0x1fc444d82b7125e 0x132082c00d0006)) (q (w 0x9a468182090b5e 0x24ac12885610b9a 0x1fa431682c71262 0x11408282950006) (w 0x11c0828015001a 0xc3d787e9008a 0x30400680fd0282 0x11604181ac802b))) (q (q (w 0x52023cdc717d1 0x1e7200ac0c10312 0x3e408b40838446 0x5600a814481f3) (w 0x16d42db83d104cd 0x33cc08e855a81fb 0xc3f3410598e6 0xc3d44117901a)) (q (w 0x1edc315411d8f32 0x20a400187f08283 0x50429b8014828b 0x1fa022c00d008a) (w 0x20020a0cbed19a6 0x5d20bcc7e50006 0x1140a0804519a6 0x71415c8026808b)))) (q (q (q (w 0x8d40f281e9125e 0x1ec57e4027814e 0xae411c81c880f7 0x9c053812d0d02) (w 0x1ac0318dc101f6 0x2b42096c07b0202 0x10142238c91095a 0x2ed43d787ab0a4a)) (q (w 0x4b418a83190012 0x370406c806300f6 0x29c2f080fb0202 0x260228027001a) (w 0x1b0c33a83c30375 0x22013c6a50d42 0xc40d40098182 0x2403f807b8fd2))) (q (q (w 0xc3e7412d801a 0x34004812d0f5e 0x4b60f887a68013 0x1fe19f887f00fd) (w 0x19a436180630e69 0x163a031c68b0d1e 0x1a6c64886ff0456 0x1494559829503ce)) (q (w 0x4ec5ee8047164a 0xdbc00383191762 0x2419f887f00fe 0x3402280150b56) (w 0x1b32003c0c115b6 0x37ac53a8b1b0c2e 0x3614f820c8013 0x40200ac4a300ad))))) (q (q (q (q (w 0x208a021c0fb0086 0x2baa022c7ed0006 0x301400a404781de 0x1fe0ab80a480af) (w 0x23a2060c1570fd1 0x4ee2c5815d05d6 0x1f5a0a0c02b0fc5 0x520abc7e702d6)) (q (w 0x5c462580c51bb2 0x10520aec7f30ca2 0x28c0f082430b3a 0x27fc4a985730286) (w 0x3b425681d3018a 0x1c28785f709c6 0x5ae214814481db 0x24340868f076d))) (q (q (w 0x3fc05081151332 0x202c047807315b6 0x1f2c0b587a703ae 0x1c3f88145102e) (w 0x37c46438138811f 0x4b425a85a1051a 0x1c21781ab19ba 0x104466e812d03ae)) (q (w 0x5ae003808f085e 0x231457b83c90531 0xd2419f8ceb05ce 0x14dc0d5417181c6) (w 0x23c21787cb02e2 0x34ca0b8c5ab02d6 0x1c120886f049a 0x24f4665813882eb)))) (q (q (q (w 0xcfc0ba828d00e6 0x5c409681d70356 0x20a4047842f0822 0xc0209cc00702d6) (w 0x208404788170f96 0x56432241718272 0x4fc0aa818b1a66 0x1a401a4189800e)) (q (w 0x9ac05a80fb0202 0x23b410b82b70312 0x4b41208175051a 0x20a409c882102e2) (w 0x1f2c047842f02d6 0x11ea01ac007102e 0x22a44758a2f14e6 0x1a617483090592))) (q (q (w 0x1f2c20881450a7a 0x6aa01ac035102e 0x1f2c072408f8446 0x7b4410808f102e) (w 0x38c54b8035085e 0x5cc5b9408f806a 0x2d4012830901f6 0xa340bf8289056e)) (q (w 0xd4217808f025a 0xb407c4025800e 0x37c456d833f01fe 0x6ac012802d80e6) (w 0x10bc047812d03ae 0x1c3e58411006a 0xd60538068804b 0x23e13787110072))))))))) (q (q (q (q (q (q (q (q (w 0x82455286c30349 0xe0c52787eb075e 0x23d41ee88b908be 0x9bc38880e58822) (w 0x3e601c804500f6 0x2c40d28129023d 0x3004225801b0e46 0x133405a8bcb00da)) (q (w 0x1c94679844f0446 0x1ec02280f91002 0x1c440018039011e 0x6e01281ed04de) (w 0xa2412680d1003d 0x1c120828d01ee 0x246de8db880db 0xf7427584430412))) (q (q (w 0x7a047c7a30e22 0x31cc068832f015e 0x1e6c3928cf3089e 0xe408e8405011e) (w 0x7b4036808f800e 0x6e012801b00fe 0x39601c87af01c9 0x3de01c87af00d1)) (q (w 0x26d4009810f0e2d 0x194c19282b707ee 0xeb407b87f31136 0x1fb420880e50fca) (w 0x30401281ed0072 0x2dcc07d40138036 0x31405a816f0612 0xa340bf8289056e)))) (q (q (q (w 0x9400d8013025a 0x29fc4d24013800e 0x2f6c03c818103de 0x92c067805300b2) (w 0x3d4202833513fa 0x1c120804701de 0xad430989ac8037 0x6cc0f7850b0212)) (q (w 0x2c40c08525024e 0x13743a183cd0672 0x126c00a84ed041a 0x56400d8ad308e6) (w 0x101409180ef008e 0x1c07a85690482 0x10844fe8c2081cb 0x344069801f080a))) (q (q (w 0x107c0e540f7800e 0x344069801f002a 0x29c0c940f9800e 0x2a5a084cbed0072) (w 0x2fb4087cadb031e 0x203408fc161000e 0x138c07241098212 0x2b6c05a80250a6e)) (q (w 0x36f408840e58026 0x35ec5f680091332 0x14dc084807f0013 0x1fe01280130006) (w 0x1fc3d480e51019 0xc01285370212 0x39c004407f8026 0x12c1d7899281cb))))) (q (q (q (q (w 0x2b6c54b88b911ea 0x11448281151bd6 0xe403f80e701ca 0x12e0098bed004a) (w 0x9a03fcbed00d1 0x28408a899916ea 0x1cc2088adb01fe 0x1fd4001880117da)) (q (w 0x1fd409d807d0a6e 0x60c03e85371002 0xe400180130096 0x60c03f40e5804a) (w 0x4c01280390006 0x9c15d88ec80ff 0x4543fa87fb0142 0x41456d80ff1af6))) (q (q (w 0x1044047899903ae 0x1fc0038bed00e6 0xc009804b0306 0x1fe07280250072) (w 0x12c03f81b902f1 0x12e00980250072 0x12c06080090025 0xe4025815d00ff)) (q (w 0x1fca047c007004a 0x1fb403f80390066 0x9401c8013011e 0x22940a540338096) (w 0x12c01987e50026 0x1fca03fc0250072 0x1f940a5807f045a 0x12c01280390066)))) (q (q (q (w 0x19404d407f8026 0x85c3d78adb016e 0x1fc09681d70356 0x30401987e50296) (w 0x9401c80130096 0xe7c4104013800e 0x2441b684050a82 0x96009882508a2)) (q (w 0x244019c1ed103d 0x12e06985828073 0x19600380c9153e 0x1fe003854b0b7d) (w 0x165403f80b503b5 0x138c31686651026 0x2443d280390b56 0x940a7806d0e22))) (q (q (w 0x21d203fc0070026 0x2b4a047ca5b02ce 0x27fa04dc61d0a22 0x23c04d8519083a) (w 0x176c6d681fb00ca 0x53c2d584e304d6 0x23e00380910072 0x5c2d281f31349)) (q (w 0x10f405880511652 0x2e42b9802f0286 0x2a7c3a1821912a6 0x137c03280f701f2) (w 0xf0404780d30f92 0x16ac271814f080a 0xe403f88270bee 0x1c0098091004a)))))) (q (q (q (q (q (w 0xb4c02889a4802f 0x2a7c1fa80b919ae 0x2b4c278837714fe 0x7f404880130126) (w 0xbe26f81430c9a 0x1f2400280750e41 0x344069825f136a 0x36bc2e581f3005e)) (q (w 0x137c0a185a30c9a 0x5c15b82d7018a 0xe42d584e3029e 0x4c03f88270bee) (w 0x88c00380250122 0x1f2419780ae800b 0x33cc2278c7301a2 0x24400287fd0e4a))) (q (q (w 0x1c01284050026 0x1c0ec826c800b 0x2c1c530806e802f 0x1654003801701f2) (w 0x209c2b4826f033e 0x9429b88090022 0x5e00380050026 0x6040958221012d)) (q (w 0x33c0298bdb00f2 0x2a1c042820d0e86 0x3bc21584a3002a 0x5544f5801b008e) (w 0x14202826b0246 0x904012853709c6 0x1c00980170f4a 0x5430f800c805f)))) (q (q (q (w 0x6c023842b03de 0x2d4091802f018a 0x5c3d282410202 0x9420285690a6e) (w 0x4c271800500e6 0x22a43d2400d800e 0x85c367880903ae 0x9aa00ac007103e)) (q (w 0x1e9412086d3030e 0x202456d80b51982 0x348c1364017800e 0x3a4062402f800e) (w 0x67c56d80b5005e 0x54413801703ae 0x138c006881f042e 0x140098073004a))) (q (q (w 0x2294413400d800e 0x1f402487a5103e 0x4c00687fd020a 0x2c82006c005004a) (w 0x2a5c05a80d900ae 0x114420280730202 0x160028025001a 0x2022006ca8b0065)) (q (w 0x3600680158446 0x9340628857146d 0x904146817f0252 0x337c39084ad0f4a) (w 0x207c40485bd0c36 0x1ff4111800703da 0x209400287ef001a 0x152c213400d8026))))) (q (q (q (q (w 0x1e542d180c4802f 0x1764203826b1b5a 0x1c2fb80170bba 0x1e94146805e802f) (w 0x2d406880d31086 0x7b440f814f002e 0x1fbc2718459000e 0x344138825000a)) (q (w 0xcfc6b740178026 0x1e9469f80e31012 0xc9406281ff196a 0x127c44d86531896) (w 0x3441380170ffa 0x4c41280050fde 0x1b2c564400d800e 0x5e3e38813096a))) (q (q (w 0x37c3d28ddb1a0d 0x3b2012c017104e 0x209c09888090a96 0x1fbc012881f002e) (w 0x340098825000a 0x166c47785c2802f 0x17e41318dc307ce 0x2dec08982b70baa)) (q (w 0x127c2b4865d188e 0x4c41280170ffa 0x7344764025800e 0x15fc25c85b704e2) (w 0x1f1c0eb88090c36 0xbe00383b3042e 0x57c07d82df061d 0x1e9407181771376)))) (q (q (q (w 0x1fbc3e38813005e 0x9440f8217000a 0x209a017c013001a 0x9440f802f045a) (w 0x209400680170ffa 0x4e048800d8026 0x18b401085410019 0x5e006836d000a)) (q (w 0x154189828f02e9 0x4c0068539000a 0x5c4144021800e 0x97c16a40178042) (w 0x8600382b11232 0x376c3d1828f0cf9 0x1c25a80730c36 0x9629c84b51b1e))) (q (q (w 0xcac1b982f301ad 0x1e6c120828f049a 0x150401287f51bb6 0x1402a85390026) (w 0x1c00b800d0042 0x966ed80908027 0x1e8a017c9051045 0x24401781190262)) (q (w 0x4c19f8541004a 0x340028055002e 0x943cd402f800e 0x8401788010232) (w 0x1402a80170026 0x242010c007001a 0x4643ce80e3152e 0x5c0098021101a))))))) (q (q (q (q (q (q (w 0x14006853900aa 0x9bc04c4005800e 0x13c5478136801b 0x1c44174830d04ee) (w 0x29c00285eb04de 0x91406882648027 0x863888068802f 0x142f58ad50025)) (q (w 0x960f687fa8027 0x3400240138026 0x4e0098179001b 0x1fd2017c9970009) (w 0x140178c190446 0x265c0bc402f8026 0x4e0028013005e 0x960028c2d0049))) (q (q (w 0x1fec29b83270fe9 0x960098025001a 0x1fdc1378711063d 0x9400680050026) (w 0x4a404a801e801b 0x1c8c34b863314fe 0x1014001844f04a6 0x23cc38b4003800e)) (q (w 0x2afc23980030fe6 0x3002001c1bd0422 0x1aa410d8b7d0a12 0xb8c00180ab0d42) (w 0xc2410081df05d2 0x181416689bf1532 0xe002826f0e22 0xc022880f00d1)))) (q (q (q (w 0xe006826f0e22 0x65a009c0070095 0x9ec2a7823b0682 0x32045e68a7b04ee) (w 0x38c2f583eb05d2 0x313c370822e804b 0xd3c4b68071097e 0xb344df80b701fe)) (q (w 0x38c13787111086 0x1401284e3064e 0x612001c00d0006 0x18141668a9901b6) (w 0xc002826f0e22 0x265c006c0330007 0x9600180050ffa 0x17ac640857f0029))) (q (q (w 0x2a7c3a34015800a 0x4c00a802f904e 0xc3f78025089e 0x1c00b400d801a) (w 0x158408681ce802b 0x1a940a3821318a6 0x210c05f8a410d1e 0xcfc4c58165059a)) (q (w 0x9bc38888090e3a 0x7b41f1881f1026 0x1c00680050006 0x13e418540038446) (w 0x9cc08b8a45151e 0x3fc0c7816102b6 0x1c444d1807315b6 0x1429b800704de))))) (q (q (q (q (w 0x3460f8044801b 0xc002853f000a 0x1b52006c0031222 0x47c00140178abe) (w 0x122c29b86c0804b 0x340128809000a 0x1460f802e804b 0x943fe844f0026)) (q (w 0xa006c00d0fde 0x12001c00d1222 0xc3cd8711017a 0x124c62782bc801b) (w 0x9656b88a7184a 0x140a017c1ed0f45 0x229c23984cd0252 0x18140998661148e))) (q (q (w 0xbc2d580338c5a 0x140068799089e 0x9201cc003023a 0x18144df8a471542) (w 0x9600285ab0bd6 0x2b5c453847f0745 0x18144df8a470412 0xecc00b879f0e22)) (q (w 0x5e00280250f46 0x2d1423f85b30165 0x69c2f782c11976 0x1e7c388833f15ee) (w 0x26fc1048213186a 0x7b43d184110106 0xc01c8005002e 0x309424982bc802f)))) (q (q (q (w 0x80c56b8025914e 0x18144df8a470416 0xcc08e80050b56 0x1408e8799089e) (w 0x3600b800d0006 0x104429b802d0f39 0x14fc3d140338e22 0x5c00180330073)) (q (w 0xa1a006c005001a 0x5400f81731236 0x2d4120824d029e 0x5e003828d0512) (w 0x2ffc1a180631941 0x2f408a81570d02 0x1cc56d80ff0142 0x14208800717da))) (q (q (w 0xc006801703ae 0x5b467f4033800e 0x12fc08a8a410406 0xb406e8a4b061e) (w 0x181456d806101fe 0xcc0038bed00e6 0x5c0eb80050822 0x360038003001a)) (q (w 0x954040814d05ed 0x1f2419f81ed103e 0x5fc00a824d0fde 0x9040a7828d00da) (w 0xc3d281d71012 0x16a200ac007001a 0x15b41138d4d056a 0x9040eb8181008e)))))) (q (q (q (q (q (w 0x144c2e14033800e 0x884023826b03f2 0xf3401981a91372 0x1a0406c804109da) (w 0x2a5c39080b5016e 0x122c1598101022a 0x18143168663059a 0x5403982410f8e)) (q (w 0x1fbc15587fd080a 0x1400680030f4a 0x6c5694033800e 0x3540c088dd0352) (w 0x6c405c805906aa 0x1430280f505fa 0x1e94155824103ae 0x209c0038003001a))) (q (q (w 0x1fbc00a881f0066 0xc84413401b801a 0x16ac10b86671a4e 0x5400286050036) (w 0xaac3fe81d71012 0x3400187a50fde 0x2eac546401b800e 0x10dc40987c716ee)) (q (w 0x3400d8015000a 0xabc08387948037 0x28c4ec81290242 0x26a403c403381de) (w 0x22c04e827d082a 0x9ac01881d5010e 0x261c0198151044e 0x343d28241024a)))) (q (q (q (w 0x1c09483f30006 0x1c8407f80d9154e 0x5403980050342 0xe006801b0ffa) (w 0x14001853f103d 0x7a001c00d002a 0xfc04f8c230a2a 0x2d45fd8aee801b)) (q (w 0x1cc54b810101b2 0x114404884050c0a 0x4c00680050006 0xa006c00308a2) (w 0x150400140138122 0x4c0b08901002b 0x14e400687e70f32 0x2a5c009400d8006))) (q (q (w 0xe2006c00d01c6 0x14009800d002a 0xa3c039867c800b 0x5c001800d800e) (w 0x29c0144003800a 0x4e40d8028800b 0x3a00ac0030345 0x13a427684b70186)) (q (w 0x1e5c3cf811d002a 0xac66e87e2801f 0x273c3a48076802f 0x601580170002) (w 0x1e7c3d48965111d 0x601580010f2e 0xac3f187d900cd 0x2b5465640178006))))) (q (q (q (q (w 0xa6c150829302c2 0x29c454830915f6 0x6bc00986fd05d2 0x1c4400b8add158a) (w 0x40f685ab0056 0xc000800f0006 0xac0028012801f 0x11a2002c003002e)) (q (w 0x1e7c00a84e9096e 0x1e5c3d1811d026a 0x1c44000800f000a 0xb3414040018006) (w 0x209400887ee800b 0x1c00187df043a 0x2244138005001f 0x30c40f80030fbe))) (q (q (w 0x1c443d280030fbe 0xc3ef89410002 0x162a080018002 0x2008c0030675) (w 0x58408740138122 0x1e8c29c88070026 0x1c00287110002 0x5660a801c800b)) (q (w 0x137c0e58c330549 0x6e10e8054802f 0x4e0028cc10025 0x24445280151019) (w 0xf7449a880b0036 0x14e400180130fae 0x600285ab0002 0xc00082150009)))) (q (q (q (w 0x16003826a8003 0x522009c0070481 0x1c16b4015800e 0x7600385868037) (w 0x312014c0070689 0x1c0fa4031800e 0xe60038ca08067 0x75a01fc00701e5)) (q (w 0x1c2d64041800e 0x12e003828e8093 0x53a027c0070595 0x1c1464051800e) (w 0x15e003817e80a7 0x63a02cc0070511 0x359420b4007800e 0xebc2e78007094e))) (q (q (w 0x2adc4568ce904f6 0x1c4417481ed02c2 0x1f5401588010fee 0x1fec21780030002) (w 0x43ea82a90002 0x14dc3fa40078006 0x1e00087fb000e 0x1f5402fc94f0121)) (q (w 0x400387fd0006 0x18602d87d4800f 0xd2031c94f0fbd 0x19621780358e22) (w 0x19e001894f0281 0x194033800f104d 0x7b460f800f8a82 0xc176814080cf)))))))) (q (q (q (q (q (q (w 0x18c03381ed001e 0x3e001854103da 0x7aa01bc169006d 0xac1078037183e) (w 0x1e00780070006 0x1fba01bc05b0d3d 0xc04887df00b6 0xc4a687d280c7)) (q (w 0x376c01b406780e6 0x3c003806300ce 0x203c01040078006 0x17c40f400f800e) (w 0x1f74217800f008a 0x1f72007c003000e 0x3c3f6800300b6 0x3e0178007800e))) (q (q (w 0x1e00780070021 0x1a4415681630071 0x4606380bb001f 0x662010c0610fc9) (w 0x2092017cd4317f2 0xf44017403786da 0x31c02e841b1656 0x6dc3f7402f8652)) (q (w 0xd409e803c8073 0xd603280010006 0x1f7c01d8bbf03d5 0xd60328003006a) (w 0x306402a403b8122 0x1f5a01cc5e10072 0x14e401c8ddb00b6 0x1c001803b006a)))) (q (q (q (w 0x5043ef403580ca 0xee0bc87fc8073 0xae3f7802b0fe5 0x1c388807b025d) (w 0xf600180350072 0xfc01b84910045 0x204c00380010e22 0xd401c80c3104e)) (q (w 0x401d803d0006 0x16c01c4023806a 0x8e0118003006a 0x14fc3ff40378122) (w 0x8c00385ab019a 0xd440084df0006 0x7a01dc0370002 0x50c26c84ab02a6))) (q (q (w 0x5e01f80170a2a 0xd40038cc11019 0xd601180370a72 0x114c29c8003002d) (w 0x1c2d5819d0cae 0xec26084cb0196 0x8200bc0350046 0x5e00b80010006)) (q (w 0x401f853f06d9 0x8c01b8017006a 0x15643664017800e 0x13428583330a32) (w 0x1adc486855d011a 0x30dc08d8a17015a 0x1443cf87110bd6 0x1e5c003857f0216))))) (q (q (q (q (w 0xc1a010c003002e 0x11f41ae80fd0ede 0xffc5db8419091e 0x10c080806b0d02) (w 0x8408180c301f6 0x1e7c388857f0216 0x4740018797000e 0x404887a5085e)) (q (w 0x600b8083002e 0x42c518802f009d 0x15fc03981910336 0x2003c5eb042e) (w 0x5c0018797129e 0x1e5c1cd87988003 0x600b80030002 0x182c2af8c7f1405))) (q (q (w 0x3ec06c825c802f 0x2d402b82b70026 0x86000805300b2 0x10bc05280090fa9) (w 0x840e887e304de 0x42a004c0010006 0x9c362818d0a3e 0x35ec4cc800f027e)) (q (w 0x2d405f80b7000a 0x294009807315b6 0x1f8c3d5826f085e 0x1043eb802103a2) (w 0x62002c0030002 0x11c38a80330252 0xb8411f82b301ea 0xadc00d80310612)))) (q (q (q (w 0x840098009000a 0x1f740008041085e 0x5f2002c0030fc2 0x42c2dc8a3110c6) (w 0x8410b88ed1af6 0x1401c80098afe 0x402080030fae 0x2d407a801c800b)) (q (w 0x84002804b15b6 0xb3401240058002 0xe456b8d7b1346 0x14fc0018021000a) (w 0x82002c0050042 0x160008005001a 0x2a40da801106e1 0x36010807315b6))) (q (q (w 0x16010894f0009 0x3e536873715b5 0xcc0c08003147d 0x1fb2008c01d0092) (w 0x29dc00640138a82 0x1043f387af014a 0xc3e9802b04de 0x52c1bf80050002)) (q (w 0x36002800303d6 0x1a943468015001d 0x344d18ad70d42 0x1f4c0158d7b158a) (w 0x1f9c3d780a50006 0x413780050082 0x104008400d8042 0x3e000804b0042)))))) (q (q (q (w 0x3600280130019 0x1043eb87ab0059 0x84000800d0006 0x22006c00d00b6) (w 0x1ebc3f3802b000e 0x9bc00187d3014a 0x3400280010082 0x5ec00440058042)) (q (w 0x1eac3eb8039001a 0x402080030fb2 0x38400b4003800a 0xc3417582e5121a) (w 0x87410b857f0bd6 0x2c40488130f8e 0x402080050006 0x2c0e18021001a))) (w 0x340028003043a 0x7 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,182),(1,248),(6,112),(7,2039958),(15,9798992004),(16,40),(20,136901815623813),(1251,1548336)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2610896 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (w 0x3ac00f89c70051 0x8410b800f01e2 0x680010006 0x0) (w 0x0 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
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
  intro h12 h14 h15 h28 h32 h36 h44 h58 h59 h64 h76 h78 h79 h96 h100 h114 h116 h122 h123 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u32 (R u14 (R u12 Z789 12) 14) 32)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u52 := (R u116 Z2647 116)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2610896 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4140,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1182,(R u57 Z2076 57),(R u121 Z3150 121)⟩,⟨Z286,Z1384,Z2340,Z3427⟩,⟨(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140),(R Z1601 u96 96),Z2483,Z3854⟩,⟨Z985,(R u101 Z1898 101),Z2812,Z4040⟩⟩,⟨⟨⟨Z35,Z4163,Z35,Z35⟩,Z1218,Z2158,Z3204⟩,⟨(R u1 Z408 1),(R u21 Z1456 21),Z2369,Z3521⟩,⟨(R u79 Z773 79),(R u101 (R u65 Z1704 65) 101),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3915⟩,⟨(R u21 Z1044 21),(R u101 Z1939 101),Z2851,Z4060⟩⟩,⟨⟨Z88,(R u121 Z1265 121),Z2211,Z3251⟩,⟨(R u14 (R u12 Z471 12) 14),(R u14 Z1510 14),(R Z2408 u15 15),Z3635⟩,⟨Z894,(R u36 Z1774 36),(R u116 (R u114 Z2684 114) 116),Z3999⟩,⟨(R u21 Z1078 21),(R u101 Z1988 101),(R u116 Z2903 116),Z4094⟩⟩,⟨⟨(R u12 Z149 12),Z1328,(R u37 Z2284 37),(R Z3312 u96 96)⟩,⟨(R u12 Z521 12),Z1553,(R u79 Z2428 79),Z3754⟩,⟨Z945,(R (R (R u36 Z1840 36) u44 44) u164 164),Z2768,Z4020⟩,⟨(R u21 Z1133 21),(R u36 Z2030 36),Z3052,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4151,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u32 Z1191 32),(R u121 Z2100 121),Z3178⟩,⟨(R u79 Z334 79),(R Z1392 u123 123),(R u14 Z2344 14),Z3447⟩,⟨(R (R Z669 u69 69) u78 78),(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160),Z2487,Z3899⟩,⟨Z1001,(R u37 Z1906 37),Z2823,Z4045⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4167,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1227,(R Z2167 u122 122),(R Z3209 u122 122)⟩,⟨(R u65 Z437 65),(R u85 Z1481 85),(R Z2379 u78 78),Z3545⟩,⟨(R u79 Z812 79),(R u36 Z1727 36),(R (R Z2620 u59 59) u179 179),Z3983⟩,⟨(R u85 Z1060 85),(R u37 Z1959 37),Z2858,Z4064⟩⟩,⟨⟨(R u1 Z102 1),(R u121 Z1277 121),(R Z2220 u123 123),(R Z3260 u123 123)⟩,⟨(R u12 Z475 12),(R u32 (R u14 Z1514 14) 32),Z2413,Z3649⟩,⟨(R Z908 u50 50),Z1791,(R u116 (R Z2698 u100 100) 116),Z4006⟩,⟨(R u21 Z1083 21),(R u101 Z1998 101),(R u57 Z2925 57),Z4098⟩⟩,⟨⟨(R u12 Z155 12),(R Z1338 u122 122),(R u101 Z2307 101),Z3317⟩,⟨(R Z538 u15 15),(R u32 Z1560 32),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3769⟩,⟨Z957,(R u37 Z1873 37),(R u114 Z2790 114),Z4025⟩,⟨(R u21 Z1143 21),Z2046,Z3105,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4155,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u32 Z1196 32),Z2117,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z372,Z1429,(R u14 Z2348 14),Z3496⟩,⟨(R (R (R u14 Z693 14) u16 16) u142 142),Z1659,(R u116 (R u114 Z2579 114) 116),Z3904⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1911 37),Z2832,Z4049⟩⟩,⟨⟨(R u65 Z62 65),(R Z1234 u96 96),Z2181,Z3226⟩,⟨(R u65 Z447 65),(R u85 Z1490 85),Z2385,Z3557⟩,⟨(R u21 (R u1 Z842 1) 21),Z1756,Z2632,Z3989⟩,⟨(R u85 Z1065 85),(R u37 Z1970 37),Z2869,Z4084⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2252,Z3292⟩,⟨Z495,(R u14 Z1519 14),(R u79 Z2417 79),Z3665⟩,⟨(R u114 Z927 114),Z1811,(R u37 (R u21 Z2719 21) 37),Z4010⟩,⟨(R u85 Z1104 85),(R u36 Z2017 36),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4102⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),Z1352,Z2325,Z3322⟩,⟨(R u79 Z555 79),(R Z1579 u15 15),Z2472,Z3816⟩,⟨Z968,(R u37 (R Z1888 u5 5) 37),Z2794,Z4030⟩,⟨(R u85 Z1157 85),Z2053,(R u57 Z3117 57),Z4131⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4159,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u32 Z1202 32),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3193⟩,⟨Z403,(R (R Z1446 u76 76) u96 96),Z2358,Z3505⟩,⟨(R u79 Z752 79),(R u37 (R u1 Z1678 1) 37),(R (R u114 Z2592 114) u122 122),Z3909⟩,⟨Z1023,(R u101 Z1934 101),Z2841,Z4055⟩⟩,⟨⟨(R u65 Z69 65),(R u57 Z1245 57),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u12 Z462 12),(R u32 Z1501 32),Z2394,Z3610⟩,⟨(R u85 (R u65 Z868 65) 85),Z1765,(R u116 (R u114 Z2675 114) 116),Z3995⟩,⟨(R u85 Z1073 85),(R Z1983 u167 167),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4090⟩⟩,⟨⟨(R u65 Z129 65),Z1317,(R (R Z2274 u76 76) u100 100),Z3298⟩,⟨Z512,(R (R Z1547 u78 78) u96 96),(R u79 Z2424 79),Z3689⟩,⟨Z936,(R u36 Z1822 36),(R u101 (R u85 Z2745 85) 101),Z4015⟩,⟨(R u85 Z1112 85),Z2025,(R u121 Z2942 121),Z4118⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u14 Z2333 14),Z3327⟩,⟨(R u12 Z567 12),(R u79 Z1596 79),Z2477,Z3821⟩,⟨Z979,(R u101 Z1892 101),Z2799,Z4034⟩,⟨(R u85 Z1168 85),Z2064,(R u121 Z3137 121),Z4136⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4148,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u32 Z1187 32),(R u57 Z2080 57),Z3155⟩,⟨Z289,(R Z1389 u123 123),Z2341,Z3428⟩,⟨Z618,(R u32 Z1608 32),Z2484,Z3866⟩,⟨Z989,(R u101 Z1901 101),Z2813,Z4041⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4164,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1220,Z2161,(R Z3205 u122 122)⟩,⟨(R u1 Z417 1),(R u21 Z1458 21),Z2372,Z3522⟩,⟨(R u79 Z774 79),Z1712,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3917⟩,⟨(R u21 Z1046 21),(R u101 Z1941 101),Z2852,Z4061⟩⟩,⟨⟨(R u1 Z90 1),(R u121 Z1268 121),Z2214,Z3257⟩,⟨(R u14 (R u12 Z472 12) 14),(R u32 Z1511 32),Z2409,Z3639⟩,⟨Z897,(R u36 Z1775 36),(R u116 (R u114 Z2686 114) 116),Z4000⟩,⟨(R u21 Z1080 21),(R u101 Z1995 101),Z2909,Z4095⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),Z1331,(R u37 Z2287 37),(R Z3313 u96 96)⟩,⟨(R u12 Z522 12),(R u32 Z1554 32),Z2435,Z3756⟩,⟨Z946,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z2769,Z4021⟩,⟨(R u21 Z1140 21),Z2031,(R u116 Z3095 116),Z4123⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4152,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u32 Z1193 32),(R u121 Z2102 121),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z335 79),(R Z1393 u123 123),(R u14 Z2345 14),Z3488⟩,⟨(R u14 Z688 14),(R (R (R u32 (R Z1630 u16 16) 32) u64 64) u160 160),Z2488,Z3900⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1907 37),Z2824,Z4046⟩⟩,⟨⟨(R u1 Z43 1),(R Z1230 u96 96),(R Z2168 u122 122),(R Z3210 u122 122)⟩,⟨(R u65 Z440 65),(R u85 Z1482 85),(R Z2380 u78 78),Z3546⟩,⟨(R (R (R Z829 u76 76) u78 78) u96 96),Z1730,(R u116 Z2626 116),Z3984⟩,⟨(R u85 Z1061 85),(R u37 Z1960 37),Z2859,Z4081⟩⟩,⟨⟨(R u1 Z103 1),Z1282,(R Z2221 u123 123),(R Z3262 u123 123)⟩,⟨(R u14 Z477 14),(R u32 Z1515 32),Z2414,Z3651⟩,⟨Z920,Z1808,Z2700,Z4007⟩,⟨(R u21 Z1084 21),(R u101 Z2000 101),(R u57 Z2926 57),Z4099⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R Z1339 u122 122),(R u101 Z2310 101),Z3318⟩,⟨(R u79 Z550 79),(R u32 Z1562 32),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3774⟩,⟨Z959,(R u37 Z1874 37),(R u114 Z2791 114),Z4027⟩,⟨(R u21 Z1144 21),Z2047,(R u57 Z3106 57),Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4156,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u32 Z1197 32),Z2135,Z3187⟩,⟨(R (R Z379 u16 16) u136 136),Z1435,(R u14 Z2349 14),Z3500⟩,⟨(R (R (R u14 Z694 14) u16 16) u142 142),(R u37 (R u1 Z1666 1) 37),(R u116 (R u114 Z2580 114) 116),Z3905⟩,⟨(R u116 Z1019 116),(R u37 Z1913 37),Z2837,Z4051⟩⟩,⟨⟨(R u65 Z63 65),Z1235,Z2188,Z3227⟩,⟨Z455,(R u85 Z1493 85),Z2387,Z3559⟩,⟨(R u21 (R u1 Z847 1) 21),(R u114 Z1757 114),Z2639,Z3990⟩,⟨(R u85 Z1066 85),(R u37 Z1971 37),Z2875,Z4085⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2255,Z3293⟩,⟨Z505,(R u14 Z1520 14),(R u79 Z2418 79),Z3666⟩,⟨(R u114 Z928 114),(R Z1813 u100 100),(R u37 (R u21 Z2720 21) 37),Z4012⟩,⟨(R u85 Z1107 85),Z2019,(R u121 Z2939 121),Z4114⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),Z1358,Z2329,Z3323⟩,⟨(R u79 Z556 79),(R u79 Z1591 79),Z2473,Z3817⟩,⟨Z970,(R u101 Z1889 101),(R u114 Z2796 114),Z4031⟩,⟨(R u85 Z1159 85),Z2057,(R u57 Z3118 57),Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4160,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1205,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3194⟩,⟨Z404,Z1447,Z2361,Z3506⟩,⟨(R u79 Z756 79),(R u101 (R u65 Z1692 65) 101),Z2594,Z3912⟩,⟨(R u116 Z1024 116),(R u101 Z1936 101),Z2842,Z4056⟩⟩,⟨⟨(R u65 Z70 65),(R u57 Z1248 57),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u12 Z463 12),(R u32 (R u14 Z1503 14) 32),Z2399,Z3612⟩,⟨(R u85 (R u65 Z873 65) 85),(R u36 Z1770 36),(R u116 (R u114 Z2677 114) 116),Z3996⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1985 101),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4091⟩⟩,⟨⟨(R u65 Z130 65),Z1322,(R (R Z2275 u76 76) u100 100),Z3302⟩,⟨(R u12 Z515 12),(R (R Z1549 u78 78) u96 96),Z2425,Z3694⟩,⟨Z941,(R u36 Z1825 36),(R u101 (R u85 Z2746 85) 101),Z4016⟩,⟨Z1129,Z2026,(R u121 Z2943 121),Z4119⟩⟩,⟨⟨Z247,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2335,Z3328⟩,⟨(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140),Z1597,Z2478,Z3823⟩,⟨Z980,(R u101 Z1894 101),Z2803,Z4036⟩,⟨(R u85 Z1170 85),(R u57 Z2067 57),(R u121 Z3138 121),Z4137⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4149,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1189,(R u121 Z2093 121),Z3158⟩,⟨(R (R Z298 u69 69) u78 78),(R Z1390 u123 123),(R u14 Z2342 14),Z3445⟩,⟨(R (R Z644 u5 5) u15 15),(R (R u32 (R (R Z1627 u16 16) u28 28) 32) u160 160),Z2485,Z3868⟩,⟨Z990,(R u101 (R Z1904 u69 69) 101),Z2814,Z4043⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4165,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1221,(R Z2164 u122 122),(R Z3206 u122 122)⟩,⟨(R u1 Z421 1),(R u21 Z1461 21),Z2376,Z3524⟩,⟨(R u79 Z775 79),(R u36 Z1723 36),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3981⟩,⟨(R u21 Z1057 21),Z1957,Z2855,Z4062⟩⟩,⟨⟨(R u1 Z91 1),(R u121 Z1271 121),(R Z2217 u123 123),(R Z3258 u123 123)⟩,⟨(R u12 Z473 12),(R u32 (R u14 Z1512 14) 32),Z2411,Z3641⟩,⟨(R Z906 u50 50),Z1782,(R u116 (R u114 Z2688 114) 116),Z4003⟩,⟨(R u21 Z1081 21),(R u101 Z1996 101),(R u57 Z2923 57),Z4096⟩⟩,⟨⟨(R u36 Z151 36),(R Z1336 u122 122),(R u37 Z2290 37),(R Z3315 u96 96)⟩,⟨Z528,(R u32 Z1557 32),Z2437,Z3757⟩,⟨Z954,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R Z2776 u50 50),Z4023⟩,⟨(R u21 Z1141 21),Z2035,(R u116 Z3096 116),Z4124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4153,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1194,(R u121 Z2106 121),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z353,Z1422,Z2346,Z3491⟩,⟨(R u14 Z689 14),(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),(R Z2511 u50 50),Z3901⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1908 37),Z2829,Z4047⟩⟩,⟨⟨(R u1 Z44 1),(R Z1232 u96 96),(R Z2169 u122 122),Z3211⟩,⟨(R u65 Z441 65),(R u85 Z1487 85),Z2382,Z3547⟩,⟨Z830,(R Z1737 u50 50),(R u116 Z2627 116),Z3985⟩,⟨(R u85 Z1062 85),(R u37 Z1961 37),Z2862,Z4082⟩⟩,⟨⟨(R u1 Z104 1),Z1288,(R Z2222 u123 123),(R Z3263 u123 123)⟩,⟨(R u14 Z478 14),(R u32 (R u14 Z1516 14) 32),(R u79 Z2415 79),Z3661⟩,⟨Z923,Z1809,(R u37 (R u21 Z2710 21) 37),Z4008⟩,⟨(R u21 Z1085 21),Z2011,(R u57 Z2927 57),Z4100⟩⟩,⟨⟨(R u36 Z157 36),(R Z1340 u122 122),(R u101 Z2316 101),Z3319⟩,⟨(R u79 Z551 79),Z1566,(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3810⟩,⟨Z962,(R u37 Z1875 37),(R u114 Z2792 114),Z4028⟩,⟨(R Z1154 u151 151),Z2051,(R u57 Z3111 57),Z4129⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4157,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u32 Z1199 32),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3188⟩,⟨Z400,(R (R Z1441 u76 76) u96 96),Z2350,Z3501⟩,⟨(R (R (R u14 Z695 14) u16 16) u142 142),(R u37 (R u1 Z1672 1) 37),(R u116 (R u114 Z2583 114) 116),Z3907⟩,⟨Z1020,(R u101 Z1932 101),Z2838,Z4052⟩⟩,⟨⟨(R u65 Z66 65),(R u57 Z1239 57),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3231⟩,⟨Z459,Z1496,Z2388,Z3560⟩,⟨(R u21 (R u1 Z849 1) 21),(R u114 Z1758 114),(R Z2646 u123 123),Z3991⟩,⟨(R u85 Z1068 85),(R u37 Z1972 37),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4086⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2261,Z3295⟩,⟨(R (R Z506 u76 76) u78 78),Z1533,Z2420,Z3668⟩,⟨(R u114 Z929 114),(R Z1814 u100 100),(R u101 (R u85 Z2736 85) 101),Z4013⟩,⟨(R u85 Z1110 85),(R u36 Z2022 36),(R u121 Z2940 121),Z4115⟩⟩,⟨⟨Z173,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2330,Z3325⟩,⟨(R u79 Z557 79),Z1592,Z2475,Z3818⟩,⟨Z971,(R u101 Z1890 101),(R u114 Z2797 114),Z4032⟩,⟨(R u85 Z1166 85),(R Z2058 u100 100),(R u57 Z3124 57),Z4134⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4161,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1214,Z2154,Z3198⟩,⟨Z405,(R u21 Z1449 21),Z2366,Z3517⟩,⟨(R u79 Z771 79),(R u101 (R u65 Z1698 65) 101),Z2610,Z3913⟩,⟨(R u116 Z1033 116),(R u101 Z1937 101),Z2849,Z4058⟩⟩,⟨⟨(R u65 Z71 65),(R u57 Z1251 57),Z2201,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u14 Z466 14),(R u32 Z1504 32),(R Z2404 u15 15),Z3613⟩,⟨(R u85 (R u65 Z875 65) 85),(R u36 Z1771 36),(R u116 Z2680 116),Z3997⟩,⟨Z1076,(R u101 Z1986 101),(R u116 Z2890 116),Z4092⟩⟩,⟨⟨Z139,Z1325,Z2276,Z3304⟩,⟨(R u12 Z516 12),(R (R Z1550 u78 78) u96 96),(R u79 Z2426 79),Z3746⟩,⟨Z943,(R u36 Z1831 36),Z2753,Z4017⟩,⟨(R u21 Z1130 21),(R u36 Z2028 36),(R u121 Z2944 121),Z4120⟩⟩,⟨⟨(R Z270 u5 5),Z1373,(R u14 Z2336 14),Z3372⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u79 Z1598 79),Z2480,Z3824⟩,⟨Z982,(R u101 Z1895 101),Z2806,Z4037⟩,⟨(R u85 Z1171 85),(R u57 Z2070 57),(R u121 Z3143 121),Z4138⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4150,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u32 Z1190 32),(R u121 Z2096 121),Z3167⟩,⟨(R u79 Z331 79),(R Z1391 u123 123),Z2343,Z3446⟩,⟨(R u79 Z660 79),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2486,Z3898⟩,⟨Z995,Z1905,Z2815,Z4044⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4166,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1224,(R Z2166 u122 122),(R Z3207 u122 122)⟩,⟨(R u65 Z434 65),(R u85 Z1475 85),(R Z2377 u78 78),Z3525⟩,⟨(R u79 Z776 79),(R u36 Z1725 36),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3982⟩,⟨(R u21 (R Z1059 u5 5) 21),Z1958,Z2856,Z4063⟩⟩,⟨⟨(R u1 Z92 1),(R u121 Z1274 121),(R Z2219 u123 123),(R Z3259 u123 123)⟩,⟨(R u12 Z474 12),(R u32 Z1513 32),(R u79 Z2412 79),Z3644⟩,⟨(R Z907 u50 50),Z1785,(R u116 Z2691 116),Z4004⟩,⟨(R u21 Z1082 21),(R u101 Z1997 101),(R u57 Z2924 57),Z4097⟩⟩,⟨⟨(R u12 Z152 12),(R Z1337 u122 122),(R u101 Z2304 101),(R Z3316 u96 96)⟩,⟨Z532,(R u32 Z1558 32),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3765⟩,⟨Z956,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R Z2778 u50 50),Z4024⟩,⟨(R u21 Z1142 21),Z2045,(R (R Z3101 u122 122) u123 123),Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4154,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1195,Z2112,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z365,Z1424,(R u14 Z2347 14),Z3495⟩,⟨(R (R (R u14 Z692 14) u16 16) u142 142),(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160),(R u121 (R u114 Z2516 114) 121),Z3902⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1910 37),Z2830,Z4048⟩⟩,⟨⟨(R u1 Z45 1),(R Z1233 u96 96),Z2170,Z3225⟩,⟨(R u65 Z446 65),(R u85 Z1488 85),Z2383,Z3555⟩,⟨(R u21 (R u1 Z836 1) 21),(R u114 Z1755 114),(R u116 Z2630 116),Z3986⟩,⟨(R u85 Z1064 85),(R u37 Z1969 37),Z2863,Z4083⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2250,Z3291⟩,⟨Z479,Z1518,Z2416,Z3663⟩,⟨(R u114 Z924 114),Z1810,(R u37 (R u21 Z2716 21) 37),Z4009⟩,⟨(R Z1102 u150 150),(R u36 Z2016 36),(R u57 Z2928 57),Z4101⟩⟩,⟨⟨(R u12 Z158 12),Z1341,(R u101 Z2322 101),Z3321⟩,⟨Z554,Z1571,Z2467,Z3813⟩,⟨Z967,(R u37 Z1878 37),Z2793,Z4029⟩,⟨(R u85 Z1156 85),Z2052,(R u57 Z3112 57),Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4158,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u32 Z1200 32),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3192⟩,⟨Z402,(R (R Z1445 u76 76) u96 96),Z2356,Z3503⟩,⟨(R (R (R u14 Z697 14) u16 16) u142 142),(R u37 (R u1 Z1677 1) 37),(R u114 Z2586 114),Z3908⟩,⟨(R u116 Z1022 116),(R u101 Z1933 101),Z2840,Z4054⟩⟩,⟨⟨(R u65 Z68 65),(R u57 Z1242 57),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u14 (R u12 Z460 12) 14),Z1500,Z2390,Z3608⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1760 u100 100),(R u116 (R u114 Z2674 114) 116),Z3992⟩,⟨(R u85 Z1069 85),(R u37 Z1974 37),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4089⟩⟩,⟨⟨(R u65 Z128 65),Z1315,(R (R Z2273 u76 76) u100 100),Z3296⟩,⟨(R (R Z507 u76 76) u78 78),Z1544,(R u79 Z2421 79),Z3670⟩,⟨Z930,(R u36 Z1819 36),(R u101 (R u85 Z2742 85) 101),Z4014⟩,⟨(R u85 Z1111 85),(R u36 Z2023 36),(R u121 Z2941 121),Z4117⟩⟩,⟨⟨Z179,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2332,Z3326⟩,⟨Z558,(R u79 Z1595 79),Z2476,Z3820⟩,⟨Z972,(R u101 Z1891 101),(R u114 Z2798 114),Z4033⟩,⟨(R u85 Z1167 85),(R Z2060 u100 100),(R u121 Z3132 121),Z4135⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4162,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1215,Z2156,Z3200⟩,⟨Z406,(R u21 Z1452 21),Z2367,Z3519⟩,⟨(R u79 Z772 79),(R u101 (R u65 Z1703 65) 101),Z2613,Z3914⟩,⟨Z1036,(R u101 Z1938 101),Z2850,Z4059⟩⟩,⟨⟨Z87,Z1256,Z2205,Z3241⟩,⟨(R u14 (R u12 Z470 12) 14),Z1507,(R Z2406 u15 15),Z3632⟩,⟨Z883,(R u36 Z1773 36),(R u116 Z2682 116),Z3998⟩,⟨(R u21 Z1077 21),(R u101 Z1987 101),(R u116 Z2891 116),Z4093⟩⟩,⟨⟨Z141,Z1326,(R u37 Z2278 37),Z3307⟩,⟨(R u12 Z520 12),(R (R Z1552 u78 78) u96 96),(R u79 Z2427 79),Z3752⟩,⟨Z944,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z2767,Z4018⟩,⟨(R u21 Z1131 21),(R u36 Z2029 36),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4121⟩⟩,⟨⟨Z285,Z1375,(R u14 Z2339 14),Z3375⟩,⟨(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140),(R u79 Z1599 79),Z2482,Z3825⟩,⟨Z983,(R u101 Z1896 101),Z2811,Z4039⟩,⟨Z1180,(R u57 Z2074 57),(R u121 Z3144 121),Z4139⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
