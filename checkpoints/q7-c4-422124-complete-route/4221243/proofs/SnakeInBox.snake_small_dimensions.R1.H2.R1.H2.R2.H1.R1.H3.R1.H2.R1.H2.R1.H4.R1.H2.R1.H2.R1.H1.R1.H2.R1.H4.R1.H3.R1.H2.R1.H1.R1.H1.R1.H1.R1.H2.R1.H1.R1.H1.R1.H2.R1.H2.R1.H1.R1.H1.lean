import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2566788 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 126454038577176) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1053944579064430754) (lf 62127843418185) (lf 62129856716849)) (node (node (lf 1171471) (lf 11274838056) (lf 1171471) (lf 1171471)) (lf 1482805) (lf 14832853147) (lf 8658083953)) (node (node (lf 102815008792731) (lf 139653010145376) (lf 102815008792731) (lf 102815008792731)) (lf 105015844126878) (lf 1013431976714764448) (lf 3277117)) (node (lf 1008894837821472912) (lf 119311039013063) (lf 132506789388489) (lf 3539303))) (node (node (node (lf 4630814725) (lf 125354795368476) (lf 4630814725) (lf 4630814725)) (lf 1433647) (lf 114912724066449) (lf 811059)) (node (node (lf 1204243) (lf 123157382692916) (lf 1204243) (lf 1204243)) (lf 20804255782) (lf 139103322218701) (lf 3383707)) (node (node (lf 8117414157133615939732) (lf 17046683755) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1630403) (lf 13134550210374361710628) (lf 3408201)) (node (lf 55528894341157) (lf 1794253) (lf 1925347) (lf 3359091))) (node (node (node (lf 13355835527) (lf 125354929586206) (lf 13355835527) (lf 13355835527)) (lf 16040452239) (lf 186923151458324) (lf 16980599003)) (node (node (lf 29138736029701) (lf 15435874371) (lf 29138736029701) (lf 29138736029701)) (lf 12819325083) (lf 69825364418639) (lf 3326235)) (node (lf 7010483411371519295630) (lf 1026932878448541828) (lf 13208364209366475784230) (lf 3473749)) (node (lf 6912548903) (lf 14832738501) (lf 139104127393965) (lf 3473791))) (node (node (node (lf 79791760533807327459983364) (lf 15033172003) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 132503030849681) (lf 6510288969) (lf 70927023726687)) (node (node (lf 10330573015638421438472) (lf 16913072200) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 139100905906333) (lf 53332690051105) (lf 3244331)) (node (lf 6509830173) (lf 1035941177349128326) (lf 62129454227529) (lf 3440993)) (node (lf 10920940892388331929608) (lf 14027448519) (lf 132507192058031) (lf 15771762704)))) (node (node (node (node (lf 1597573) (lf 16912678936) (lf 1597573) (lf 1597573)) (lf 4094009381) (lf 62127843385361) (lf 111225344864161882050265136)) (node (node (lf 113810124972175) (lf 123156577386536) (lf 113810124972175) (lf 113810124972175)) (lf 1387141674136125476) (lf 14698569883) (lf 3162371)) (node (node (lf 1286173) (lf 131956697071716) (lf 1286173) (lf 1286173)) (lf 8657559601) (lf 1859683) (lf 3440961)) (node (lf 417827) (lf 7969930299079227113608) (lf 128108474212521) (lf 3342701))) (node (node (node (lf 13221601413) (lf 131951865233436) (lf 13221601413) (lf 13221601413)) (lf 4228243495) (lf 132506252353737) (lf 2056371)) (node (node (lf 14161191059) (lf 15772057652) (lf 14161191059) (lf 14161191059)) (lf 1384601) (lf 1135030266232520908) (lf 3490067)) (node (node (lf 10551960982613844549658) (lf 17047715966) (lf 10551960982613844549658) (lf 10551960982613844549658)) (lf 5167980613) (lf 130307766132901) (lf 3539273)) (node (lf 88255274414894044026257412) (lf 1794243) (lf 62129722662957) (lf 3252619))) (node (node (node (lf 1122313) (lf 16912728094) (lf 1122313) (lf 1122313)) (lf 62125695688745) (lf 1540282755513507910) (lf 16846119099)) (node (node (lf 3557007381) (lf 16107724912) (lf 3557007381) (lf 3557007381)) (lf 4094124085) (lf 140202833862875) (lf 3178785)) (node (lf 8191210140627843072142) (lf 56630687899719) (lf 1071984270166999238) (lf 3408215)) (node (lf 88859811084653856798556166) (lf 15906480269) (lf 1957999) (lf 83572547584016))) (node (node (node (lf 110511187370119) (lf 15435874339) (lf 110511187370119) (lf 110511187370119)) (lf 132503030800529) (lf 15101272265) (lf 14093889002893577404510)) (node (node (lf 10330573015638421438472) (lf 15435874390) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 516155) (lf 106389051217826615441096736) (lf 3375413)) (node (lf 6509830161) (lf 44535120453641) (lf 13282160193960348811304) (lf 3539297)) (node (lf 11879653541) (lf 14966972615) (lf 140203773452495) (lf 85772107743256)))) (node (node (node (node (lf 1335443) (lf 10940022812) (lf 1335443) (lf 1335443)) (lf 12685025453) (lf 123709085573321) (lf 132507057856721)) (node (node (lf 44531361898505) (lf 15771959336) (lf 44531361898505) (lf 44531361898505)) (lf 12685058227) (lf 6241869853) (lf 3293443)) (node (node (lf 51131384602653) (lf 15772467302) (lf 51131384602653) (lf 51131384602653)) (lf 11806492702015303843872) (lf 8634112179769926238370) (lf 3547567)) (node (lf 1466531) (lf 8560262142083443753096) (lf 15638012073) (lf 3342703))) (node (node (node (lf 2617319431) (lf 10940039198) (lf 2617319431) (lf 2617319431)) (lf 11879702695) (lf 8855446076609906966728) (lf 1908953)) (node (node (lf 1220629) (lf 13422362691) (lf 1220629) (lf 1220629)) (lf 4094124083) (lf 69825498701915) (lf 3408153)) (node (lf 122608365609119) (lf 55530236715013) (lf 1062977070777794724) (lf 3260747)) (node (lf 125906229436549) (lf 6241787981) (lf 132507057823949) (lf 3244411))) (node (node (node (lf 22541666164741) (lf 12080021539) (lf 22541666164741) (lf 22541666164741)) (lf 62125695672361) (lf 188022797295686) (lf 139105067049149)) (node (node (lf 86321931657349) (lf 17047249022) (lf 86321931657349) (lf 86321931657349)) (lf 4094009373) (lf 140202833862815) (lf 3309863)) (node (lf 53328528793629) (lf 98530627489893313900199942) (lf 1071983720075411622) (lf 3539287)) (node (lf 783718705347707014) (lf 6376005711) (lf 69826572574799) (lf 92368640737296))) (node (node (node (lf 110512261177481) (lf 1925283) (lf 110512261177481) (lf 110512261177481)) (lf 434227) (lf 123159866572952) (lf 14093884496544365527102)) (node (node (lf 14563877015) (lf 2064470) (lf 14563877015) (lf 14563877015)) (lf 1040447) (lf 123710025212121) (lf 3506485)) (node (lf 123705863954589) (lf 99135754527527676485877828) (lf 128108608659625) (lf 3457381)) (node (lf 10994736881380318609442) (lf 14966972559) (lf 8855513644349823500462) (lf 92369177608216)))) (node (node (node (node (lf 2483101701) (lf 13087506460) (lf 2483101701) (lf 2483101701)) (lf 11611185293) (lf 123709085573265) (lf 1085498367650955440)) (node (node (lf 7674638247921714299016) (lf 12080144436) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4228276263) (lf 12839366271999406604316) (lf 3449251)) (node (node (lf 121508719763613) (lf 16107044971) (lf 121508719763613) (lf 121508719763613)) (lf 565315) (lf 57731139018789) (lf 3342661)) (node (lf 55528357437477) (lf 745539) (lf 876643) (lf 3457393))) (node (node (node (lf 10134560903) (lf 13087522846) (lf 10134560903) (lf 10134560903)) (lf 11745419407) (lf 5973254165) (lf 8523833403)) (node (node (lf 3556941843) (lf 15033172035) (lf 3556941843) (lf 3556941843)) (lf 12819341499) (lf 69825498701903) (lf 3522841)) (node (lf 122606218076303) (lf 97926681079912863791333380) (lf 13208364209916567371846) (lf 3260753)) (node (lf 1368103) (lf 7315628109) (lf 132507057627309) (lf 3359103))) (node (node (node (lf 40133852274697) (lf 13422362659) (lf 40133852274697) (lf 40133852274697)) (lf 62125695639569) (lf 5973401625) (lf 139104999932092)) (node (node (lf 87421443301511) (lf 126457259802696) (lf 87421443301511) (lf 87421443301511)) (lf 139100906021021) (lf 1008928926708908190) (lf 3457321)) (node (lf 18143888220177) (lf 113812943986823) (lf 57731273498665) (lf 3211615)) (node (lf 26940786663433) (lf 7449731143) (lf 110621361578709332567638062) (lf 9664380944))) (node (node (node (lf 112710479126669) (lf 2064547) (lf 112710479126669) (lf 112710479126669)) (lf 417811) (lf 6241869851) (lf 140204511576254)) (node (node (lf 17044376608787) (lf 15033262176) (lf 17044376608787) (lf 17044376608787)) (lf 8523341871) (lf 123709890961617) (lf 3424567)) (node (lf 88521223381137) (lf 99135754527527676485877768) (lf 15638257865) (lf 3408231)) (node (lf 1925293) (lf 53331750412361) (lf 70926084202605) (lf 109961363914776))))) (node (node (node (node (node (lf 1106053) (lf 10201423896) (lf 1106053) (lf 1106053)) (lf 1417261) (lf 44535388905489) (lf 62129454063665)) (node (node (lf 9961593105863934074886) (lf 13087604776) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 33538661834789) (lf 14967070931) (lf 8658083937)) (node (node (lf 120407194837147) (lf 126459138850916) (lf 120407194837147) (lf 120407194837147)) (lf 139650796044462) (lf 1013431976714698912) (lf 3350935)) (node (lf 1335331) (lf 119311039013061) (lf 132506789388457) (lf 3211625))) (node (node (node (lf 9463472261) (lf 126454307012636) (lf 9463472261) (lf 9463472261)) (lf 3288719399) (lf 132506252353741) (lf 203417839222834)) (node (node (lf 1812111379) (lf 125356405981236) (lf 1812111379) (lf 1812111379)) (lf 170428463464486) (lf 123709890863261) (lf 3178761)) (node (node (lf 8117414155484147122316) (lf 17047576702) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1728707) (lf 13134568224772871192612) (lf 3424585)) (node (lf 55528894275589) (lf 1925325) (lf 2056427) (lf 3391859))) (node (node (node (lf 11208417415) (lf 126454441230366) (lf 11208417415) (lf 11208417415)) (lf 1450033) (lf 186922882859028) (lf 16980598971)) (node (node (lf 1677893637) (lf 15436636262) (lf 1677893637) (lf 1677893637)) (lf 12550824091) (lf 52232641437727) (lf 3359007)) (node (lf 8191075032088930599054) (lf 1630279) (lf 128108608413863) (lf 3490133)) (node (lf 56627600613383) (lf 15906480325) (lf 8855504637150434525356) (lf 3506559))) (node (node (node (lf 79791760605864921497911300) (lf 15033720928) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 97318390276241) (lf 6510288921) (lf 69827243663455)) (node (node (lf 1261056276323049492) (lf 139651399532616) (lf 1261056276323049492) (lf 1261056276323049492)) (lf 851282596235411612) (lf 53332689952801) (lf 3260715)) (node (lf 2214797329) (lf 1646665) (lf 62129454227497) (lf 3473761)) (node (lf 10920940892388331913224) (lf 14966989007) (lf 140203907735759) (lf 131951059927056)))) (node (node (node (node (lf 1204359) (lf 139648178307096) (lf 1204359) (lf 1204359)) (lf 7315234853) (lf 62128917192721) (lf 111225898279995991730552880)) (node (node (lf 96217938911367) (lf 125355600674856) (lf 96217938911367) (lf 96217938911367)) (lf 1387141674136125460) (lf 9224371956933029675162) (lf 3187075)) (node (node (lf 51129237069845) (lf 16913301604) (lf 51129237069845) (lf 51129237069845)) (lf 1441185969645944864) (lf 6913040483) (lf 3473729)) (node (lf 811043) (lf 8560226109437932765320) (lf 16175145161) (lf 3244399))) (node (node (node (lf 13221798021) (lf 16912711708) (lf 13221798021) (lf 13221798021)) (lf 7449468967) (lf 123709085524113) (lf 1859795)) (node (node (lf 10403111059) (lf 131953475846196) (lf 10403111059) (lf 10403111059)) (lf 12080971928) (lf 1008927827197264028) (lf 3522835)) (node (lf 10551960982613844549646) (lf 42336097181701) (lf 1062977070778040516) (lf 3162443)) (node (lf 125905692598437) (lf 1053962173398220994) (lf 13429734148749316948012) (lf 3449251))) (node (node (node (lf 22541666164743) (lf 139648580960286) (lf 22541666164743) (lf 22541666164743)) (lf 7583703087) (lf 1540282755513507910) (lf 9372081034554964132026)) (node (node (lf 3556941829) (lf 2064451) (lf 3556941829) (lf 3556941829)) (lf 4094124061) (lf 123710025195679) (lf 3178789)) (node (lf 8191210140077751713934) (lf 47833655336967) (lf 1071984270166999206) (lf 3424599)) (node (lf 127005338443943) (lf 8707854109071898083468) (lf 69826572574823) (lf 85771570872336))) (node (node (node (lf 110510650499205) (lf 15436374118) (lf 110510650499205) (lf 110510650499205)) (lf 797232803100295312) (lf 123709622395033) (lf 14093889002893577404478)) (node (node (lf 10268893333) (lf 876630) (lf 10268893333) (lf 10268893333)) (lf 8523341883) (lf 106390194929471084095537184) (lf 3391797)) (node (lf 87046200935750735069642768) (lf 57729259986953) (lf 132506789404901) (lf 3342691)) (node (lf 15637815465) (lf 16040714439) (lf 140203773452463) (lf 86871619387416)))) (node (node (node (node (lf 1597587) (lf 92369446043676) (lf 1597587) (lf 1597587)) (lf 11879686285) (lf 132505178595529) (lf 1085498367919587536)) (node (node (lf 97317584773257) (lf 131952670539816) (lf 97317584773257) (lf 97317584773257)) (lf 12148170917) (lf 6510321741) (lf 3326211)) (node (node (lf 103914386186389) (lf 131956831289446) (lf 103914386186389) (lf 103914386186389)) (lf 1441222253663879200) (lf 1876069) (lf 3178821)) (node (lf 1859747) (lf 630851) (lf 8855486620552901755048) (lf 3375473))) (node (node (node (lf 4764803079) (lf 92369580261406) (lf 4764803079) (lf 4764803079)) (lf 12819243183) (lf 8855378520966094717072) (lf 1900760)) (node (node (lf 15944596496403) (lf 13423370312) (lf 15944596496403) (lf 15944596496403)) (lf 4094124059) (lf 53332690001999) (lf 3424537)) (node (lf 87421577519247) (lf 6778626117) (lf 1892455) (lf 3293515)) (node (lf 6641602578041397330052) (lf 7315529805) (lf 132507057823917) (lf 3309947))) (node (node (node (lf 40133852209157) (lf 12080930868) (lf 40133852209157) (lf 40133852209157)) (lf 7583703085) (lf 1777753) (lf 139104127525053)) (node (node (lf 810731505810817156) (lf 13422477384) (lf 810731505810817156) (lf 810731505810817156)) (lf 11658617006051033448476) (lf 140202699612319) (lf 3375401)) (node (lf 2214846489) (lf 98531217785703672605851654) (lf 1908841) (lf 3178845)) (node (lf 1384489) (lf 7449747535) (lf 69826572574767) (lf 98965710602256))) (node (node (node (lf 7379454317793297612932) (lf 16107044899) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 3959857203) (lf 1794139) (lf 140203773386943)) (node (node (lf 14563942553) (lf 17046683734) (lf 14563942553) (lf 14563942553)) (lf 8523341871) (lf 123710025212113) (lf 3522869)) (node (lf 88521357598865) (lf 99135164195684672269221896) (lf 16175145191) (lf 3506533)) (node (lf 1433773) (lf 16040714383) (lf 9372026984762365821102) (lf 98966247473176)))) (node (node (node (node (lf 4630585349) (lf 109961632350236) (lf 4630585349) (lf 4630585349)) (lf 15906218149) (lf 132505178595473) (lf 1085497268139327664)) (node (node (lf 7674638256168252850316) (lf 13087703092) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 170428463464486) (lf 139103322218715) (lf 3482023)) (node (node (lf 121508719730829) (lf 16108052592) (lf 121508719730829) (lf 121508719730829)) (lf 581699) (lf 59930162274341) (lf 3227975)) (node (lf 29139809902597) (lf 12175328519692063703106) (lf 1007723) (lf 3482023))) (node (node (node (lf 11208302727) (lf 109961766567966) (lf 11208302727) (lf 11208302727)) (lf 16040452263) (lf 6241689621) (lf 8255135803)) (node (node (lf 15944596496389) (lf 15033983072) (lf 15944596496389) (lf 15944596496389)) (lf 12685107379) (lf 69825498701855) (lf 3162395)) (node (lf 122608365592731) (lf 125907840344261) (lf 13208364209916567371814) (lf 3342673)) (node (lf 3154452519) (lf 14027432133) (lf 139104127590605) (lf 3383707))) (node (node (node (lf 40134926016521) (lf 13423108168) (lf 40134926016521) (lf 40134926016521)) (lf 7583703057) (lf 53332287348809) (lf 1139548160517701820)) (node (node (lf 83573018345606) (lf 13422649416) (lf 83573018345606) (lf 83573018345606)) (lf 103915996946589) (lf 1144036915530023070) (lf 3506473)) (node (lf 2214830105) (lf 127007083520135) (lf 62129454243913) (lf 3318163)) (node (lf 57727112241161) (lf 5302181903) (lf 110621361574202983892762670) (lf 123154966773776))) (node (node (node (lf 112711552966797) (lf 17046683683) (lf 112711552966797) (lf 112711552966797)) (lf 12550840499) (lf 6376087579) (lf 140203706269886)) (node (node (lf 10404369013426501156891) (lf 15772418144) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 8523341855) (lf 123709890961569) (lf 3473719)) (node (lf 123705863938201) (lf 99135754527527676485861384) (lf 15638257833) (lf 3424615)) (node (lf 1532079) (lf 62127843434569) (lf 62129856946257) (lf 10201251864))))) (node (node (node (node (node (lf 1204357) (lf 15771828248) (lf 1204357) (lf 1204357)) (lf 3288703013) (lf 62128917192781) (lf 111225898279995991999184976)) (node (node (lf 87420906365063) (lf 109962437656616) (lf 87420906365063) (lf 87420906365063)) (lf 29140480991253) (lf 16846151899) (lf 8657969249)) (node (node (lf 120407060603027) (lf 15301697636) (lf 120407060603027) (lf 120407060603027)) (lf 4228358193) (lf 1013431976446263456) (lf 3375425)) (node (lf 303139) (lf 119311039013001) (lf 15638241481) (lf 3178861))) (node (node (node (lf 13221568645) (lf 10469859356) (lf 13221568645) (lf 13221568645)) (lf 4228259887) (lf 123709085556881) (lf 2056419)) (node (node (lf 1234013787435204627) (lf 126455917625396) (lf 1234013787435204627) (lf 1234013787435204627)) (lf 1482921) (lf 139103322218653) (lf 3293449)) (node (node (lf 8117414157133615890572) (lf 16913399920) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1859779) (lf 13134568226422339960868) (lf 3457353)) (node (lf 88253503491431971867082756) (lf 1695939) (lf 1941613) (lf 3506547))) (node (node (node (lf 13355901063) (lf 10604077086) (lf 13355901063) (lf 13355901063)) (lf 3288719401) (lf 186923151294484) (lf 17114816731)) (node (node (lf 3556974613) (lf 1925187) (lf 3556974613) (lf 3556974613)) (lf 9224227824150620029082) (lf 69825364418591) (lf 3440927)) (node (lf 8191210140627843104918) (lf 47834058006599) (lf 127008828350631) (lf 3539285)) (node (lf 6912598055) (lf 13758931085) (lf 9298240007368015970476) (lf 3539327))) (node (node (node (lf 92918464454791) (lf 15301640227) (lf 92918464454791) (lf 92918464454791)) (lf 132503030833321) (lf 5973286937) (lf 69827243532351)) (node (node (lf 1261056275853246472) (lf 15033172054) (lf 1261056275853246472) (lf 1261056275853246472)) (lf 1135011022429913260) (lf 53332555735073) (lf 3309867)) (node (lf 53328528744465) (lf 44535120453701) (lf 57731139051561) (lf 3490145)) (node (lf 11342766245) (lf 16040730831) (lf 140203907735727) (lf 16912613392)))) (node (node (node (node (lf 1335431) (lf 86871887822876) (lf 1335431) (lf 1335431)) (lf 7315365933) (lf 101553901283135817486237712) (lf 111225898279994892218925104)) (node (node (lf 113811198828687) (lf 126455112319016) (lf 113811198828687) (lf 113811198828687)) (lf 1387137825643986964) (lf 1810525) (lf 3227907)) (node (node (lf 51131384569883) (lf 139653278580836) (lf 51131384569883) (lf 51131384569883)) (lf 1441222253663977520) (lf 106993846205060452603936802) (lf 3506497)) (node (lf 1351843) (lf 8560262138234951729288) (lf 16175145129) (lf 3285391))) (node (node (node (lf 7231862348606289805445) (lf 139648446742556) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7449600047) (lf 132505178546321) (lf 1859763)) (node (node (lf 12013756563) (lf 16912908340) (lf 12013756563) (lf 12013756563)) (lf 1531963) (lf 1826911) (lf 3293461)) (node (lf 122606352326811) (lf 6778593349) (lf 1062977070778040484) (lf 3195211)) (node (lf 125905424130181) (lf 1679437) (lf 13429720636300764741676) (lf 3187075))) (node (node (node (lf 40133852209159) (lf 11274616867) (lf 40133852209159) (lf 40133852209159)) (lf 3288703017) (lf 188022797303895) (lf 139105067180253)) (node (node (lf 83417800140907063963435012) (lf 2064579) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 4094074925) (lf 140202833862863) (lf 3227941)) (node (lf 1318945) (lf 56630687948871) (lf 1044962122311188646) (lf 3473751)) (node (lf 127004935774343) (lf 1695823) (lf 62129856897103) (lf 86871082516496))) (node (node (node (lf 110511187370117) (lf 1925155) (lf 110511187370117) (lf 110511187370117)) (lf 1080961229026328744) (lf 15101272217) (lf 14093889002893577273406)) (node (node (lf 10805780631) (lf 1925206) (lf 10805780631) (lf 10805780631)) (lf 516143) (lf 106390194929471083827036192) (lf 3424565)) (node (lf 88521357631641) (lf 44535120437257) (lf 15638257893) (lf 3375461)) (node (lf 8560081976655523119240) (lf 13893165199) (lf 131407143362735) (lf 10200834072)))) (node (node (node (node (lf 873787397950718084) (lf 98966515908636) (lf 873787397950718084) (lf 873787397950718084)) (lf 15906250925) (lf 114912858284177) (lf 1085498367919587504)) (node (node (lf 6493974569610265067656) (lf 16912810024) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12685058213) (lf 6510321693) (lf 3350935)) (node (node (lf 121508719730843) (lf 16913317990) (lf 121508719730843) (lf 121508719730843)) (lf 1441222253529661472) (lf 59930162520133) (lf 3227973)) (node (lf 1351717) (lf 745549) (lf 893035) (lf 3408241))) (node (node (node (lf 2617368583) (lf 98966650126366) (lf 2617368583) (lf 2617368583)) (lf 16040468655) (lf 14698569875) (lf 2056315)) (node (node (lf 1677893651) (lf 704579) (lf 1677893651) (lf 1677893651)) (lf 8254890043) (lf 69825498701911) (lf 3473689)) (node (lf 122606218076311) (lf 5167947781) (lf 57731273252903) (lf 3342667)) (node (lf 8412490009117514285188) (lf 6241755205) (lf 139104396091597) (lf 3342715))) (node (node (node (lf 40134925950981) (lf 1335363) (lf 40134925950981) (lf 40134925950981)) (lf 3288670225) (lf 6510288983) (lf 139105000063196)) (node (node (lf 810733704834072708) (lf 123158724870216) (lf 810733704834072708) (lf 810733704834072708)) (lf 103916399665309) (lf 140202699514015) (lf 3408169)) (node (lf 53328528793625) (lf 98531217821735768159698950) (lf 62129454243941) (lf 3277149)) (node (lf 26940786663461) (lf 5436465167) (lf 69826438291535) (lf 9664225296))) (node (node (node (lf 86321394720901) (lf 16107462768) (lf 86321394720901) (lf 86321394720901)) (lf 3557187603) (lf 6376104027) (lf 140204511707358)) (node (node (lf 14563877001) (lf 125359358771296) (lf 14563877001) (lf 14563877001)) (lf 8523341855) (lf 123710025179345) (lf 3359031)) (node (lf 123705863954585) (lf 99135754491495030974873608) (lf 132506789404873) (lf 3539301)) (node (lf 1417379) (lf 8781650092566125265038) (lf 9372022478413690945710) (lf 10201096216)))) (node (node (node (node (lf 2483200005) (lf 10469687324) (lf 2483200005) (lf 2483200005)) (lf 15906349229) (lf 123709085556937) (lf 1007715)) (node (node (lf 7674638256168252850312) (lf 109963242962996) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 20804255794) (lf 123709890977949) (lf 3514795)) (node (node (lf 6936696433977169445004) (lf 2064491) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 811075) (lf 13134568226422340206660) (lf 3342663)) (node (lf 55528894308389) (lf 1695949) (lf 1941739) (lf 3506545))) (node (node (node (lf 13355786375) (lf 10603905054) (lf 13355786375) (lf 13355786375)) (lf 12819226767) (lf 186923151458372) (lf 13946306040904549089338)) (node (node (lf 29139004497941) (lf 15301640259) (lf 29139004497941) (lf 29139004497941)) (lf 12685107355) (lf 69825364451415) (lf 3244315)) (node (lf 122608365592727) (lf 125907571875973) (lf 13208337187768711561254) (lf 3375445)) (node (lf 56628003282983) (lf 14832771277) (lf 139104127590573) (lf 3408255))) (node (node (node (lf 40134926082057) (lf 704547) (lf 40134926082057) (lf 40134926082057)) (lf 97318524493969) (lf 53332287348761) (lf 139104060407996)) (node (node (lf 1253401) (lf 15772221512) (lf 1253401) (lf 1253401)) (lf 139100905971885) (lf 1843297) (lf 3522857)) (node (lf 53328528777241) (lf 127007486173319) (lf 62129454243881) (lf 3375457)) (node (lf 10920940892388331929636) (lf 7449862223) (lf 140203907735783) (lf 125353990062096))) (node (node (node (lf 918828891648401540) (lf 17046986878) (lf 918828891648401540) (lf 918828891648401540)) (lf 12148170899) (lf 14967087323) (lf 1148555359906676926)) (node (node (lf 10404369013426366930962) (lf 131956428636256) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 140200551866527) (lf 1013431976714764496) (lf 3506487)) (node (lf 123705863938193) (lf 114912455614661) (lf 128108608430249) (lf 3457383)) (node (lf 1925295) (lf 62128917192783) (lf 62129856946225) (lf 123155503644696))))) (node (node (node (node (node (lf 1335429) (lf 131951596797976) (lf 1335429) (lf 1335429)) (lf 7315267629) (lf 62128917192777) (lf 111225898279995991999184944)) (node (node (lf 96217938927759) (lf 11274993704) (lf 96217938927759) (lf 96217938927759)) (lf 33538661720085) (lf 14967070875) (lf 1729453183866896480)) (node (node (lf 981886983952621714) (lf 15772450916) (lf 981886983952621714) (lf 981886983952621714)) (lf 4228358177) (lf 1013430876934635680) (lf 3408193)) (node (lf 319523) (lf 8560262142083443769540) (lf 15638241449) (lf 3309933))) (node (node (node (lf 11074117765) (lf 15771861020) (lf 11074117765) (lf 11074117765)) (lf 7449485359) (lf 132505178579089) (lf 2056403)) (node (node (lf 10134659219) (lf 12080472116) (lf 10134659219) (lf 10134659219)) (lf 1482905) (lf 139103053652125) (lf 3293455)) (node (node (lf 1302559) (lf 139654083887216) (lf 1302559) (lf 1302559)) (lf 1613893) (lf 130307766132963) (lf 3490121)) (node (lf 88255274378863047984037892) (lf 1794255) (lf 62129722662989) (lf 3539315))) (node (node (node (lf 13356032135) (lf 131951999451166) (lf 13356032135) (lf 13356032135)) (lf 26941189333009) (lf 52232775721031) (lf 17114816699)) (node (node (lf 1946329093) (lf 16107044931) (lf 1946329093) (lf 1946329093)) (lf 1548349) (lf 105785658228184424664121374) (lf 3522847)) (node (lf 8191210140627843104910) (lf 56630151028807) (lf 131407143297191) (lf 3359063)) (node (lf 6912532487) (lf 15906611405) (lf 9298226494919463764140) (lf 3342721))) (node (node (node (lf 110510650499207) (lf 15302156388) (lf 110510650499207) (lf 110510650499207)) (lf 132503030833297) (lf 53332287234073) (lf 69826438225983)) (node (node (lf 1261056276323049480) (lf 15301640278) (lf 1261056276323049480) (lf 1261056276323049480)) (lf 1564735) (lf 106390194929471084095537232) (lf 3326251)) (node (lf 6509830169) (lf 40136939708425) (lf 62129453998121) (lf 3514795)) (node (lf 11879653543) (lf 14027448463) (lf 132507191861423) (lf 139647641436176)))) (node (node (node (node (lf 1597575) (lf 10469269532) (lf 1597575) (lf 1597575)) (lf 11879686309) (lf 101553901350691461298487312) (lf 132507192107241)) (node (node (lf 927837190414786694) (lf 11275165736) (lf 927837190414786694) (lf 927837190414786694)) (lf 1387141674136010772) (lf 6510321755) (lf 3252619)) (node (node (lf 33537319477269) (lf 15435915366) (lf 33537319477269) (lf 33537319477269)) (lf 1441222253663977504) (lf 15504023779) (lf 3522881)) (node (lf 1368227) (lf 8560262142083443769480) (lf 132506789159081) (lf 3309935))) (node (node (node (lf 1105927) (lf 10603487262) (lf 1105927) (lf 1105927)) (lf 7449468943) (lf 132506252353681) (lf 137454121795762)) (node (node (lf 14161240211) (lf 139650057355316) (lf 14161240211) (lf 14161240211)) (lf 4228358203) (lf 53332690034775) (lf 3375385)) (node (lf 122606352326807) (lf 4899512325) (lf 1044961022799544484) (lf 3244363)) (node (lf 125906229502117) (lf 5436448837) (lf 139104396091621) (lf 3219847))) (node (node (node (lf 40134925950983) (lf 11275624488) (lf 40134925950983) (lf 40134925950983)) (lf 26941055115281) (lf 188022394642502) (lf 139105067180221)) (node (node (lf 99516339626131) (lf 17046683715) (lf 99516339626131) (lf 99516339626131)) (lf 4094074909) (lf 123710025097375) (lf 3309861)) (node (lf 2214846493) (lf 56630687883271) (lf 1071984270166769830) (lf 3490135)) (node (lf 127005338427527) (lf 5436465223) (lf 62129856897071) (lf 9663963152))) (node (node (node (lf 110511187435657) (lf 1335403) (lf 110511187435657) (lf 110511187435657)) (lf 1466419) (lf 14564270233) (lf 14093889002892771967038)) (node (node (lf 10268893321) (lf 16107044950) (lf 10268893321) (lf 10268893321)) (lf 516127) (lf 106390194929469984315408416) (lf 3473717)) (node (lf 88521357631633) (lf 57729259970569) (lf 128108608659657) (lf 3391845)) (node (lf 385069) (lf 16040845519) (lf 140203773255855) (lf 10939990040)))) (node (node (node (node (lf 1409359877) (lf 10469531676) (lf 1409359877) (lf 1409359877)) (lf 12684992677) (lf 132506252353743) (lf 1085498367919390896)) (node (node (lf 7674566190327676371080) (lf 139649252048936) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 846776247694688404) (lf 6241755165) (lf 3416479)) (node (node (lf 103914654638229) (lf 139653412798566) (lf 103914654638229) (lf 103914654638229)) (lf 1597507) (lf 55531981545509) (lf 3260741)) (node (lf 29140078370853) (lf 647235) (lf 909419) (lf 3441009))) (node (node (node (lf 4765048839) (lf 10603749406) (lf 4765048839) (lf 4765048839)) (lf 12819226791) (lf 119860928987282) (lf 8523833435)) (node (node (lf 1946329107) (lf 1597526) (lf 1946329107) (lf 1946329107)) (lf 8254906427) (lf 53332690001951) (lf 3490073)) (node (lf 105014032031887) (lf 6778560517) (lf 56631493189671) (lf 3359055)) (node (lf 8412526040113556504708) (lf 7315497029) (lf 139104396091565) (lf 3416479))) (node (node (node (lf 22541666230281) (lf 1597603) (lf 22541666230281) (lf 22541666230281)) (lf 7583703081) (lf 5973401673) (lf 139105000063164)) (node (node (lf 87421443301523) (lf 125357748158536) (lf 87421443301523) (lf 87421443301523)) (lf 139100906021045) (lf 1144037465621479630) (lf 3424553)) (node (lf 6509830175) (lf 127007486189767) (lf 57731273498697) (lf 3342685)) (node (lf 22542605918217) (lf 6375989319) (lf 110620845065368920025317422) (lf 109960827043856))) (node (node (node (lf 95118293082253) (lf 2064419) (lf 95118293082253) (lf 95118293082253)) (lf 483379) (lf 8255152219) (lf 140204511707326)) (node (node (lf 7969714099905612644488) (lf 126458870415456) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 8523341883) (lf 123710025179297) (lf 3408183)) (node (lf 123705863954577) (lf 99135754527523827993837576) (lf 132506789404841) (lf 3359079)) (node (lf 1532077) (lf 1712209) (lf 1974385) (lf 13087473688)))) (node (node (node (node (lf 4630683653) (lf 123155772080156) (lf 4630683653) (lf 4630683653)) (lf 15906218125) (lf 132505178579145) (lf 1007667)) (node (node (lf 7674638256168252833928) (lf 12080300084) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 20804157478) (lf 139103053766813) (lf 3547567)) (node (node (lf 8117288054694580748428) (lf 2064619) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1614019) (lf 13134568226422340206628) (lf 3375433)) (node (lf 55528088969221) (lf 1679555) (lf 1958123) (lf 3539313))) (node (node (node (lf 11208351879) (lf 123155906297886) (lf 11208351879) (lf 11208351879)) (lf 16040583343) (lf 1531274456746983444) (lf 17114833147)) (node (node (lf 1946361877) (lf 15302418532) (lf 1946361877) (lf 1946361877)) (lf 12819325107) (lf 52232909938719) (lf 3277083)) (node (lf 122608365592719) (lf 918844288368394372) (lf 13208364209916567142438) (lf 3391829)) (node (lf 2751782919) (lf 15906513101) (lf 130307497500845) (lf 3441023))) (node (node (node (lf 79790579942186610048679940) (lf 1335382) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 132503030849705) (lf 48934106505241) (lf 2089087)) (node (node (lf 18143619751945) (lf 131954818023496) (lf 18143619751945) (lf 18143619751945)) (lf 139100905971869) (lf 53332690051153) (lf 3162411)) (node (lf 2214830097) (lf 927851487757353094) (lf 57731273269289) (lf 3408225)) (node (lf 10920940888539839889416) (lf 100949364644900102929432590) (lf 132507192058063) (lf 126453501706256))) (node (node (node (lf 918828892453707908) (lf 98967321215016) (lf 918828892453707908) (lf 918828892453707908)) (lf 837768498751226002) (lf 14832853203) (lf 70927023743073)) (node (node (lf 87421711769747) (lf 16913268832) (lf 87421711769747) (lf 87421711769747)) (lf 140200551768223) (lf 8302034753247350751392) (lf 3522871)) (node (lf 123705863905425) (lf 119310502125765) (lf 16175145189) (lf 3506535)) (node (lf 1925307) (lf 53331750395977) (lf 70926084202545) (lf 125354526933016))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x112231ec59b0c79 0x1122495c34908b6 0x1dba496c34d0966 0x24be3ca876f8f6e) (w 0x24c635087470895 0xa2a499c0e70d5e 0x1d1a49ac271018a 0x24e638f89378f76)) (q (w 0x1bf429e8621053d 0x1d3c34d869d0efa 0x157c0e0844b0e9a 0x1eec37a469b8692) (w 0xa7449ec6af1277 0x24fe062827101c6 0x250602580510001 0x7c417c81bb0535))) (q (q (w 0x1a3c36586e1034e 0x4344868d0d16 0x250e22c80e28d97 0x251634085cb0cd5) (w 0x11344a3c9370d5d 0x16422f80e71293 0x19b430f829c9297 0x1a743df86fd129b)) (q (w 0x1a663a5874f0d32 0x253e26784cb0755 0x19524a8c2710539 0x115c22049538c7e) (w 0x255e3dd87b892ab 0x11324acc457089d 0x2576262895b8d32 0x254c457495f88ae)))) (q (q (q (w 0x16bc4514961915a 0x14e24b1c8ab115a 0x11b446a49658a16 0x11a43fe496788de) (w 0x19624b4c9670ff2 0xaa443f496b8c7e 0x1d1c3dd873c92db 0x25c63db870692df)) (q (w 0x1ee44b9c7bb0eb9 0x110a4bbc4ed12eb 0x1e84311497992de 0xb7432c47a18d42) (w 0x15e4319497b8c7e 0x25fe47b88d512fb 0x1d32376c7ab0dd9 0x1ba24c0c77d0f36))) (q (q (w 0x1edc39f49839276 0x1ffa4c3c75f130b 0x1d1a4c4c7f90b0a 0x1a84374498b92e6) (w 0x1d963b38764931b 0x2646276898f8e1a 0x25c437549938622 0x1a5c375828c932b)) (q (w 0x2666153896c932f 0x19b24cdc63f0cad 0x1eec382499d85e2 0x268649d8704933f) (w 0xa3a4d1c16d0281 0x1bb618587090dda 0x11e623d847909d1 0xa6a23dc46f1139))))) (q (q (q (q (w 0x10a428349a58dea 0x26a63dd8792934f 0x16bc32e49ab8eee 0x26be3148656935b) (w 0x1cca4d8c9a10625 0x7c41cd86e50eb6 0x26d62f282009367 0x19621edc3db0891)) (q (w 0x1b9a4dbc48d058e 0x1482373c1f10d2a 0xb7c32c49b98c42 0x26f60b680f69377) (w 0xe3a4dfc16d1065 0x1baa1c6c38d0776 0x16d432e49c18f6e 0x1d9c37849c3894e))) (q (q (w 0xa344e3c743138b 0x9c44e5c4431393 0x273e23788d2939b 0x27463b8879b0e81) (w 0x13ba4e9c5210886 0x267c3dc49d5930e 0x27664ca831493af 0x20fa4edc7670e85)) (q (w 0x19724eec17b02da 0x1eec3bb49df8b4a 0x19b24f1c76d13c3 0x16bc30949e58c6e) (w 0x27a6246865893cf 0x7c24f5c49f0755 0x134428246e58dca 0x26a43dc49ed82ea)))) (q (q (q (w 0x120624085009353 0x122a4f7c4a51375 0x186a082c435020a 0x20e400a443584ca) (w 0xd5c46948319062 0x27c617882a09073 0x67412b89d9051d 0x27ce03780f693b3)) (q (w 0x27d622985430c65 0x1b524fbc2f10535 0x27ee37589f98f6e 0x95c2b1828903ba) (w 0x1eac38449fd833a 0x121c26b49ff8dae 0x28060a4814107d2 0x1bfc228869f0ea1))) (q (q (w 0x28160ab87ea9407 0x1122503c19503b9 0xa6c37e869d0e9e 0x1d2a504c2f1096a) (w 0x1124505c7bf0f56 0x282430f899d141b 0x1eac3914a09896a 0xde4508c761141f)) (q (w 0x18fc33a4a1389da 0x1efc3d586f8942b 0x285e02d87c88df3 0x437087a90d19) (w 0x14bc10d85c49433 0xb741004a1b8a56 0x1b5e3d586d6943b 0x18340ee8a1f8f2e)))))) (q (q (q (q (q (w 0x14ac29785a5032a 0x287616b8a1c9443 0xa224b9c9730de9 0x1ea43974a2384e2) (w 0x289e25a8448944b 0x28a639f87b70e41 0x14b2515c5bb0a55 0x9c414d4a2d8b76)) (q (w 0xb641708200945f 0x27ae25389ea9463 0x19b2519c19d0a41 0xb041814a3592ea) (w 0x1a4a181c1490286 0x1cfc21e46938d2a 0x1d9427346958d2e 0x28e63b3874e946f))) (q (q (w 0x6740ee4a3b8dfa 0x28ba51fc563147b 0x19043174a4185e2 0x135e26b84831487) (w 0x1254522c0c90881 0xeac2e08200948f 0x197432c86410c86 0xaaa2e0c9eb1462)) (q (w 0x1a0c50449eb8396 0x27d40dc83431493 0x6742b285209497 0x202c52587fa949b) (w 0x1a7437e8a2e9497 0x293e17384490e9e 0x13ac528c98f061d 0x293c15287f294a7)))) (q (q (q (w 0x12b411b87fb03a2 0xd0c31f86750cee 0x202402381b9031e 0x292e4fa85471496) (w 0xc3a4c3c98709d5 0x29561458a4f932a 0xeaa52bc40709dd 0x186430a83e10b72)) (q (w 0x85430945b98642 0x262c2754a598c32 0x297612b831294b7 0x171e3098a590b8d) (w 0x296611881e703a1 0xa7a52fc6470401 0x9c42258a619476 0x1c9e3b3872694c7))) (q (q (w 0x7841bc8a658db6 0x299e12b8567080e 0x3a435cc69f0d71 0x29ae20584ec94d3) (w 0x2052536c32d0879 0x1a340004a6f817e 0x1a844d24a718d1e 0x11044b78a26934b)) (q (w 0x27e64fc873e94e7 0xdda53ac73f0881 0x4040a24a778aca 0xbc452e888694f3) (w 0x39a52ec1671412 0x17453b4a7b80ae 0x227419688a294ef 0x29fe373879094fb))))) (q (q (q (q (w 0x1bfa36ec69f0db9 0x72c10046ff8d3e 0x101c2b383789503 0x314138828c9507) (w 0x1bce34f86f2950b 0x3a250cca1903e1 0x28442774a87817e 0x2a2e0628a749513)) (q (w 0x7c2546c40706e1 0x188414d4a8f8dc2 0x2a4e2b289089523 0x802397c72f0735) (w 0x1e6216ac2db05aa 0x1e663b182db8f36 0xdc254ac4ef0c1a 0x122a54bc32d0ac2))) (q (q (w 0x1edc358448b8206 0x1dbc39046eb8dd6 0x2a6e12b8a3e9533 0x1b5254ec0bf1035) (w 0x1a7c3cf4a9f8ede 0xa32550c70f0c1a 0x17044144aa3818a 0xbc44d889f6954b)) (q (w 0x1c963cd87249363 0x3145374aa78d6a 0x2b6056827e94df 0x110a553caa701d1) (w 0x1cfc21f4aa99452 0x1c241894aab8d2e 0x1a3c3468940955b 0x2ac62de852c955f)))) (q (q (q (w 0x19b2545c7b71515 0x26143584ab38c3e 0x2ade249843c956b 0x1a2634586890001) (w 0xa82345c1030295 0x1a5c53a4ab985f6 0x29d60b380e68d2f 0x113c3a386a10d5e)) (q (w 0x292c4fa83431577 0xdfc3194abd91e2 0x7c40cc890b0a5e 0x2504346868f0dc2) (w 0x1bf414f827704f2 0x884227874f0d3a 0x6e40c7834303a2 0x232c43b891d008e))) (q (q (w 0x225402e88e1032a 0x2b063838314957f 0x27d42a28543157d 0x23c45258abd054a) (w 0x286c2b1890a957b 0xdf421081dd124a 0x7c404e824d085a 0x1a3c41586e102de)) (q (w 0x23843f2868d017e 0x8e411880e31092 0xbbc02e80571282 0x22540e8816705da) (w 0xa7c13b8279054a 0x1abc36986fd0542 0x1d1c3a786a10d3a 0x6e40c78343089e))))))) (q (q (q (q (q (q (w 0x27d42a28543008e 0x232c43b891f123a 0xd0c55e8abb0092 0xdf64788a4b13ea) (w 0x1ad4346c79b0db1 0x1b864a3844e8d1f 0x2a2c3a449419286 0x298c4a0844f09c2)) (q (w 0x23c44fa81b90686 0x292c1be88ad018a 0x251e530844e86fb 0x168c52f4a8b84e2) (w 0x110455a80e294bf 0x2af655a84409577 0x2afe0c782a503a1 0x24fa561c6970ded))) (q (q (w 0x40c1d54ac585e2 0x1ace3d586b2958f 0x2b2e0718ac98e12 0x2822566ca091059) (w 0x3fc06d4acf8686 0x135c0b781471402 0xa7c02b826f0fce 0x1a7435786fd01ce)) (q (w 0x113c3a3874f0d42 0x238c425889706ae 0x59c26e8343159e 0x2b3e17782a089af) (w 0x296e25a8a5b144d 0x1c3c220869f0e89 0x2b4631f86768d3f 0x261e24a8987148d)))) (q (q (q (w 0x1cfa52cc18f14b1 0x6e44f8497192e2 0x2b4e17382a093e3 0x113c0dc88f315a2) (w 0xd0c37a874713e2 0x27c61be89f50a8e 0x2b1452e82a5113d 0x59c3418a0911de)) (q (w 0x13ac24a881c94bb 0x285411b84ad0b82 0x63c47688f315a2 0x2afc11c84d68b83) (w 0x2b444578acd054a 0x1bf41508acf05ce 0x113c05f874f0d3a 0xc842e089431516))) (q (q (w 0x59c1ab83630a8a 0x186452e875d0d5e 0x11c41c0804714b2 0x1c142a384dd0c66) (w 0xdf42a189f10d42 0xd0c0dc89f51496 0x2fc11b8aa489af 0x246c493894315a2)) (q (w 0x297426b868511de 0x1abc3828a590c32 0xc840b389f10d42 0x11c0dc818f0686) (w 0xe0452589f50a8e 0xdf4319847106ae 0x29fa1bec4dd0a86 0x19b411685d705d6))))) (q (q (q (q (w 0x267c3a344d78cd2 0x1a7620388ee8b83 0x1aea350c747089d 0x1a7441c46bb8f5a) (w 0x1adc4e2828a8d3b 0x112c4c584ec9073 0x221c25a8896933f 0x22bc3428a08938b)) (q (w 0xf8430c8a151156 0x2964456889f07d2 0x18cc23782a706be 0x11c19083430372) (w 0xdf44fa85470a86 0x292e38f8a9693e3 0x29763b387730a49 0x290253fc05b14cd))) (q (q (w 0x2a6c36c879b0df6 0x2a963dd86d28db3 0x28244434abf8dea 0x28244774acd8d06) (w 0xaa41be4a098d06 0x2884014833e95ab 0x1b643ec88e70132 0x299c2b3804900b6)) (q (w 0x95c52488d30d3a 0xe7419083431412 0x186434183ed07c2 0x2b540e88acd0462) (w 0x150c1a1818f0372 0x27c44fa85470a8a 0x11c190835f07c2 0x1a7617d895e8a8b)))) (q (q (q (w 0x2744938a7f0fcd 0x3cc07a88970c32 0x18cc1548a5911c6 0xf841f68545142a) (w 0xd0c0dc835f07d2 0x151c2a180470642 0x18ca2a2c37d13ea 0x150c2a2895f88de)) (q (w 0x2754523437d86fa 0x251c4784545892a 0x6e41be8a0984e2 0xdf64f889f50686) (w 0xa224f8c2ef145d 0x11bc1af49f5949e 0x293e4c584e69443 0xc5215ec2bd05c9))) (q (q (w 0x28ec22742e584aa 0x181a53fc2a314cf 0x18ca566c6691352 0xc8433d83e91442) (w 0x2b5623686329443 0xaa40e84ad79202 0x63c56b8a21046e 0x11a447f4a21808e)) (q (w 0x19ec1f4863306be 0x63c0e8823715a2 0x140a56bc0470642 0x28244564ad9829a) (w 0x6e431f863308a6 0x25c41894a098686 0x1fcc22c889e92e3 0x2b764c1828a95b7)))))) (q (q (q (q (q (w 0x2b7e18989a10541 0xd7c570c4690c65 0xa94504867507d2 0x151c2a1837d15ae) (w 0x298a571c0470642 0x1ff447288a108b2 0x282433a84ad15c6 0x2b5c15283430372)) (q (w 0x28262a1854706fa 0x18cc2298a8b11e5 0x159c0f04a638686 0x249c3698a8b84ae) (w 0xf8435086190f76 0x17422988f306be 0x74444b86330462 0x63c53188af054a))) (q (q (w 0x2b8447183210686 0x6e4023880b1202 0x151c1be8a211412 0xfb456345438a86) (w 0xc844a78149028a 0x1a861e1852c8a8f 0x253e05f815b1281 0xc52504c6dd03b9)) (q (w 0x11644a74a219596 0x298e3dd876c929f 0x188428f46f58dea 0x1a3c0744ac7851a) (w 0x2b2e02e856703c2 0x250256bc35708e1 0x1740f0494188b2 0x18743384ae38ace)))) (q (q (q (w 0x21c04e4ae58a72 0x2ba62e5866895cf 0x182a531ca630f71 0x1eac3df49a99352) (w 0x15b4287854c95d7 0x28a6514837a95db 0x1d1a577c32d0885 0x25bc2204af1954a)) (q (w 0x15c3eb4af3889a 0x134433c4af580ba 0x38655e80e095ef 0x14fc55ec981089d) (w 0x2bee3db877895f3 0xdda57ec3eb0be5 0x1eac3cb4aff9272 0x2c0e3bd86071603))) (q (q (w 0x14ea582c7930c15 0x25bc2274b039606 0xd2422b8955160f 0xa8e30f82a29613) (w 0x1e6c3df86fb0ce2 0x2c2e3bd877d0f56 0x14f2497c92f0c0d 0x1d3c31087670efe)) (q (w 0x141a3a7c44f14fe 0x14ea53fc4a1083a 0x162c48d4b0b9616 0x1d9c3b94b0d91ba) (w 0x2c464e8851c961f 0x195a3dcc98d0f71 0x2bac3bd498d8b4a 0x1df63cd877c95d7))))) (q (q (q (q (w 0x110a39fcafb0e7d 0x2bee1b18a7d08ae 0x19d23bbcaa50eed 0x29743a14aa58b92) (w 0x29764e384448e87 0x1c8a3b8c79b0ee1 0xdec30687239602 0x15323cdc05b0812)) (q (w 0xb12580c1b90686 0xc9c1c442c58202 0x2c562d786569627 0x237a58bc657123d) (w 0x153258cc8ef0692 0x189433b4b1b807a 0x2c7e204837a963b 0x2590c3bf0a0d))) (q (q (w 0x16c1bd46938d26 0x2c961a4874e9647 0x4a2593c0850139 0x110c21e810b8216) (w 0x1eec3d5873d0d8a 0xcb422687470e96 0x1c8c1bc46c588ae 0x1d1e20485cb0c16)) (q (w 0xdda3a5c50b0a75 0x1c8c3054aa99552 0x2cae2e4867c9653 0x2cb612b82550fc5) (w 0x14f2387c7110e1d 0x1b12597c3490a16 0x2241fa46c5829e 0x172c1a48af89663)))) (q (q (q (w 0x1f9412c892495f3 0x2c3e58786b69667 0x1dea59ac4570899 0x12b4280477b8f56) (w 0x2cde28785488f57 0xde259cc327070d 0xd242244b3b9272 0x1b1e38886c6967b)) (q (w 0x297a3a1c7430879 0x2cfe33d86790bca 0x18d414e82e70cf1 0x289438a4b418c3e) (w 0x19e238ac3390736 0x289652f820105fa 0x2d0e470832d1215 0x63401382190369))) (q (q (w 0x9fe0c8827e968b 0x17d2325c5a30c95 0xc841b045f58b3e 0x17c62cf85f086c3) (w 0xd7a288c3250a21 0xc8c21b435f8642 0xd0618f83408647 0x74219fc31f067d)) (q (w 0x167c2f941d1831e 0x170e2ce85c2886f 0x6d22e2c59d0b89 0x6340d941b5831a) (w 0x6de0c681b68367 0x2bf2056c2c30159 0x16542d642c38b3e 0x16ae2ca85aa8b5b)))))))) (q (q (q (q (q (q (q (w 0xce20e4c1870391 0xc6c1a843398632 0xd5618d835486a3 0x6921a9c31b06a5) (w 0x165c2ec41a5830a 0x176e2cb85da8bb3 0x14322ebc5970bad 0x6140d3450d8b32)) (q (w 0x6a60c281a8834f 0x2cba2f9c455144d 0x11545394afd8aae 0x16e60fc85b894e7) (w 0x15122a3c1710a8d 0x13041ed454588aa 0x1e6e12c879a87b7 0x1d1a57cc55b15f1))) (q (q (w 0x61436547478ab6 0x634880008d97 0x292348c6a90149 0x1b7c0f840a58d56) (w 0x7c637181f08d53 0xe6a355c72b0735 0x1cc41cd46df8e5a 0x1cae399839a8dc7)) (q (w 0xf7a1cdc7350735 0x1dac28643df8e6e 0x1cb63d186228a1b 0x188a398c7a70c45) (w 0x1ed431e46238f4a 0x1cd63d9863c8e67 0x1b0a31ec7b10c79 0x1eec1ef46c38f76)))) (q (q (q (w 0x1cb63db872c87bf 0x1a4235bc7670d6d 0x1c4405246918ece 0x1aa63d686a8814b) (w 0x1b7a355c7ad0d55 0x1ea436646df8f5e 0x1c463d4871a8d9b 0x1ce238bc78d0e2d)) (q (w 0x1e340f8471b8f1a 0x1b8e3c686e283e3 0x1a9a352c75b0d49 0x1d6c35646a78eb6) (w 0x63ad80008d5b 0x1b02395c75b0e55 0xe9400a46c18e06 0xc7e18f8014874b))) (q (q (w 0x5218bc3170029 0xc9400a43218642 0xe7e1cf8014864b 0x521d4c3a90029) (w 0x22fc00a47039106 0x1ce645980148e6f 0x523adc8cd0029 0x232400a476791a2)) (q (w 0x1e3645b80148ed7 0x523d1c8c30029 0x22ec00a47a58fee 0x1ea644d80148f4f) (w 0xeaa00ac8190029 0x215c1d540138026 0x2600483aa8f5b 0x1eb2007c00f0755))))) (q (q (q (q (w 0x64c28843ab90e2 0x2b60c880ac8a23 0xc9218bc855062d 0x62c28643258326) (w 0x1c0e42787028a1b 0x1ce239bc8670e6d 0x21e43ad473990b6 0x1d9e43e87668eb7)) (q (w 0x1e323b5c8750ed5 0x21ac3d1478d90be 0x1e963f787a48f47 0x1ea23d3c8630f4d) (w 0x204400a47a990a6 0x1e6e2b3879a802b 0xc2a3d6c19d158d 0xbbc4a887af9342))) (q (q (w 0x1ece0ce85248f63 0x1ed60ce89b90511 0x28623dbc2cf1055 0x66c3ddc27504e6) (w 0x1ed23fbc28f0516 0xa723dac9c10ede 0x1bfc14e481985de 0x190c13282e290ab)) (q (w 0x16bc32e86550c36 0x133400748578b06 0x87432c48718992 0xd2445248838b86) (w 0x8fc180489b913a 0x22ce31f8a150cf2 0x22de45585cb1149 0x22ee486832d11c5)))) (q (q (q (w 0x195245fc2711031 0xbbc41d48839106 0x1ec616787b09187 0xbbc1388add12a1) (w 0x23362338a569193 0xc52468c68502ce 0x2fc21f49b9858e 0x2b1e203837a94af)) (q (w 0x3a456ecab5087d 0x2d1e24a80bf165f 0x78a544ca8906f5 0x2a543b4851b0dba) (w 0x1a140b388d11512 0x2d26203805d04ae 0x2d2e253821b0b85 0x125405f869f0629))) (q (q (w 0x59c40e868504ae 0x1a7e47882c705be 0x28625a6c9850885 0x19e250cc1bd0386) (w 0x17243034b4f8c7e 0x172c0e0853a96a3 0x12c44f24b538a16 0xff4202839a93cb)) (q (w 0x170c314865a96ab 0x2d1403b8079052e 0x7043a5465b824a 0xb1613d82c496af) (w 0x2d662e484ad0ce9 0x181a5adc2570629 0x7725aec5950b2e 0xe6a5afc187030a)))))) (q (q (q (q (q (w 0x1ae40734b61891e 0x1cac3c385ac96c7 0x2d9605a80e28f0f 0x2d9e028804b0d25) (w 0x13aa5b4cb6501ce 0x123c25889e512ea 0x169c2e8839a92eb 0xa725b5c60d0c16)) (q (w 0x6640dd86e704ee 0xa725b6c1e303c2 0x2d9c5b64b6f84f2 0x14543964b6796de) (w 0x123c25884ea8a2b 0x2dc624689de96db 0x14745b9c5a51335 0xc6418e88bd119e))) (q (q (w 0x2dde34b875e96eb 0x65414b4b7989d6 0x2df6321865896f7 0xb4e16981f10e01) (w 0x2d9c4f28b5516d5 0x2dae2568a148e03 0x2a3a5bfc0b301c5 0xba41768b63155e)) (q (w 0x1c3c18a82d10626 0x1ae45bf86dd16be 0x2dfe0e0853c955f 0x2d9a5c0cb670735) (w 0x19625c1c6ff0dba 0x2cc0004b85878e 0x78c28d860c8167 0x146e02e840706f6)))) (q (q (q (w 0x2e1e02e832d06f5 0x1d9a5c4c1bf053d 0x1d9e4918009001e 0x2e2e03a806b013d) (w 0x1102033c067164d 0x172c29c4b27891a 0x105404f4b8d8a16 0x1ae03a806b0012)) (q (w 0x1d604280770129 0x39a5c7c40509dd 0x1740734b918096 0x894113866a9727) (w 0x2e5618c843c844b 0x165435587850b55 0x2e6617b829a972f 0x2e625cdc2070b55))) (q (q (w 0xc6453b4b9984ee 0x166428f4b9d8636 0x167c11d8a1c973f 0x6140ef4ba1831e) (w 0x88c3a54ba3830e 0x30c0744223844e 0x188414e422780a2 0x2e9e285851c974b)) (q (w 0x2ea61da83b90a49 0x2eae39780b514e1 0x18a614b86290cb1 0x2eb62cd85970cd1) (w 0x14725d7c6210a39 0x169432a4bb18772 0x2ed602e83789767 0x13b25cfc595173d))))) (q (q (q (q (w 0xac18f4bb787aa 0x2ee600e81de863f 0x24009800f0e6d 0x67c02881e28e6f) (w 0x2ef634681e09777 0x149218fc18d063d 0xebc34a4bbf832a 0x2f0e25c866c9783)) (q (w 0x2f162ca85990a39 0x28525e3c6390cd5 0x16dc4cd4bc98bc6 0x106c04d42dd85ba) (w 0x934372441b8112 0xb7c4b54bcb848a 0x2f3624a88f1103a 0x4c004800f0f19))) (q (q (w 0x28441bd4bcf91da 0x27fc0f04a1189da 0x6ec17689ff8626 0x2f4e312867c97a3) (w 0x26cc17586390cd9 0x1acc384830e97ab 0x1f1435c8b6897af 0x9341228bd50736)) (q (w 0x24ec36b8b8097b3 0x2f6e56480e89703 0x2f7618989d70cdd 0x2dbc16580011795) (w 0x1d1438786ff061e 0x2fc028804b0882 0x2f86575866e97bf 0x253649d89571299)))) (q (q (q (w 0xdea5f1c77703c1 0x175a5f2c6b50e4a 0x20c33886a70f1e 0xd40e081bb0c3e) (w 0x255c0958ab9053a 0x39c35786c31276 0xf6429e403585f6 0x704285855916ae)) (q (w 0xd4638e83508107 0x15342a4823b0401 0x19642db86250c86 0x190c32b46a78cba) (w 0xc4c0ec8ab897cf 0x2dba55cc70f0dfe 0xe6c5388b69127a 0x25c42204be98e5e))) (q (q (w 0x2f7e05f8bdf12e3 0xc4a5f5c5e10a9d 0x16dc32b4bdb97b6 0x29c25f6c201143a) (w 0x2d965c88b65044e 0x152a5f7c00f063d 0x177433a8bf18c4a 0x18942a44bf38ae6)) (q (w 0x2fcc2ee837d0cea 0x1bfc3c04bf38ae6 0x1caa5fbc29b17eb 0x2f425fcc4b90962) (w 0x24f41504bd1848a 0x12c4397493d81ce 0x2f1c5e54bfb8972 0x1ca438f8b8312ae))))))) (q (q (q (q (q (q (w 0x1c442eb835514ee 0x2fe45fd839b0f1e 0x12e417886830aca 0xccc5f443558962) (w 0x2edc09545d7866e 0x1abc35986c30ec2 0x2fc5bc4a7781ce 0x9545564b83892a)) (q (w 0x29dc07380350d66 0x26964d286d2806b 0x62c5d18a9f0a41 0xfe45ec4a77830a) (w 0x29dc24983551422 0x2fa25d1c565065a 0x2cbc1fc83ff0186 0x2e02544c9751512))) (q (q (w 0x2844382870907f2 0x124c5d183550626 0xcb453b89751512 0x4c3b343558aca) (w 0xbbc49e47679246 0xc4c4c784ea9423 0x29de16f89c2931f 0x142c0e08be30a79)) (q (w 0x159c5494a898ab2 0x78434780e69527 0x196424686948d1f 0x70449e4b818c7e) (w 0x24f21aac2f106aa 0x146a1aac355037e 0x1c2c36b8a0f05b6 0x2d8c3b4451b8e12)))) (q (q (q (w 0x248a5d1c68509da 0x2ede2cf85a30cea 0x2f6614b8b450239 0x246c009800f0ed5) (w 0x1c1449d829c8ed7 0x13ac55c876897c7 0xd617d84bb006a 0xc840c88a430755)) (q (w 0x8ec0e84325864a 0x2ab2521c54d0a92 0x16842884aad8d66 0xe3c01283868a23) (w 0x2fa61a083869573 0x27fa5fec93b0541 0x2fc34b4bff8382 0x300e34289249803))) (q (q (w 0x266a602c23f0be1 0xbbc56f4b85970a 0x2636163898c980f 0x19da604cbf50541) (w 0x98452f820105fa 0x13742384c0b84ce 0x26a606c63301ba 0x19da607c261010e)) (q (w 0x19da608c5e505fe 0x287417e899b0c1e 0x284441e8c1117da 0x23a4478863f0382) (w 0x59c42f88ed0ae6 0x234c606805d08ce 0xb1c4b588f09423 0x2d2428d848d062a))))) (q (q (q (q (w 0x284447782570d0a 0x234c2b2846702ce 0xbc41aa4a1191ce 0x59c47588b517a2) (w 0x234c2b2805d08ce 0x2844479868311ce 0xbc418943558bee 0x23bc12b851b1693)) (q (w 0x2844479868306aa 0x239c46984670aca 0xbd45ee435582ce 0x1dec384451b8976) (w 0x2f4660586189423 0x18645b482431559 0xf3420985e70736 0x19042db8bcf0402))) (q (q (w 0xb7c4dd865d0c86 0x23cc40e82f114ee 0x2f3424a8493091e 0x217442f88ed091a) (w 0x2da60b388eb116a 0x18ba605c343071d 0x9ec4b58c0d88fe 0x2fb450e8bcf0a22)) (q (w 0x16d42f285e30bba 0x1f64216861b0c32 0x217c476824304aa 0x12b44c74c138c7e) (w 0x263e5688a1505ce 0x2e14317847f179d 0x2874288827b12d6 0x17942f185dd17da)))) (q (q (q (w 0x23b431f8c13131e 0x179c5f64c1390be 0x193424f827b179e 0x217c4768629052e) (w 0x1e3260ac2df0b6a 0x6d460a80cf00ce 0x16dc216816f1716 0x24f40df85d680cf)) (q (w 0x2e0c25c8bdf168e 0x186c30c8067103a 0x90c12a87d9085a 0x23ac45a885d03a6) (w 0x20f4178897511ce 0x2da460988f3006a 0x59c2fb835511e2 0x29c45e08bfa806b))) (q (q (w 0x89c5c884eb09de 0x24ec359876516de 0x1c1438387090e1a 0x23cc17880350626) (w 0x22d442e8b691826 0x23c41aa816711d6 0x12345e6403588c6 0x24c015838a80cf)) (q (w 0x2c414b8bd9036a 0x9ac13d82c11576 0x285411983e917da 0x104c2f18ad10c32) (w 0xb7c4dd849f179e 0x18fc42f88ed14ee 0x24e319845305ba 0x24c40e80bf1575)))))) (q (q (q (q (q (w 0x23cc319845300ce 0x59c0e980350d06 0xb4a01ac8f106aa 0xc4c18a82e905da) (w 0x181c3cf870f155e 0x1234101898f0b92 0x2e1432c85a50b86 0x18cc229869f1336)) (q (w 0x22d442e82810c7e 0x158c478816711d6 0x23bc342825711ce 0xb6c3804067806a) (w 0x1c2c49d89570dae 0xbc418987050e12 0x95c342806711e6 0x217401a88ef0ac6))) (q (q (w 0x59c47388eb116a 0x1c3c4dc899a806b 0x2d5c58187810b4a 0x19e0e0850b04ae) (w 0x1b5c29e8b6706a1 0x1c24025893b13c2 0xb9c18989ff0e0a 0x19c2e485cd15a2)) (q (w 0x19e0e0850b04ae 0xbc45a98a110625 0x95c342806711e6 0x162c2bc88ef11d2) (w 0xd8c47880350aa6 0x22d442e816706aa 0x77a01ac8e711d6 0x3742384067957e)))) (q (q (q (w 0xdc41eb84ec8127 0xda407340cf87f2 0x1dcc4ed843c8583 0xd56177812a86a3) (w 0xda617681c50535 0x1b9400081c7053d 0xc641b888b08baf 0x150c2a5469f8636)) (q (w 0x197c380c5490a87 0x274011807e8f1b 0x104428240238136 0x8f4047498f899e) (w 0xe9c26581450286 0x8f639687bc811f 0x18ba040c0810139 0x12b422449b98646))) (q (q (w 0x2d1e2d78654955f 0x2c6a3a3c3490e8d 0x16c430d4b1b8076 0x284e1a48a1296cf) (w 0x13ac5b4c98b0899 0x2e2e2d2851c9707 0x2a525e6c9371255 0x14e25efc25b0816)) (q (w 0x19ba1a3c5cd068e 0x1e642774bfb8b96 0x2d6429c4c138c16 0xce25acc3491256) (w 0x14b260ac6890e26 0x224a60bc5b3035e 0xcb434a4c198b5e 0x1d0e19687429837))))) (q (q (q (q (w 0x152a2a2c1610a89 0x13b21bec54906fa 0x14b260ec157096e 0x143c2954c1f8a1e) (w 0x2da42764c218ada 0x295e1968a5696d3 0xdf251aca3509d5 0xf7a611c56d0a1e)) (q (w 0x24dc2e8834507b6 0xf7e4c0853887b7 0x260429e444b8896 0x1d1e02c8746984b) (w 0x19aa1bcc71f06f1 0x2c442214c2795d6 0x295e2328a569853 0x10fa615c25b0c15))) (q (q (w 0x147a616c461065a 0x47a617c50b0aaa 0x1412097c12f026a 0x11d422041358852) (w 0x61c0c4829a9863 0x30d6287862e9867 0x118c56ecadd01c5 0x30de05f815d092a)) (q (w 0x220261cc16701c5 0x30ee15280e700ba 0x114261ec0c50885 0x250261fc4c50d32) (w 0x2dfc4404c41817e 0x231c2b9858d1182 0xc6c2a98371080e 0x1df4392831d0632)))) (q (q (q (w 0x22f42e48c229887 0x5d42804c458cde 0xc6c22c844e988f 0x12540b084ea9893) (w 0x312e22a84b50d06 0x19ea626c9c70515 0x9040a44c4f8bca 0x5445c14c518cf6)) (q (w 0x10bc2814151896e 0x31561ab854898a7 0x177433a4c578bd2 0x316e130809498b3) (w 0xc5a61fc31b187d 0x105c18bc0130012 0x14141f3814898bb 0x317e064828a87cf))) (q (q (w 0x2dfa630c21b0365 0x31725bfc31d0636 0x135433d4c5d8846 0x2ae45f44c638bc6) (w 0x319631f89ee97d3 0x1d12633c8550ea1 0xc645194c6990aa 0x28243ba4c6b863a)) (q (w 0x31b615388989413 0x31be06289411169 0x31c618e86350f41 0x2bda639c63f1821) (w 0x1dd263ac63f05fe 0x3144a04c778de6 0x27ce0b989f298f3 0x233c41b84d50cf1))))))))) (q (q (q (q (q (q (q (q (w 0x31ee17382f105de 0xa2a63ec58b0c65 0xa2a63fc7a10dd2 0x297618c80c914ba) (w 0x226416f894f102d 0x31243a886f3126a 0x2dfa4a7c2c70636 0x2f8c1874c818abe)) (q (w 0x321612a83129907 0x3172643c2a91101 0x280c4a84c5d918a 0x20dc45a82ef1407) (w 0x3226256831b09a2 0x14e2623c48d188d 0xc6c2e5894515d6 0x15cc3194aeb863a))) (q (q (w 0x32362b686329917 0x2542647c31b08a1 0x3144bc4c9185f6 0xc6422988b51892) (w 0x14e431a8aa49927 0xc7418d89e10f42 0x32560bb8504954b 0x1f54567842f106e)) (q (w 0x164c3c082550dfe 0x14cc5bf81c11512 0x22f40e985530636 0xc6c2308a8c992f) (w 0x55c1894a8d8632 0x2a9655288ce9933 0x1402575c55d15d5 0x24e42274c9b82f6)))) (q (q (q (w 0x117c64fc377193b 0x1fd42b3805d1943 0xc6c15282a71102 0x5c42804ca38632) (w 0x1a0c5268c44994b 0xaa444c888105e2 0x28e43b787c3054e 0x12d42f984710e92)) (q (w 0xc7418c831b09ba 0xdca622c8b1116a 0x328c06f8163081e 0x12643aa871b1876) (w 0x2264221843d017e 0xc641cb831b1926 0x1ae422983990726 0x1c943a489850ea2))) (q (q (w 0x11b43fa8c490e9a 0x22d462283739172 0xc6461e43939162 0xe662468b94872f) (w 0x22f45468a991499 0x15ec2b688c71102 0xc7418c85530ae6 0xdc426f843c881f)) (q (w 0x24dc39389db0892 0x29342b2876d0ee6 0x1c6e18e83190636 0x1a1412b8b2906e1) (w 0x177446384070ace 0x1c6c45e8c230b92 0x22c445c82a91102 0xc6418d846f08da))))) (q (q (q (q (w 0xa542964b2988a6 0x30f602c80e69877 0x301633a8c050cf1 0x1e04622c6ff13ed) (w 0x172c57585410c3e 0xbc40e0831d0636 0x120624384808a83 0x30122a0c5411101)) (q (w 0x11742274aeb931e 0x18fc4654c498636 0x14025acc9e116b2 0x7342a64aaf955e) (w 0x1972649c35b0a1e 0x9c43964ca79642 0x32ae138828a9953 0xbbc656c153061d))) (q (q (w 0x31c43748288995f 0xb1c2968655032a 0x32c613889ad0b5e 0xc5a62ec00f18b9) (w 0x16bc5f34317801e 0x105c4628c5c97cf 0xc5e462831698bb 0x29fa462c50f0a5d)) (q (w 0x31342214cb3829a 0x32d6178830c989b 0x32de1f183e50cf5 0x13f465cc4a11195) (w 0x32f60ba84da9977 0x141c0ba8c8909b5 0x32ec65c82a71132 0x323a65cc3a1073a)))) (q (q (q (w 0xbc445a827118ce 0x32262568c89119e 0x32fe46584a109fa 0x330624684591729) (w 0x1f5415280571101 0x3104499881702fa 0x141c0a6831b08b2 0x323c3a489851982)) (q (w 0x231a499ccb90fea 0x2dfc34088c10ae6 0x25362a989e1129a 0x24ce25689331169) (w 0x15cc4588c811181 0x24cc65d4cb98b16 0x22d2499ccbf1132 0x15e44588cbb9946))) (q (q (w 0x27842a98b7f1182 0x33060bd82aa997f 0xe64661c4571169 0x205a1ccccc10a0e) (w 0x276c1448399059e 0x6743ba87730de6 0x32fc44c8271149a 0x15e42b688b1117a)) (q (w 0xc640e98b7f1182 0xe662a989e1063a 0x3224552cb8d1549 0x226446088bd04e2) (w 0x2204152857b0b0e 0x154c4f0831b0732 0x32fe178829c8733 0xe643194cc184e2)))))) (q (q (q (q (q (w 0x1e0437f8cbe8733 0x22641528540997f 0x32562688c948a83 0x15c56787d5106e) (w 0x95c3c081e10dfe 0x1fd444081c116fe 0x20da662c2a7054a 0x226415589f113da)) (q (w 0x7045bf87810dfe 0x18cc2a98cc503a6 0x24d2663c3990da6 0x232c5ba8cc9858e) (w 0x220415485870fea 0x233c6628899198e 0x18cc2a986e90da6 0x14e25bac3990eda))) (q (q (w 0x154c5ba85cb197e 0x9c418e831b0c66 0x22622a0cb750a82 0x22f44408a4d1976) (w 0x15e42b6857b1162 0x1db431985411182 0xe6618e83190732 0x233c41b82fb1405)) (q (w 0xc6c26484cb0a83 0x13342a04a03895a 0xc6c5018317099e 0x18ca2a0c8b5095a) (w 0x323c3a6877d1972 0x150444c82a51102 0x22c22a0c4ad116a 0x162c2bf8c9700ba)))) (q (q (q (w 0xa9c44087f50c66 0x31bc3fa4a03854a 0x2dd644c814d0636 0x5ec40b82cf14b9) (w 0x2264138848d16ea 0x150427e85051406 0xe644638c8b1182 0x330c53643999266)) (q (w 0x6e44608aed117a 0x26144f081e11902 0x1ca4390871f0dba 0x1f5412c805b06ea) (w 0x10641f088c71162 0x126c18b8c5d0822 0xfdc18c831b091a 0x220a2a0c6330aa6))) (q (q (w 0x230457685510c4a 0x27840f08c810372 0xdd4394871f0dba 0x22c43ea825900b6) (w 0x10641f283e1118e 0xc6c18b8c5d0822 0x10ca499c3f70632 0x253c2c287f502fe)) (q (w 0x87430888b50b86 0xe9c32086590caa 0x154c2a085011266 0x150646583990c66) (w 0x32e428e85f9118d 0x30d431988bd0aa6 0x9bc30f88c10ce2 0x1f0c150829d0382))))) (q (q (q (q (w 0x28e437f876f0efa 0x30fc3a887490e9a 0x233c41b82fb08a2 0x120c26484850996) (w 0x12b41f188b5062e 0xc7418c831b0a82 0x163431944518732 0x232c24d88828a83)) (q (w 0x24cc32088ca9267 0x22042a086330b0e 0x2784552454188a2 0x9c402c83750e3e) (w 0xa9415488990fea 0x22f42a983190636 0x24ce2bd88c10b0e 0x231c45887d50c66))) (q (q (w 0x317420883e30832 0xe641fb8541062e 0x2262228c4511102 0x25322a0c2a51912) (w 0x18fc4678c710532 0xefc1de86550c66 0x1c7c36e81e11196 0x16c12c83750e52)) (q (w 0x12b42a088810ace 0x22c41fb83190636 0x1f5421188c7083a 0x15061cc8451084a) (w 0xc541ba8a0f0e11 0x220412b868100b6 0x18cc46785531266 0x195432e863f058e)))) (q (q (q (w 0x14040a683190636 0xef41fb85411196 0x231c20e88b1077e 0x114421287d50846) (w 0xdcc45843758732 0x13741ba8469116a 0xdcc54688b886e7 0x23021bac7250aa6)) (q (w 0x16442bc888116fe 0x154c3be83751162 0x1fd4624803486eb 0xe661b988b9054e) (w 0x1de43b78c6b1132 0x220446088bd16fe 0x154c2c885790b0a 0xe62228c3750e9a))) (q (q (w 0x2a321ccc3750e9a 0x1506640877f0e4e 0x154c1cc856d1182 0xdcc45c84511162) (w 0x22c42a985408733 0x15061b988b908a2 0x22642a0840f1181 0x22e422888b10732)) (q (w 0x2d6438f439986e6 0x116c513869f119e 0x22042bd88c1116a 0x114445884070732) (w 0xc6c2a983750e9a 0xdd61b988b9063a 0x22643fa816718f1 0x22e418d82a50552))))))) (q (q (q (q (q (q (w 0x134c18b439986e6 0x18fc5a78b8518f6 0xbc417788cf106e 0x95c0b3831305ce) (w 0x205c46582df0d0a 0xc641cb8c371132 0x1c3c4c283731172 0x312422e87510e92)) (q (w 0xdcc45c895f0fea 0xc5e1cc888106ea 0x18cc6518b291131 0x32043fa88cf1182) (w 0x24dc4f08c49144e 0x116c2b3869f0e3e 0x220418b88b1080e 0xdcc45c831b0732))) (q (q (w 0x95c305431786ea 0xc5e18b88b486eb 0x231a1cbc9770cdd 0x2c52207c31718fa) (w 0x292445e88cf0c7e 0xc6c5bf81c10ab2 0x22f2228c3731172 0x266c58a85a50a46)) (q (w 0x148e18e83190c7e 0x12d417886830d31 0x65431682968a83 0x233c2ee85230f1a) (w 0x220422888c10a82 0x1dbc3be88990732 0x1d243a680b1018a 0x59c6248941129e)))) (q (q (q (w 0x103c229846f0fea 0xdcc45c831b1196 0x22d418b88c70b16 0x1dbc5268c6c881f) (w 0x103c4588cb90ef2 0x22f42c68881063a 0xc6418b88c70afe 0x70452444518c66)) (q (w 0x233c59488c08a47 0x24dc4f08a271902 0x22d420788b10636 0x114422983731172) (w 0x19543128cb08d33 0x1a6439e8b95091a 0x1c6c45e88cb0b5e 0x103c45882a71132))) (q (q (w 0x22e418b88c7116a 0x1a66228845306e6 0x29b439384df0d3d 0x1d043a6877f1256) (w 0x310c65c88c1117a 0x1a642a985730afe 0xc5c46383731172 0x22d4229840f1162)) (q (w 0x233a228cc8708a2 0x308c31985dd0726 0x32045ce88c1117a 0x1df462183991102) (w 0x231c624874d0e4a 0x11443fa8467062e 0xdcc45c840f1162 0xdce55a80e4862f))))) (q (q (q (q (w 0x2c521c9c2df1359 0x22d21ccc63f05be 0x104c30c4317862e 0x11460b0830e881f) (w 0x14aa034c06901ed 0x137e315852f18c2 0x2d1a34cc2e70619 0x12345d9469f8c7e)) (q (w 0x13345e4471b8a3a 0x238422b88f08eff 0x2ae41e183408fab 0x3144a147f5870e) (w 0xb1617e82c4902f 0x24ce2518079023d 0x17ca4a6c235086d 0x97c30a494f869a))) (q (q (w 0x25de32e8a310bc2 0xd24501c1d706ed 0x11d41cd4a4995fa 0x17742a74a4d8772) (w 0x29ae33f8a6a94bb 0x85c546c02b0365 0x1954312852d0a56 0x2332552c5af135a)) (q (w 0x105459848cd8cfe 0xd1e2ad83469573 0x2ca60b481570f99 0x1a4a502c1671409) (w 0x1e92598c0b90196 0x2014004800f0026 0x104420e800e8f4b 0x2dd649b844c96b3)))) (q (q (q (w 0x195410e82b90401 0x243b54b7f8cb2 0x31a4220476b9236 0x1eee3dd828a972b) (w 0x69a4dec0d91379 0x2a3c00086cd1712 0xfcc2f846cd8dca 0xf3c1a94b9d8482)) (q (w 0x1b4c49d829e9793 0x21cc12b8b5f187f 0x6240c385530b16 0xa9442686331887) (w 0x10844cd84a89893 0x4dc04a8097042a 0x1dc08e81250206 0x19e417f82d5144a))) (q (q (w 0x1f3c43d882f02de 0x12b425a84b7101e 0x2c405f804900ae 0x18d407180e7089a) (w 0x1bf439686b71472 0x21740b3829f0dee 0x3124229846910c2 0xa9c15287ed109a)) (q (w 0x21b40c18189030e 0x28e459a41838316 0xc32254c9510dfa 0x2f5c07147cf8e0a) (w 0x15c12a8bda90db 0x61c1a4853c97af 0xcb42904bdb8316 0x31760c581851893)))))) (q (q (q (q (q (w 0x307a630c25716bd 0x6c419f4c6d8b5e 0x16bc296852b0942 0x21cc432850f135a) (w 0x157c2b3856510d2 0x154c152884d10b2 0x2b82637c55315c2 0x31b44324c718aa6)) (q (w 0x159c2b2886910e6 0xa5463888590abe 0x154c152884d18de 0x114c0ad8a8698db) (w 0x18fc4f78633101e 0x24ec35b89f710f6 0x61c0ef86d30db6 0x213463681850312))) (q (q (w 0x2a1e15387ed054a 0x2a1c02e8ae110b1 0xa9c3f682a5109a 0x77a621cc43150f) (w 0x310c42c805d187e 0x1fb40c28189030e 0x2af2621cc6d054e 0x217457e834908be)) (q (w 0x15ec42c886510d2 0x310c42685910b0e 0x61c15387ed150e 0x2986530844c950f) (w 0x216255ec1af1561 0x39c0c1c05d0306 0x114c14f86fd0d6e 0xa9c3f681670c66)))) (q (q (q (w 0x2a1c4308189030e 0x77a543c2a5109a 0xa7c37d868d0306 0x21340c28189030e) (w 0x60e5438553054a 0x60e0c182a70fd9 0x14ea543c5dd15a1 0x287c3054be197c2)) (q (w 0x2fae0e58bea943f 0xd7a0c1c18310ed 0x31b62a58c4387d6 0xa7a207c5e3081d) (w 0x1e32637c189030e 0x278c62e4c798bba 0x2164432886915fa 0x61c2c5857f0ae6))) (q (q (w 0x260c63749e38aa6 0x60c4288185150a 0x269e23589a698df 0x277a63dc6f30511) (w 0x87c2e149df858e 0x124c5c74c818792 0x2d7c1828288971f 0x1bfc36e86f31866)) (q (w 0x6242af8bdb0f02 0xc160c18851030a 0x159c2038a1f18c1 0x19dc43985c904ae) (w 0x2904173887b150e 0x60c42881871866 0x21cc2b38c60943f 0x12345368865162a))))) (q (q (q (q (w 0x1a3414482c70cb2 0x1bdc37d89c1130a 0x21440c28189143e 0x1bdc5204a1f8306) (w 0x18d431f872d10f6 0x21440c58189030e 0x11b4430418b8306 0xc144348633143e)) (q (w 0x21dc0c58c6f0fda 0x287c4af8858943f 0x218250fcc6f0fda 0x2bdc24684ad09d6) (w 0x21ec4178659169e 0x27c416382e7060e 0x1d941448c331482 0x1b4c36d89c11276))) (q (q (w 0x278c4398c610daa 0xaa44268a1f0aa6 0x1fb40c28189030e 0x60c428818b18de) (w 0x129432c46db90ee 0x324163880f143f 0x6140c4828d0512 0x20ba0c2c18310a2)) (q (w 0x27c443d82e715ee 0x1ba449d8a41145e 0x21840c2c18b030a 0x60c428818708aa) (w 0x61c0c2418990ee 0x60e43b818310a2 0x1bdc2b2876f18b9 0xb9c6118c3310ca)))) (q (q (q (w 0xc144348a870bba 0x278c319846f10b2 0x1a0c342887b10e6 0x60c43082a9109a) (w 0x1b6c43b8c6f0fda 0x1bcc3c041838312 0x61e4cb86d4830b 0x141a0c4c25d15cd)) (q (w 0x18dc396418b87c6 0x1b6e0b38314860b 0x31e23f6c9c70881 0xf942fa480f8ae6) (w 0xcfa2fac6150c36 0x108c30d482f8056 0x1284653484d8b6a 0x60e0c1885c90a3))) (q (q (w 0x24ca18ec31d0a19 0x1654526450d82fa 0x21762bb8bea90b3 0x2e32430c55d16a5) (w 0x53c3d848658aaa 0xd560a983548f63 0x2e1a434c63f1709 0x16543c348738aca)) (q (w 0x146e0ab851a8f0f 0x2f5a43bc45715f1 0x13041ed487b82c6 0x24ce25a8b6887b7) (w 0x2d5a4bbc57712ed 0x119443949978ab2 0x278e1d88bc090e7 0x2a9228dc6830a35)))))))) (q (q (q (q (q (q (q (w 0xfec1ed4a4d8afe 0x24ce341893287b7 0x10f2552c1671745 0xfe40278b3116c2) (w 0x60c1b8837707fe 0x123c249839a87ff 0x28ce2858a3295cf 0x2ce0c180bb0165)) (q (w 0x2fba05dc4a50725 0x285c3fc43938026 0x32040924a1795ea 0x1bfc14f4b538cba) (w 0x2d7e0e0827116af 0x88c11689a503b9 0x88e4cb81c10ab2 0x26960e08271187d))) (q (q (w 0x147c1db85fd1735 0x7745af87750a42 0x15643548785134a 0x9c4111850b0382) (w 0x60c4cb8597033a 0x1aa61db8b968447 0x88c354863b0e61 0x148428f85fd040e)) (q (w 0x20c18b8b5f0eea 0x7042ac81dd132e 0x16a42ec42078a16 0x60c3c58597151e) (w 0x18ee18e87a08bfb 0x10f2354c1a30519 0x1e1622b832d1452 0x186a3c5c1831829)))) (q (q (q (w 0x271c147426784ce 0x12341638441134b 0x41a514c6550cae 0x48c092800502e2) (w 0x26ea083cb45036a 0x184a5a2c641093e 0x1cfc57e4b5f8706 0x292652485208e7f)) (q (w 0x1d044f087250ee2 0x142c22b8a6d0e7a 0x2da61e1865c96c3 0x2e161a486e101c9) (w 0xf044174b8780ba 0x2b9a5cbc52d171b 0x60c53684431662 0xa3463b85209747))) (q (q (w 0x2f5e4a480e29783 0x14e2548ca910a75 0x265c44445398692 0x142c29c4bdb91ee) (w 0x1cde483873697d7 0x2cfa5f7c49b0942 0x28542f2821d16fe 0x19542da87370992)) (q (w 0x241c3bf8bef12d6 0x35260ac63f10ce 0x131a06ac00b0006 0x113a263c6df0eb2) (w 0x169c28e47598692 0x317613c829e9867 0x23ca115c22b0bb5 0x212a630c4bb096e))))) (q (q (q (q (w 0x3186630883d096a 0x1402637c5eb0cf9 0x2f8c186418b8316 0x19ba63bc2f104e2) (w 0x16a44d949a99352 0x60c290851f076e 0x18dc25e8668876f 0x320625f844c98f3)) (q (w 0x1952643c71d06a5 0x39a644c8830b7a 0xec42754c8f82a6 0x60c26b4c9789da) (w 0x1fde0c187f689af 0x1a2250cc1831431 0x60c34946898306 0x29c60c18a708d27))) (q (q (w 0x1b92000c1830001 0x60c37346e58306 0x2a3e0c18a8e8dcf 0x2f520f8c18303e1) (w 0x60c4d94bd58306 0x2f2e0c18bca9367 0x2d92169c18305a5 0x60c5d54b658306)) (q (w 0x175e0c185d69757 0x2cc23ddc1830f75 0x60c3664b318306 0x1b3617a8cac8307) (w 0x12ec559815714a9 0x722651c2f50d06 0x4a2653c0010da2 0x1b0408580b901fa)))) (q (q (q (w 0x13b464b83d30736 0x1c14361859709d6 0x1b92085c70d0eca 0xaa43fd43d38002) (w 0x4a264bc8870d83 0x65c64b40a38146 0x7c4117812a992f 0x165c09480fd0d7e)) (q (w 0x115406484bb192e 0x27943368639018a 0x1b0c05186830cde 0x1c1417a84bb02ae) (w 0xbd43418157061e 0x2acc0ab89f51946 0x28e17a86830976 0x15ec2c88b191225))) (q (q (w 0xc5c08541f18b1a 0x18e465180a3061e 0x19bc0ab89e50cda 0x28e34184bb05ea) (w 0xc3a085c0c514a9 0xbd405187c50e1e 0x2f82051c68302ae 0x1afe28585cb0aaa)) (q (w 0x1b3a361c6890d45 0x182a0d3c1a70002 0x2fc5eb49f5880e 0x240434289269633) (w 0x1a0434188fc992f 0x3c3d34c97992e 0x1e9e47d80130012 0x328e2da841f0c25)))))) (q (q (q (q (q (w 0x1e92656c6930735 0x2f2a658c4a7093e 0xd141b84cb985d2 0x188429d43f987f2) (w 0x32ee37f89e1053e 0x48e091812d0249 0xa32096c3c116d1 0x63c5404b69833a)) (q (w 0x32fe22c844c9503 0xa24145801d034d 0xd2c598831c9987 0x54c5eb4cc58692) (w 0x7cc0fd82e2998f 0x12cc257872e9997 0x317e1678c5e999b 0x195a667c3291959))) (q (q (w 0x14b2668c59d0b46 0xe8c2958cd3905e 0x152a1d1c5a10b3a 0xf41af4cd58372) (w 0x335e2b5854a807b 0x152266cc19d03c5 0xd4a66dc54b008e 0x28ba66ec72f0e22)) (q (w 0x7041504cdf8382 0x338e06280e499c3 0x392672c27f0c5d 0x188429c4ce78d72) (w 0x33ae51b879c99d3 0x88a676c6771245 0x337c14482f7041a 0x278449d89c104e2)))) (q (q (q (w 0x1b543b7851f0da6 0x88e2ac850b033a 0x24aa504ca090a3d 0xcb45b04cef9302) (w 0x33ce11181dc99e3 0x9c40f189fb0511 0x1a4c6434cf5833a 0x16742d18654990f)) (q (w 0x33e6246891f19ef 0x2a362968a8d0a55 0x184a67dc04303a1 0xdf447d8cfd885e) (w 0x33fe2d0859d0b3e 0x340602280410605 0x7e41368cff04d5 0x7e4136857303fa))) (q (q (w 0x2acc14d4cff83fa 0x11a41af4d0392ae 0x15ec0f3854a9a0b 0x79e67f85a10b3e) (w 0x33fe104820d0a3d 0x201447d8167127d 0x22a4154845309e2 0x1954152863305ce)) (q (w 0x167c2d18a1515a2 0x1b9a683c91f0b3a 0xc32684c2c9059a 0x33e45ca4d0b932a) (w 0xa9445480c504e2 0x2e56683892305e2 0x2e54683c2a91009 0x341c22c88ec972b))))) (q (q (q (q (w 0x6746794b95972a 0x27fa679c5590382 0x284a683c16700ba 0x1c72509c8ed096a) (w 0xcb45194d0d8d26 0x1b0e36180609a1f 0x23b2688c34f089d 0x79c48884ad1256)) (q (w 0x33c44764d13926e 0x157c67c83a3120e 0x10b40f3891111ba 0x2244135826d0c26) (w 0x7f42cf81f9172a 0xa9c454426b8b3a 0x70436981dd033a 0x79c48882431a26))) (q (q (w 0x9ac2bf89070aa6 0x7f40fc81d304da 0xe8e2cf85a30cea 0x247a5cacd130e09) (w 0x2e5418582c71336 0xb9c121859d02ce 0x2e541d18804972b 0x167c2d186770cea)) (q (w 0x2e560b383128747 0x9b42fb83a31619 0x9ac0fe81f903a6 0xe8c0f588908747) (w 0x134418041eb84d6 0x7ac47d86770cea 0x7fc0fe859f0b46 0x174153880483d7)))) (q (q (q (w 0x90c6798a891152 0x7ac49181e71222 0xd242bf89071122 0x7e413685f7161a) (w 0x79c488826b03fa 0xe8e63d87c484db 0x17445480c5165d 0x241c1968167006a)) (q (w 0x9b613688ec9513 0x33dc246845714d9 0x14e43bc8985123e 0x142c2c888dd0aa6) (w 0x246c2e58587120e 0x248c135826d0b1a 0x23b40f3891103d6 0x168c1638b1683cf))) (q (q (w 0x28640ee41eb8b3a 0x9b6373879084d7 0x2a631780a90645 0x1d2a58bc55f16c1) (w 0x2523bbca3d0eee 0x1f8441380f50236 0x59c0b48161100a 0x4c409f868514a6)) (q (w 0xb9c180845311f6 0x19dc31984ad09e2 0x246c0ff81fd142a 0xb1c2cf81e70c2a) (w 0x167432a848d19a2 0xdf447d413f8b46 0xb8c66f84a51222 0xaa415388911152))))))) (q (q (q (q (q (q (w 0x16840ff859f03f2 0x19bc25a88ec98f7 0x16841be89110b96 0x167c0f386151236) (w 0x250c47645a18b3a 0x23ec2528827017e 0x1acc63d88050b42 0x1c14384893b12ae)) (q (w 0x195466882c7061e 0x248c17885a30b3a 0x1f3a2d0c91f027e 0x31ec448893b04ae) (w 0x209a3e7c2c70552 0x59c0ad88fb094a 0x1a042d087cf100a 0x195409f892305e2))) (q (q (w 0x246c2d1891f19a2 0x16742cf81e70c2a 0xb9c1788cec827f 0x19d22d0c59f0b46) (w 0x1f3e2cf85a309a2 0x2a52476c2531365 0x24dc3ac4c7b8b4e 0x28cc37a8cde99db)) (q (w 0x2c342c6832d1122 0x1bd609f85531236 0x139a43bc1c110ed 0x33ce203845b096a) (w 0x33de23280c51699 0xdc229cc9ab0a71 0x26ca4d5c51d1532 0x344e2d48cf98b4e)))) (q (q (q (w 0x16742d184a50ca9 0x28365068ae89a2b 0x283268bc7231769 0x119c5294d198692) (w 0x1bd44544d1b82ce 0x23ec68d8805054e 0x1954163848d09e6 0xb9c5db84ad1336)) (q (w 0x2c342d189230cee 0x79c2ce859f0c2e 0x15fc48385731222 0xa2237ac13f1236) (w 0x1bd448f4d1b9306 0x59c2318a528deb 0x19dc1738bb7095a 0x248c4cd82c70b3e))) (q (q (w 0x168c2ce8655091a 0x1f3e3e783009a3b 0x7fc0fe8d1d11f6 0x167c2d189230cee) (w 0x6741444d1d923e 0x24442b689071a3f 0x1c1c49d89c119be 0x9c4690c30d0e0a)) (q (w 0x2244454825703d6 0x347440282a9054e 0x248c33b82e70dea 0x1bd609f859f0b46) (w 0x168c32a848d1511 0x284a544c4670b3a 0xfdc2a9816708ce 0x79c2ce859f0c2e))))) (q (q (q (q (w 0x15cc488880500ba 0x2c3448d858d1122 0x295a509c6f5027e 0x209c18a8707130a) (w 0x195468a82c7091a 0x34762ce85a319a2 0x58c5ffc2f117fd 0x23ec21787e104aa)) (q (w 0x2244488805d1426 0x2c342c685730c2e 0x79c2ce859f1236 0x201437a813f0aa6) (w 0x1bc44ed8a568fc3 0x23ec0b3810a9427 0xb8c17882711a2a 0x7fc0fc82a51152))) (q (q (w 0x334416388050dea 0x348e430891083f3 0x1d9446688dd0af2 0xc54382870d13c2) (w 0xb1c40286f502ce 0x167432a848d19a2 0x224412b813f0b46 0x348a466c7e103f2)) (q (w 0x2374382857913c2 0x209c0ad8d1d062a 0x1bd446688fb1a2a 0x4fc66882c7100a) (w 0x1f840fc889104ae 0x23443cc89f4919b 0x209c0ad8bfe99a3 0x17466888fb1a2a)))) (q (q (q (w 0x161448888dd0b96 0x95c46689070ada 0x195424681f91122 0x4fc2a9859d0b46) (w 0x7e63f088050dea 0x247a3f0c9d70619 0x67468d41f983f2 0x24444838cdf119b)) (q (w 0xaa444885730afe 0x4fc0f586f505e2 0x7e415388a904e2 0x246c12b8d2091bb) (w 0xbc40f5827111ba 0xaa415388911152 0x7e609f86f503f2 0xd243b08a0f1769))) (q (q (w 0x59c2338a8909d2 0x195424684f311f6 0x24442bf85530b46 0x167c30b83f70ae6) (w 0x224458681e70b3a 0x12b409f891b0b1a 0x2cba0f3cbb7123e 0x56c05f832d08ca)) (q (w 0x345432a8827091a 0x79c34188fb123e 0x7e42ce85a300ba 0x241c2c68891161a) (w 0x79e09f891b0afe 0x337c0f582711199 0x201415388a90b42 0x2244488890703ce)))))) (q (q (q (q (q (w 0x246c2c685730afe 0x1f3c568413f827e 0x1a0448f88fb1246 0x7fc0fe859f0d0a) (w 0x2d3209fc13f03f2 0x14f20f3c0c5065a 0x9340f141eb9432 0x2d407241f98332)) (q (w 0x67c19b852083fb 0x169c4f1860c83ff 0x167602e837a89e7 0x167e54781bf14e1) (w 0x26ca2d0c2570619 0xcc22745a38926 0x1f3e01b86928deb 0xc3a402c3b10c19))) (q (q (w 0xbac372482785ce 0x6e4150489185e6 0x233630e853a9153 0x113246ec5cb15d2) (w 0x8b429d48fb896e 0x75414442298452 0x1bfc379830d145e 0x6fc00041d58e1e)) (q (w 0x24460b48c84920f 0x1b9248dc985148d 0xdc0f0491f8332 0x182a1a9c3530066) (w 0xc321eec3dd07a2 0x34345e4410f821e 0x275e68886929247 0x208c48a8c65122d)))) (q (q (q (w 0x2ec421e4a8991ee 0x1d5424c4b0d8666 0x2f2422446e38dc6 0xe6c199843c9763) (w 0x165c6564bb595ce 0x2ede0e0899718ba 0x15325e4c03703bd 0x18fc4164bff8372)) (q (w 0x32164d68b4705be 0xf5c00d83670e29 0x32fc618844f01ca 0xd9e2208443076a) (w 0xa3a668ca191535 0x4c3d44d0d859e 0x346e62988aa9a2b 0x3456004800f1a29))) (q (q (w 0xa3a55bc333156d 0x2aca68ec2cd0342 0x31944044d21860e 0x1fcc3fe880b0fd2) (w 0x348e26487a498cb 0x22bc451869f1155 0xd146564d25915a 0x6f44d94d27865e)) (q (w 0x1a4c57341bd869a 0x18a42d28bbe9a53 0x125c6564bbf8cba 0x2ee2695c0c70922) (w 0x740f14bb9802e 0x16643d04017802e 0xf64302401d8b36 0xca41cd43cf879e))))) (q (q (q (q (w 0x91e1238a8e9a5b 0x34be0cb82cd051d 0x19b41ec86370735 0x18dc3d043d98cde) (w 0xcb41948d27198a 0x65c365466d8172 0x2cda365c19d04e2 0xce2698c56b0bba)) (q (w 0x1d543558717068a 0x1aae1da84990ea6 0x2a3a38bc17b134d 0x16b2124c2510492) (w 0x93c12342518772 0x23d42528820848f 0x2354252881a849f 0x16bc2c085308b5b))) (q (q (w 0xb34164826a8ea7 0x110c1da878a84d7 0xad439947558882 0x34b421e447788ee) (w 0xa6c15b87a08e67 0x127c253876a856f 0x349a696c82916a6 0x26d2693c3290696)) (q (w 0x85c59f8a150572 0x18fc58a8753031a 0x19043b34753827e 0x1c5e2528716936b) (w 0x2f2259fc1751019 0x20125e4c44f0066 0x1a62402c6e30772 0x11d44024699858e)))) (q (q (w 0xa0c3d043dd87ba 0x201602481e08507 0x70466f86670a7d 0x704332863a8ccf) (w 0x126231dc29f053a 0x177466b449988ea 0x13c1bb4cd78a1e 0x70429f43778696)) (q (w 0x3e607c86909a67 0x126c250877f1a29 0x22844578d251156 0x1894295477f827e) (w 0x349605b8d2a9a2b 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1823994134176776196),(4,1053962173398220933),(7,1053962173398220935),(9,1053962173398220947),(10,702641815212294172),(11,10920940892388331790341),(14,27716837426),(17,515044718053547161499015979150),(26,8412530502476195242009),(30,113263121064073),(51,11474343210751126437896),(52,65289410570967669760229511),(53,4746623650774252489188737853563013),(58,435807185773826451725500874887),(64,7674638256168252801039),(65,1612345298226110505),(71,557139212270719285252192338054),(73,123159866572825),(81,572010483016966175),(82,1950086128187113491),(84,1126024166287753365),(86,12081062043),(89,14942159953224739758086),(93,9335137994716411764893),(103,58492684761830381863098606585945554976),(106,98966516703367),(112,3394597243923630030856),(124,15827531612268540362771),(130,9224371956933029240979),(131,310374907631947240924395466014091417723028),(133,38687913894178391631069209),(135,96718788214902771012575253),(145,67405731857672160349945996),(150,139101979844796),(151,67405731727066671241920652),(154,8892344075504450085024),(159,235),(168,38689205310397983312044061),(193,421967749281312230811522467259221696200708),(194,2941237),(195,1337598229742911508),(196,62870599741582824055120008),(197,1013430876934627488),(210,10773132750418941878276),(211,247607956756593339174915981316),(212,10773348927599370608644),(217,810742502202318980),(218,1026915284316102788),(219,1026919682631049348),(222,144296839210555928168030771995941166981159),(228,10847144907794660253702),(232,95668787273862),(234,130870942619022643610140713),(243,15385039469419541471257),(245,3991977687542609296293890848450006720660520964),(248,128104446951495),(252,10920940921525658525704),(254,1261056275853238280),(255,13134550210374361489413),(259,886454532439467931273647169572),(273,10957937993567776972841),(274,14093889002893576904751),(275,10330573020586693566469),(276,13208337187768711503919),(277,13503584176538181550119),(286,210564664803378),(291,14610298719827592028177),(292,14610330271413866733609),(295,9335079443514820132892),(296,1639370194458222636),(307,8892393620597372199057),(309,3300654586388159899675400504979053442463055876),(310,1652879341253935148),(319,102266662445202),(321,15237560097918792671269),(337,170432557203494),(347,15238406774648604082214),(350,1135011022027194523),(352,84628054364812721866932249),(353,1144046262788087982),(354,77078245219249011094184093),(361,32038784983802034472189980),(362,8633927506343123763357),(365,3481969),(366,1148557009375109293),(370,11806492700914517016593),(385,76774980683611986398986382),(386,1878070870179274802),(395,67),(398,224307217989731),(399,108312969494662),(400,896305396087570564),(401,14631461010),(402,626461136084909589234153734276),(412,11953940561512800755716),(415,112163609419908),(416,125358017388676),(419,13208377720165357969481),(424,196269000294468),(425,6612798422729536300421297610293289),(426,1288081172555046926),(431,113263121064070),(432,126457663250566),(435,56831393532348857358359814851365380116),(436,170431214927919),(441,1535775853122846728),(442,111225898279995991730552873),(443,812120101089538250969568321543),(444,124523196739434889154707464),(446,1071984270166999137),(454,8560262140434176327816),(457,8634058124478226407589),(459,2596462899286431431994423353262112),(460,9408979020804116619421),(461,15053020595190753755202),(463,923326993851793540),(465,1724911646188912676),(466,932334193106534532),(468,986377388634980484),(469,119860593524899),(475,3969686470582679748221268326546125840978395172),(487,111225898279994892218916935),(489,262463237744553761983627837444),(492,67798375982450341819159346552366448702),(493,124826276857160326758129737),(494,500916914047728736808634654312452399169564),(495,12654961887705280823366),(499,557140121031335525053537443990),(508,812120101421584155593287475268),(511,31060567259791251540058258034441628011458411700245),(519,9408924972659309617328),(525,72845418376549429549342860),(538,8892393620597372199081),(539,1144046262788145326),(549,272378244514564324466952429638),(552,11806492721256891645981),(571,1837537925454864445),(572,106389051204313616998465563),(573,977380085454143540),(576,1013430327178428571),(581,75566055071195379098968221),(588,12839366273099119558684),(596,423386198628089909),(611,2555846082366163931527589801771038),(619,63473233261632646693503998543599878188),(623,70126147096801536703266948),(633,8458675967281456266927013980905520),(646,8301958157414907936913),(648,15436906723),(650,15385134056558467522610),(653,572017632325533727),(657,38387195238941208670158889),(668,111527465611576750140743753),(672,188574767784023),(673,8781695141208057766014),(674,4722803379867625103389),(675,579423947990079194407487381654),(718,812120101089506725772176728089),(719,2150098843603384418182525842767876),(720,11806492730052984668201),(721,2150175606465544500002193808932908),(725,1639371844329504812),(726,9335047906772287815708),(732,72846562326915467196104877),(736,2810177),(737,1080994217999302828),(738,1135039063399170220),(739,623994626362167588914137268428),(747,51509735027119074660946957828498800644),(748,13503584177088541343790),(749,13503584176538181550126),(760,1080995317645164718),(761,1540300898059345990),(762,76775681939149551442460846),(766,980486596373007170792585642030),(785,235303676428338),(788,9335043396581295685780),(797,1022661794320878137077051834409),(798,1783494729926393914),(805,1144052860663316666),(813,344405636788797412577180640848649682845841),(819,7261870199318887106998354420604969),(822,4605276764553005210012924943816417639674322950),(836,1751936540138848260),(837,67103463518287554891923598),(838,3481897),(839,257518126310462718574569136136),(840,1932071729677631507),(841,1842008532686258180),(842,229254349127748),(843,229254349127700),(844,1441256896803635248),(845,3800452665933491150889),(846,576530577130856479),(847,1148557009375502556),(848,8560320698774472663204),(850,3318025),(851,5132046387553528947709637396234402),(852,11363649242107861958661),(853,144296340871766825958790567160883603275780),(854,3318037),(857,3449113),(859,3514649),(860,3547417),(861,3186971),(863,316951037621258201802096492582),(864,11342102552),(865,178283313818643190094904737796),(866,30528845325008547973685277),(867,3547423),(869,421971238626495623837709520239032994414596),(870,11806492737749431607321),(875,3449129),(876,4685981957009013284902),(877,11806492721256757329945),(878,3547433),(879,14499618272979467206722),(880,154487289995334),(881,262472305979671133941301526556),(882,1819512527466643500),(883,1842030525603495980),(885,2531609),(886,18740564052032768300023828),(889,3547445),(890,1540279456910876679),(892,3137847),(895,3547447),(896,1071984270166999166),(897,756685010740740136),(903,3547457),(904,3252551),(906,2150183033198643116711202311913476),(907,9335137992515777699993),(909,881489781753121847771413585988),(913,3023177),(914,3481929),(915,3514697),(917,14942340130748496445506),(918,229256362475570),(919,14610298737421724516418),(920,237502699683890),(921,8276064949556524417626995826434114),(922,1819523526945357882),(923,1026940575633997924),(924,900800198816596040),(927,12581143384562709635110),(929,32644834507276465109278756),(931,21270224078383899693974583369707757585),(933,13208364209916567396390),(935,31435871735624143372533798),(937,77078356138427326098120900),(938,6896266879848449680114073011798020),(940,1540287703315832905),(941,138548264091780),(946,3514721),(947,1144034165945630846),(949,1080983771162443888),(951,3416421),(952,3481957),(955,272378244514577812723161440294),(957,3449191),(958,3481959),(959,76471199486006963150258228),(962,31435797966662247714988040),(963,32946918338680239438708780),(965,247610980104290664207699984388),(966,1148548762434330850),(972,3023201),(973,316946806196354540473571155985),(976,227057339220018),(977,1035908187637710950),(978,981897982155882520),(979,1008926177124515936),(980,810728206269186100),(981,1013430876934242399),(982,881506399244266231986032812052),(983,1400653572999610400),(984,29140279615517),(985,107598382910851808959569961),(986,126034354072493372836585513),(987,138548934582325),(988,3137845),(989,51177427936563469212387987540404125700),(999,15089756444154457636868),(1002,16913072217),(1008,1724949030188318768),(1014,169880721227796),(1018,71637415128356456089854150),(1019,51177427936563469212387987541813526534),(1026,10921089541962830520358),(1031,140203907670242),(1035,1261055727976579097),(1036,20804157471),(1043,1441256892709437472),(1047,112163609419941),(1048,711649014467035166),(1052,1265544484197122068),(1062,9335137996365679403184),(1064,9335065929974206136480),(1066,29058646066),(1067,626470506108633892545019322524),(1068,15053034108739421585474),(1070,1085494517078286505),(1072,13208440776058035019817),(1074,13208440776058035019846),(1076,140204712763580),(1078,38688873133881270865174548),(1080,9408893443614701092999),(1081,12101519019901194674201),(1083,4685981958110806876201),(1085,38688873133870825034907665),(1089,9335178533160573698252),(1096,1819524075560099884),(1101,8486403092793753395252),(1108,20805115966),(1113,1148557008100081822),(1115,8855473082259450224692),(1117,1144039663100477509),(1119,20804182047),(1121,109961766567999),(1122,1044962122512498852),(1124,32988905857044),(1126,13208422760010325221414),(1128,12987016787981905764377),(1134,7748766872353378643851472991404070),(1142,2292174755704676234238832587186222),(1149,1540284404780949535),(1155,14942159959822749024260),(1160,11806492721256891490321),(1165,1878054376833458205),(1167,122105418945716624359235621),(1169,252564251418715710793019604996),(1173,12618036870511575359561),(1174,12618036870511172706383),(1175,107901352276055761768742960),(1176,1860038329056813126),(1177,4685909892270431797280),(1178,169328817643545),(1179,3383639),(1180,2810185),(1181,3383607),(1182,3246906201042646671368),(1183,396350855626096665),(1184,391851652635893780),(1185,1261055726567235604),(1186,14093884496544566927422),(1187,396364600662442022),(1188,154487692656727),(1189,3468379739159299039249),(1190,1144046262788145329),(1191,12618144960201368461391),(1192,20804255797),(1193,140204713017564),(1194,1531274456679915540),(1195,3383679),(1196,188022327418950),(1197,4722938491705274064958),(1198,4722938488406671867935),(1199,15570903193),(1200,1062970470419120180),(1201,1067452075250319412),(1202,13208364209916567396422),(1203,119307280056392),(1204,119303454654488),(1205,140204712886460),(1206,98966314582056),(1207,2810197),(1208,38689020824928551438647316),(1209,2892087),(1210,38690312137562053356797984),(1211,5132046388158065644493244875423901),(1212,188572150300692),(1213,1148557007965823149),(1214,15503917257),(1215,1008925070632681544),(1216,2941271),(1217,2548021),(1218,3416405),(1219,38689205319405180285091869),(1220,1049422282772512792),(1221,2892119),(1222,139104999022653),(1223,8302007724501753921695),(1224,97021019827457707723063328),(1225,2596388618048038926261396158414880),(1226,2629941),(1227,1612349146651205673),(1228,10268082216),(1229,140204713017532),(1230,1720445434923532382),(1231,316941969976567255590391824416),(1232,2629943),(1233,57429843203460139597349006),(1234,1535760461839237140),(1235,8892344074403931488409),(1236,2596462900193605457090606491222064),(1237,2190757759251544668352068463411268),(1238,1139543212245614780),(1239,139104060145843),(1240,4722938467513333497888),(1241,262470492037476332793191841836),(1242,9372085538152712339582),(1243,139104998891581),(1244,1126024166287753362),(1245,1139548159443640477),(1246,65287861030954679141466247),(1247,6198831174628346757150),(1248,3416373),(1249,1139543210634739869),(1250,1144006670839177256),(1251,2793781),(1252,1535756613347213332),(1253,3246933230887956152340),(1254,396354154161012756),(1255,119307279974472),(1256,2924885),(1257,31435797993684394429415444),(1258,103065648925529754084966432),(1259,1012738319093443759446482370564),(1260,316946805937974011655142768660),(1261,3514709),(1262,725165861937872926),(1263,139102985756733),(1264,3383655),(1265,229254080634957),(1266,14093889002891899527230),(1267,9335137999664684245200),(1268,139104999669853),(1269,1040430481714503832),(1270,9408852906269245431961),(1271,1139548159779184797),(1272,170427859386399),(1273,65289410566464070132859025),(1274,911162558709727164257830248496),(1275,170432825540646),(1276,2793769),(1277,2531625),(1278,34155880916661281571020838),(1279,316944084415979791197355114504),(1280,628941247145531512119742349454),(1281,6652887868124980829597840940785701),(1282,86871619936289),(1283,10921215642752396894246),(1284,267426484283635801780595769380),(1285,3137879),(1286,2596462902913799227184365301325894),(1287,3449161),(1288,2941249),(1289,11400542751697301381145),(1290,140204713033950),(1291,900803498021822473),(1292,2150190453584585897409895756611588),(1293,623994323983129723818510745796),(1294,9335106447525834768546),(1295,1139548159779242141),(1296,38688873124867474540666900),(1297,169328817643556),(1298,77077655076553892289593503),(1299,12618144956902229598278),(1300,76473782525560044204097556),(1301,9335097462319832735940),(1302,9335097462319832735908),(1303,170428463489062),(1304,9335106447525364908189),(1305,107598235332395619655786537),(1306,2596462902913208890840510437507104),(1307,129662016957052695708631120),(1308,3514711),(1309,2810167),(1310,89464348029142593159110694),(1311,89464680070535919931039782),(1312,170432825565222),(1313,8560329705973257404550),(1314,1531274456746860573),(1315,1531277205525930013),(1316,3992318007127934411533373064717028596948434985),(1317,124523528839379409598750790),(1318,9335137994716076212392),(1319,103670111835338168452448336),(1320,1589841041367203872),(1321,316941969976585270537449078816),(1322,38687913894178391631069204),(1323,12544240884267293581337),(1324,11879637126),(1325,316951037030912844700194488352),(1326,9408924972660920205478),(1327,1148555905367113890),(1328,423386749323329574),(1329,3137893),(1330,2695465),(1331,170979964411974),(1332,15975276702193544232968),(1333,871548175221081539510446325777),(1334,1531279404817907785),(1335,98966515687445),(1336,1787965337157812228),(1337,4685909894469454970900),(1338,1261061227883470856),(1339,1139543210634682525),(1340,67102393593621030745907350),(1341,10330573020586693566481),(1342,1026930678283411508),(1343,9335065929974206242976),(1344,8634116660276118233255),(1345,812122821504678280811744927752),(1346,169328347742233),(1347,1148557009375518910),(1348,8486317494715026243612),(1349,10920981438528873611272),(1350,71335183677961894102401192),(1351,1783483730447679532),(1352,108210298332288151586324518),(1353,1080989261941514281),(1354,21269940112270350741253668589885849632),(1355,99136086627472196929921094),(1356,2924873),(1357,10920981453922841731110),(1358,900805692213108757),(1359,2924841),(1360,97021019899522999416127536),(1361,1387137825643986969),(1362,34155733495850322691825672),(1363,12138353934861957496840),(1364,31435318265738591692029960),(1365,1878051628054511636),(1366,1265581868196429856),(1367,846818997066093688840629444678),(1368,9335097462319832473764),(1369,14093889002891697963059),(1370,2793753),(1371,1531279405153452109),(1372,71939277553794800009076881),(1373,414379546377396244),(1374,9335097462319832539309),(1375,2548009),(1376,1873567817757229088),(1377,170980232855572),(1378,572005534744707097),(1379,812122821762973238486863740936),(1380,2629913),(1381,2292130184724220264900957787332628),(1382,2596462902913799258717260348112944),(1383,20804059167),(1384,140204713033918),(1385,20805312550),(1386,15571099801),(1387,8523404687681248616600),(1388,1013431976714698785),(1389,98966247776308),(1390,3394597263715309133844),(1391,576494840385421344),(1392,15571099849),(1393,89464679944432381115809817),(1394,7748766872050519959116362566647870),(1395,15053020599040051101762),(1396,115457138711704186299146334),(1397,42374213562325846760059961035703189663),(1398,127008962560166),(1399,1531279404549349396),(1400,2810153),(1401,423388948413997076),(1402,900799093062967305),(1403,1148555359033999519),(1404,38387564200844280625438758),(1405,102767107193236857987432468),(1406,13208332683068834390054),(1407,103669226351078687398985736),(1408,1044962122310148135),(1409,2596428236965737314760591606677542),(1410,124524082295756912652320816),(1411,187472638828614),(1412,463921344993107988),(1413,314470019275912684102266372134),(1414,107606942200102012205072461),(1415,2924825),(1416,12581165904211053658180),(1417,7969930299079226622021),(1418,1139548160853319868),(1419,31133566511758589951508521),(1420,3468384250455507836953),(1421,1044962122310688903),(1422,140203706310846),(1423,812122821762932697843544236040),(1424,8744770121815262077088),(1425,812120101089506725772176728081),(1426,31435871735624143573860390),(1427,186931808501780),(1428,86871083065377),(1429,1148555358832672879),(1430,131951059410985),(1431,27808540784355812424450056),(1432,1842008535035191302),(1433,1135039057156775977),(1434,188022797295689),(1435,1071984270167023814),(1436,8560262142083443769413),(1437,103669226351082535891025928),(1438,12618036868861905264713),(1439,8301759998481479745564),(1440,170441416884347),(1441,138553767559237),(1442,139102919237789),(1443,1139548160853319900),(1444,1441222258025955360),(1445,76473413595259146729726109),(1446,229254080528404),(1447,140204712902846),(1448,111229993524735999197642800),(1449,626470203840285489743847989396),(1450,123314603042287727034376258),(1451,29058547750),(1452,8634089656273023344775),(1453,11806492730052850294816),(1454,13577380161132121882672),(1455,72846562344937563495145669),(1456,257522661737870855768969347113),(1457,1950107019310735368),(1458,119996218169786276782538777),(1459,8892375604549595537584),(1460,11363649242107862130708),(1461,140204713033823),(1462,106390195064580722116984864),(1463,20804255763),(1464,139100838273117),(1465,140204712624237),(1466,227055460089943),(1467,194069977038868),(1468,38689205319407381657157652),(1469,846776247694557221),(1470,139102986404027),(1471,76473782516625421978943650),(1472,15385733114479583625284),(1473,38689205319407381657608224),(1474,31133086873886975563300872),(1475,31133086873886976637083668),(1476,170427658084359),(1477,13135149190774271000644),(1478,121509458256037),(1479,106390195001530327132381216),(1480,10330573020586693566471),(1481,10330573038179483648025),(1482,11806492721256891547673),(1483,71335183677961896854094021),(1484,170432825614374),(1485,1639371844329504817),(1486,131957436235919),(1487,1603340298196131876),(1488,1139542110049312935),(1489,462801633332184017381191570540257448730630),(1490,20804558910),(1491,13134568226422474448964),(1492,13134550210374026240036),(1493,2150158270771006118223683948429316),(1494,1720445434923409502),(1495,13134568226422339960883),(1496,6937391252185562137352696920342534),(1497,139104999932013),(1498,8276064949556856490546620172714050),(1499,487335859104958825437394136562487884038148),(1500,10920940888539839766533),(1501,89464348029139843910148101),(1502,15680200863405396246536),(1503,7221164283057729943153543209590852),(1504,257522057164172478927826354196),(1505,115457138711704185225207870),(1506,1603340298196131908),(1507,14093889002892771704891),(1508,846840451219170722520232132615),(1509,1819512527466668073),(1510,15237474528978331689033),(1511,119860593524822),(1512,5172611207969831899645456053166225),(1513,1148548762098712766),(1514,519972726879255022191171031727895971479596),(1515,3468384250455507804180),(1516,4624854909797813294788254985568404),(1517,108207347366681900420472928),(1518,38690312196110496035110944),(1519,2596428236361126799469441966145553),(1520,2596462899286689726949350430982182),(1521,21542453298),(1522,84930876147055783683063816),(1523,1139543212245352635),(1524,70126110225837986101665990),(1525,108202919607636520111628361),(1526,626473226634512921529914081442),(1527,9335079445721964462180),(1528,1130534363924848806),(1529,1148550411634589793),(1530,2941239),(1531,197366498344998),(1532,122408425186410819356295234),(1533,115457138711699237825658942),(1534,27716468774),(1535,1044962122311188519),(1536,1878051628054192153),(1537,138554572284001),(1538,9408965509455546138830),(1539,576487143132889119),(1540,24092590118),(1541,8560262142083443261511),(1542,1126024166489415858),(1543,72845455265533977341075596),(1544,1148555360107618463),(1545,21269940117222110898395189689482346528),(1546,9408979020804049870948),(1547,8892375604550803300525),(1548,9335119980314076512296),(1549,1878056576125435977),(1550,106390194929467785225043999),(1551,1062977070912282788),(1552,129757876101316),(1553,130857387728993),(1554,12654934865557425012774),(1555,13245338775502938030142),(1556,32644834507279763644121108),(1557,111225898279995991730552849),(1558,12544240887017348079636),(1559,13134590746619634556964),(1560,1531276106215915540),(1561,107598567378292548068548676),(1562,1126026915805282482),(1563,53330877587481),(1564,1261061227883470868),(1565,8707908163813707849909),(1566,10330573038178879610897),(1567,19931742246),(1568,391851652635926553),(1569,131405062922374),(1570,238052790648870),(1571,8302034751044501839965),(1572,13134550210374361751588),(1573,1585336894333050909),(1574,3246933234736448290836),(1575,1148550411030347951),(1576,77077212210581484134981782),(1577,8892344075504718184593),(1578,8781695141208057831625),(1579,9408884439714182586569),(1580,1148555360108077278),(1581,72844237712862870622011528),(1582,20804059155),(1583,169328347856925),(1584,139648580722783),(1585,1148550410023714975),(1586,5608377704740800397336),(1587,23018848306),(1588,22884630578),(1589,13134550210372281212969),(1590,70126220951334026250338438),(1591,9408965504507206680751),(1592,15101141097),(1593,1148557009375060127),(1594,1148557008301318303),(1595,576530575318753328),(1596,14093889002892771942487),(1597,174243349318581647217507659110908426584096),(1598,16175005897),(1599,4501446939737518915604),(1600,1540281106246066207),(1601,576494841190826016),(1602,76473450452714096398680092),(1603,252563344724350999821138575364),(1604,9335178533160036696237),(1605,16175128792),(1606,15504023768),(1607,1261056276255940616),(1608,170432825565215),(1609,8560329707622726180999),(1610,9408852906269245431953),(1611,139654084690049),(1612,11806492721256891547679),(1613,8302034753247350333593),(1614,180875569061958),(1615,31435318328790635877269512),(1616,31435281372250444272967688),(1617,9335137999664684048585),(1618,8302034753247350349981),(1619,252559716987521837668862312452),(1620,229256362475573),(1621,169328817643540),(1622,262470492037476332790507159556),(1623,1441222253529522201),(1624,9335047910074916995096),(1625,9335065929974206242849),(1626,1441222258026053680),(1627,140201759989950),(1628,1819512527802212393),(1629,15976740414958695407654),(1630,76775091584784699388862617),(1631,188022797295641),(1632,20804788277),(1633,51177306242105847302383458256748167174),(1634,247617931981173787687251255317),(1635,3468384250455440695316),(1636,169337474687001),(1637,103915929854108),(1638,119687567288493311217205314),(1639,2150158270770895451292580360273924),(1640,3300664114626740771555920539435111211285495812),(1641,71335183677961895713243333),(1642,1071984270166999079),(1643,1148550411634647206),(1644,89464348029142593159110664),(1645,1071984270166999175),(1646,2150187984958800258232302042628102),(1647,1396172513494868009),(1648,170431215026217),(1649,1261056277732335624),(1650,9224389965831766179986),(1651,1950107018840932360),(1652,108202919607636519171989555),(1653,111528129662833258088038480),(1654,1860043276859138121),(1655,13245226169017700114505),(1656,31435871794173688448360489),(1657,871548477969117336475181703241),(1658,31435797822528365793714184),(1659,1878041181351747609),(1660,18777556485582551763053622968556306476),(1661,95668787273879),(1662,8892402629997261234321),(1663,13134550210374361653293),(1664,76774980796209673731825799),(1665,124833028433066739810943014),(1666,1013429226996031622),(1667,2596405950114729802901514191421465),(1668,1842030525804879918),(1669,1391682657762902064),(1670,1387137824704405524),(1671,107598235332395619991330857),(1672,1540287703315832839),(1673,2292182188181463838263381710028846),(1674,1130533264413204676),(1675,913631184310907908314039132185),(1676,2596462902913799227184365301325897),(1677,557140121178787863959593418804),(1678,1387164214124453908),(1679,11363649245956354228265),(1680,115457138711688789646270497),(1681,77077323039681759478480920),(1682,32039965665502439871258630),(1683,262470492369504218070599090194),(1684,262472608211071987802104184836),(1686,5132043909859102223147538257412124),(1687,1387137825308483604),(1688,1148550411634647238),(1689,13208364209916567142441)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2566788,get4 s2566788 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2566788 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2852332c6650f41 0x15ac2954d2b8bd6 0x9e43328b6e9a6b 0x8400d81de8ccb) (w 0x22aa69bcc5d0d26 0x228c45788a519ae 0x7c6938c869a73 0x6ce2de81b2803f)) (q (w 0x22ac69ac50f1a69 0x34ee45188a512c6 0x28c2100c13f0401 0x4fc16a4a31827e) (w 0x286e09f8a1a85ab 0x171a2a3c13f0a8d 0x4fc50e45c7827e 0x289609f8a24943b))) (q (q (w 0x3a004c13f0011 0x4fc009400f827e 0x21c609f88708027 0x2fb2353c13f0d4d) (w 0x4fc0354bed827e 0x2f4609f8bd080d7 0x25da5bfc13f16fd 0x4fc5ac4977827e)) (q (w 0xe4e09f839296b3 0x91a09fc13f1501 0x29c436181d91732 0x9dc15b41d9862e) (w 0x1884116829a848f 0x704699853d0bb2 0x31745dc80cc845b 0x82e10581a8819b)))) (q (q (q (w 0x21f443a8cd710d5 0x77215bc18f10ce 0x35c3ad420b8416 0x2a0600487a881af) (w 0x1b925ccc2570c19 0x10742e14bb985da 0x25ec27e86550852 0x4c3ad497b8c7e)) (q (w 0x10445ac80091a7b 0x448f4b59883a 0x107420887669a7f 0x4c00787a2883b) (w 0xf441b847a38012 0x25bc3ac43d187ae 0x4c0078a809a83 0x2400987029a87))) (q (q (w 0x35166088a248e07 0x313e50e82ff189d 0x8026a3c50b0a3d 0x31441a4d4985fe) (w 0x1b9c18e4d4b8fd6 0x2dbc3e7844e9a9b 0x131c1cd82ef159e 0x1f3e2b888c4898f)) (q (w 0x2316004800f1a79 0xa2466182050619 0xb2416686e4840b 0x1ff406288a09987) (w 0x2dfc25087a49a7b 0x28545a785eb0bd2 0x113a6a7c63f0fde 0x10ac2824d518696))))) (q (q (q (q (w 0x314617f8c509aa7 0x22aa6aac5bd0cad 0x1fca6abc807018a 0x356653787e90192) (w 0x356e45180c50ffd 0xbbc65789510fe5 0x31be17f8c6e995f 0x27764ee8b3f103d)) (q (w 0x40c100807b0f49 0x32c409281210202 0x18fc63785e91462 0x127c3d3407b8fde) (w 0x26fe4df88128243 0x25aa59fcc4f12d5 0x9941004c4f9462 0x163c0f6826584be))) (q (q (w 0xfa41f586748b1f 0xfbc26c4d5d86c2 0x28726afcb4f15a2 0x328c32b861b046a) (w 0x52651c5b5083e 0x560048013001e 0x27c092825d1461 0x19726b0c42100f2)) (q (w 0x287432c4d63842e 0x359e1df838a9acb 0x35a616681a10511 0x313a615c4091855) (w 0xbb45174d6b9a56 0x35aa115c5db0456 0x30ac0b54d6b894a 0x1c0e007870282d7)))) (q (q (q (w 0xb340d34d6d94fe 0xcdc65641a78042 0x349434987329adf 0x802399c0c7016e) (w 0x160c30a4d718c86 0x35ce45588a312c6 0x333a034c46b00d1 0x30c3494ccf865e)) (q (w 0xcb41b34d75816a 0x142c5864d778886 0x1b8a6bcc76f130a 0x35ee1a68ae90c6e) (w 0x35f626584cf1a85 0xc326bfc4170a05 0x174c3034225844a 0x2e406583d29b03))) (q (q (w 0x36162d78d149b07 0x1e926c3cb470b06 0x260457e4d898996 0x31b42a64d8b8eb2) (w 0x152a6c6c57b18db 0x26043ac4d8f8586 0xd8c452889b12ca 0x36463cc860a9303)) (q (w 0x202a6c9cb4f1159 0x1ff26cac82d017e 0x1faa6cbc81f017e 0x1b8a6ccc80d017e) (w 0x12545bb4d9b876a 0x2e740a34b779896 0x1df43e188dc9897 0x2ac26cec74d1472)))))) (q (q (q (q (q (w 0x17842a54d9f8356 0x368e1b984429b43 0xb161008a5f0589 0x15f463785eb17e1) (w 0x2ad44a1457d8396 0xb042774bf18886 0x113a160c167089e 0x55c5c14c6f984a)) (q (w 0xccc3714da5896e 0x35fe2678d7e9b4f 0x220c32a83bf0a05 0x33e26d4c63f09a2) (w 0xb4416584bd0ba6 0xc442268c2b0c1a 0x1c3c49b83db05b6 0x10243a2873d0e82))) (q (q (w 0xbc412d815f14da 0x10260ad8aba8623 0x2756536840713a9 0x150625a85410899) (w 0xd9a615cd4114d9 0x1bf44c286b71472 0x12f43994cf98dee 0x19603280748e67)) (q (w 0x1d61ed834506f1 0xde62d785830a59 0x1e322c1c5bd0401 0xe6a6d5c57b0bd6) (w 0x1c7a6d6c92d13ae 0x33b61a4837119da 0x1db26d7ca711999 0x301428e84ad1262)))) (q (q (q (w 0x220c32a839d0b4a 0x141c65e84fc9263 0x19541ce83a1077e 0x1c3c3cf4cbd9106) (w 0x148454c8a969b63 0x266a54cc50b0692 0x14826d9c8690b86 0x17242a5435186a2)) (q (w 0x289a6dbc66b1b6b 0xa726dcccf31316 0x35d41cd4baf975e 0x1d1431088549b77) (w 0x36fe01b8c869b7b 0x25126e0c6f70539 0x329a505c7591416 0x354433580530ba6))) (q (q (w 0x1ae449b895701ca 0x1d426e1c7450e7a 0x56c5f84ce799ce 0x187c6e14dc5817e) (w 0xbc45b7829d0542 0x1a4a6e1c7450dfe 0xd3c1cd893b0cca 0x2aec23a84c10d5e)) (q (w 0x56c5eb89431282 0x24ec49b84c68ccb 0x2aec357834d0922 0x56c4a18bd71282) (w 0x371e5568942898f 0x37261a781c70e9d 0x19aa11ec23d178d 0x255c6e5c29d0c3e))))) (q (q (q (q (w 0x373e5fa874a9b9b 0x36b2032c26300c9 0x71c6124263926e 0x2eac4ebc9d7069e) (w 0x124c06180b515ce 0xd344cf4c25891e 0x113a6e8c4b307fa 0x5545c14dd38686)) (q (w 0xccc1dc8c2882ab 0x173c0e2853a9bab 0x226c57f87589baf 0x2dba6ecc89d114a) (w 0x37243a88ccf0dfe 0x10dc2a44ddb8eb2 0x37766c6835f0396 0xc4a588cb110879))) (q (q (w 0x142c4eb4db19b62 0x55625b815493af 0x377e1ed871f07f1 0x2d5238dc71b0879) (w 0x370c2214de19aea 0x106403e4de388b2 0xdc6198cdc80fb 0xa8414e844f0c42)) (q (w 0x1d0437f89370ee2 0x116421e87450e7a 0x29b44b78d509867 0x10f46de852092df) (w 0x379601b82a09b7b 0xf461a28c9d07a1 0x110a64ec1631295 0x2ab40734de78036)))) (q (q (q (w 0x37a602c825b155b 0x1ae449b875f0581 0xb063a2873d130a 0x2bfa6f5c5ef0cf9) (w 0x327a57fcd510696 0x2bfc6ba839b068a 0x7240f781a4993f 0x1b3c36882a11b7a)) (q (w 0x1d0400086ff0ee2 0x30ac536896f0e8a 0x3c6ee41a5865a 0x106444186250c82) (w 0x35ac3e9842f03df 0x214c0a681630a06 0x39a615c57b115a 0x35ac0f74be597ca))) (q (q (w 0x1f4c0be8c530a06 0x15ec6158be500b2 0xeb41d88ced114a 0x12b423a83d10dc6) (w 0x22b456d8853062e 0x2fc6ac848d1142 0x74c4cc82a50fe6 0x2eba0f7c3630876)) (q (w 0x25843b686ff0b4a 0x32fc4ad8b750ea2 0x35ae2c88ae0975f 0x2ebc0f78dbd913a) (w 0x266456d87f30876 0xa9445088a303a6 0x18846ea41ef891a 0xf4437f86e3053a))))))) (q (q (q (q (q (q (w 0x37145d7874508ea 0x1234451832d15f6 0x2b6c18b81ef1b7a 0x22840e989990fe6) (w 0x6946de41ef854a 0x2b6c0e980b50186 0x370c44e41a58fe6 0x187c21588af128a)) (q (w 0xa7428188ab1b52 0x1bfc4ab84a518a6 0x1cf440a87d3106a 0x58c0a984ad0e8a) (w 0x2bcc220814d02b6 0x22b40f781a51576 0x26643f98adb062e 0xa9445188a103a6))) (q (q (w 0x20d42688d92834b 0xb9c17882ef115e 0xa9445081a503df 0x36f649b8dd2834b) (w 0x36d26e9c33f1435 0x37743ce8605039a 0x106428787271156 0x1f4c6ec837b18a6)) (q (w 0xd8c2c3816301be 0x8846c740df8a06 0x22940e4850f15da 0xa740dc861f1416) (w 0x726455865f0542 0xd0c44d85c9166d 0x1c9416d83710c0a 0x1b4445581c90df6)))) (q (q (q (w 0x1343e9800118a6 0x5c406f8be500b2 0x2b6c32f895d106a 0x2d46ac83630b0e) (w 0x74c4cc87f30186 0x285411f8a3081bf 0x37c457896b169e 0xf4437183b90762)) (q (w 0x228442984ad08ea 0x2b6c0d288ad091a 0x1fcc05f8d59062e 0x10ec0e98999054a) (w 0x32bc63a88348393 0x1bfc4b582c71462 0x2dd43a888af0e0a 0x35640e48cbf12b6))) (q (q (w 0x22b424688a110a6 0x74c4cc87f315b6 0x282c6f141c9854a 0x33e40e6c29d0c3e) (w 0x58c3e98c531156 0x2b6c2468513029a 0x12b445089990fe6 0x26643f98adb17e2)) (q (w 0x31045b78d268773 0xca43718cf902b6 0x2b6c28984c10772 0xee623a89990fe6) (w 0x2d3c50a823f16fd 0xee445783d18c7e 0x22b42468853095a 0x134463a8a248773))))) (q (q (q (q (w 0x258441a85bd0da3 0xee44ad8cc7115e 0x22b424688530392 0x26643f98adb034a) (w 0xa9445081d3062e 0xee6570889c8393 0x22840d285870392 0x18fc57b41c9854a)) (q (w 0xbbc4578835166f 0x22b40e482e705e2 0xcfa0e4c2a51142 0x14ac29683bb035a) (w 0x32be2c386550c4a 0x333c227804d1675 0x32bc2d280df1a4e 0x12940b8850307ee))) (q (q (w 0x69418b8d59016a 0x20d425e84c106c6 0x1fcc4ad84ad12ba 0x22b40e9899915b6) (w 0x346a026c2a51142 0x58c37f87d3039a 0x10fc56e8745029a 0x110206fc95b095a)) (q (w 0xc9c6ed8d3b1b86 0x7240d28513062e 0x1fcc4ad84bd0982 0xa940e9899915b6) (w 0x129440a41cd809a 0x73456e80df02b6 0x2b6c18b88ad009a 0x22840e989990fe6)))) (q (q (q (w 0x226a026c1c9054a 0x113c0dc834315da 0x1cf437f89370542 0x1d6469c40df8e8a) (w 0x24f435781b9126e 0x2b760b18de8839b 0x1646f481cd191d 0x5f40b887d3106a)) (q (w 0x2043e941cd829a 0x252c1aa82430092 0x54c3638313191e 0x20d43a887050d5e) (w 0x134427a8cbf16ea 0x8fc6274081895a 0x22b45a78a15094a 0x214c6ac81cd0102))) (q (q (w 0x74c4cc87f315b6 0x161c45786330a26 0xd8c02680df0882 0x22840e9899915b6) (w 0x1360e481a5054a 0xee2040c4a51949 0x6942c388a1009a 0xa9445081ef054a)) (q (w 0x142c6e88c24809b 0x22ac45288a310da 0x16342bd8587058e 0x22b431f86330cb2) (w 0x22bc0b38317091a 0x1fcc56d804d0a82 0x69615281d31332 0x228c0e4c5870c65)))))) (q (q (q (q (q (w 0x228a0e6c2c114da 0x17242bd85871302 0x22b41738ad10c66 0xd8c23881cd034a) (w 0x1342a088af09ba 0x74c4cc87f315b6 0xdc65341a5854a 0x24dc150844f1b5a)) (q (w 0x2d406187051276 0x28c4436830f0442 0x205431f8659058e 0x1254249848f115a) (w 0x59c4298317091a 0x2b6c0268541115e 0xa940e989990fe6 0x25409b811c839b))) (q (q (w 0x2f7c3e9807102de 0x16dc10a821f1156 0x3564518899b0b4a 0x1fcc0b388530162) (w 0xbfc5128abb05fe 0x20d425688ad169e 0x214c0e681551706 0x1342a088af02ce)) (q (w 0x74c4cc87f315b6 0x4de15281a5113a 0x1c3c6e888ed0629 0x17ac3a888ab114a) (w 0xb1c5188cbf18e6 0x2d3c5688659095a 0x123c45688150c7e 0x214c24684950926)))) (q (q (q (w 0x12b46c9415582ce 0xbb441a81551706 0x4dc17382e905de 0x1342a08167115e) (w 0x266415287f315b6 0x2b92026c1d3062e 0x1d3451c877d0f86 0xd3426085d50892)) (q (w 0x6962f48a14826f 0x7362d8833b0a61 0x131a0f7ca1d1629 0x123449842c18666) (w 0x175615288ac8773 0xfdc30c82690fa5 0x376467685c900b2 0x2b6c2c688a51302))) (q (q (w 0x26aa476c89d0fe6 0x36841a183f70a12 0x4fc2f0885d0c32 0x163416c8a3104ca) (w 0x80409f8da09303 0x287c572c6250c86 0x25dc2d285b71302 0x371440a84a511da)) (q (w 0x163442988a314fa 0x23b644e8adb0fe6 0x35cc1348c9d0fa5 0x19862fb85c90cc2) (w 0x1bfc3be8ce90539 0x26063ac87510e9a 0x7a40d6884d067d 0x229469d850f06f2))))) (q (q (q (q (w 0x23b428986611302 0x2b6c2c685f7113a 0xbc40e989990fe6 0xa942ea858d15c2) (w 0x144c47641e9809a 0x7a4319877f08d2 0x26642c685f709ba 0x7a60e982a50baa)) (q (w 0x2c408f8027036d 0x2f5c24381ed0302 0xe142168653046e 0x185456884ad09b2) (w 0x31cc2078a150c32 0xb6451882650bca 0x1634319847105c2 0x12dc6a28834804f))) (q (q (w 0x3a0c0c853095a 0xfdc1c58d5d06b2 0x1d7407384e90092 0x32fc3a889370d72) (w 0x16dc58883270302 0x21a4246849f0b4a 0x214c01386590cae 0x18fc45087f315b6)) (q (w 0x142c2c6863308e2 0x2aea0dbc8a3114a 0x7b640a8a6f092a 0x163c56b82fd09b1) (w 0xfdc0ca81b90716 0x13a428f82a10092 0x1d743b686ff01ce 0x2dd419387510d5e)))) (q (q (q (w 0x14241738b11197e 0x123424f85a5095a 0x195c5f9880f150e 0x7b401381b70cb2) (w 0x1fcc56d88531146 0x18cc238863f1142 0x17946b941b78b1a 0x214c16c8a3104ca)) (q (w 0x12b43a941ed8bee 0x205461b8b19064e 0x6dc2898b1503da 0x22bc31f863308e2) (w 0x7a4450868302ce 0x74c4cc87f315b6 0xa942ea858d009a 0x27c0248c8e836f))) (q (q (w 0x1f4c357817d04ba 0x54c256894b16ea 0xefc1e488351166 0x28c4441865518ea) (w 0x20542528a1f05b2 0x115c4cc87f31b8a 0x214c0e9889d14fa 0x35ac457863f1142)) (q (w 0x22ac34086851142 0xb9c2e48980813f 0xc2a0f4cb4f142a 0xbbc16389810bfe) (w 0x13c441a896b02a6 0x1d4438781e909a2 0x114c34088af0eb2 0x1a144508469113a)))))))) (q (q (q (q (q (q (q (w 0x126c2508d4283d3 0x12b40ad8b1883db 0x2dfc5188b4f102a 0x36ac2f481ed12d6) (w 0x7a4452850f0f1a 0x18cc4cc84530fe6 0x1a1445788a10c7e 0x161c42981d30d02)) (q (w 0x17540db88ab013e 0x1482026c04d054a 0x1dbc3968443050a 0x68c4e6409f930a) (w 0x13040198cdc836f 0x1d240728cbf089e 0xbcc11241e98d62 0xa3c68e81a30f76))) (q (q (w 0x1c1c3de87450de6 0x3602112c443169a 0x36406b425d8496 0x274c141873c81af) (w 0xd3422540d98886 0x5ec41442838982 0xd661548808850b 0x24dc35b89db06cd)) (q (w 0x24d41b3c6e90de2 0xa7c1eb8dbe870b 0x2f7a225c44f089a 0x3245bb448782d2) (w 0x2bfc01889468b1f 0x271c62f45d58696 0x9c4330ca470bff 0x270468e89b28ea7)))) (q (q (q (w 0xdc23ddc2e905da 0xc8c61a484d9272 0x252e0dc829e91db 0x12dc4ccc2ef0951) (w 0x333c573843c9677 0x36c00180d296ef 0x1bfc4a840a7814e 0x101c527892a81a7)) (q (w 0x2f7e30e83de949f 0x12d468c83491256 0xbf453c4c9d8b96 0x2ec65d884e694f3) (w 0x24d4626832d06cd 0x4d6234813499d3 0x33a613880c519d1 0x3132676c15301c5))) (q (q (w 0x14244074d19865a 0x29a653487449a37 0x347637b848d0d2d 0x25664ac8a3b1031) (w 0xe12652c4d11949 0x13445754385818a 0x34e6234817115d7 0x2fc43a2830701a5)) (q (w 0x3141968ce90886 0x54c177893e81a7 0x1d5c1da84989a77 0x1b9c55d8bf117ae) (w 0x33e44a882ed060e 0x34c16782cd0592 0x232c6b588e119d2 0x13426e8359018a))))) (q (q (q (q (w 0x1ffc23881c88933 0x1d5e25b8cc68393 0xccc1eb84af0f75 0x25045eb893f0d62) (w 0x314465881717e2 0x23fc1ac8167009a 0xbb42d147bb8932 0xf5c25782cd0592)) (q (w 0x2f5c1c2893f1576 0x3140b387bb1282 0x126447f88cb06b2 0xd346564499809a) (w 0xf9460245a3869e 0x126422c83588f77 0x2a5c1a58ba28933 0x5ac1894cad87f2))) (q (q (w 0x1a2412585d30d92 0x29045b78d51194e 0x1c3c37f893705b6 0x1d1439e8741059e) (w 0x27342218c4d0346 0x1a741788271065a 0x1b262e5898082d7 0x8bc5ea498185e2)) (q (w 0x1f0c095866f07aa 0xec43a88a390d8e 0x12d44998da5089a 0x4ae17a815712ea) (w 0x375c37281a1076d 0x1cb43be872b0c72 0x1d34249848f0ede 0x113457982830e92)))) (q (q (q (w 0x172c2858271096a 0x1d540108442845f 0xa0e4e08985051a 0x20641dbca3b0899) (w 0x1452499c4b707ab 0x1cac306843d0e6a 0x13cc27184e10592 0x1c144c28313061a)) (q (w 0xa7437d893b05b6 0x2adc4d9451584e2 0x35a428a82e905da 0x145613889c1130a) (w 0x1cae0b4825b0625 0xc322c4c5891925 0x198c30247359542 0xb3439682510762))) (q (q (w 0x33143c4839b087a 0x113c598801f040a 0xb6c51c87051aa2 0xa7437d86fd1276) (w 0x1304178827103a6 0x2e44c289c1097a 0x7e17886c9009a 0x110c22083290dc5)) (q (w 0x12f42608985003e 0xbc402682711b82 0x816178895a803f 0x317c2218da70881) (w 0x35ba128c9c1130a 0x8435546638666 0xa342218441089e 0x27044c28a3918be)))))) (q (q (q (q (q (w 0x9c414e86f70dfa 0xe6c18287bc8d57 0xc16285813717f6 0x1bdc3ca822b0c09) (w 0xccc58886950a16 0x2b9c5aa839b0b4e 0xcdc0db422b8f22 0x17cc24983d8836f)) (q (w 0x261451c87c5087a 0xf6637b86fd0dfe 0x1caa2f9cc670899 0x1a5620581691322) (w 0x892364cb5509d9 0x198c310861f01b2 0x169c12e40d984ea 0x1a4c538839b151e))) (q (q (w 0xb3416486f30d52 0x198c2218c4d0e8a 0x1d2437a80e4844b 0x366c220425d8d62) (w 0x69c55146638886 0x8920d3c0c50516 0x36606c82510f2a 0x12f417882511b81)) (q (w 0x251a112c2710982 0x1542128c1c7069e 0x1a04102455186be 0x28c166812a8e57) (w 0x1cb65988ae68257 0x2fec1828d790f79 0x25d62538d60860b 0x168c2e683df1259)))) (q (q (q (w 0xf7e249848f15ce 0x2b424c8c2e91771 0x1aaa4e6c5eb05fe 0x313a355c4bd05e2) (w 0x18941bc4a3b894a 0x1a045fd4379968e 0xc9c6264aa185ea 0x2ade3f68c5e9547)) (q (w 0x8045dcc5bd1335 0x29e66288a791462 0xe4a5eac4c5198d 0x361c32084170846) (w 0xde65a3837910ae 0x16ec19d8d150ca9 0x313e1eb8d9a90af 0xc1c3a886f31269))) (q (q (w 0x3145eb8cbf0be6 0x1bac40b4c5184e2 0x1bae138815b18be 0x270437382cd1269) (w 0x1ac457382e905da 0x205e259893f1576 0x2aea633c1671872 0xdea0aec49502ba)) (q (w 0xf741d8825b00be 0xb6c1cd86a314da 0x2cc434489850e4a 0x33042ea86f70df6) (w 0x9c425e84c103a6 0x7c19680cb0172 0x1aaa00fc04d0192 0x5a4535405f844a))))) (q (q (q (q (w 0x17561a58370844b 0x102c12d8d910449 0x217451886a6844b 0x201c3f4880114d7) (w 0xd0c0f882a90fde 0x10f42278759091a 0x1bdc37e89851472 0x126406280c91982)) (q (w 0x1bfc66041f1809a 0x3544653c7511927 0xc5c05c81f1199e 0x7c602684bd0982) (w 0x34f43f480810fd5 0x7c468ac9690552 0x32406284990502 0x131425a84ad009a))) (q (q (w 0x10f420086e283e3 0x357639e871f06e2 0x7a6b0c46d0a09 0x12d402680c5062e) (w 0x131468a81f10d02 0x126414084ad096a 0x7e02680c9018a 0x13413882f10be5)) (q (w 0x112200fc01f03e3 0x172c1a48a0d17be 0x1c942ea8ba297bf 0xcb43a4874d130a) (w 0x34562bd86328bab 0xc5c00f805f0099 0x110c0ad8d9a803f 0x1ae44c280e3062e)))) (q (q (q (w 0x1d6458487510e92 0x7e00f81f09ad7 0x5c42468ab70fd1 0x131409a84fd0fd6) (w 0x20020f8c429095a 0x150400f4ab78552 0x19041718658803f 0x11400781fb0a8e)) (q (w 0x36341ae82c3047e 0x16ec0f28aed0a96 0x1234610852f0b7a 0x15ec2218441064e) (w 0x1dbc38d435d8a1e 0x18d438d4547930a 0x27e4c2876f013e 0x1de454b85fb12c9))) (q (q (w 0x142c614809f0e42 0x130c6b545fb865a 0x331a4b2c0c5097e 0x17bc6024a97818a) (w 0xaa44054d6b942a 0x35643f78a3a9adf 0x12b44cc4d739a7a 0x35cc63a8d2b0fd6)) (q (w 0x2dfa4ccc2811a7a 0x2d3c6a78d2b0936 0x23226a7c7ef0c7e 0x134432c87eb058e) (w 0x26643fe8d4f09e2 0x20042bd863312d2 0x36066b7863f0552 0x28526c7c0c91059))))))) (q (q (q (q (q (q (w 0x2fac6c8c4ad0b92 0x27c3a487790892 0x2fae1a4850b065a 0x34f46b98c751a95) (w 0xa041a489590552 0x16443fc4d9384e2 0x366e4b486330552 0x1fa429882cf1545)) (q (w 0x28ec2c385bd0356 0x1ffc63a84d1144a 0xaa43f587ef0ffa 0xd245f58d9312b2) (w 0x9c46c08d6f1b36 0x32c426a81a49b27 0x1fac4e68a310cb2 0xaa43f78da78fd2))) (q (q (w 0x1d4c6b7863f156e 0x126400f8d931266 0x35ba6dac04d04e2 0x26dc1454d6f803e) (w 0x2fac15481c8936f 0x7c6c984dd06c6 0x12646b78db5009a 0x370626a8a249b7f)) (q (w 0x196432b8cb10b6e 0x1fbc31f8c111462 0x1c40b780949bb3 0x121c50a87c9173a) (w 0x169410a821f09aa 0x195c6d9848d1962 0x201c342863f0cb2 0x3fc4dc4ddb9bb2)))) (q (q (q (w 0x1e642764ddd815a 0x1f2420587998c0a 0x377408f814d02de 0x32c432a85a50792) (w 0x134c26a85c90f4a 0xbfc5a78ad1095a 0x18fc2888ddb1462 0x376440386850fde)) (q (w 0x32c42de8dc08817 0x18fc51886590cae 0x32c442b4dc18fde 0x2d3c26984d50f4a) (w 0x2b4242bcdc105fe 0x29c17f81410482 0x102c51881170226 0x1fac2c888571bb6))) (q (q (w 0xaa43f787f90fd2 0x36d42998d6f1b7e 0xa046c987531266 0x134138801f0932) (w 0x14bc1938bf0814f 0x19640ca83070c4a 0xb1c2c38a8512a2 0x33a4486836719f2)) (q (w 0x20423488e301a6 0x12b40628317094a 0x212c375882d18a2 0xc5c63341139a76) (w 0x240208bcc51018a 0x113a089c1170226 0x110c2208c31189e 0x1bdc37e89851472))))) (q (q (q (q (w 0x44c5a782e712a2 0x314437584ad022e 0x7c18b80a7018a 0x27a00fc499009a) (w 0x332204fc50b065a 0x12343a886590de6 0x29e0628af3089a 0x24fc4a884e11585)) (q (w 0x29c256867905ce 0xcfa183c0c50c7e 0x1f3c5168d8d0006 0xa7c24cc1950372) (w 0xd9c67c850f150a 0x254468e8b7e9587 0x313e4f082069863 0x674111828d0dd2))) (q (q (w 0x66c365422384e2 0x26de4db8b088d97 0x24dc4f086670891 0xcb44e546679276) (w 0x27242204b09833a 0x19742d287b29393 0x251a633c48d0876 0x251a664c1bf0696)) (q (w 0x152c2a481b90686 0xfa41f085029a3b 0x1bfc1788cde9adf 0x7644ed8de69b27) (w 0xa340ee81df0de2 0x1b5466f82f70d96 0x9c418b82830dee 0x257a0ecc2230382)))) (q (q (q (w 0xfcc18146cb8af2 0x2bb26dac5ed07de 0x8ec11f82411402 0x1d7c6794dbf886e) (w 0x2e8c598898515ce 0x377c2ea8a270696 0x3706196867f080e 0x240a58fc05b163d)) (q (w 0x6f26edc5730afe 0x1b7462741bd8c72 0x67428f87750eda 0x2a0a627c2710a16) (w 0x16946274a8380b6 0x379e49d82469bc7 0x18fc33b83ef169d 0x1c943be8a489bd3))) (q (q (w 0x142c3a4874d0ede 0x22844518a7d144e 0x29261a4836310fe 0xd8c4518a7d16c1) (w 0x37be25a844c9bdb 0x17242568cef1a65 0xd2431f8677169e 0x257617d895c99df)) (q (w 0x290a6dfcdb51b7d 0x59453d4c439886 0x75c28b888a82cb 0x26140728a850886) (w 0x28e431186b90de6 0x298431a87510e92 0x31413880a7089a 0x145e31089d2814f)))))) (q (q (q (q (q (w 0xccc2214a7b9612 0x1bc44e089db03d2 0x67454241e9950a 0x37c637b8cf91382) (w 0x7a26f9c0c512a2 0x9c4062819d1612 0x1ae40eb80e483d3 0xd9c5308751150a)) (q (w 0x2c260628271089a 0x2bb2673cce70899 0x1aba6fac3430372 0x75c37380e50c76) (w 0xbe414f8a85032e 0x37cc67c836705ee 0x2b8231dc0c504e2 0xcb453d46e78af2))) (q (q (w 0x18ec5844a7b833a 0x31411181e88c77 0x2c2624d870283d3 0x2bea6fbc319199d) (w 0x144c44e805d06e6 0x362e0e08d8a9bf3 0x37ee4528b871139 0x18ec05384bd03d1)) (q (w 0x263c0f68500814f 0x17ca0f4ca7f1afa 0x1eb26fec4c505f6 0x1d143a086f30ee2) (w 0x380618388969bff 0xa7a701c47d1a85 0x1eb26f8c2711be2 0x1974379876f0b4a)))) (q (q (q (w 0x113424687510e92 0x1aec07d4e0595e6 0x294389828b0566 0x110c3aa833904ea) (w 0x174028804b130a 0x124c24787510e92 0x2bcc2268ce706ce 0x2960628757096a)) (q (w 0x1d4407dc6f3051d 0x674702844d058e 0x1d2c1398a188567 0x37fc4f087a10b52) (w 0x2b8235dc50b0e7a 0x2ee451247138b0a 0x38165a782ff143a 0x30a26f8c0c51be1))) (q (q (w 0x381e4828c29865a 0xe2a704c5df0a9d 0x382e001803b0682 0x2b0a706c0dd0555) (w 0x2212561c271018a 0x23f2707c7f108de 0x177c30c4e11896a 0x38562ef86129c27)) (q (w 0x385e06587ed0d51 0x337270cc1bf14c1 0x9c46fe43cf879e 0xcdc28b8e169c37) (w 0x6cc29745178196 0x6c429741b38a56 0x10c2a64e17867a 0x387e2f5854a9c3b))))) (q (q (q (q (w 0x6b619e81ad0f9d 0xa0c145810d0d21 0x261413880c90882 0x1a343be8206821b) (w 0xa0e138819d0df6 0x1a464f0895711b9 0x764374893b18b9 0x70413882510516)) (q (w 0x11045b887ac83b3 0x1eb64e089850ede 0x1cf23e7c1c11be1 0x237622087451976) (w 0x274c19b869307bd 0xf7e2ae850b033a 0x4c004800f0e71 0x24141c288a296e3))) (q (q (w 0x159453d4385862e 0xf9e26783e69977 0x1dbc536848d177d 0x38226f8c32d130a) (w 0x9a430d4e0986ae 0x80409f8e1e84d3 0x28ae19d8a2a827f 0x186a709c4131c25)) (q (w 0x1b2c1554e1f8b6a 0x1fd61a187f49c43 0x802711c49f0cb1 0xdf42f085df0756) (w 0x16dc31286410c86 0x177c3b34e258b6a 0x13c44b54e278bba 0x38ae31f8c591c53)))) (q (q (q (w 0x16b422082cf1349 0x16dc10049a5891a 0x16dc17e82009c5b 0x38be4cd8a87139a) (w 0x123432e8e250cb1 0x38bc2a088e29c63 0x25a413889331076 0x216c44e86331c1a)) (q (w 0x3145eb4e339c42 0xe0430c4e35896a 0x38d60b38e349c6f 0x38e62db82110c29) (w 0x9c44b389331075 0xae410082ab05fe 0x15cc2ee8a871c72 0x259a71dc89d10b6))) (q (q (w 0x38ec47182ab0a82 0x15cc71086331c66 0x31562ef8c549c67 0x17846d082310c29) (w 0x1eb435880e29c77 0x245c06281670ab2 0x238c4af880b121a 0x38fe2ac8c4e9c7b)) (q (w 0x169423788d711b2 0x38f4319899b0556 0x378e6f1899a9c7b 0x162c46b88d911c6) (w 0x11a44804e418aa6 0x11a447b4e4391c6 0x18cc4b382aa9c8b 0x38cc7208e3d12cf))))))))) (q (q (q (q (q (q (q (q (w 0x390623d82aa9c7b 0x22742c58e478c66 0x2de271ece3d1c93 0x337a725c0c502ce) (w 0x393e1788e4d8506 0x11bc1554e519002 0x393c46c4e538c66 0x287c4114e5591ae)) (q (w 0x260c66f4e5791ee 0x162c2a089669cb3 0x38f47198e551cb7 0x397472d889c9cbb) (w 0x10342744e3d9c7a 0x351e2ac8d46881b 0x351a722ce4511b1 0x396e37785a50ee2))) (q (q (w 0x28a60ce828f1452 0x179c3094e5d8c7e 0x398672988d89cbf 0x9c40e08283053d) (w 0x20ec6398a309cc7 0xa0c3a988191036 0x235a732c8e304e2 0x39841558e6312be)) (q (w 0x235c73288d89cc3 0x3986730858b10b6 0x235c732ce6311b1 0x398673089670b16) (w 0x269c411848d1489 0x1bc40ba871713b6 0x37cc14488431ca2 0x23dc13882f11c36)))) (q (q (q (w 0x393c0ce8317121e 0x20844e0810c948b 0x337c38b86f70dfa 0x9c417887ff04a2) (w 0x240c48288f50f9e 0x398472a8541148a 0x38f41638e33062e 0x269c4c781ec821b)) (q (w 0x4347244a4582ea 0x1860b48060821b 0x14b41c1820f0c35 0x15fc2878c21151a) (w 0x143c6108633172e 0xba40c14b978afe 0x1bfc66f836918ba 0x27243a281970336))) (q (q (w 0x60e0e082710882 0x18fc4cd8c111461 0xebc2734df38b5e 0x1bf41ec87650f16) (w 0xbc452084b50d06 0x2e45988df311c6 0x206c41d81830196 0x7043a982511266)) (q (w 0x236c42d88d904e2 0xc5c4b382ab08de 0x29345cb848d0a26 0x4342bf86330b5e) (w 0x4342bf86331c82 0xf662a08896821b 0x21fc08b8e0f0c65 0x38ce442858b111e))))) (q (q (q (q (w 0x222271ec58b15c1 0x4344428e3d1c66 0x9d413981ea821b 0x38ce14581eb8c42) (w 0x1dcc39089db07fd 0x22ec687809f0692 0xd8c48689171242 0x33c441043ff862e)) (q (w 0x6743a14cf19046 0x343e0c189028e87 0x28c432c8e2f091a 0x2cec41088411822) (w 0x219c486863f0ea6 0x390618b8cbb120a 0x21023a1c5650e85 0x219c4868e2f1676))) (q (q (w 0x38944f487429c93 0x389c1be4e258b4a 0x20b431286411386 0x3924712899b0cae) (w 0x25aa712ce410192 0x15943a183ff091a 0xbf617e8d489c4f 0x2cec2af8cef1082)) (q (w 0x389c433890d1206 0x352672085a50b6e 0x266c486856507fd 0x38967208e251a92) (w 0x14943ba86f31445 0x389e2b2819d065a 0x2cec5188c731081 0x3926433890d1042)))) (q (q (q (w 0x1bcc1a886210511 0x2e8c349874515ce 0x165439083f906ee 0x6741968e270f6a) (w 0x2e406583170aca 0x3241638e491c4f 0x35244cd4e499c82 0x38942a9857307fe)) (q (w 0x148a6a4ce411c92 0x15046a445238692 0x15947138a7a9a93 0x2c4468d88a49c4b) (w 0x1d2424681811256 0x2e0432c85a50b6e 0x153a0c0c63f1336 0xd0c4fb85c90372))) (q (q (w 0x255c5138ab30cde 0x1d1439e86ff126e 0x2ace1788683096a 0x15cc5598e3114d9) (w 0x6044578a49114a 0xd8c53e88a309ba 0x16941a189aa8303 0x186430a8a5d07ee)) (q (w 0xae41008233046e 0x177454385091c72 0x22924d5c573101e 0x2ace4518a499b16) (w 0x2acc4d58541115d 0x228c53e85650302 0x4341b18d4910a6 0x29f6252896a8303)))))) (q (q (q (q (q (w 0x1d0a534c15b14d1 0x266c32c85a5091a 0x62c4da4ab38c7e 0x5ec50f89c3136b) (w 0x2404416846d094a 0xf843094d1b9016 0x169428485df0a92 0x127c3a183510f4e)) (q (w 0xcb40ce8565091a 0x352611b8a008e87 0x1e9c10083ed1b42 0x189432086430b6e) (w 0x1d0c32c865d0d4e 0x218c559863301e2 0x29ec064881f1386 0x393447b85730aca))) (q (q (w 0xbc470d883f13ba 0x3245598d1b1a7a 0x1d0e2b28a7b018a 0x1d0c4e1cad50555) (w 0x12342528cf095ab 0x141c70d89dc99e3 0x11b4678865d0c22 0x1d0c56a85731ca2)) (q (w 0x3240628ab31a36 0x23da3a1c56514f6 0x218c4808beb1356 0x2fac40049dd865a) (w 0x9c41034ad59016 0x209a68dc19d122e 0x183c2838ad1029a 0x346c31f86550c22)))) (q (q (q (w 0x15cc6788ad508da 0x17dc34389dd1386 0x1b5438380c9018a 0xddc59887c70ef2) (w 0x1d0c16387b50e42 0x29ec0c08317065a 0x1bdc660810d0aca 0xcb43a182c70f6a)) (q (w 0x183e08681810aca 0x317c224824f0f55 0x199c37e86e91472 0x154c6ed834919be) (w 0x305448682f104e2 0x11b40ba863311ea 0x18ec70d87ff1082 0x241447a8c15121a))) (q (q (w 0x60408683170c1e 0x13e470a81ec8c1f 0x11b4155463b8ca6 0x1a1e2b989c28ca7) (w 0x183c45188a11492 0x20ba0c0c10d0302 0x1894295852d025a 0x183e2bf85af162a)) (q (w 0x5a43ef808718b5 0x12d434182f114a6 0x28c408d8df3122e 0x1d4c59d88231086) (w 0x1d0e163848d10d6 0x11043a286f31955 0x14f40c282888f8f 0x14ac2988509032a))))) (q (q (q (q (w 0x2784496822c830b 0x1d1439e86ff126e 0x1e440c28327087a 0x9c40e082511662) (w 0x15fc24685af0bee 0x1f1c2918317058e 0x3cc3a1855f0692 0x123426e847101ea)) (q (w 0x183c163857f0c66 0x199c39e40f586c6 0x207c6f9843d1202 0x614064883f064e) (w 0x9c40e0818312b2 0x23e447b855f0692 0xc5c155846d10c6 0x2e5c246851301ea))) (q (q (w 0x15fc31985af149a 0x3d61b1860f058e 0x61667782e70e9d 0x11b44508523115e) (w 0x226c2af82ab0382 0x2e5c31980f5114a 0x6042d7857f149a 0x1c0a07ac10d06c6)) (q (w 0x38bc1ec41818c82 0x8b659d8833109e 0x8b45188c7307b1 0x20cc3a98813109e) (w 0x289c44b422d9676 0xd2404f8beb0e92 0x8b444643d98aae 0x12b46b0422d87b2)))) (q (q (q (w 0xdc4224817507ee 0x256439087491066 0x22342ab8349013e 0x1fc411688890d0e) (w 0x21fc196827101a6 0x50a069c881111e 0x179c046861307c6 0x129c24f8a310e06)) (q (w 0x1d4c4198813022a 0x9c41a4888912b2 0xaac079846d01e2 0x183c5cb8633111a) (w 0x222c2d7857f149a 0x3d443f884f01a6 0x2e8a069c10d06c6 0x1c9c4ed83f906ee))) (q (q (w 0x1fda07ac32d0aca 0x307a086c6f31a5e 0x158c6ff41158ad6 0xf8e493890d045b) (w 0x17a43b5822d0e6d 0x2ffa116c3e3142a 0x189454d857906ae 0x249c48688e30ece)) (q (w 0x8b42d2899b0cae 0x1ffa116c7450dba 0x12b457945239c96 0x2bca116c441045a) (w 0x11046ff85631c22 0x12d46908b788d0f 0x1d0e220873d12ae 0x235454d857917fd))))))) (q (q (q (q (q (q (w 0x195c312874311fa 0xa3c4e486870b4a 0x1d1437986dd033a 0x197c64b83430882) (w 0x1b2c25a85228f8f 0x1f1c291c8d711ea 0x2c1c116865f192e 0x1b2c405422d8882)) (q (w 0x1b2c39c47c791c6 0x24009800f0f4a 0x95c34283128e73 0x3262413cd57140a) (w 0x237c41d82570d0a 0x25fa413c8270d96 0x2dd4382482f92d2 0x135441788271387))) (q (q (w 0x17a41738a15095a 0x209e29987c71bd2 0x277646b86cb1ab5 0x2a6c0f180310d85) (w 0x296c3a881690dba 0x12d40ce83170892 0x1132524c56304ae 0x321c01b8a3f15e2)) (q (w 0x12d418b82571492 0x237c36588069493 0x23543658d3c94a7 0x27745298a4914b7) (w 0xf34413865f192e 0x31406580b90e72 0x1b6c3ff4a7b8a66 0x23d436582570d0a)))) (q (q (q (w 0xa3c0ce88d71212 0x1d14163870f0de6 0x8b653d8441045a 0x245c467892119a1) (w 0x158c48946db924e 0x266c2d2851f1a8e 0x272416486210db6 0x1dc436e819d051e)) (q (w 0x1d143798d2f0e82 0x156448946db8882 0x9d436d85170ac6 0x343a36dc19d1392) (w 0x29ee18b86db120a 0x1bcc14787431391 0x1d0e34184410e8a 0x2ba43488c790379))) (q (q (w 0x240c2ae85cb080a 0x139c3a1819d1212 0x12d4341831b175a 0x1cf44ab8a7b14e6) (w 0x1bcc69789850ebe 0x1aea0dec4410e8a 0x27242e5861f04ea 0x15740ce86db0a2e)) (q (w 0x23d445c88f911ee 0x6f622081bd11fa 0x14f4110834f0fed 0x240c50c8a310aba) (w 0x241443388bd1212 0x674310827504e6 0xb1c147828b0336 0x1bcc4f08d2f037a))))) (q (q (q (q (w 0x6f622087450e7a 0x3dc08e81331085 0x5e404a82711266 0x169424387df00de) (w 0x266c2378215043e 0x200434285631b66 0x398c48988d9122e 0x378a04ac0c50162)) (q (w 0x23f447b89010aba 0x393c47b4095812a 0x254348c5410267 0x377410f811c812b) (w 0x1aee31f8db31336 0x29ce6c987c517f5 0x1aec48684b505e2 0x9c4499884102da))) (q (q (w 0x23d46ad89030d0a 0x2c428880951212 0x1c742568bb0812b 0x2cc449b8765169e) (w 0x6fc37486f105fe 0x24cc4fe82891086 0x245c3428a3104e2 0xb1c18b891310d6)) (q (w 0xb9c726471d833a 0x398c38e4a7b9bd2 0x1e9c53d89008e3b 0x6f404a871d11ee) (w 0x123424f84a7045a 0xbfc4204a7b81a6 0x28c46f482711266 0x219c47a8737121a)))) (q (q (q (w 0x8b40de809514f6 0x34c246849f094e 0x1bc20a809694f7 0x89442087dd011a) (w 0x15742e584b50146 0x1cdc6ad89031462 0x235c433890911ea 0x29ec32f8c970d22)) (q (w 0x25416381190236 0x127c253822d037a 0xf8a037c0d3091a 0x25632e88690b4a) (w 0x8b208cc2c71955 0x46432c80950c82 0x25622087450de6 0x67434389df051d))) (q (q (w 0x25432f8c970a46 0x25622087450de6 0x1eb41be879516a1 0x325c12b85630af2) (w 0x18fc49388e31202 0x197432c85a50c4a 0x1f1c0b389d8837b 0x211a116c927192e)) (q (w 0x294c5188757139a 0x13945cc43e390ea 0x277e342856313b2 0x18fc32a85a507c6) (w 0x8b60de82c7045a 0x28c467689cd107d 0x8b4431882f1202 0x1bbc37882db0d6e)))))) (q (q (q (q (q (w 0x8b629981bd0232 0x1d5c51889cd1081 0x1b2c31f87ff0cb2 0x235c43388f5121a) (w 0x2d741e7422d845a 0x1d243ca8bc9144e 0x95c2b187ad0daa 0x123c71a831714a6)) (q (w 0x197c64b85330926 0x259a1f1c5a5033a 0x19741f188d50af2 0x158c1ee82b287c7) (w 0x37bc47e88f904ae 0x1bbc49b82db062e 0xf8c163828f0dd2 0xace32f8c97033a))) (q (q (w 0x23d436580a50ffd 0xacc46b8905117a 0x4240698095045a 0xb1c07d409580de) (w 0x67422086db0e8a 0x1e8413a83de814b 0x351c504876d0386 0x248412b855d0a16)) (q (w 0x249c4808917119e 0x19642d286350c7e 0x346a07dc19d0cba 0x1bbc34686e913c2) (w 0x244a116c19d051e 0x195451485a513be 0xb6c052822d0c7e 0x8b60ce828f0dde)))) (q (q (q (w 0x8b447b8e5d1201 0x3ee05280fb058e 0x17243038b750f25 0x12b426c82ff15a2) (w 0x16941ce83a1180a 0x196432a88831462 0x95c342855d0c7e 0x242447a8903121a)) (q (w 0x244a116c0fb10ce 0x2ba41e743df8446 0xc5c5e48a2716ba 0x1b543a487950f7a) (w 0xf7c12b85630f5a 0x67425a8493091e 0xf7e3ca8606879f 0x95c2b185cb0f5a))) (q (q (w 0x1a1c1e788fd11ee 0x197432c85a50c6a 0x37ba1e7c65f192e 0x67414786e9126e) (w 0x21941ee8d7a87c7 0x23e447b82570ac6 0x110c19983e311fa 0xb6c4ed83170882)) (q (w 0x1bbc37889e112ae 0xf3c163828f0dd2 0xf3e32f8c97033a 0x19642d286351599) (w 0x12d457943e38cba 0x844a787148d0f 0x1b745a6893703c6 0x1e7c3ca87930092))))) (q (q (q (q (w 0xf241df8607012e 0x241432a88830b4a 0x8943ee8257117a 0x242425a855d0b96) (w 0x1f141a7810c8043 0x8431a8669141a 0x21c3438493091e 0xf8c1638a310442)) (q (w 0x89442087dd02de 0x12d42ae85cb0a36 0x242447a890304ae 0xf3c4828867117a) (w 0x254116865f192e 0x86037810901a6 0x136409d8131023d 0x26e204acad1142a))) (q (q (w 0x4600881910326 0xf2404a85eb1462 0x196432a88830742 0x2c441387c70c7e) (w 0x1b7449b8bc8821b 0x2b9c3ba876d1662 0x165c2e88a4918ce 0x2e406584b507c6)) (q (w 0x95c0ce80c5062e 0x182a098c6810ac6 0x29241fe85d119d6 0x12d4340856304ae) (w 0x1ed43838cb48277 0x4c4163813b0876 0x158c086868114b6 0x14cc4ee8a5304ae)))) (q (q (q (w 0x43605c80cb018a 0x245c098c563189d 0x19642d2863f124e 0x2ecc627413b8cba) (w 0x244c31f8559044b 0x5a4361422d924e 0x1d2418a8bc903c6 0x10ec3da87070daa)) (q (w 0xc5c05c86850e3a 0x158c12b82c7033a 0xf8e06280cb045a 0x23dc480863f0449) (w 0x4ec116856307c6 0x34c0378021021a 0x4bc6ee89a2844b 0x2544208673173a))) (q (q (w 0xf241388933180a 0x1954441839d0742 0x23d46ad890d0c7e 0x43428880b1044a) (w 0x4be069806f0042 0x23d2112ce4f1225 0x43409786910a82 0x86069806f0042)) (q (w 0x1be24f84a70e71 0x158c4cd85a51bfd 0xb1c1678829105a 0x1d14379819d051e) (w 0xb3c0b08314821b 0x23d441082570d0a 0x1d14387810d1212 0x23f45238828825f)))))))) (q (q (q (q (q (q (w 0x59c36587e887c7 0x1a1452389d91036 0x20bc375881e8cd3 0x14cc0de82c70cd2) (w 0x4bc1f18441091a 0x23d45238820837b 0x6f609781bd07c7 0x1d1440f86f31a19)) (q (w 0x1ff2334c4410e86 0x23544ec86cb02b6 0xacc24a82cf11fa 0x325c0ce8669091a) (w 0x125429142b38cbe 0x325c15988f51042 0x8406981bd0cbe 0xf8c24680fa837b))) (q (q (w 0x4ca07dc12f0882 0x19a424683cf092a 0x2082097c0fb033a 0x3ec09788f50b1e) (w 0x3ee01080d3037a 0x20843658e631045 0x324097cd591036 0x2542010c02101f6)) (q (w 0x31d437488c31276 0x238c4b58a3b0232 0x3ee25286e710b6 0x18fc4b582c71451) (w 0x4ea099c9271226 0x16a450c41bd894a 0x9d41398a9b1a8e 0x18d43d0868d0ee2)))) (q (q (q (w 0xa3c51486e90dde 0x274c19b81bd058e 0x245c46789210a16 0x3ec0998563033a) (w 0x12b45ba41bd894a 0xe741478c050dd2 0x18fc4b58883058e 0x67407d84a5037a)) (q (w 0x12b466387fe837b 0xe7453f8c0502f6 0x18fc65288831082 0x6f446b890d08d2) (w 0xa3207dc4a501f6 0x12b4138899d0f72 0x5ec65e85010c6a 0x67405389690ff2))) (q (q (w 0x22c446f88d70d02 0x129426e86e711b6 0x29a0dec0fb0cbe 0xf7a053c90f1182) (w 0x158c32e87ad0b4a 0x31e45cf85a28567 0x255c3b8827510ca 0x1ba43778c7f13c2)) (q (w 0xb1c514828f0c6a 0xc6419b83330566 0x67428585cb13a6 0xace340856304ae) (w 0x29fc0c586410f45 0xf3e400817b197a 0xacc46c8e45014e 0x197c25284dd044a))))) (q (q (q (q (w 0x132c39b40a781f6 0x5c4040898f14fe 0xf7c70d884087bf 0x29c46b846907bf) (w 0x8406980fb037a 0x182407c8922814f 0x20ec01886210892 0x78c28f84ad0b92)) (q (w 0x2d3c5688af71536 0x24dc346877105b6 0x1ba437786f116fe 0xa3c19b8ccb0b4a) (w 0x269422186590caa 0x674086863f059e 0x238c40d82570ac6 0x216c45888df11ae))) (q (q (w 0x3e626e85330dce 0x210a07dc5f115a1 0x18fc4648b7f15ee 0x2a6c0e0886b122e) (w 0x332c14786ef0d1a 0x1234099813b058e 0x29607c819d014a 0x43645e89050305)) (q (w 0x332c1ce8b7f01f5 0x434246896b1106 0x219c481890d0c7e 0x1ce2052c0f9014a) (w 0x140428384250996 0x25a441d87d70316 0x5340ad814f02be 0x67416789d9134a)))) (q (q (q (w 0x237c46b881b0d02 0x208a07cc4dd0dce 0xa3c63582cf1432 0x1dc42ca85a91536) (w 0x9d413986dd0de6 0x145c3a287411bfe 0x158c0ce84411392 0x141c21587de821b)) (q (w 0xb3c4ec814d02be 0xacc41188d91c8a 0x894340810d091a 0x56c510410d89ba) (w 0x157416781d9059e 0x240c41082570d02 0x3e408689051212 0x8406980a7014a))) (q (q (w 0x19545908882814b 0x1fe431f817b014f 0x3e625286e70f8e 0x18fc0bd8a7f1105) (w 0x129446c89171002 0x32f453f89b4821b 0x1294471880b02f6 0x1694098822c8267)) (q (w 0x5ec4c4863f0caa 0x18cc441859314fe 0x3e408681330c7e 0x294062896901a6) (w 0x3e601084a509ba 0x12b413883a31339 0x2d4c2808635058e 0x674340817b197a)))))) (q (q (q (w 0x1b9c4ee8a530ff2 0x197c25280c50162 0x12941e788d88263 0x6f64978c2e8277) (w 0x224431a82730479 0x16942d486551432 0x70c00081bd0b2a 0x1a0428585cb0eee)) (q (w 0x67411282570ac6 0xf7c46b41d9862e 0x197c098813b03b2 0x32c06984a501f2) (w 0x29406289690172 0x324097802109ba 0x2dbc1e94021814a 0xb9c1b4828b056a))) (q (q (w 0x37a437f86f30f42 0x1c0c3a2873d0342 0x127c25384411392 0x142c440888f091a) (w 0x2961388251036e 0x47c5ce80eb1345 0xe8417f8ddd15a2 0x19544418a310792)) (q (w 0x20cc4df80a50cb2 0x38043f882711266 0x42442788970c7e 0x222c710888d0a22) (w 0x22342aa822f110a 0x220444788851c42 0x52c8931116 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1823994134176776196),(4,119860593524869),(7,119860593524871),(8,16779002019),(9,119860593524883),(10,981897982155915292),(11,10920940892388331790341),(14,27716837426),(15,761166618121928791),(16,5132014184789647135695688643813417),(17,515044718053547161499015979150),(19,1563334790775710933539691520506427226949235123522988408857),(26,8412530502476195242009),(30,113263121064073),(38,761166618121920564),(47,2576128491969815592949284929445908),(48,653661659850286218500846436356),(50,52292277418492987725455495),(51,11474343210751126437896),(52,68009493665100585403318407),(53,539803519761609985081052635269),(55,76473081481796126996234264),(58,2576145825547958968577912887386120),(61,347130055942791821369308422363250263490584),(62,68009789024702986265403524),(64,9335065933273478979741),(65,1612345298226110505),(71,557139212270719285252192338054),(73,123159866572825),(74,42374274404601083984714829197982466188),(79,1032518461159484468185619046453),(81,572010483016966175),(82,23112671040086155738507345894771305782259533283348),(83,626473226597592433227825086624),(84,1126024166287753365),(86,12081062043),(89,14942159953224739758086),(93,9335137994716411764893),(102,51513589113282506644953956218218676245),(103,58492684761830381863098606585945554976),(105,9335137967774550917207),(106,98966516703367),(107,1134994527540666500),(108,784732759928838294830099027034909490264060995619440967686),(111,844344325175310610802552586292),(112,3394597243923630030856),(122,71282001459477308395322872580345864233),(125,77078356133924275152732334),(130,9224371956933029240979),(131,310374907631947240924395466014091417723028),(133,38687913894178391631069209),(134,344405636829382050008967601743130815692824),(135,96718788214902771012575253),(137,5152358488069167625756303073648665),(138,1085497268072390820),(139,3911146641174630408217),(140,169337474686996),(144,76472823227379098217324640),(145,67405731857672160349945996),(149,2596462898077505585357645718921247),(150,139101979844796),(152,23112671044177520665776766372106700780946241953813),(153,42208120910080938768021395641943523352),(154,1085491220154228896),(155,38387232159450953853558846),(157,345768926495388003054815086453622051504152),(159,631419546256495266526410383522),(168,38689205310397983312044061),(170,1563287643006152689219523938573706894625074112374711369753),(174,436897544312922132),(178,10330613578822467133457),(181,784732759928815991362641561039308184265727622311145832468),(192,9335183018066892357672),(193,2150190463861709940903384430485524),(194,347130053204349574444687339370863116230694),(195,1337598229742911508),(196,62870599741582824055120008),(197,1013430876934627488),(210,1148557008704356559),(211,51177306249535300926825159649875083270),(212,10773348927599370608644),(214,1040457421494231173),(217,626467786025566774630070681732),(218,1026915284316102788),(222,2596428236965737314760591808004132),(228,8265042157866287136792),(230,8892375604549394178212),(232,95668787273862),(234,130870942619022643610140713),(243,15385039469419541471257),(244,626465669925654504324447068212),(245,487301963811353665401371977905545115148292),(246,9335065932723052249140),(247,76473782548155566501773474),(248,22016377540168924856872079245024680574204533473300),(252,10920940921525658525704),(254,1261056275853238280),(255,13134550210374361489413),(256,102266259734690),(258,576530577600741463),(259,886454532439467931273647169572),(261,49187358577548517910310562427864137732),(273,4685936921012739579924),(275,10330573020586693566469),(276,13208337187768711503919),(277,37269719171151820797861409086684677944324479533109),(291,1860157076983472166),(292,14610330271413866733609),(295,9335079443514820132892),(296,463919145969664007),(302,15348087433923989241863),(305,562164084513662868524632204501809876844548),(306,1085469776657326242),(307,8892393620597372199057),(308,8892393620597372166289),(309,3300654586388159899675400504979053442463055876),(310,1652879341253935148),(319,102266662445202),(321,1400676115739484201),(322,8855450553817697746972),(337,170432557203494),(347,734156016010969188),(350,1135011022027194523),(352,11510507473689501226083176654672040150169668452356),(353,1144046262788087982),(354,631406246227570903356657623197),(361,32038784983802034472189980),(362,851279847053607069),(365,3481969),(366,1148557009375109293),(370,11806492700914517016593),(382,1148522919883980959),(385,76774980683611986398986382),(386,305313539461226088575345979761857971391323583338233906),(387,77078355489831455126102041),(392,11693429349792574269027992276852116183702877478929),(395,67),(398,224307217989731),(399,108312969494662),(400,896305396087570564),(401,14631461010),(402,626461136084909589234153734276),(412,11953940561512800755716),(415,112163609419908),(416,125358017388676),(419,13208377720165357969481),(424,31435797993686594795110436),(425,6612798422729536300421297610293289),(426,1288081172555046926),(428,16912818200),(430,31059742332327537250634213223549291233303740481556),(431,113263121064070),(432,126457663250566),(435,765078984502329976903092609044),(436,170431214927919),(441,1535775853122846728),(442,111225898279995991730552873),(443,812120101089538250969568321543),(444,626470506108656417140225941660),(446,1071984270166999137),(450,68915412996308745484468249),(454,8560262140434176327816),(457,981897982156251301),(459,2596462899286431431994423353262112),(460,9408979020804116619421),(461,15053020595190753755202),(463,923326993851793540),(466,932334193106534532),(468,986377388634980484),(469,119860593524899),(475,170980367073367),(476,190836766552482839011568706870765952101907666775359556),(488,1148557008100360354),(490,423386749323329567),(492,42040243066557555010012442335979675688),(493,124826276857160326758129737),(494,500916914047728736808634654312452399169564),(499,68010047279112320812572822),(508,812120101421584155593287475268),(511,23204159849993361071295288384394857272779540340757),(516,414379546176069652),(517,1563334789770928526567222402888531283173467647300988502040),(518,3925388513053690981686093550623829330971852816),(519,9408924972659309617328),(525,72845418376549429549342860),(526,9371959419221405409406),(538,8892393620597372199081),(539,1144046262788145326),(549,56830784619348653176776037682020237316),(552,11806492721256891645981),(571,1837537925454864445),(572,106389051204313616998465563),(573,977380085454143540),(576,1013430327178428571),(579,316946806196426611263359614993),(581,75566055071195379098968221),(588,5132024103726016743160279873151013),(596,423386198628089909),(611,1405091244346761510781745001013511972481826820),(619,63473233261632646693503998543599878188),(623,70126147096801536703266948),(633,8458675967281456266927013980905520),(646,8301958157414907936913),(648,15436906723),(650,2556298354646192264176953286224098904890852214432327966768),(653,572017632325533727),(668,111527465611576750140743753),(672,69825498644567),(673,8781695141208057766014),(674,4722803379867625103389),(675,1032518466545938241309106700356),(680,71939609680759268614389894),(702,77077544396104293640642719),(705,9335119980315284979874),(708,1040457421494231175),(718,812120101089506725772176728089),(719,2150098843603384418182525842767876),(720,11806492730052984668201),(721,2150190460839210870385628521054212),(725,1639371844329504812),(726,9335047906772287815708),(732,72846562326915467196104877),(736,2810177),(737,1080994217999302828),(738,1135039063399170220),(739,76171219038349435975893196),(746,3824722098553589055442726520544150377799893045),(747,51509735027119074660946957828498800644),(748,13503584177088541343790),(749,13503584176538181550126),(760,1080995317645164718),(761,423386749323427890),(762,76775681939149551442460846),(765,42039127536505838857193637994438238228),(766,980486596373007170792585642030),(767,187470289715229),(775,1139543212245450940),(785,235303676428338),(788,9335043396581295685780),(797,42041724001886446529684509953602519092),(798,1783494729926393914),(805,1144052860663316666),(809,123709622223016),(813,344405636788797412577180640848649682845841),(816,436897545923739677),(817,6896281737547436925804364555321364),(818,1416241616946067387171720163490684047737389060),(819,8376949634513990107304182531137577),(822,4605276764553005210012924943816417639674322950),(836,1751936540138848260),(837,67103463518287554891923598),(838,3481897),(839,257518126310462718574569136136),(841,1842008532686258180),(842,38689795628729638756794385),(843,229254349127700),(844,1441256896803635248),(845,3800452665933491150889),(846,576530577130856479),(847,1148557009375502556),(848,8560320698774472663204),(850,3318025),(851,626470506219363903181455589538),(852,11363649242107861958661),(853,21103644616120552141437420175813419028),(854,3318037),(857,3449113),(859,3514649),(860,3547417),(861,2843689418449443262822728933783647986891595924),(863,316951037621258201802096492582),(864,11342102552),(865,178283313818643190094904737796),(866,30528845325008547973685277),(867,3547423),(868,555399311443214344427040748572495107866656),(869,15503794329),(870,11806492737749431607321),(872,9408979012004198236319),(875,3449129),(876,4685981957009013284902),(878,3547433),(879,14499618272979467206722),(880,154487289995334),(881,262472305979671133941301526556),(882,1819512527466643500),(883,15503990985),(885,47832312815641),(886,18740564052032768300023828),(889,3547445),(890,1540279456910876679),(892,3137847),(895,3547447),(896,1071984270166999166),(897,981897982156013608),(903,3547457),(904,3252551),(905,15369773257),(907,9335137992515777699993),(909,7221379694600490660604196099391556),(913,3023177),(914,3481929),(915,3514697),(917,572019281391976535),(918,262472608211071987804453117958),(919,14610298737421724516418),(920,237502699683890),(921,3791299564806799761766737654140936455968694278),(922,316946806196426601915497283632),(923,1026940575633997924),(924,8523377660035968073752),(927,12581143384562709635110),(931,21270224078383899693974583369707757585),(933,13208364209916567396390),(935,31435871735624143372533798),(937,53332219961373),(938,6896266879848449680114073011798020),(939,3579064714897698005012),(940,1540287703315832905),(941,138548264091780),(946,3514721),(947,1144034165945630846),(949,1080983771162443888),(951,3416421),(952,3481957),(955,272378244514577812723161440294),(957,3449191),(958,3481959),(959,76471199486006963150258228),(962,31435797966662247714988040),(963,32946918338680239438708780),(965,247610980104290664207699984388),(966,1148548762434330850),(972,21269940117223320082491742647799644192),(973,316946806196354540473571155985),(976,227057339220018),(977,1035947774888738918),(978,981897982155882520),(979,1008926177124515936),(980,810728206269186100),(981,1013430876934242399),(983,1400653572999610400),(984,29140279615517),(985,107598382910851808959569961),(986,126034354072493372836585513),(987,138548934582325),(989,77078245453464782308622545),(995,1144041307401420824),(999,262474421415374501407766159385),(1002,16913072217),(1008,1724949030188318768),(1014,169880721227796),(1018,71637415128356456089854023),(1019,51177427936563469212387987541813526534),(1026,10921089541962830520358),(1031,140203907670242),(1035,382494994657707949829403349829352310382612),(1036,20804157471),(1047,1008862398067048472),(1048,711649014467035166),(1052,1265544484197122068),(1062,103669226351082535891025988),(1064,9335065929974206136480),(1066,29058646066),(1067,5172640916717201412270845955604504),(1068,15053034108739421585474),(1070,1085494517078286505),(1072,13208440776058035019817),(1076,140204712763580),(1078,38688873133881270865174548),(1080,1148541615004549255),(1081,12101519019901194674201),(1083,4685981958110806876201),(1085,38688873133870825034907665),(1089,9335178533160573698252),(1101,8486403092793753395252),(1108,20805115966),(1113,1148557008100081822),(1115,8855473082259450224692),(1117,1144039663100477509),(1119,20804182047),(1122,138553096519884),(1124,32988905857044),(1126,13208422760010325221414),(1128,12987016787981905764377),(1134,33249297426090978951086100),(1142,9224412494277410963602),(1149,1540284404780949535),(1155,14942159959822749024260),(1160,11806492721256891490321),(1165,1878054376833458205),(1167,122105418945716624359235621),(1173,12618036870511575359561),(1174,12618036870511172706383),(1176,190836766552482839011568994073761871377824855647371332),(1177,436897548205441055),(1178,169328817643545),(1179,3383639),(1180,2810185),(1181,3383607),(1182,3246906201042646671368),(1183,396350855626096665),(1184,391851652635893780),(1185,1261055726567235604),(1186,14093884496544566927422),(1187,396364600662442022),(1188,154487692656727),(1189,20805115954),(1190,1144046262788145329),(1192,20804255797),(1193,140204713017564),(1194,1531274456679915540),(1195,3383679),(1196,391853304453677087),(1197,4722938491705274064958),(1198,576530577198080031),(1199,15570903193),(1200,1062970470419120180),(1201,1067452075250319412),(1202,17614360270052514216056780615321903129),(1203,1044934080871530568),(1204,119303454654488),(1205,140204712886460),(1206,98966314582056),(1207,3726656682439398203399),(1208,38689020824928551438647316),(1209,2892087),(1210,42040993758369691959087138203828887688),(1211,626470506366937855769185632413),(1212,188572150300692),(1213,5172640915508128113312758343737525),(1214,15503917257),(1215,1008925070632681544),(1216,38387564205356126657241161),(1217,2548021),(1218,3416405),(1219,38689205319405180285091869),(1220,1049422282772512792),(1221,2892119),(1222,139104999022653),(1223,8302007724501753921695),(1224,222108462866476),(1225,2596388618048038926261396158414880),(1226,2629941),(1227,1612349146651205673),(1228,42374274387248158194583867068592095253),(1229,140204713017532),(1230,1720445434923532382),(1231,316941969976567255590391824416),(1232,2629943),(1235,8892344074403931488409),(1236,2596462900193605457090606491222064),(1237,347130055983356630603047290637978786406468),(1238,1139543212245614780),(1239,139104060145843),(1240,4722938467513333497888),(1241,262470492037476332793191841836),(1243,6247608631146257040041663252545556),(1244,1126024166287753362),(1245,1139548159443640477),(1246,65287861030954679141466247),(1247,6198831172421740118044),(1248,3416373),(1249,176477925212247),(1250,1144006670839177256),(1251,2793781),(1253,3246933230887956152340),(1254,1148557008703971487),(1255,119307279974472),(1256,2924885),(1257,31435797993684394429415444),(1258,316946805938140666284986671136),(1259,67958890910148780492683638912401334276),(1261,3514709),(1264,3383655),(1265,229254080634957),(1266,14093889002891899527230),(1267,9335137999664684245200),(1268,139104999669853),(1269,1040430481714503832),(1270,9408852906269245431961),(1271,1139548159779184797),(1272,170427859386399),(1273,65289410566464070132859025),(1274,911162558709727164257830248496),(1275,170432825540646),(1276,2793769),(1277,2531625),(1278,34155880916661281571020838),(1279,316944084415979791197355114504),(1280,628941247145531512119742349454),(1281,6652887868124980829597840940785701),(1282,86871619936289),(1283,10921215642752396894246),(1284,267426484283635801780595769380),(1285,314473646385412915818534608958),(1287,3449161),(1288,2941249),(1289,11400542751697301381145),(1290,140204713033950),(1291,900803498021822473),(1292,2150190453584585897409895756611588),(1293,76171182117838041390874820),(1294,1139514621721690274),(1295,1139548159779242141),(1296,38688873124867474540666900),(1297,169328817643556),(1298,9408839372378203242655),(1299,12618144956902229598278),(1301,9335097462319832735945),(1302,9335097462319832735908),(1303,170428463489062),(1304,1139514621251829917),(1305,107598235332395619655786537),(1306,2596462902913208890840510437507104),(1307,129662016957052695708631120),(1308,3514711),(1309,9408979012004332454045),(1310,89464348029142593159110694),(1311,89464680070535919931039782),(1312,170432825565222),(1313,8560329705973257404550),(1314,5132046384832855422636381376290868),(1315,1531277205525930013),(1317,124523528839379409598750790),(1318,9335137994716076212392),(1319,2596428234849711257023324682379337),(1320,1589841041367203872),(1321,1080990911678709784),(1322,38687913894178391631069204),(1323,12544240884267293581337),(1324,11879637126),(1326,9408924972660920205478),(1327,1148555905367113890),(1328,423386749323329574),(1329,3137893),(1330,2695465),(1331,170979964411974),(1332,12581075790981719293960),(1333,5132046386949029094862482914427037),(1334,1531279404817907785),(1335,98966515687445),(1336,1787965337157812228),(1337,316951037621258197951658237993),(1338,1261061227883470856),(1339,1139543210634682525),(1340,5172640915810248617503006563475606),(1342,1148557008301424797),(1343,9335065929974206242976),(1344,65894058146388948185825332),(1345,812122821504678280811744927761),(1346,169328347742233),(1347,1148557009375518910),(1348,8486317494715026243612),(1349,10920981438528873611272),(1350,71335183677961894102401192),(1351,1783483730447679532),(1352,108210298332288151586324518),(1353,1080989261941514281),(1354,21269940112270350741253668589885849632),(1355,3468384250456917139481),(1356,18777455066106893195242785382301466660),(1357,10920981453922841731110),(1358,900805692213108757),(1359,2924841),(1360,14093884491596093440031),(1361,7268413514797677953044),(1362,34155733495850322691825672),(1363,12138353934861957496840),(1364,31435318265738591692029960),(1365,1878051628054511636),(1366,38688873133874673795407880),(1367,846818997066093688840629444678),(1368,9335097462319832473764),(1369,631425891530065249154420351017),(1370,2793753),(1371,126455179427864),(1372,71939277553794800009076881),(1373,414379546377396244),(1374,9335097462319832539309),(1375,2548009),(1376,1873567817757229088),(1377,23112581841196892189607044521502369491680074571801),(1378,572005534744707097),(1379,812122821762973238486863740936),(1380,2629913),(1381,2292130184724220264900957787332628),(1383,20804059167),(1384,140204713033918),(1385,20805312550),(1387,8523404687681248616600),(1388,1013431976714698785),(1389,98966247776308),(1390,38689795588185695493234705),(1391,576494840385421344),(1392,15571099849),(1393,89464679944432381115809817),(1394,626473528865958842726360621218),(1395,15053020599040051101762),(1397,5172633491494854340824332420513951),(1398,127008962560166),(1399,1531279404549349396),(1401,423388948413997076),(1402,900799093062967305),(1403,1148555359033999519),(1404,38387564200844280625438758),(1405,102767107193236857987432468),(1406,13208332683068834390054),(1407,31435318328790635742560263),(1408,1044962122310148135),(1409,2596428236965737314760591606677542),(1410,124524082295756912652320816),(1412,76472860120867245636517928),(1413,314470019275912684102266372134),(1414,107606942200102012205072461),(1415,2924825),(1416,32644834507279763912720452),(1417,7969930299079226622021),(1418,1139548160853319868),(1419,31133566511758589951508521),(1420,3468384250455507836953),(1421,1044962122310688903),(1422,140203706310846),(1423,812122821762932697843544432657),(1425,812120101089506725772176728081),(1426,31435871735624143573860390),(1427,186931808501780),(1428,86871083065377),(1429,1148555358832672879),(1430,131951059410985),(1431,27808540784355812424450056),(1432,1842008535035191302),(1433,1135039057156775977),(1434,188022797295689),(1435,1148557008301441183),(1436,8560262142083443769413),(1437,436896997510127647),(1438,12618036868861905264713),(1439,631425893485965129097560735903),(1440,170441416884347),(1441,138553767559237),(1442,139102919237789),(1443,1139548160853319900),(1444,1441222258025955360),(1445,76473413595259146729726109),(1446,229254080528404),(1447,140204712902846),(1449,626470203840285489743847989396),(1450,123314603042287727034376258),(1451,29058547750),(1452,1135030815786934473),(1453,11806492730052850294816),(1454,13577380161132121882672),(1455,72846562344937563495145669),(1456,257522661737870855768969347113),(1457,1950107019310735368),(1458,119996218169786276782538777),(1459,8892375604549595537584),(1460,11363649242107862130708),(1461,140204713033823),(1462,106390195064580722116984864),(1463,20804255763),(1464,981897982156275784),(1465,140204712624237),(1466,227055460089943),(1467,555397317154968036855602119447483552776198),(1468,38689205319407381657157652),(1469,846776247694557221),(1470,139102986404027),(1471,9335178522162974015650),(1472,15385733114479583625284),(1473,38689205319407381657608224),(1474,31133086873886975563300872),(1475,31133086873886976637083668),(1476,170427658084359),(1477,13135149190774271000644),(1478,121509458256037),(1479,106390195001530327132381216),(1480,10330573020586693566471),(1481,10330573038179483648025),(1482,11806492721256891547673),(1484,111225898279994892218925097),(1485,1639371844329504817),(1486,131957436235919),(1487,1603340298196131876),(1488,1139542110049312935),(1490,20804558910),(1491,13134568226422474448964),(1492,13134550210374026240036),(1493,2150158270771006118223683948429316),(1494,1720445434923409502),(1495,2453326996412309174512357319320240960636878873),(1498,8276064949556856490546620172714050),(1499,487335859104958825437394136562487884038148),(1500,1148557008569860269),(1501,89464348029139843910148101),(1502,15680200863405396246536),(1503,7221164283057729943153543209590852),(1504,257522057164172478927826354196),(1505,115457138711704185225207870),(1506,1603340298196131908),(1507,14093889002892771704891),(1508,846840451219170722520232132615),(1509,1819512527466668073),(1510,15237474528978331689033),(1511,119860593524822),(1512,631422266597870850165708152977),(1513,1148548762098712766),(1514,4685869359320271101972),(1515,3468384250455507804180),(1516,4624854909797813294788254985568404),(1517,108207347366681900420472928),(1518,38690312196110496035110944),(1519,2596462900193384091658122886307913),(1520,2596462899286689726949350430982182),(1521,21542453298),(1522,257518127491198470972730712072),(1523,1139543212245352635),(1524,70126110225837986101665990),(1526,76473782548131927001776290),(1527,9335079445721964462180),(1528,3247018807526005350420),(1529,1148550411634589793),(1530,2941239),(1531,197366498344998),(1532,122408425186410819356295234),(1533,115457138711699237825658942),(1534,27716468774),(1536,1878051628054192153),(1537,138554572284001),(1538,9408965509455546138830),(1539,576487143132889119),(1540,24092590118),(1541,8560262142083443261511),(1542,1126024166489415858),(1543,72845455265533977341075596),(1544,1148555360107618463),(1545,21269940117222110898395189689482346528),(1546,9408979020804049870948),(1547,8892375604550803300525),(1548,9335119980314076512296),(1549,1878056576125435977),(1550,106390194929467785225043999),(1552,129757876101316),(1553,130857387728993),(1554,1182081070102560498962621953313743991715602453),(1555,13245338775502938030142),(1556,32644834507279763644162068),(1557,21102972480208564140966736169063143557208855552025),(1558,12544240887017348079636),(1560,5132068657476143390563820460482580),(1561,84566322337541638780091286670203357828772822736420889),(1562,1126026915805282482),(1563,53330877587481),(1564,1261061227883470868),(1565,8707908163813707849909),(1566,10330573038178879610897),(1567,19931742246),(1568,391851652635926553),(1569,72241878051680066580316294),(1570,238052790648870),(1571,8302034751044501839965),(1572,13134550210374361751588),(1573,594283460661206683532781674650),(1574,3246933234736448290836),(1576,423386749323354137),(1577,8892344075504718184593),(1578,8892375605650315141321),(1579,9408884439714182586569),(1580,1148555360108077278),(1582,20804059155),(1583,169328347856925),(1584,139648580722783),(1585,1148550410023714975),(1586,5608377704740800397336),(1588,22884630578),(1590,8560329705973391605894),(1591,31435871780660690542968870),(1592,15101141097),(1593,1148557009375060127),(1594,1148557008301318303),(1595,576530575318753328),(1597,174243349318581647217507659110908426584096),(1598,16175005897),(1599,4501446939737518915604),(1600,1540281106246066207),(1601,576494841190826016),(1602,76473450452714096398680092),(1603,252563344724350999821138575364),(1604,9335178533160036696237),(1605,16175128792),(1606,15504023768),(1607,1261056276255940616),(1608,170432825565215),(1609,29059178549),(1610,9408852906269245431953),(1611,139654084690049),(1613,8302034753247350333593),(1614,2596462900193384091659772153749577),(1615,1182081067942362156952157869211953170244345864),(1616,31435281372250444272967688),(1617,626473226634503924777362038946),(1618,9408852908468805558429),(1619,23019380789),(1620,229256362475573),(1622,254448167070265264233288025384440151053193739195924533),(1623,76473265985273361182818473),(1624,9335047910074916995096),(1625,9335065929974206242849),(1627,140201759989950),(1628,1819512527802212393),(1629,3726638659792269549588),(1630,5152358512554121880115829651734681),(1631,188022797295641),(1632,20804788277),(1633,1819512527668027438),(1634,247617931981173787687251255317),(1635,3468384250455440695316),(1636,3247018810275992510471),(1637,103915929854108),(1638,119687567288493311217205314),(1639,262470492037462823644113813510),(1641,71335183677961895713243333),(1642,1071984270166999079),(1643,1148550411634647206),(1644,89464348029142593159110664),(1645,1071984270166999175),(1646,2150187984958800258232302042628102),(1647,1396172513494868009),(1648,170431215026217),(1649,1261056277732335624),(1650,9224389965831766179986),(1651,3468384250455038001160),(1652,262469887906594408006628581401),(1653,111528129662833258088038480),(1654,1261056276255940628),(1655,5172640904018868178911959192248361),(1657,871548477969117336475181703241),(1658,31435797822528365793714184),(1659,1878041181351747609),(1660,770030744659471498002689105940),(1661,95668787273879),(1662,8892402629997261234321),(1663,13134550210374361653293),(1664,76774980796209673731825799),(1665,124833028433066739810943014),(1666,1013429226996031622),(1667,2596405950114729802901514191421465),(1668,1842030525804879918),(1669,1391682657762902064),(1672,1540287703315832839),(1673,2292182188181463838263381710028846),(1674,15503917225),(1675,913631184310907908314039132185),(1676,30528623901022121246474260),(1678,71939646596776401769783346),(1679,11363649245956354228265),(1681,77077323039681759478480920),(1682,32039965665502439871258630),(1683,262470492369504218070599090194),(1684,262472608211071987802104184836),(1685,1148557008704356527),(1686,5132043909859102223147538257412124),(1687,1387137825308483604),(1688,1148550411634647238),(1689,13208364209916567142441),(1690,1085497268072390852),(1691,8296273140182238024199414672048134),(1692,631424986754742961525400789149),(1693,48382068645913),(1694,1008905282778824725),(1695,17614319630945720442027993338986151940),(1696,1535784103688462409),(1697,981897982156111924),(1698,77078245457959032194351263),(1700,5152286696615640776488465791631502),(1701,810734804546076693),(1702,32040297805993102333558828),(1703,77078356093389130800758808),(1704,1540279456911400967),(1705,8302034751047320469649),(1706,1139548160047677613),(1707,1080962876816883733),(1708,98966516727829),(1709,1026919681288339477),(1710,37634927297671472609709671382223056978437485379612),(1711,9408979011457529659550),(1712,1013431975908999321),(1713,1139540462862180517),(1714,9335178522162302927010),(1715,71637415024765417651994760),(1716,1387164214124494893),(1717,77078356178965770595451055),(1718,5132006768635978128671527161561128),(1719,1013430876330582176),(1720,1139548706112372898),(1721,631425891235246141933780926485),(1722,1842008533156143110),(1723,56831393532348856915633445786127376404),(1724,15385052988466640126029),(1726,8302039248048468779060),(1727,8892344074404334141599),(1728,626448741643320063700784029720),(1729,262463237744585288282276012038),(1730,9335183037310225391812),(1731,9335137994716076343465),(1732,68010305529033449633153048),(1733,3800484191130882744361),(1734,8523413685532104114310),(1735,1144000075715223573),(1736,140204711993439),(1738,1144000077460652053),(1739,1008892088639291413),(1740,711654513232298005),(1741,92915175587864),(1742,849265557261980495376026419238),(1743,9335097462319832473769),(1744,8892375605650314879142),(1745,396354152281833480),(1746,4722803382616941322271),(1747,5172640922157441211868729798000664),(1748,631425893449098665299302154399),(1749,1148544913740521641),(1750,465523892308116344901033815991187704791044),(1751,2150175607069896720337864199553028),(1752,1661898635405033504),(1753,9408979020254293754028),(1754,76775608129641509874294934),(1755,7748454942596971277129470153015358),(1756,2596462900193125787698196449402950),(1757,262470492037476332790977044486),(1758,227062506520663),(1759,5152326322788222419398171116691606),(1760,1416251145350923398515126279126544741885714453),(1761,3802451302025121364062252926702759629532897300),(1762,396364600528052249),(1763,38688836240386526376304660),(1764,3837386686477556498439),(1765,14094708658575850192958),(1766,15238406791145842393150),(1767,11474370266987869544486),(1768,316946806011927640380734562336),(1769,623994323909329235074046558340),(1770,31435797993687144550998036),(1771,13208377720715449483311),(1772,77078356138388838828671000),(1774,75566202636119325621330075),(1775,2576145825548291014478687577382980),(1776,2292174757820739162940198594191366),(1778,170429067542535),(1779,227055728287782),(1780,140204712779966),(1781,9408965499558397722799),(1782,4624835079482595347197479061192745),(1784,8458391259208816879037283046195273),(1785,77078356138427322071244957),(1786,127008961519655),(1787,32039854985041848588976134),(1788,4056927609673100785756531119562772),(1789,4665449439260507251074870823559188),(1790,572005537026555935),(1792,5131865615661814887606738858868761),(1793,8228243265655498244148),(1794,77078356084380279527194783),(1795,564533302859334660358784229396),(1796,8892375605649040023718),(1797,574473094674898860917516460167),(1798,12080971801),(1799,977373482948296728),(1801,8892375605649040023728),(1803,8560320698774204096645),(1804,3468384250456715894791),(1805,572005537026580511),(1806,8560329705973257265287),(1807,9335137996364538552496),(1809,1139548159376588957),(1810,250093207633791280563773415465),(1812,9408979012007621238972),(1813,77078356138428425811206332),(1814,9335137999111840972962),(1815,77078356138428423327727775),(1817,32704533594336532138455877778571282005578324541444),(1819,72846562326914917574697136),(1821,8892393620598916137135),(1822,16175079625),(1823,486445391383273513),(1825,1144033610820223048),(1826,1035947218152718408),(1827,1044934080871333940),(1830,463926291117547561),(1831,572013784303312937),(1832,69518843010052266819657752),(1833,127556839178408),(1835,76473782498593425310089244),(1836,1391668913867497513),(1837,11401155247295816867876),(1839,8892393620597372477615),(1841,56631627259945),(1842,8486403049362037317673)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2566788 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29605287531025 0x5ec2568cc70fe1 0x20cc1df8a7f09fa 0x18fc65286551106) (w 0x1c0a07cc4a508d2 0x20453f818b0996 0x20ca097c4a502e2 0x3e444b812f1c36)) (q (w 0x5d457540f988d2 0x1fc44648833036f 0x1b9c234863f0dd6 0x2dbc06c41d9859e) (w 0x4dc37486371276 0xbc41288c5f18fe 0x76444b868104e2 0x155407c8813059e))) (q (q (w 0x2224373888d0a16 0x22044478885014a 0x37a2052c88b1126 0x1aec3818a3105fe) (w 0x366427849f094e 0xf241d08ddd023d 0x18fc06c86551106 0x2714178830481b3)) (q (w 0x20cc4df80d9112e 0x220444786851266 0x222c2aa82711026 0x60444140d99126) (w 0x5ec2528a7f0316 0x94459880d91112 0x1b2c446851104e2 0x3243f88e0f1026)))) (q (q (q (w 0x220405280b1018a 0x860698021110a 0x2965d68a63173d 0xcdc5dd89f90885) (w 0x2a6c55f8a2e81b3 0x1ba207cc2ed0376 0x330c144818196ea 0x67470c81d98002)) (q (w 0x2a6a112c0f904e2 0x2cc40df85150daa 0x89425984af0456 0x95c18b80b90196) (w 0x1d245e4422b8ac6 0x294112422d8daa 0xc5c25a8563033a 0xc32117c0cb0172))) (q (q (w 0x330c19987b50e0e 0x32c59880010736 0x1b6211ec3170172 0xbc407c823d037e) (w 0x394a11ec56304ae 0xace46f82758b0a 0x160a182cb4d0e0d 0x70453043a38c86)) (q (w 0xf3e3e3891704e2 0x58450288570fd1 0xf4e2c2863308de 0x196416389c30629) (w 0x18fc1e98b79091a 0x38343428257079e 0x60414542b38566 0x123432c82c704e2))))) (q (q (q (q (w 0xacc471863f15e6 0x16144af880a8303 0x206c518899a8567 0xbfc51287530b7a) (w 0x216c471883b169e 0x60425684b704ea 0xf3e2c286328303 0x16f446486d11075)) (q (w 0x123432c8655058e 0x18cc2b688d90306 0x216c46a88e30c7e 0xc5c4b483cf11b6) (w 0x144c06981811c1a 0x16144af41818042 0xace15988e287a7 0xf7e46f83d31aad))) (q (q (w 0xf8e2dd84a70ca9 0x145626984d516e1 0x14545a782e70be5 0x9d440d883b07c6) (w 0x18fc06482711266 0x28c46aa8a248a2b 0x9d442d881b1076 0x12dc50a8b4f047e)) (q (w 0xacc31f8515095a 0x2982159c0c9018a 0x140428ac1c1095a 0x9c4252817b122e) (w 0x2404405882d0f8e 0x14042648b708a2f 0x16b40bd83e30316 0x16144c488d51036)))) (q (q (q (w 0x25a428b863f0c66 0x31401085130566 0x22220c0c1810192 0x18cc3898e0f1c02) (w 0x840c088850b0a 0xace0b38bd68303 0x386228bc04b19cd 0x1aac102452384e2)) (q (w 0xf3c46d88df0d02 0x144c706831712d2 0x34c01081810a82 0xbc425689a88b07) (w 0x15742e5850107ee 0x95c340817b0a0e 0x1fe440d85ad11b2 0xf3c44288df11aa))) (q (q (w 0x3242a08969191a 0x840698583018a 0x36fc61140218302 0x1ef427286968303) (w 0x172c5fd89a917ba 0x1e1a272c2570aba 0xdd430385838766 0x19a61a18a428b1f)) (q (w 0x58416986ff048d 0x2de42e787450e7a 0x80c2468b030882 0x266c6d986590b4a) (w 0x173e342863f058e 0x344422081ff1a51 0x26143b78b6f125a 0x1c14383893b126e)))))) (q (q (q (q (q (w 0x1952339c50b061a 0x1de42d28985164e 0x2b442e489971606 0x7042e7867305ce) (w 0x1fcc36588a50a16 0x95c44c88a70566 0x228c2b186850c7e 0x138c1ba45cf9156)) (q (w 0x1d0438782db0626 0x2dfc24684410e8a 0x20d42e482e705fe 0x12b425b8a15169e) (w 0x95c44e88530b9e 0x158c34288af0c7e 0x1962271c8ab1146 0x2d3c6f488691c06))) (q (q (w 0x2e5418a82e7058e 0x391a2e7c1670c7e 0x34c44e84e30b0a 0x772271c02110fe) (w 0x34446eb81ff1a7e 0x1dbc36b8b6f0ce7 0x24ec49b89e1048e 0xc3438287070e12)) (q (w 0x91e0e0850b04ae 0xb9c1778af71069 0x13344f688b28d0f 0x25ac0fb81ed0822) (w 0x1a4638984691b66 0x2b3a0dbc469036d 0x6dc41a83b7876e 0x18fc43f81c10556)))) (q (q (q (w 0x228437388a5115e 0x1cf44f089968d2f 0x8fc5bf848d0882 0x12b450a8b4f0b92) (w 0x1c4c45288a30d2e 0x34c27188a10dce 0x22bc31f889d10a6 0x173a271c02110fe)) (q (w 0x27ca34bc6851386 0x20d45688a15027a 0x2c0c6d287d30b92 0x19642d2848d090e) (w 0x2294342863f1336 0x1ab4066413d8d96 0x42437286ff0dba 0x1d2c66585a90f02))) (q (q (w 0x2b442e485f11606 0xb9c17682e91bd2 0x70409e82c7048e 0x11ec36588a50a16) (w 0x22742b186970fe6 0x2c412b8899114e 0x2eaa066c8ab0d0a 0x13b424783fd1722)) (q (w 0x1acc3b28b8f09d6 0x173c06187090e1a 0x18cc23d87f302ce 0x227406688a30b0a) (w 0x1a1412b8899114e 0xb1c09e40cd9156 0x229428581c1048e 0x158c155847b0d96))))) (q (q (q (q (w 0x95c44c88a7113a 0xb9c45586850162 0x138c06684ad169e 0x84069887f115e) (w 0x33413a88a2819b 0x2d8a066c021113a 0x11343e9875100ae 0x20d453f815302fa)) (q (w 0x35642528d391106 0x1c4c234863f0fe6 0x7041db413d8dce 0x18fc09e81b7106a) (w 0x22ca09ec6e7114a 0x35640ba86910572 0x8fc2088a3b0a0a 0x12b450a8b4f180a))) (q (q (w 0x228423486e7027a 0x22bc31f84e3019a 0x21fc44e885301a6 0x188462240cd8042) (w 0x7043378be10f8a 0x22942ae868105e2 0x7a209ec87f0dce 0x131441a82ab02ea)) (q (w 0x22dc4508469027a 0x3342a088a10dce 0x8406988ab113a 0x244c5e686ae8043) (w 0x59c02e8c8d01d2 0x13741b1880708e2 0x29e4269876a819b 0x1d4c423882907c6)))) (q (q (q (w 0x3cc07885e91676 0x21d42b686331846 0xb1c719413d8c7e 0x110c246832f0cb2) (w 0x26143be8d2f12aa 0x1d443a4874d0de6 0x244c2af83491256 0x249c31f80cd027a)) (q (w 0x32ec4848919118e 0x4644f48954819b 0x1e7c3ca86f3130a 0x123451b86f0848f) (w 0x16944cd86550232 0x243431f82470c1a 0x101c12b85671976 0xc62142478d0a))) (q (q (w 0x110c19381b307fb 0x17241ba8795130a 0x91c2b6850f1846 0x1a14203856706c6) (w 0x18fc08c8658848f 0x2554495848d122e 0x1e4c3798985126e 0x34ba08cc79f0f2a)) (q (w 0x123c3a887870de6 0x293c49585cd0926 0x11ee34283171976 0xbfc4c981571085) (w 0x2b441638a3105ce 0x245c411886b1336 0x182c2d285c908f6 0x151412381190c1a))))))) (q (q (q (q (q (q (w 0x159c203868504ae 0xb1c71240cd819a 0x249c09e89091566 0x4f61738cde8233) (w 0x1d4437f855f19de 0x46448982479256 0x8aa08cc9271aae 0x8ae342890d1242)) (q (w 0xfe42738b5d0e59 0x1c843af879506ee 0xcb455982c70f6a 0x1a142038567062e) (w 0x2734518447b84ae 0x2104271cb53090f 0x139c60e814d091a 0x2b422f8c86709da))) (q (q (w 0x16942e4899b0d32 0xb6c306860b0d2f 0x17c43b487630e1e 0x2c4115847b1042) (w 0x1a1420385670192 0x166c65445f184ae 0xdc45988cc515ce 0x139c21d837707f2)) (q (w 0x1e5c3ce8a0f0eca 0x308c2e483750f2a 0x159c18b85f10a26 0x240a1fcc685080e) (w 0x159c1ff847b048e 0x10ec426424787f2 0x101c52783491256 0x1234675860c87ff)))) (q (q (q (w 0x18fc4cd86590b4a 0x37a426987a288f7 0x11ec51882ff169e 0x18fc1f18b3b1086) (w 0xffc48b882310d6 0x1a1412b83f9048e 0x32408c8567080e 0x16f448440cd819a)) (q (w 0x20a41708ab31336 0x2d3c17f8753144a 0x12b443a8927108e 0x3c46df4119896e) (w 0x3234611847102da 0x1374486882d18c2 0xc4c2708954848f 0x1e7c3ca870f130a))) (q (q (w 0x2d3c2e482e706ea 0x32ec12382e1942a 0x95c2b384ad06c6 0x46434284070a8a) (w 0x8ac289824687f3 0x1a14203854506c6 0x2892115c3f90232 0x21bc48288450b7a)) (q (w 0x266c0f1804f199e 0xb1c1438a6d087a 0x2614189830d09c2 0x1e7c3ca870f0dba) (w 0x17ac173824786ea 0x8ac50a8b4f0b92 0x12b41fc80b9062e 0x159c25b84af0966))))) (q (q (q (q (w 0x46412b8685080e 0x9c40e089468457 0x12b417089170692 0x95c34284070ace) (w 0x9445988b7685c3 0xc5c05c82711a82 0x12bc2598921122e 0xb9c11f824687f3)) (q (w 0xfe450a8b4f0b92 0x8ac17080b9062e 0x159c203868504ae 0x12cc25784b70232) (w 0x1962066c0cd095a 0x12344198119890e 0x18fc42784e7183a 0x15841968cac8457))) (q (q (w 0x283c3af8985080e 0x28c471142478ec2 0xf8c2f485eb0e06 0x8ac123888b1846) (w 0x18fc440884f111e 0x1a1420385451026 0x173413989b28457 0x1814145822104a6)) (q (w 0x16941638a310c1a 0x195432c86f305b6 0x124c24787510e9a 0x24ac2ad83ff091a) (w 0x223c115888d149e 0x204c31f8881109e 0x8ae34284070a8a 0x222c2f483d91119)))) (q (q (q (w 0x266c24f85bd0e06 0x28945188b7f10d2 0x28545a78833047e 0x204c11584ad096e) (w 0x101c342863f0a8a 0x3344278893112e 0x8ae3298c8c819b 0x220a123ccbb1212)) (q (w 0x323405342e1877e 0x20a423684a502f6 0x91c1ecc0c91aae 0x33449388fd0c7e) (w 0x32ec115890c848f 0x1c8458f87e687f3 0xb1c3b387b5084a 0x2d4c48688bb0c82))) (q (q (w 0x62c6468cbd0a0e 0x20b423684a502f6 0x2c406280c91016 0x3341b1890107f2) (w 0x21021fcc2470ace 0x287c63a82c71192 0xffe433863f1476 0x25542468c7516fd)) (q (w 0x21043788af713b6 0xb3c13888c918be 0x23d443383ff1042 0x137a1ffccbb0c7e) (w 0x6440038c35067e 0x388c3d340078ada 0xf8c0038a3b1462 0x1e342f585e90c7e)))))) (q (q (q (q (q (w 0x1822003c56d0a1e 0x308422485a506ca 0x1bbc193893705b6 0x9c462f8c4d0dd2) (w 0x1c329881f059e 0x15b4287878d0b92 0x159c1b183ff191a 0xb9c4a8436584ae)) (q (w 0x1ed42f586f715a2 0xcb455982c71462 0x141a1ffc8f510c6 0x2664243c46d02f6) (w 0x129432a8883077e 0xffe062863f07fe 0xb1c3da87491669 0xffc410832d1566))) (q (q (w 0x11b440f44df8192 0x323400384e79ab2 0xd8c1b280c909be 0xfe41238567019a) (w 0x219c5f78b7e86cb 0x128400a44df91ea 0x207c4088b7f0936 0x137c65d80c907fe)) (q (w 0x17fc4aa40158c7e 0xffe5bf848d04e2 0x18fc3298863103e 0x323450a85eb169e) (w 0x139a2a2c363000e 0x323400385450192 0x2d3c2f485eb002a 0xfe41b284ad142a)))) (q (q (q (w 0x3341b182470ace 0x202c243882c802b 0x314064848d07ee 0x67465d8b611532) (w 0x159c1b1890d1176 0x19641d1865c848f 0xb2450c43659462 0x145c57181fd0fee)) (q (w 0x1b7435c825700ba 0xcbc3a886f31a5e 0x11243a489850886 0x233c3e741fd8692) (w 0xe8e00a89171242 0xe8c405846d1935 0x2404252869b095a 0xe8e00a8917019a))) (q (q (w 0x1ec40c18c471095 0x202c2368921119e 0x20b434d84ad170e 0x91c28982570746) (w 0x5448b80cd1202 0x1b744024247924e 0x140413885148747 0x20b4236817b094a)) (q (w 0x91c06280c91016 0x5406689171202 0xb1c4648846848f 0x23f451d8a1f18ea) (w 0x7821fcc63f10ea 0xb1c3fb804f0386 0x12341b286590442 0x1bcc4c28d2f12aa))))) (q (q (q (q (w 0x139e3a887490dba 0x8fc5bf848d0305 0x11242568a15169e 0x23e447b834909ce) (w 0x18fc47a88b910c6 0x12b466341839976 0x31d460287ff1082 0x18cc51d839d08da)) (q (w 0x18fc2c988671106 0x31443f74515894a 0x21140fe88428a2f 0x11220feccc7106e) (w 0x200c400834909ce 0x88463a81fd062e 0x95c2b385171476 0xc8c67241fd8c7e))) (q (q (w 0x22cc29384c90026 0x5ec3198ca50316 0xb64252865508da 0xb6631f83e3143e) (w 0x8fc1d380111475 0x12b450a8b4f180a 0x60c28a82d903fa 0xd8c1fc856704ae)) (q (w 0x7aa008ccbb0c7e 0x1df46978c5f065e 0x1d243a686f3169a 0x12ac5bf41838ea2) (w 0x301411f839d074e 0x11242568a15169e 0x23dc2b383490306 0x22e443188f9103e)))) (q (q (q (w 0x3ea0c1c63f11fa 0x21ac1ff40fb9bd2 0x1bfc66f41eb9046 0x7ac1a484490ea2) (w 0x7f631f80fb05ce 0x208c42182cf1191 0x255439e8937167a 0x31d4665896b091a)) (q (w 0xb8a0c1c18303fa 0x25ac64481fd8572 0x337c0f543f98c7e 0x12344aa87450dfe) (w 0xb9c11f839d07f2 0x12b450a8b4f180a 0x4631f80110306 0xfec0c1cccf1ab9))) (q (q (w 0x19540e185a50c12 0x1724239849f0a7e 0x4f46f48ad10f4e 0x1df416d88f507c6) (w 0x1d3449b86ff013e 0x23e431f87510e92 0xd2447e82570ace 0x2e406488f70eb2)) (q (w 0x37a469141c3862e 0xb9c25441eb969e 0x27c6ad83e303d6 0x31431f8b3d0e92) (w 0x27c2568d6a813f 0x355c6b988010ace 0x27e0e180c50c7e 0x11b416c85930c65)))))))) (q (q (q (q (q (q (q (w 0x441b181c3013e 0x27b43dd8a14813f 0x256440681c389a2 0x208c236834904e2) (w 0x32404f8d59103e 0x54123863f0022 0x23244194011819a 0x28ec50f8c75058e)) (q (w 0x204a00ac63f109e 0x27e44480150dd6 0x323444582711a31 0xb3c04f87f108da) (w 0x5644480151026 0x1fc44198965152d 0x223c51d82d918ea 0x20ca04fc889109e))) (q (q (w 0x1fc423688c90386 0x27c40982cf0dd6 0xd242ad85fb1116 0x22244498015111a) (w 0x4444b863f019a 0x27e1708654802b 0x5ec25282d9014d 0x3243f8881308da)) (q (w 0x222431f8015018a 0x460668011112e 0x211a00ac5a51731 0xbc44d440a79676) (w 0x29c2b3840704ae 0x172407880f30302 0x197c64b8c8d1846 0x36fc68e40a7896a)))) (q (q (q (w 0x3cc1388e1b107e 0x15b4287847101e2 0x23d432f8363191a 0xb6c697858e819b) (w 0x95c3a287410de6 0x3344c088f68387 0x442a088fd0ace 0xcfc0d940cd9976)) (q (w 0x1caa123c00303d7 0x32342808909095a 0x1294155846d02f6 0xfe60668cbb0022) (w 0x9c41788d0b18bd 0xb3c12b83ff8d02 0x2ac2273c8211212 0x139a28ac5bd1ac6))) (q (q (w 0x32ec00883f90456 0x70c33143f9819a 0x201a0e1c4c1097a 0x243a273c913170e) (w 0x165c2cc8b5d0a72 0xdce1b986628a2f 0xdcc18d83191551 0x17462884c1097a)) (q (w 0x1a0428b810909ba 0x2f7a1b9c56704ae 0xc5c40085cb0386 0x95c340851706e6) (w 0x42465d84e70ace 0x31143a841c389ba 0x244c59e82710382 0x1404256872b06e7))))) (q (q (q (q (w 0x12940e1846d02f6 0x199c3748c5e8387 0x20a42af834904e2 0x9c462f44e79226) (w 0x342a29cc8230a4f 0x208c29c82cf05e2 0x95c34089810a73 0xfe40e184e70ace)) (q (w 0x356a066c011019a 0x200c2b38c8d1b82 0xd8c6ab8d3d08e2 0x34b20e1c0c5062e) (w 0x35a416384d7079a 0x1484310861d0512 0x3d43e186f10ee6 0x24240b6819d065a))) (q (q (w 0x4ac05388471526 0x2c448c88fd096a 0x197c64b83170192 0x9c433640f58a66) (w 0x1d741a58985087a 0xc5c6798db90ebe 0xddc49c8a268257 0x377c1cd8b310696)) (q (w 0x4ac21d8493091e 0xc5c11789050257 0xf6c52543778ace 0x8921fcc34507f6) (w 0x89618b80b90196 0x135e1bb88f511f2 0x135c11ec4bd0479 0xddc47c88f507f2)))) (q (q (q (w 0x3d607a865f192e 0xd7c0e883ed1a91 0x36fc2a58549008e 0x3c40798e1b107e) (w 0x32342b6850f014e 0x2082053c65f06c6 0x3d440f8829045e 0x33406481c3014e)) (q (w 0x29e008865f192e 0x3d647e84b506e5 0x95c28b83170255 0x9440c1412b8ace) (w 0x130425e82710cce 0x23dc0c1c34917be 0x159c12b85170256 0x197c64b80a701ea))) (q (q (w 0xc5c05c80c90022 0x1c8459140a7819a 0xb1c21287b50fc6 0x62c5a983f70ed6) (w 0x12940bd832d090e 0xf6441489090c82 0x154c64680c90162 0x89207ac46d0c66)) (q (w 0x296340819d014a 0xb1c17887e11339 0x14045a98635095a 0x197c252817b197a) (w 0x4ae34082570162 0x20841fc823d0449 0x3d4340812b104a 0x44155846d191a)))))) (q (q (q (q (q (w 0x3d605380cd0192 0xfdc1ba86670f25 0x13146a581710a06 0xd242e58bdf095a) (w 0x20042b38681094a 0x4ae0628d571ab2 0xdcc252817b0f55 0x18d432a41c39052)) (q (w 0x1cd438285a50f42 0xc741108cc3061a 0x41b2827105e2 0x29443589031662) (w 0xfdc2568bdf0a46 0x12940bd84870a02 0x11b418b80b90196 0x159c34082570a2e))) (q (q (w 0x2940c18822814b 0x159c12b86810a2e 0x3d4095846d0386 0x2e418b80a709ba) (w 0x29600880cd0192 0x15841fc85d51669 0x20ca053c407096a 0x3c407981811676)) (q (w 0x29c066c88b191a 0x2204447865f1112 0x5ac44540a79126 0x11b43198c8d0aa6) (w 0xaac06e80a709ba 0x224c34088810a66 0x2602053c011014a 0x224c053888d0ab6)))) (q (q (q (w 0x3702053c011014a 0x197c44480cd0ac2 0x1fc44498881111e 0x12b42f940cd818a) (w 0x5ec280827105e2 0x1fc4066846d094a 0x3360648813018a 0x12b423684a51935)) (q (w 0x156c64e8bdf1112 0x1fc440980cd111a 0x1a0405380c50192 0x4600880a51126) (w 0xfec1ed85d11609 0xdd434b8b98814b 0x1d143a0870f05b6 0x144c57d40a784ae))) (q (q (w 0x28c40b08814819b 0x1a14429847b09da 0x20540b0831281eb 0x12b45a78a7905ce) (w 0x1d9447d883501ea 0x1e4c3ce870f126e 0xdd407880f30f3e 0x308c23885c90bd6)) (q (w 0x137412b8853191a 0x544b040f18d0a 0x293c3a6848d05b6 0x1a1420385670892) (w 0x5645283631136 0xdd43c989e11a65 0x12b450a85c901eb 0xd8c452889b002a))))) (q (q (q (q (w 0x1a1420388af0ace 0x29c0788afa802b 0x1a14203856706c6 0x37ea095c8af002a) (w 0x7043a7416b86c6 0x606452889b0d0e 0x18fc455856706c6 0x7b20c1c8a1115e)) (q (w 0x36a44f68a1507ca 0x344a0e1c46d09a2 0x6ec25f8c290986 0x2b3c59a862104ee) (w 0x5fc0e188351032 0x37e458f87f30fa6 0x1d0437f89370e4a 0xcb406687450e7a))) (q (q (w 0x226445383630a26 0x228445788ab0ace 0x2bb4438835e8387 0x2dfc0dc85bb169e) (w 0x56c0f68acb12c2 0x1e343f985e90bd6 0x15b4287881508da 0x70c4518007191a)) (q (w 0xd8c09588a10306 0x21fc455825710a6 0x8400888af0c7e 0x17ac04a400781a6) (w 0xe741d083c91462 0x258432c8883102a 0x228c536848d092a 0x214c1b180a701e2)))) (q (q (q (w 0x1374457863f0ace 0x22ac00a8685080e 0x2564a48c8e802b 0x31d46958835095a) (w 0x1fcc6ac805d1476 0x18842a340f190a6 0xcb459a85f30e92 0x17a40f68b7e8257)) (q (w 0x12b450a8b4f1a56 0x159c42986870256 0xee20c1c63f1156 0x229444d8ded0a16) (w 0xd8c289832d0306 0x60e31f88ab0ace 0x604078846d1919 0x5445081831146))) (q (q (w 0x22bc31f80070162 0x21fc455856706c6 0x1e01080d30022 0x368a00aca65158d) (w 0x7b2078c32d00ba 0x35f428085050832 0x20d418682c710a2 0x11b40bf869d05e2)) (q (w 0x2c7c3e980f10fe6 0x1d143a0870f0e4a 0x95c2b3832d019a 0x12941b240cd8d02) (w 0x60e11588a28303 0x150445088ab019a 0x32fa066c01110fe 0x1c9c49b879d07ba))))))) (q (q (q (q (q (q (w 0x159c43987850e3e 0x70e05f805d04ae 0x140c25682f1175d 0x229c0b881c307ee) (w 0x22ac34085671132 0x228453784a5065a 0x8ae2628094844b 0x89602e8225106a)) (q (w 0x141c6b084a11af9 0x1f4a117c17508da 0x12340f683110832 0x12b40408501102a) (w 0x20d40ba822f12b6 0x1fcc236869d05e2 0x159c44c88a7044a 0x150445088ab0d02))) (q (q (w 0x150445080cd0306 0x3d2066c01110fe 0xdd207ac22f07ee 0x129428183f71a2e) (w 0x5ac3e98d5902ee 0x20d407a87f30e8e 0x226c5ef84ad098a 0x228406688b7114a)) (q (w 0x95c00386810a82 0x44455887f0ace 0x1e069802106c6 0x129c21080790795) (w 0x9aa008c5bb0676 0x122419140cd850e 0x342c14540af815e 0x1542069c27105e2)))) (q (q (q (w 0x22e046808b0482 0x382207ac5810399 0x1564519416b8aea 0x7362ba8c548307) (w 0x1b0a112c3190f15 0xc6c643422f862e 0x90616a82c4847b 0x2c62135c567163d)) (q (w 0x11645eb428788b2 0xc463bf88ac858b 0x79a1b9c31b19b9 0xc6c69341e788ca) (w 0xee62f48db486ef 0x344a1e5c6850d29 0xc6c2d143d98b2a 0x22e11c808a8637))) (q (q (w 0x15021edc5590eed 0x11645f843ed88aa 0x122622a893288f7 0x1d225fc45f1709) (w 0x1c44ba407587f6 0xfee2358a4480e3 0x81a0dec5550379 0x161442b4207833a)) (q (w 0xf765ae83dc88d7 0x332261c57714d5 0x20c5db40cd802e 0x112e18b844a89af) (w 0x192273c6811b85 0xcb458b406582de 0x148e22b896e8a2f 0x2aea273c45f09cd))))) (q (q (q (q (w 0x59c353853f891a 0x1b9c3b3890106ae 0x249c53b87c7168a 0xb7c471857910fa) (w 0x333438883528a8b 0x12cc35a83330d1a 0xacc61c894108f6 0xd4e2b1825702ce)) (q (w 0xd4c0ae85451059 0x1b9c48082a71016 0x14cc48688e31242 0x382c52c4353862e) (w 0xd5c207816b0a8b 0x64c71784d90826 0x18cc4078c5908e2 0x103e434863f0ae6))) (q (q (w 0x23f42a3c1671575 0x26ec246840f14a6 0x18fc16f8a1f168a 0x11f42074551854e) (w 0x103e31f8c590cb2 0x8dc1198e3714b9 0x11c40c9840f143a 0x18cc2ee880f150e)) (q (w 0x20a2207c2a70ae6 0x294c2c7c8fd02ba 0xa1a2d1c551081e 0x1fe462c815b095a) (w 0x168c37388df1036 0x154631f82a70aa2 0x1fac2d1c4d51429 0x151c39c8da50bd2)))) (q (q (q (w 0x2dac57945cd8d0a 0x12342e687a70bd2 0xb7c5a289bb10d2 0x250a2e6c2a70c7e) (w 0x95c0b38b951592 0x5844b845d58d0a 0x95c34285d50fd2 0x207c20487fc8bab)) (q (w 0x11f45a782e70baa 0x21a432c848d0956 0x59c51044098c7e 0x27343f545d5858e) (w 0x1fbc24a8151143a 0x175634285d50fd2 0xa1c50e84ad1a55 0x207c3fe886302b6))) (q (q (w 0xa9c2e684090baa 0x34ac5bf45cd84ae 0x12b424685f1969e 0x18fc0ad82871576) (w 0x194e15387f88bf7 0x27bc42d881b0bf6 0x18fc2a885cd0dce 0xcd423d435386a6)) (q (w 0xbc62e8373047a 0x24ec5768a430372 0x12cc25786af0686 0x59c15989431282) (w 0x1b9c15389011016 0x15b429988e31242 0x1daa19ac3530a1e 0x21a432c827b181a)))))) (q (q (q (q (q (w 0x14cc15b8a1d0402 0x290a15bc80f0c7e 0x241d583218642 0x2d141f1800f0026) (w 0xafc10045518a1e 0x11fc5a78c350322 0x21a432c84ab08fa 0x143c3c685eb0c7e)) (q (w 0x218c50e41918ada 0xa9c55e81910baa 0x15b4287878d0bd6 0x21a424d8b708323) (w 0x1b9c42d8a1d12d6 0xadc12b85510322 0x18fc3c685e90bd6 0x15b42878abd066a))) (q (q (w 0x2dfa0c8c3530a26 0x2d3c4e683358a7e 0xacc3ab84ad1066 0x18fc44487f102ce) (w 0x225c42786e7054e 0x3920c8c191110a 0xa9c405435380ba 0x1d1435c83530aa3)) (q (w 0x6441b188bb0886 0x249c12b8ae28b9b 0x15240dc8ba10c1e 0x1a34227834315da) (w 0xd4c35786b5126e 0x1544287856d06c6 0x2cba2e6c1910b9a 0x23f4196805d02ce)))) (q (q (q (w 0x18cc2b98909100e 0x27bc4dd8471091a 0x163c403466786c6 0x163e23886330ae6) (w 0x316443a85fb1051 0x18fc02e8ce7095a 0x18cc4d58e2a8bf7 0x201c19685650ae6)) (q (w 0x163c2fd87ef0ffe 0xa9c31f83630cce 0x23d460d86b08b1f 0x29a2a3c54706a6) (w 0x30b420380a78d0a 0x12342a387ff18ca 0xa0408489ef1376 0x151e2c785670c7e))) (q (q (w 0x207c3fe832d1b89 0x95c20485d511ea 0x17a457784de8813 0x261450a8b4f1a56) (w 0xd4c67386b1095a 0x137e26e863f00ba 0x13443f582ef0255 0x137c6a787ff095a)) (q (w 0x159c31f85470812 0x2b8a204c2a70b1e 0x24dc346844f1bea 0x137e1a986af0d6a) (w 0x1fbc6a78a1d1c51 0x11c415b825709be 0x1e3415385e90bd6 0x15b42878c8d157a))))) (q (q (q (q (w 0xd8c2e684090a26 0x27bc44442b78322 0x10266e28c391026 0x102426fc2a70fe1) (w 0xcb457787450d72 0x21a458444098c7e 0x17ac2388a1d12d6 0x32343c682a70bd2)) (q (w 0x1024445856d0a1e 0xd8c15b8897109e 0x135a0c8c0070322 0x24ec4f0834f066e) (w 0x1abc4a0847b1af2 0x30e40b384af0d62 0x249a15bc5590566 0x12b4162440998fa))) (q (q (w 0x141c27e814d09af 0x10762528b45083a 0x107441682c11b89 0x390c204825701b2) (w 0x238c49082b71202 0xade48685510ab2 0x2aec0ae848d1909 0x1c4c48042c182ce)) (q (w 0x98a160c9270582 0x31740f08b8f00a2 0x1ae449d868d0ed2 0x30e425786af0d6a) (w 0x240464b82b302ce 0x15742fb81c11242 0x1443aa426384ae 0x24ec3468c5d03c2)))) (q (q (q (w 0x1abc35a834f130a 0x56c4a189410d62 0x98c234841d105a 0x704160855d04ae) (w 0x154415b851311c6 0xade02e84be84c7 0x245c44b82630aa2 0x8fc19a4263862e)) (q (w 0x59c2568a15169e 0x18fc47b886b0566 0x2d3c49d8ad28583 0x30e419ac4ad0d5e) (w 0x364446e44098566 0x131a20ec1c115e6 0x26ec40f8dc5066e 0x156420e848d1baa))) (q (q (w 0x102447c863f0a16 0x17940f744c78382 0x12b42ae8a1511fa 0x218c31f8af3083a) (w 0x22ca0f7c1c10812 0xb1425685479c0a 0x26ec16b881f02b6 0x23d40f7848d0cb2)) (q (w 0x7042048863098e 0x7be31f83170582 0x12b455d848d12f5 0x2a24389815b058a) (w 0xb0626e8e4511b2 0x15742ac8c151211 0x220c65982c4898f 0x18cc4bd858b095a))))))))) (q (q (q (q (q (q (q (q (w 0x22ca2a8c63f08d2 0x56c63a82c5095a 0x154442d881b143a 0x1074246896b05ae) (w 0x107631f89ef098e 0x56c4a183350589 0x70420e87131036 0x18fc0f789ef0582)) (q (w 0x1e9450e88688583 0x2b4426a84d305fe 0x265c3f585c9142a 0x1cf449b89e111f6) (w 0x26ec3f443358fde 0x110220ec48d092a 0xcd631f841d066a 0x12b431f841d15e5))) (q (q (w 0x21a414a8530892b 0x1e922c7c5bb0676 0x2bca2e6c4d509a6 0x125470287eb096e) (w 0x18fc20e83350ffe 0x317433943358fde 0x24dc4f08de70ee2 0x1cf43a086ff0dba)) (q (w 0x125628581c10e8a 0xbbc050831b0e9d 0x134431787eb0646 0x25ac4bd82910992) (w 0x12342488497066e 0x95c24a84410886 0x1ffc263858b100e 0x319438986330a22)))) (q (q (q (w 0x70419a87fd12d2 0xb043fc88011006 0x28631f83170502 0x2c345b783371b59) (w 0x24dc173888b0e36 0x38144c2876f1276 0x14d435886af169e 0x12bc4a088330a6e)) (q (w 0x1d5c2048c39095a 0x223c31f82b302ce 0x56c29f4291909e 0x27bc38988130aa2) (w 0x22343f882911112 0x18fc18b80a1110a 0xa9c003819104c6 0x123407040a1800e))) (q (q (w 0x2d3c0ad823f16fe 0x13742568a89142a 0xadc0f78ce710d6 0x2002070c63f00ba) (w 0x1cfc57741ef854e 0x157c1a481848583 0x1ffa0c2c1ef0382 0x13447024335854e)) (q (w 0x131e177874e892f 0x1fbc3fe84970fd5 0x15463be8d328a6f 0xcd426382a70a6d) (w 0xd242af82c1030a 0x98c07081ef0382 0x56c4f7881281c3 0x18fc14889411112))))) (q (q (q (q (w 0x12b47028832830b 0x61426f41ef9b4a 0x284070888d0692 0x1c0c8831704c6) (w 0x16bc61d8b148143 0x5ac2a28e1281c3 0x29dc3d3841306ae 0x6163738579168a)) (q (w 0x12f449d8de506e5 0xb141eb83330d5e 0x56c6208dc51286 0x8f4227419185e2) (w 0x1bfc49b825d16de 0x198c3a2873d130a 0x158c25e84c101b2 0x325c47e895b04ae))) (q (q (w 0x23d40c8881f030a 0x14cc17883170cbe 0x3661f686e711f2 0x454320833b0725) (w 0x16bc07081cd1842 0x36fa0e6c50f0af2 0x2ae45768a430086 0x976287857906ae)) (q (w 0x21457680430285 0x40c08283a906b6 0x9743d38641093e 0x1b9c431801102de) (w 0x207c0ad8dc68023 0x95c3ed84ad0022 0x325c47e887b12b6 0x3642878e17039a)))) (q (q (q (w 0x197c2bc86e7107e 0x10e1f68bd505e2 0x113406cc4750dc5 0x28e422081ff0cca) (w 0x1bf44c2876f1af2 0x156415081370dee 0x23e447a81c10a16 0x4161f682f111ee)) (q (w 0x243c48181911045 0x1a04256895a8287 0xbc442189130102 0x11340a687aa8323) (w 0x1bf435b8a391286 0x12940c881c10542 0x1f2a0c8cbd505e2 0x58c0ad84ad1aa6))) (q (q (w 0x28e44a1844d029a 0x70415086fd0d6e 0x11a471e81910286 0x802082c2f1020a) (w 0x50e30d8613046a 0x23e40e08cf90541 0x144c1f682f111ee 0xc5c02181050e26)) (q (w 0x29dc6bf8b708087 0x2dc2082c171168a 0x12b428183bf0832 0x1a0443d895b0fae) (w 0x5c432e810511be 0x206c2d682df168a 0x23545ea883b05e2 0xed41b9410587da)))))) (q (q (q (q (q (w 0x371455d81c1037e 0x1abc25e893b0542 0x31044a182c507ae 0x10c46d810502b6) (w 0xfb43fe404385e2 0x6463738105854e 0x10c2c58ae10209 0x50a0e6c0070142)) (q (w 0x50e3128413157a 0x216211ac9690c65 0x110c37f86dd1a6e 0x12543c08b030882) (w 0x172c35f81371b92 0x156412b868110c2 0x1ffc40381c10a16 0xa9c17888011006))) (q (q (w 0x1a0425a84e484bb 0xa9c4008807046a 0x73412e858505e2 0x28418b80430322) (w 0x2840218653000e 0x2b844444043800e 0x37320c8c58b07da 0x56c4a186af1276)) (q (w 0x20444688130b96 0x222425686e708d2 0x1a0417883ed12b6 0x2f5441981911126) (w 0x1c021888509be 0xa5408a40438142 0x2bba0c8c5af0c1e 0x2bb448741cd94d2)))) (q (q (q (w 0x110c1a18377120a 0xa845b7844f0372 0x261449d893715de 0x339c35886af097a) (w 0x1741788353056e 0x9766458800846b 0x37da131c3d91851 0x1b7449b8b6f1792)) (q (w 0xa463cf87930dfe 0x24dc5b78d511bed 0xdb40f186d31276 0x16940ca82911732) (w 0x159c193852b0a5e 0x160c305429184ae 0x10fc3a082db0c0e 0xc3418982d10222))) (q (q (w 0x70457c4111860a 0x41611a8104856f 0x7fc4e981bb1a7d 0x187c30e863913ee) (w 0x169467e8a16860b 0x14240dc8c2903c2 0xd0c2e485490a9e 0x15941b184490ce2)) (q (w 0x255c49b87450dba 0x27da1b6caef0e7a 0x30a4292862103ae 0x154349839b0766) (w 0x15941968aa906e2 0x1dc439287450dfe 0x195a02acaef0e82 0x178431285a5143a))))) (q (q (q (q (w 0x18842a7854d1852 0xd0c150829d0372 0x159425e84c100aa 0xbc43a286ff16de) (w 0x2bbc39e89371aa2 0x186421787c880ab 0xdb42e4824304aa 0x354418280550ce2)) (q (w 0x24dc4ab877116de 0x1d1439e87410dfe 0xc5c196856515de 0xa9c40187ef05e2) (w 0x6443ff40558ae6 0x1561b182a700aa 0x20043ff81c10581 0x8d40828055054e))) (q (q (w 0x123455587788583 0x14241938b470a7a 0x7041a4855f0c4a 0xa54400852d0a62) (w 0x15fc2d7860f054e 0x8d41b180550582 0x9dc1314055820a 0x174c25e829d0c42)) (q (w 0x3544182866b133a 0x24dc4ab877116de 0x1d1439e87410dfe 0x1a04052832d15de) (w 0x200c40387ff04ae 0xa9c54982f1062e 0x1f22131c055046a 0x16ec3cd87a50832)))) (q (q (q (w 0x5c432e85030b4a 0xb0616f84a5168a 0x7840a68023142d 0xc1638786dd0626) (w 0x9ac3e481770045 0xf8404683050e52 0xd7c52c81d1073a 0x152c2a481b9008e)) (q (w 0xb043f481110b92 0x1cac25684bd0522 0x1a04052869d0fd6 0x200c403856704ae) (w 0x15b428782a7157a 0xbc411a831706c6 0x98c2898055020a 0x201c15b88008047))) (q (q (w 0x8d402a8023054e 0x159c2af89128047 0x12d415984de80ab 0x4460118889020b) (w 0x12945a28d7f0e05 0x37140a6881314ee 0x222a11ac32d08f6 0x2f5441982350322)) (q (w 0x8c1b182a70fe2 0x106438141918222 0x2d1432e85030b76 0x22a211ac2df094a) (w 0xd0c3578aed1276 0x204c0ad8c411286 0x12b43e88177046a 0x2bbc4ad8add1116))))))) (q (q (q (q (q (q (w 0x14cc178888109ce 0x1a0434e88330222 0x137c01181911126 0x8c08241118046) (w 0x222c5058c18820b 0x129457786350cba 0x204c4c282df13de 0x2504227815b0e92)) (q (w 0x444446834905e2 0x137c01181051112 0x1c05080430046 0x10e46d801e8047) (w 0x1e0c54288a70dbd 0xccc18b85690a32 0x209426189188143 0x1234050801f10de))) (q (q (w 0x74c0ae847b1576 0xacc25784b30a66 0x27040b389410686 0x228a050cc390d62) (w 0xdca082c90d060e 0x22bc4538409006e 0x12bc25981671282 0x7408b41118566)) (q (w 0x2e3c088801d84e2 0x1da408280a10d0a 0x59c61c86af0d72 0x482050c5330046) (w 0x17a45188b7f10d2 0x20fc50a8b4f0afa 0x34ec31f881f095a 0x240443186eb18a2)))) (q (q (q (w 0x44c45741059142 0x6e420481119242 0x250428783430a9a 0x11c408281670142) (w 0x8c2bd82a90c66 0x18fc2448da68143 0x1fbc3fe82710ea6 0xaa405087f31016)) (q (w 0x14d402640a18046 0x22bc45388a50812 0x30e44a086af003a 0xbfc618401d82ce) (w 0x12b441f8b4f05ce 0x218c6288d3b0c7e 0x7600e88a11202 0x11ac40385550ffd))) (q (q (w 0x12243f487eb1bb2 0x20041388753003e 0x202c3fc88030ffa 0xaa4050801d0fe6) (w 0x164402140a18046 0x31d451d40438aa6 0x34ec40d883b020b 0x11a444e885b0dd6)) (q (w 0x366c02181110c66 0x28601180a109ba 0x196432e86431c59 0x179c30c41139462) (w 0x166439841178826 0x254402f86ff0b36 0xc5c178827118a2 0x14d45fe405f87da))))) (q (q (q (q (w 0x5344a189410d5e 0x11a402688a503d2 0x229c44e88350dce 0xfb45ea805f1142) (w 0x9c42f9412185e2 0x5346a987c882bb 0xb3c0698a5504b6 0x20440387e90d02)) (q (w 0x1fac0ae84ad03e2 0xbc415487f90ffa 0x25a41f682711bfa 0x8c050812107da) (w 0x57415487f282bb 0xa9401180a10242 0x166470340a18046 0x72090c01f0b2a))) (q (q (w 0x37426e84711a2a 0x6465e2801e82bb 0x24dc3b8844f06d6 0x2bbc6d1873d0e82) (w 0x93c4b541e9865a 0xe1437581f1858e 0x72127c90d1146 0xc5c45088f91586)) (q (w 0x395a00ec58702ba 0x2b0c1b382c7136e 0xd8c1388ce90dd6 0x98e2c381e9062e) (w 0x2dfc0ad84d7169d 0x17a451d81ed102a 0x2294287878d1b56 0x98c42983110ab6)))) (q (q (q (w 0x44431f8587003e 0x7a40ae824f003a 0x41441241ed86c6 0x229c69d86eb108a) (w 0x7408881ed10de 0xd8c0ae81e9049e 0x4162a98190803b 0x36020aec905003d)) (q (w 0x18cc2ab847109ba 0xd8c3f98803003e 0x28400e82a90323 0x1d043b881050046) (w 0x284011832d15de 0x351427c8434820b 0x1fac34f85af09a2 0xd242ad8959100e))) (q (q (w 0x18cc0e484dd1b02 0x1fbc3ff863f04e2 0xd8c154880b0fe6 0x28400e801f0393) (w 0x200a0f6c1050046 0x28400e81ed0552 0x161c0ae401d8046 0x8c082801d0aa6)) (q (w 0x58c02c80e8803b 0x32bc12f861a80b3 0x5762178268820b 0x8fc0c484f50291) (w 0x2bb42a58b1b008a 0x143c0e580871b1a 0x161c090408782ee 0x25dc1bc41218aa6)))))) (q (q (q (q (q (w 0x62642986330c76 0x7b625f836f0885 0x258c45581890c1d 0x17dc1ae41899146) (w 0x37c0f688a50312 0x13445188a1106a 0xbc42a08bd5114e 0x4841b1805f03d2)) (q (w 0x15043fe405f8cbe 0x28400e805f0552 0x33043f940df8046 0x2bbc3a282a90dfe) (w 0xb1c551418980be 0x7a62d7860f1842 0x1bcc52084990519 0x7a41ae87450dfe))) (q (q (w 0x9c470d850f0fd6 0xaa43f987ff1002 0x12344aa41e98cbe 0x1bc419389db1b0e) (w 0x183c163828b189a 0x1fcc3ff880704e2 0x6240f4855b06c6 0x37c1548803003e)) (q (w 0x4841b1801d00be 0x8c15280230142 0x6740c38a9a803b 0x23d40e0827111fa) (w 0x22844b382750b16 0x8e44488d5105e 0xb1c32a8e5b051d 0x18fc0ce8a7d094a)))) (q (q (q (w 0x115422b896680bf 0x20b416789fc8143 0x249c09982710382 0x144c44b88af122e) (w 0x95c3d8882281bf 0x2294489810d1086 0xbbc726410d911a 0x2032090c893108e)) (q (w 0x70440c89fd059e 0x17e138828300be 0xb1c1678a7d1025 0x48402f88331192) (w 0x2054252888280bf 0xc2c0a6814f14fe 0xb1c567893b0e0a 0x1a4441a81c104ae))) (q (q (w 0x17c43f86871156 0x37c31f81b7021a 0x17e28986e70b16 0xf9424d84a116e1) (w 0x27b42688a150a02 0x24ec40c883b02ea 0x674138828d0dd2 0x17c442889d11c6)) (q (w 0x115c22982ab0142 0x2624319405f88b2 0x238c2c2890c8143 0x23243d881f081bf) (w 0x222c45182571082 0x162c2c28909036e 0x2bda086c63f0dce 0x1ba441d893b027a))))) (q (q (q (q (w 0x23641678c5f1192 0x9c416c8c8d1036 0x434442889d11ae 0x2844b380df0c7e) (w 0x115c229802300be 0x8e00e845508b2 0x2a8202fc4530c65 0x88c47b410d898a)) (q (w 0x115c46a805f0af2 0xf3c47a412188aa 0x222446a88a10242 0x48622a845708a6) (w 0x2040c58a7f1b11 0x3942040c4a502e2 0x2b6c3f887f90dce 0x4f6090845908ae))) (q (q (w 0x330209dc7170275 0x9c414686e91276 0x263c6b64187833a 0x184c3fa853c8313) (w 0x2c2c37d85c90efa 0x10a441a84c5159e 0x720f4c2f107f6 0x95c29c405f80be)) (q (w 0x229409d89130d02 0x7b6373865f111a 0x7c6320849b1979 0x4320c4c1750311) (w 0x62441989510df2 0x7c4727889305e2 0x265a086c65f0a26 0xbc40e081899812)))) (q (q (q (w 0x7b4086887f116e 0x114c373805f0b16 0x4f4289845908ae 0x43600e80230242) (w 0x43444281871139 0x43600e802308ae 0x1542069c2cf01a5 0x172c53986fb088e)) (q (w 0x228c4848cdf0d02 0x161417881ed1116 0x114c02f85530b16 0x115c22c810d0556) (w 0x17e00e80230242 0x287c428864116e1 0x16b4163817b0316 0x270462f828b1036))) (q (q (w 0x323446c8cdf0dee 0x227446b827105e2 0x434155805f110a 0x115c22980230242) (w 0x81a011c01d08aa 0x1bbc13889e10d1a 0x124589405f8dd2 0x1b744c281e1088a)) (q (w 0xfac4cb87810ef2 0x13342088a150b92 0x21a4246849b0f4a 0x20042ac81c112d6) (w 0x1c14185410d8dce 0x2b3c0a787ae8243 0x287463a87eb05de 0x201c12b810d058e)))))))) (q (q (q (w 0x202c63286330b16 0x20040e087ef0502 0xa82086c7fd0dce 0x3024430413d8dee) (w 0x61e178814f8382 0x7b60c38c7d100d 0x1fe43738801021a 0x114c22a87fd08ae)) (q (w 0x115c22980a108b2 0x11643f8801d08b2 0x8c1538023003a 0x1fe42c886328047) (w 0x43622c845708a6 0x8c1548023003a 0x8e1e08654803b 0x302a111c27107a9))) (q (w 0x6fc1b9424f8092 0xa84227886109e6 0x24ec49b89e105b6 0x158c38287070e16) (w 0x98e4ad84bd0982 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1823994134176776196),(3,1139509673046245463),(4,119860593524869),(7,119860593524871),(8,23204159863605156298011620726798697246651854127200),(9,119860593524883),(10,735370539327279661443118039048),(11,10920940892388331790341),(14,16979255316),(15,761166618121928791),(16,9334863241594842832968),(17,1139548160517578949),(19,1563334790775710933539691520506427226949235123522988408857),(26,8412530502476195242009),(30,113263121064073),(33,1049431627816165448),(38,761166618121920564),(42,1080990361453142057),(44,10330573038178409807889),(47,1391668916484743209),(48,653661659850286218500846436356),(50,6383334645262242160775),(51,11474343210751126437896),(52,68009493665100585403318407),(53,539803519761609985081052635269),(55,76473081481796126996234264),(56,5131957245894737787974504175272081),(58,314470925970209835031416348680),(61,347130055942791821369308422363250263490584),(62,68009789024702986265403524),(64,626465669925654492779373592600),(65,1612345298226110505),(67,38552297681425551926923569492082811025),(69,8523413685532506710159),(71,557139212270719285252192338054),(73,123159866572825),(74,3468384250455440695304),(79,9335178533160573698257),(80,972861089107214360),(81,572010483016966175),(82,2596462900193384024100279580958768),(83,844352185148191245327131082793),(84,1126024166287753365),(86,12081062043),(87,1728667),(89,14942159953224739758086),(93,9335137994716411764893),(102,402911936814960925253344788205450859552786),(103,58492684761830381863098606585945554976),(105,4722938469162600865812),(106,98966516703367),(107,1134994527540666500),(108,262472306053471621035021844508),(111,1144042406913278024),(112,76473782548157218990866613),(120,3726638659791464112148),(122,1085493418036633764),(124,508962286787223593),(125,9408979020254427988142),(130,5132046388157991848509752862957737),(131,310374907631947240924395466014091417723028),(133,38687913894178391631069209),(134,92918933823575),(135,96718788214902771012575253),(136,628950011156652849091658309657),(137,9335137989765186732189),(138,1085497268072390820),(139,8892375592454497632431),(140,631425893818047054819703906461),(144,1855517135364030496),(145,67405731857672160349945996),(149,5132068631179313283066101332779070),(150,139101979844796),(151,626465669925654497727310176296),(152,23112671044177520665776766372106700780946241953813),(153,42208120910080938768021395641943523352),(154,1085491220154228896),(155,38387232159450953853558846),(157,2832539044188642954044332171548756389304795160),(158,27917795366),(159,631419546256495266526410383522),(161,344407464741002569065189810118393047982242),(167,4685981958111746310185),(168,38689205310397983312044061),(170,1563287643006152689219523938573706894625074112374711369753),(174,8892393620598513016977),(178,10330613578822467133457),(181,1085494517682479270),(192,9335083949318437355677),(193,13134545706772720951337),(194,626470506182456893788652806240),(195,572019281996062761),(196,4058747622507218804774),(197,1013430876934627488),(200,344404306587119685919658627743548856410136),(210,1148557008704356559),(211,51177306249535300926825159649875083270),(212,10773348927599370608644),(214,1040457421494231173),(217,626467786025566774630070681732),(218,1026915284316102788),(219,631424986754742961525400789145),(222,316946806270231605255845838884),(225,1427401517950127850474660180637798334852177941),(228,42041541331435507575789310607081676824),(230,30528623901005076936949768),(232,95668787273862),(234,130870942619022643610140713),(236,1182067456315357986057352892233201448090910724),(243,1878056574850080793),(244,12706331411747875979036905041816792330389867327994561546321958),(245,5132024103121443053809331965591684),(246,534850851102102126064457555992),(247,23295503700957604673528842219267258028922273194024),(248,628950013370527904749437255833),(252,10920940921525658525704),(254,860291444757594268),(255,13134550210374361489413),(256,102266259734690),(258,576530577600741463),(259,108209781791927237704302633),(261,49187358577548517910310562427864137732),(273,423386749323354143),(274,30225949719762040749342724),(275,10330573020586693566469),(276,13208337187768711503919),(277,4685869359320271101960),(278,125732122559053364472348679),(279,21761550277852453192908804),(282,42041480595637320452997765217435918376),(286,30830486416546749686530052),(288,77075699505508196780597405),(291,5132024103121443053809331965591687),(292,14610330271413866733609),(295,8560262142083442728969),(296,463919145969664007),(302,1085486267653472280),(305,3579443850039815142554345104129607600697638953),(306,1085469776657326242),(307,8892393620597372199057),(310,1652879341253935148),(319,102266662445202),(321,1400676115739484201),(322,8855450553817697746972),(323,423386195876356121),(328,173623930751056721567242823631099057931773224203829289),(337,170432557203494),(350,1135011022027194523),(353,1144046262788087982),(354,423386195876323348),(361,32038784983802034472189980),(362,851279847053607069),(364,77078356084381928727486617),(365,3481969),(366,1148557009375109293),(368,76473782543656368075407569),(370,11806492700914517016593),(382,1148522919883980959),(385,76774980683611986398986382),(395,67),(397,262474421489161483201370275844),(398,224307217989731),(399,108312969494662),(400,574474002033184207512389337220),(401,14631461010),(402,626461136084909589234153734276),(410,125356473090072),(412,11953940561512800755716),(415,112163609419908),(416,125358017388676),(419,13208377720165357969481),(424,31435797993686594795110436),(425,10330573038179483590676),(426,1288081172555046926),(428,16912818200),(431,113263121064070),(432,126457663250566),(434,9335083946569658286237),(436,170431214927919),(441,262474119257666047147497807878),(442,111225898279995991730552873),(443,32039855025574245369946130),(446,1071984270166999137),(454,8560262140434176327816),(459,2596462899286431431994423353262112),(460,9408979020804116619421),(461,15053020595190753755202),(463,923326993851793540),(465,15975497418159247663142),(466,932334193106534532),(468,986377388634980484),(469,119860593524899),(475,423386749323231263),(476,8818584112557280452758),(485,4169401061505166196753),(487,15369699529),(488,1148557008100360354),(489,15369576601),(492,279807395833728110513388732462),(493,33249260523574189116170278),(494,61147084234341282059398067755359272988),(495,8855468578658815901717),(497,1139548160047816861),(499,68010047279112320812572822),(502,8523620439),(508,38387564191837081370746953),(510,72241878051680066580316293),(511,4685981934469024972829),(517,1563334789770928526567222402888531283173467647300988502040),(518,3925388513053690981686093550623829330971852816),(519,77078356138428426012590261),(525,72845418376549429549342860),(526,76473782277897252024066072),(539,1144046262788145326),(549,6937351638104083639743167588352004),(552,11806492721256891645981),(565,631425893043148662199641374744),(571,1837537925454864445),(572,106389051204313616998465563),(576,1013430327178428571),(579,1013430876397346969),(580,53332152827935),(581,75566055071195379098968221),(586,464163925975793466749562648591436926550057),(587,77078356084381928794636447),(596,423386198628089909),(611,31435871735624143372337183),(625,347130055963074232788562445010435042418836),(646,8301958157414907936913),(648,15436906723),(650,9335097462319832858797),(651,3800484193329905999913),(653,572017632325533727),(657,454914145738366983),(659,20669964317),(671,995343898308190228),(672,69825498644567),(673,8781695141208057766014),(675,77078356084380279862894754),(708,1040457421494231175),(711,77078356097894928310935733),(718,812120101089506725772176728089),(719,2150098843603384418182525842767876),(720,11806492730052984668201),(721,1148557009173995679),(725,1639371844329504812),(732,72846562326915467196104877),(736,2810177),(737,1080994217999302828),(738,1135039063399170220),(739,76171219038349435975893196),(742,9408843892469632532504),(743,6491002499059769574609231811051545),(747,51509735027119074660946957828498800644),(748,13503584177088541343790),(749,13503584176538181550126),(760,77078356178960822256238754),(761,423386749323427890),(762,76775681939149551442460846),(766,980486596373007170792585642030),(767,187470289715229),(775,1139543212245450940),(785,235303676428338),(788,9335043396581295685780),(798,1783494729926393914),(805,1144052860663316666),(813,344405636788797412577180640848649682845841),(816,436897545923739677),(817,6896281737547436925804364555321364),(820,8560329705971243860039),(836,1751936540138848260),(837,67103463518287554891923598),(838,3481897),(839,257518126310462718574569136136),(840,5172640919134905477563459090718772),(841,1842008532686258180),(846,576530577130856479),(848,8560320698774472663204),(850,3318025),(852,11363649242107861958661),(857,3449113),(859,3514649),(860,3547417),(864,11342102552),(866,30528845325008547973685277),(867,3547423),(868,555399311443214344427040748572495107866656),(869,15503794329),(870,11806492737749431607321),(875,3449129),(878,3547433),(880,154487289995334),(882,1819512527466643500),(883,15503990985),(886,18740564052032768300023828),(889,3547445),(890,1540279456910876679),(892,3137847),(895,3547447),(896,1071984270166999166),(897,981897982156013608),(903,3547457),(905,15369773257),(913,3023177),(914,3481929),(915,3514697),(918,262472608211071987804453117958),(919,14610298737421724516418),(921,3791299564806799761766737654140936455968694278),(923,1026940575633997924),(935,31435871735624143372533798),(940,1540287703315832905),(941,138548264091780),(946,3514721),(947,1144034165945630846),(949,1080983771162443888),(951,3416421),(952,3481957),(957,3449191),(958,3481959),(962,31435797966662247714988040),(966,1148548762434330850),(972,21269940117223320082491742647799644192),(973,316946806196354540473571155985),(977,1035947774888738918),(978,981897982155882520),(979,1008926177124515936),(980,810728206269186100),(984,29140279615517),(985,107598382910851808959569961),(986,126034354072493372836585513),(987,138548934582325),(995,1144041307401420824),(1002,16913072217),(1014,169880721227796),(1031,140203907670242),(1035,382494994657707949829403349829352310382612),(1036,20804157471),(1048,711649014467035166),(1052,1265544484197122068),(1064,9335065929974206136480),(1066,29058646066),(1068,15053034108739421585474),(1070,1085494517078286505),(1072,13208440776058035019817),(1076,140204712763580),(1078,38688873133881270865174548),(1080,1148541615004549255),(1081,12101519019901194674201),(1083,4685981958110806876201),(1089,9335178533160573698252),(1113,1148557008100081822),(1119,20804182047),(1122,138553096519884),(1126,13208422760010325221414),(1128,12987016787981905764377),(1142,9224412494277410963602),(1149,1540284404780949535),(1155,14942159959822749024260),(1160,11806492721256891490321),(1165,1878054376833458205),(1167,122105418945716624359235621),(1173,12618036870511575359561),(1174,12618036870511172706383),(1176,190836766552482839011568994073761871377824855647371332),(1178,169328817643545),(1179,3383639),(1181,3383607),(1182,3246906201042646671368),(1183,396350855626096665),(1185,1261055726567235604),(1186,14093884496544566927422),(1187,396364600662442022),(1189,20805115954),(1190,1144046262788145329),(1192,20804255797),(1193,140204713017564),(1194,1531274456679915540),(1195,3383679),(1197,4722938491705274064958),(1198,576530577198080031),(1199,15570903193),(1200,1062970470419120180),(1201,1067452075250319412),(1204,119303454654488),(1205,140204712886460),(1206,98966314582056),(1209,2892087),(1211,626470506366937855769185632413),(1212,188572150300692),(1214,15503917257),(1215,1008925070632681544),(1217,2548021),(1218,3416405),(1219,38689205319405180285091869),(1220,1049422282772512792),(1221,2892119),(1222,139104999022653),(1223,8302007724501753921695),(1224,222108462866476),(1226,2629941),(1227,1612349146651205673),(1229,140204713017532),(1230,1720445434923532382),(1231,316941969976567255590391824416),(1232,2629943),(1235,8892344074403931488409),(1236,2596462900193605457090606491222064),(1238,1139543212245614780),(1239,139104060145843),(1240,4722938467513333497888),(1241,262470492037476332793191841836),(1244,1126024166287753362),(1245,1139548159443640477),(1246,65287861030954679141466247),(1248,3416373),(1249,176477925212247),(1250,1144006670839177256),(1251,2793781),(1253,3246933230887956152340),(1254,1148557008703971487),(1255,119307279974472),(1256,2924885),(1258,316946805938140666284986671136),(1259,67958890910148780492683638912401334276),(1261,3514709),(1264,3383655),(1265,229254080634957),(1266,14093889002891899527230),(1267,9335137999664684245200),(1269,1040430481714503832),(1270,9408852906269245431961),(1271,1139548159779184797),(1272,170427859386399),(1274,911162558709727164257830248496),(1275,170432825540646),(1277,2531625),(1279,316944084415979791197355114504),(1280,628941247145531512119742349454),(1281,6652887868124980829597840940785701),(1282,86871619936289),(1283,10921215642752396894246),(1284,267426484283635801780595769380),(1287,3449161),(1288,2941249),(1289,11400542751697301381145),(1290,140204713033950),(1293,76171182117838041390874820),(1294,1139514621721690274),(1297,169328817643556),(1298,9408839372378203242655),(1301,9335097462319832735945),(1302,9335097462319832735908),(1303,170428463489062),(1304,1139514621251829917),(1306,2596462902913208890840510437507104),(1308,3514711),(1310,89464348029142593159110694),(1311,89464680070535919931039782),(1312,170432825565222),(1313,8560329705973257404550),(1315,1531277205525930013),(1318,9335137994716076212392),(1320,1589841041367203872),(1322,38687913894178391631069204),(1323,12544240884267293581337),(1324,11879637126),(1326,9408924972660920205478),(1327,1148555905367113890),(1328,423386749323329574),(1331,170979964411974),(1334,1531279404817907785),(1336,1787965337157812228),(1337,316951037621258197951658237993),(1338,1261061227883470856),(1339,1139543210634682525),(1342,1148557008301424797),(1343,9335065929974206242976),(1344,65894058146388948185825332),(1345,812122821504678280811744927761),(1346,169328347742233),(1347,1148557009375518910),(1348,8486317494715026243612),(1349,10920981438528873611272),(1350,71335183677961894102401192),(1351,1783483730447679532),(1352,108210298332288151586324518),(1353,1080989261941514281),(1354,21269940112270350741253668589885849632),(1357,10920981453922841731110),(1358,900805692213108757),(1359,2924841),(1362,34155733495850322691825672),(1363,12138353934861957496840),(1366,38688873133874673795407880),(1367,846818997066093688840629444678),(1368,9335097462319832473764),(1370,2793753),(1371,126455179427864),(1372,71939277553794800009076881),(1374,9335097462319832539309),(1375,2548009),(1376,1873567817757229088),(1378,572005534744707097),(1379,812122821762973238486863740936),(1383,20804059167),(1384,140204713033918),(1387,8523404687681248616600),(1388,1013431976714698785),(1390,38689795588185695493234705),(1391,576494840385421344),(1392,15571099849),(1393,89464679944432381115809817),(1394,626473528865958842726360621218),(1395,15053020599040051101762),(1398,127008962560166),(1399,1531279404549349396),(1402,900799093062967305),(1403,1148555359033999519),(1406,13208332683068834390054),(1407,31435318328790635742560263),(1408,1044962122310148135),(1409,2596428236965737314760591606677542),(1414,107606942200102012205072461),(1415,2924825),(1416,32644834507279763912720452),(1418,1139548160853319868),(1421,1044962122310688903),(1422,140203706310846),(1426,31435871735624143573860390),(1428,86871083065377),(1429,1148555358832672879),(1430,131951059410985),(1432,1842008535035191302),(1433,1135039057156775977),(1434,188022797295689),(1435,1148557008301441183),(1436,8560262142083443769413),(1439,631425893485965129097560735903),(1440,170441416884347),(1441,138553767559237),(1442,139102919237789),(1443,1139548160853319900),(1444,1441222258025955360),(1445,76473413595259146729726109),(1446,229254080528404),(1447,140204712902846),(1449,626470203840285489743847989396),(1450,123314603042287727034376258),(1451,29058547750),(1452,1135030815786934473),(1453,11806492730052850294816),(1454,13577380161132121882672),(1455,72846562344937563495145669),(1457,1950107019310735368),(1458,119996218169786276782538777),(1459,8892375604549595537584),(1460,11363649242107862130708),(1462,106390195064580722116984864),(1463,20804255763),(1464,981897982156275784),(1465,140204712624237),(1466,227055460089943),(1469,846776247694557221),(1470,139102986404027),(1471,9335178522162974015650),(1472,15385733114479583625284),(1473,38689205319407381657608224),(1476,170427658084359),(1477,13135149190774271000644),(1478,121509458256037),(1479,106390195001530327132381216),(1480,10330573020586693566471),(1481,10330573038179483648025),(1482,11806492721256891547673),(1484,111225898279994892218925097),(1485,1639371844329504817),(1486,131957436235919),(1487,1603340298196131876),(1490,20804558910),(1491,13134568226422474448964),(1492,13134550210374026240036),(1493,2150158270771006118223683948429316),(1498,8276064949556856490546620172714050),(1500,1148557008569860269),(1502,15680200863405396246536),(1503,7221164283057729943153543209590852),(1504,257522057164172478927826354196),(1505,115457138711704185225207870),(1507,14093889002892771704891),(1509,1819512527466668073),(1510,15237474528978331689033),(1511,119860593524822),(1512,631422266597870850165708152977),(1513,1148548762098712766),(1516,4624854909797813294788254985568404),(1517,108207347366681900420472928),(1518,38690312196110496035110944),(1521,21542453298),(1522,257518127491198470972730712072),(1523,1139543212245352635),(1524,70126110225837986101665990),(1526,76473782548131927001776290),(1529,1148550411634589793),(1530,2941239),(1531,197366498344998),(1532,122408425186410819356295234),(1536,1878051628054192153),(1537,138554572284001),(1538,9408965509455546138830),(1539,576487143132889119),(1543,72845455265533977341075596),(1544,1148555360107618463),(1545,21269940117222110898395189689482346528),(1547,8892375604550803300525),(1549,1878056576125435977),(1550,106390194929467785225043999),(1552,129757876101316),(1553,130857387728993),(1554,1182081070102560498962621953313743991715602453),(1555,13245338775502938030142),(1557,21102972480208564140966736169063143557208855552025),(1561,84566322337541638780091286670203357828772822736420889),(1562,1126026915805282482),(1563,53330877587481),(1564,1261061227883470868),(1565,8707908163813707849909),(1566,10330573038178879610897),(1567,19931742246),(1569,72241878051680066580316294),(1572,13134550210374361751588),(1573,594283460661206683532781674650),(1577,8892344075504718184593),(1579,9408884439714182586569),(1580,1148555360108077278),(1582,20804059155),(1583,169328347856925),(1585,1148550410023714975),(1586,5608377704740800397336),(1588,22884630578),(1590,8560329705973391605894),(1591,31435871780660690542968870),(1592,15101141097),(1593,1148557009375060127),(1594,1148557008301318303),(1595,576530575318753328),(1597,174243349318581647217507659110908426584096),(1598,16175005897),(1600,1540281106246066207),(1601,576494841190826016),(1605,16175128792),(1606,15504023768),(1607,1261056276255940616),(1608,170432825565215),(1609,29059178549),(1610,9408852906269245431953),(1611,139654084690049),(1613,8302034753247350333593),(1615,1182081067942362156952157869211953170244345864),(1616,31435281372250444272967688),(1617,626473226634503924777362038946),(1619,23019380789),(1620,229256362475573),(1624,9335047910074916995096),(1627,140201759989950),(1628,1819512527802212393),(1629,3726638659792269549588),(1631,188022797295641),(1632,20804788277),(1633,1819512527668027438),(1636,3247018810275992510471),(1637,103915929854108),(1641,71335183677961895713243333),(1642,1071984270166999079),(1643,1148550411634647206),(1644,89464348029142593159110664),(1645,1071984270166999175),(1647,1396172513494868009),(1648,170431215026217),(1649,1261056277732335624),(1654,1261056276255940628),(1658,31435797822528365793714184),(1659,1878041181351747609),(1660,770030744659471498002689105940),(1661,95668787273879),(1663,13134550210374361653293),(1664,76774980796209673731825799),(1665,124833028433066739810943014),(1666,1013429226996031622),(1667,2596405950114729802901514191421465),(1668,1842030525804879918),(1669,1391682657762902064),(1679,11363649245956354228265),(1682,32039965665502439871258630),(1688,1148550411634647238),(1690,1085497268072390852),(1693,48382068645913),(1694,1008905282778824725),(1697,981897982156111924),(1698,77078245457959032194351263),(1701,810734804546076693),(1702,32040297805993102333558828),(1703,77078356093389130800758808),(1704,1540279456911400967),(1707,1080962876816883733),(1708,98966516727829),(1709,1026919681288339477),(1711,9408979011457529659550),(1712,1013431975908999321),(1714,9335178522162302927010),(1715,71637415024765417651994760),(1716,1387164214124494893),(1719,1013430876330582176),(1720,1139548706112372898),(1722,1842008533156143110),(1723,56831393532348856915633445786127376404),(1724,15385052988466640126029),(1727,8892344074404334141599),(1729,262463237744585288282276012038),(1730,9335183037310225391812),(1733,3800484191130882744361),(1734,8523413685532104114310),(1735,1144000075715223573),(1736,140204711993439),(1738,1144000077460652053),(1739,1008892088639291413),(1740,711654513232298005),(1742,849265557261980495376026419238),(1743,9335097462319832473769),(1744,8892375605650314879142),(1746,4722803382616941322271),(1750,465523892308116344901033815991187704791044),(1751,2150175607069896720337864199553028),(1752,1661898635405033504),(1753,9408979020254293754028),(1755,7748454942596971277129470153015358),(1757,262470492037476332790977044486),(1758,227062506520663),(1762,396364600528052249),(1764,3837386686477556498439),(1765,14094708658575850192958),(1766,15238406791145842393150),(1767,11474370266987869544486),(1768,316946806011927640380734562336),(1769,623994323909329235074046558340),(1772,77078356138388838828671000),(1776,2292174757820739162940198594191366),(1779,227055728287782),(1780,140204712779966),(1781,9408965499558397722799),(1784,8458391259208816879037283046195273),(1785,77078356138427322071244957),(1794,77078356084380279527194783),(1801,8892375605649040023728),(1803,8560320698774204096645),(1804,3468384250456715894791),(1805,572005537026580511),(1806,8560329705973257265287),(1807,9335137996364538552496),(1821,8892393620598916137135),(1822,16175079625),(1823,486445391383273513),(1825,1144033610820223048),(1826,1035947218152718408),(1830,463926291117547561),(1831,572013784303312937),(1836,1391668913867497513),(1839,8892393620597372477615),(1841,56631627259945),(1842,8486403049362037317673)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2566788 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9a622781bf0479 0x4b430985e11439 0x14ac0d8833f0846 0x16bc2b5850f022a) (w 0x9ae2688b3e825b 0x9d626a85e91571 0x38a145c55d03b9 0x9b42ed428f82b6)) (q (w 0x83417482ed068a 0x24ac22489f51732 0x24dc16d83150626 0x1da43ae87630e1e) (w 0x1a1412b856709da 0x8c40e8426d880e 0x8c62ba816b1c26 0x1d9a159c0030012))) (q (q (w 0xec1c542b787da 0xd0456b816b0462 0x26ba0b5c4130566 0xac58882970b4a) (w 0x2ef2118c3270682 0x39c17486b51796 0x8c41c58049127a 0x31bc1a1834f0002)) (q (w 0x7042ac850b184a 0x225c4908917121a 0xf34209816b07da 0xb7c53b8b45056e) (w 0x30c2c583170162 0x5ae05a845302ce 0x8c605f83ed1059 0x2af4159c5e70401)))) (q (q (q (w 0x50a160c6250c26 0xadc58a85af17ce 0xb7c53b8b4502d6 0x202a0a1c58b0462) (w 0x50e0a1816b87da 0x28e418d84bd0899 0xa8437b86fd1af2 0xc160e085590e9e)) (q (w 0x23e447a818511ee 0x2f9c160418585e2 0x104c0c285af162a 0xb7c53b8b450f4e) (w 0x222448080c3016a 0x114c0a187fd1b2e 0xfb443e41438b16 0x2efa0a1c14310c6))) (q (q (w 0x1d24246843b0ede 0x616058844d1706 0x10f4015848d0c51 0xc4a015c3270682) (w 0x1c3422581e10532 0x1adc49d89370d1a 0xa6607386af0d6a 0x2b9c5aa8c7b0735)) (q (w 0x275c02582988583 0x12bc16082999aea 0x30c2b181850966 0x61612b80b502ce) (w 0x2c321827b1371 0x2b5c2f68a430402 0x308c55e8a2b056e 0x2d14318887d0a1e))))) (q (q (q (q (w 0x24844938185121a 0x325c11882df112e 0x50c1f68363062e 0x188461242b788a6) (w 0x251a183cb8314c2 0x82a188cc6f0c42 0x1b3c3b48a950dba 0x45c784050926)) (q (w 0x82e188834f0636 0x15746e88307095e 0x61415b89170382 0x30c64b831706c6) (w 0x8c416f80b502ce 0x225c12b89210502 0x114c0a183ed124e 0x2ac5ec418582d6))) (q (q (w 0xe42a680db0c5a 0x17b41dc838b19f6 0x2b5c61983f5064e 0xe618b83630a66) (w 0x1d3c58185a70635 0x23dc0e085cb0a16 0x1e9c04484150072 0x2d4c3ed848d094e)) (q (w 0x98c189814d02c6 0x23e41b188f50ac6 0x23f4444825705be 0x1304256895d107e) (w 0x1ff4178895b097a 0x24f201ccb4508a6 0x15c0b18aed0372 0x443d387db15ae)))) (q (q (q (w 0x114c2878e171456 0x240417887fd1112 0xc3410481a88113 0x1b3c346870503ba) (w 0xa8400086fb1276 0x23dc0e0855d1b92 0xe428980890157 0xc5c1408631168a)) (q (w 0x20fc47e888904ae 0xbc44ad84ad12ba 0x2d42298901192e 0x6143fe8d970186) (w 0x2c422980210286 0x1ff201cc363003a 0x1b22044c45908aa 0x2e0c49b848f0eba))) (q (q (w 0x12bc1604143889a 0xa640c2c1430966 0x2d40b380c30ac6 0x1ae45c841a984ae) (w 0x11340a187511aea 0x113c4c58b8e8287 0x30c6ba823d0736 0x36f43574209816a)) (q (w 0x8240178b911486 0x12bc25989170a1e 0xc5c44b89210286 0x7042ae820a805f) (w 0x37c0a184af005e 0x249c12b81a9121a 0x325c1f688971242 0x30c0b380b518fa)))))) (q (q (q (q (q (w 0x5ac18b828106c6 0xd5c59c402f8112 0x23e41b188f71866 0x10540a788f70af2) (w 0x123424f84a70f4e 0x5340b187db0cb6 0x23d42b182630626 0x95c16f88f906c6)) (q (w 0x12f4260888911fa 0x2ab206fc2f112b6 0x420a7c05702c6 0x2ac2c2850f1c2e) (w 0x37c289814f0fb6 0x256c12b883f095a 0x31f464b88fd12ba 0x240406180b505e2))) (q (q (w 0xbc3fe8d971112 0xe40108281062e 0x22400e80b106c6 0x24346c589168023) (w 0x322c1f6889711c6 0x8611882df0c1e 0x1ae421d876911a1 0x17420380e717ca)) (q (w 0x225c47189270ace 0x5ac0b3802107da 0x23da010c4710112 0x183c64588f51b16) (w 0x10043c2402f91aa 0x196c196848d193e 0x17447c80b111ea 0x222447e856705be)))) (q (q (q (w 0x1e741ee843c8073 0x16743908727130a 0x2ae1488c9f0802 0x5bc01c856d0a1e) (w 0x20fc25e87db11ee 0x95c2b3887700ea 0x23f434e895b15ba 0xb7c178802f192e)) (q (w 0x222448080bf00ba 0x1ff446a88f91b2e 0x1c23883170042 0x4600e80890022) (w 0x44010c2a7000d 0xe62378c7c805f 0x3e454d89071985 0x23dc2ae80cc81bf))) (q (q (w 0x31dc37d868d0d96 0xc5c64b82571982 0x2404450888911f2 0x228405c803911fa) (w 0x740178455054e 0x115c46a402f8022 0x43c189403988aa 0xbc01c8020819b)) (q (w 0x24ec68140118022 0x3c51288308043 0x17941d580090026 0xeaa017ca150bc6) (w 0x31cc017824109aa 0x29dc5a282dd024e 0x76c28f8224821f 0xa5c15083af032a))))) (q (q (q (q (w 0x2e44073843d09d2 0x1db413786210dfe 0x1d44357873d0eba 0x11542268b750be6) (w 0x12b425b802e824f 0x6d40028322805f 0x17cc13782970c5e 0x43c6af82e7005e)) (q (w 0x18fc16f8b4514ee 0x1032017c2dd08aa 0x20c39d8ae7161a 0x208c6ba850b0ab2) (w 0x2e440b288251042 0x20e18b8167017e 0x287426984ab12d5 0xb7431f8ca31a8a))) (q (q (w 0x20420dacc730b16 0x2002105c7ef017e 0x1d7456780830382 0x1ae44c2876f0efa) (w 0x1d243a689370dfe 0x366425b844d0ea2 0x1444017820b036a 0x17dc0588363081e)) (q (w 0x1444017408388aa 0x20020dac4711916 0x10743ff87f90a2e 0x20846c588228463) (w 0x6d411880bf1036 0x2c404184711916 0xc82041c4550c7e 0x15e462b8009001e)))) (q (q (q (w 0x2644cb87dc8013 0x5942278049047a 0x59c05a8b9101ce 0x1ffa0dac4550186) (w 0xf940da8801132e 0x1adc51c85c9173a 0x1bf450a8c050efa 0xa7425684b30df6)) (q (w 0x2407d82e70be6 0x6d622a863f06c6 0x1a1400089190dc9 0x2e0c70c82e905da) (w 0x8c618b84550be6 0x1cdc5b8868513a9 0x12b450a85e90ed6 0x30c0b380b50462))) (q (q (w 0x29c536423188aa 0x1ffc3fc8807080e 0x18cc2a985930462 0x18b413e81b508e2) (w 0x85410f829704de 0x7cc0fa82030436 0x266c4348db3091a 0x2c416f8b451376)) (q (w 0x29e22a80830c7e 0x208441486850351 0xc5c22a80bf104a 0xa844d080cc8353) (w 0x1a4c5a781bf05ce 0x158c5c18185095a 0x2dc0b0868504ae 0x1ffc3f48807018e))))))) (q (q (q (q (q (q (w 0x115431f8803083a 0x101c5f24185862e 0x20a402e8561065a 0x59c05f81a91042) (w 0x115404180a7030a 0x11c42f28b5e8107 0x18cc1058bed0a62 0x15fc1cc82d7052a)) (q (w 0x29e31f85af162a 0x12b425b8e05108d 0x21d46f482e7024e 0x12341f18b450ed6) (w 0x266c2d2863f1376 0x181a093c16705be 0xb6c15080e703b6 0x1c24385893b0d66))) (q (q (w 0xb9c2e483130e0a 0x2e0c2568b4f142a 0x6160b3868504ae 0x24f464681c11225) (w 0xd8c02e82e708e2 0x6143b581271bd2 0x2c40618167016a 0xf8c5a28455014e)) (q (w 0x169431f89bb091a 0x3812093c2df1336 0x1a146d287eb09aa 0x49c3f788070f4a) (w 0x2d144dd83e3091a 0x49e05384550c7e 0x12b425b8e051b31 0x1a140a141858416)))) (q (q (q (w 0x59c05f88251052 0x163c2e6414388aa 0x1fe44c48d991c0a 0x584342826d02a2) (w 0x200c20e87e9100e 0x49c10581850286 0x20c28980a7062e 0x1154003863f003a)) (q (w 0x1c15380110cbe 0x103c288408388aa 0x2c346d6402f805e 0x1dbc51c850b0aaa) (w 0x1bdc37e888d130a 0x18b413e829d0012 0xa5c257888504de 0x1a1410d8b8313aa))) (q (q (w 0x222c01788931b66 0x213c447888108aa 0x18fc4dd848d1336 0x2d143818de905ce) (w 0x2e0a004c2df10d2 0x29c449868503de 0x204c4dd848d0012 0x30c0b380bf016a)) (q (w 0x18fc00e80b10fe2 0x213c0088455000e 0x115400382a70106 0x26ec5a5899a8013) (w 0x78a017c2df0c7e 0xbfc6f54015802a 0x1704189408389aa 0x12dc0ab82ef089a))))) (q (q (q (q (w 0x8cc23e867a824f 0x160465186150956 0x17941cc8b470b5e 0x50e31f8b15143a) (w 0xa5a093c455024d 0x2dd413786d3140e 0x103c47b415194c2 0x32fc3a886ff19c2)) (q (w 0x178c1738a15095a 0x29dc08787a71abe 0xa9c3fe8d97168a 0x17a45ed410f9112) (w 0x1bec50a877d0b92 0xc04173829d09aa 0x7cc0fb8de904de 0x21a46d987a7052e))) (q (q (w 0x365c16f8b45005e 0x43c15388f50162 0x440038009003a 0x29e15380a6805f) (w 0x143c2b685e90f19 0x77413d8b7a821f 0x1bec256868d0a8e 0x7042ae82a102a2)) (q (w 0x37a4173810f11ee 0xb7c5a283e30f4e 0x218c31f80b11b2e 0xa9c05388fd04ae) (w 0x222400e8007005e 0x2a6a008c0110012 0x23d40e08183153e 0x22842c5858511fa)))) (q (q (q (w 0xa9c01c863312fe 0x114c22b84390112 0x7400488890022 0x190c10d81068013) (w 0xb7c5a2865d0c52 0x1fe2008c4a513de 0x2e94588402f953a 0x37c424685a50dee)) (q (w 0xe619686590cae 0x100c30c82610f95 0x314c3e5408987ee 0x2f94246814d02c6) (w 0x28742f080890f0a 0x130425e872f0072 0xbc418b812b095a 0x22619688250ae6))) (q (q (w 0x7e40dd8277151d 0x1bdc36a82a1053a 0x41e3278e3a814f 0x18940538df1143a) (w 0xcb457f8a710112 0x17441288210aca 0x2c406180bf016a 0x2262b982f1062e)) (q (w 0x188413b891f06a1 0xd0c5018350814f 0x6e46d0854f0a12 0x1bfc39280a70536) (w 0x159453687450e82 0x29e2f08221065a 0x18941508b01089d 0x37c401c86f70e92)))))) (q (q (q (q (q (w 0x148c00080a682a3 0x13c57f40a7862e 0x4ac31281068307 0x29c0c18d250982) (w 0x31c05b8151143a 0x1ffc3f48565065a 0x82c2b980891006 0x1b9c01782f1062e)) (q (w 0x2260588011054e 0x12f41cd84010385 0x1d40c1895b1aea 0x2084414832d0d02) (w 0xc5c05f805d104a 0x1c1a053ca9305e2 0xfe40668d251836 0xcb434082570306))) (q (q (w 0x200c3ff87e9100e 0x13740448a93014e 0x1b9c01782f1062e 0x2260588011054e) (w 0x29e3f880bf1025 0x2c400882a70112 0x208418288228113 0x30c05f80b5104a)) (q (w 0x218450880cc816f 0x31f4403868104ae 0x349428b87f912d2 0x20042ac8dc9026e) (w 0x2dc40187ff0fd2 0x365417880a70112 0x2c400882a7062e 0x1c00484dd003a)))) (q (q (q (w 0x1d9c2f687008113 0xf840b88502816f 0x256c2a4883b095a 0x2dc434085ed12ba) (w 0x24f2063c2f111be 0xf840dc8503029a 0x17b42a4854b07d2 0x4c1928a42820f)) (q (w 0x31c02e8107001e 0x3e25280b705e2 0x2de0e083490621 0x31e7218a8900aa) (w 0x7044a286f90541 0x41e1788e4511be 0x140a033c0670541 0x210c25681770832))) (q (q (w 0x2b7434e895b0fbe 0x70448987a30d02 0x41c02e805500ce 0x137400780c705e2) (w 0x18945a284a50212 0x27bc31986350c4e 0x49403e8502801f 0x1a743f58171099e)) (q (w 0x201c3fc87a50d02 0x5dc11a40559016 0x256c3e88833095a 0xbc43408add0d3a) (w 0x3c44b88851126 0x16ec294818100aa 0x6540d781b10e26 0x2d14314865d031a))))) (q (q (q (q (w 0x3e25280bb05be 0x1560e0855f1649 0x256c03a84bd0155 0x20a434082570ace) (w 0x208c096850f0ada 0x1c4c017805d00aa 0xc5c26e80bf104a 0x1fe2033c2f10416)) (q (w 0x397c3d240758e26 0x2d1c24d84a109f2 0xa5429686250c66 0x16bc307857f143a) (w 0xc5c399895a80fb 0x1c1c49b89851aa2 0x159c06680a50e0a 0x1f4403868104ae))) (q (q (w 0x200c3f4807506c6 0x365405382f100ce 0x74058800f0416 0xa9c04480070012) (w 0x3644226400f800e 0x1bf43be8a39132e 0x2bdc6cc40678df6 0x19c1508acf05ce)) (q (w 0x2fc41088230382 0xe8c3c040758c7e 0xe7401589970712 0x28742e483eb07ca) (w 0x134463a8a15180a 0x162c2a986e70c7e 0xae0e084690c66 0xac6cc8067159d)))) (q (q (q (w 0x201c0e08257092a 0x1d440183351002 0x11a431985530b16 0x27bc10580b10dce) (w 0x8cc30c402b8c7e 0x322c27884f516fe 0x316454385dd0ae6 0x287401c40678c7e)) (q (w 0x18fc57b8c7505ce 0xb1c386830a80fb 0x54c64780390d6e 0x95c03e8d9905de) (w 0x17441085651052 0x27bc10580b1017e 0xbbc36240398c7e 0x353c25684d11b32))) (q (q (w 0x19c01c833518ca 0x82c32f828109ba 0x366201cc63f13de 0x1234263893104d6) (w 0xcb428581c10692 0xcd440085650a2e 0xac017803900ea 0xa9c10580a7062e)) (q (w 0xc8a015c63f13de 0x9ec24d862f0026 0x2874100896b10d2 0x43c3c68abd0bd6) (w 0xe631f850f0ada 0xe454480bf1001 0x125c6cc82ef00aa 0x137410580a7005e)))))))) (q (q (q (q (q (q (q (w 0x1c4c31f89ef0cbe 0x1c00782a70056 0x3932003c009003a 0x2044008d4b05f6) (w 0x1ffc3f98d590dce 0x3e40587f10ff2 0x322c44281311139 0x136a015c6e70f8e)) (q (w 0x61c39b403983e2 0x4ec0f881330ed6 0x5ec0c589a714fe 0x2272033c4a508a6) (w 0x116403388d71cca 0x4bc01c406788ae 0xac0338885134e 0x12940bd85010316))) (q (q (w 0x114c22c8457001e 0x206c064889c8057 0x19e6c788ae8073 0x1d645280c91045) (w 0x15642858e4f03d1 0x324410407d8382 0x162c03e40819146 0x1f604086cb00ea)) (q (w 0x1f40c38e4f1155 0xe4365807508a6 0x25b203ec08108ae 0x19c03e88130192) (w 0x2400e800f0056 0x1c22b845908a6 0x121c30882e0801f 0x18fc25286550556)))) (q (q (q (w 0xae4180402b8c66 0x204a033cccb01f6 0x266c06485a51c7e 0x1d40db80670d22) (w 0xe404086cb0b16 0x18fc319802b1ab2 0x115c2298009001e 0x7b2007c01d000e)) (q (w 0xbc373880108a6 0x2e2a015c45908ae 0x287409e899b0ede 0x142c57b8c7505ce) (w 0x17e406640678c7e 0x1df4382851d132e 0x4f437d893b0ede 0x19c6cc82ef159e))) (q (q (w 0x18cc2c5880704ae 0x7042ac802b1016 0x1ffc37388010a16 0x82c053802f0fd2) (w 0x2c40078011054e 0x115c22c84530012 0x3e00e80070872 0x237c178868114e5)) (q (w 0x238c442889d11b2 0x5ec28084ad0e26 0x32342528a4d0556 0xac38980388057) (w 0x24007801d08ae 0xe2015c00708a6 0xac050871305b2 0x11642298009003a))))) (q (q (q (q (w 0x3c289800708ae 0xa9c28980a08013 0x116422b800f0012 0x202a003c00708a6) (w 0x13546a140098222 0x21a424f85b71a8a 0x214c01381131336 0x30446ec80c502ce)) (q (w 0x7469e8d59000e 0x270c5ca400f8c7e 0x32c456b8274804f 0x1fbc3e4802b89c6) (w 0xbe34283cb004e 0x24dc35986f501cd 0x229c10487050e12 0x1ec0628167172a))) (q (q (w 0x12b425984af142a 0x1a146ac80b1005e 0x1f22017cd3d1aae 0xe634283cb004e) (w 0x113c15080370479 0x2dfa01bcb6f0186 0x17a401b87ef00de 0x12b42598b4f142a)) (q (w 0x1c1449d89370072 0xbc0a6816f0626 0x1a1431f8d59139a 0x2292017cd3d1aae) (w 0xc5c0178ab7018a 0x10c319801d001e 0x314453402f800e 0x14cc2aa801f0816)))) (q (q (q (w 0x356c6ac80070162 0x3fc08e4037803a 0x1ac10f80650f52 0x1c44cd8db3093e) (w 0x27340b78a3109c6 0xe642988a50fa6 0x2adc3e4816f0055 0x96c01c80c50fde)) (q (w 0x355c6ac80b10486 0x229c0aa8b828057 0x46201cc0c502ce 0xe43f78ab700de) (w 0xbb45a78de9095a 0xac01782e705d2 0x18cc6ab8685006e 0xc5c004863f001e))) (q (q (w 0x10c00e8d3d1ab2 0x7469e83ed000e 0x1fe4062889c8013 0x2292004c01d0012) (w 0x15842ab8d571916 0x1c00e88a7009a 0x155c12e8d56801f 0x314401801f0ac2)) (q (w 0x241b18471001e 0x26003801d1ab6 0x1ea41b2849f0025 0x6b42c4810f139a) (w 0xae31f83e310a6 0x113c5c784af0635 0x1c3449b8765089a 0x25cc277402f8e0a)))))) (q (q (q (q (q (w 0x1964158848d053a 0xde18782c705a6 0xba45a784ad0071 0x92c301803705ce) (w 0x229401785cf04a6 0x37cc1ef86850056 0x4242a081110c7e 0x59c06183631ab2)) (q (w 0x1344298899016a 0x7406288a7000e 0xac235816a8057 0x18ca015c01d1ab2) (w 0x161c015802f88e2 0x7469e80070012 0x18c04884788013 0x1a2435e86a301fa))) (q (q (w 0xd54094803114e2 0x1bfc3638c8f159e 0x9dc3a886af0eba 0xbbc244844d16ea) (w 0x28146ac810903a6 0x2d40618d3d096e 0x1c44c80091a96 0x1fca015c01d018a)) (q (w 0x246a584b70446 0xaa004c01d1a7a 0x154c017800906c6 0x2406288a7009a) (w 0x132004c007003a 0x7406288a718e2 0x30f2015c009000e 0x1d4461587d30d72)))) (q (q (q (w 0x186422784f5085e 0x97c42e85e10686 0x229408989770b6a 0x3c2b085571aae) (w 0x214c6ac84a51ab6 0x1c453804d0aa6 0x314015889d0012 0x4c540400f803a)) (q (w 0x16ec26684c910e2 0x22bc4b08c751166 0x258c082401383f6 0x60428984a51aae) (w 0x1f4a017cd5910a6 0x2b746468835010e 0x156c34088a512ba 0x60400982f1005e))) (q (q (w 0x154c015889d001e 0x3144538853009a 0x356400484a5000e 0x122c3d2400f803a) (w 0x35fc312862b09ea 0x1fac6d0861902e2 0x97c64581cb0bc2 0x386c08989770b6a)) (q (w 0x155c0c88d571002 0x1fbc6ac84a50ac2 0x154c57087f90fe6 0x240038803003e) (w 0x1fe2009c00f003a 0x7c2a98ae10392 0x3c00480071006 0x16bc082402b8026))))) (q (q (q (q (w 0x5242568204805f 0x1534045823f008a 0x143c0e5854b1b1a 0x355c2ad86811002) (w 0x386c3f58171005e 0x4c3ff81810056 0x7c2a98ae10ff2 0x3c3f788030fe6)) (q (w 0x35640038009094a 0xaa4003810d003a 0x1e00382a5000e 0x10a450e85e50c25) (w 0x16bc31f8143162a 0x9942dc813e8013 0x28745be8200801f 0x7642887368027))) (q (q (w 0x802015c2c91795 0xb44372402f8466 0x13442f840318596 0x18d46db40378c7e) (w 0xcc11e40398c4a 0x237c2b188d68067 0x12cc01940439526 0x1362019c44d089e)) (q (w 0x28ba026c39d0742 0x1f42031c2f90376 0x224a032c25704b6 0x2033c065165a) (w 0x16c0f0406b809e 0x1c66858d1e80df 0x23ea03ac2711a3d 0x7dc180407b926e)))) (q (q (q (w 0x178c2d1407d83e6 0x38fc4c68d1e810f 0x252c2a6408984e2 0xb9c2e481888123) (w 0x2860e08b4f142a 0x1482053c1c115f9 0x2ae2b2819f0662 0xc4205dc1591879)) (q (w 0x189461d40c78382 0x16bc5a389ad149a 0xb1c09040cd8afe 0x13340d240fd9276) (w 0x2de22f80b6820b 0x6e43578dbd0a9d 0x2da083c93d01ce 0x396404440b78abe))) (q (q (w 0xbcc12283128213 0xc3c1298990821b 0x15bc1c84111862a 0xc601881108233) (w 0x1492048c3430121 0x140a00cc0190036 0x2cc018411182ee 0xb4a018c15b051e)) (q (w 0x265468f40b399fe 0x4860b082cf062a 0x167a094c7b51581 0x159c4fa412b8376) (w 0x654284852c825b 0x1a343be81dd0a76 0x152402381d0825f 0x28e46bb41318a96))))))) (q (q (q (q (q (q (w 0x4ce22b86b713b6 0x4de0cd832f1395 0x155c5d38b0f00b1 0x239c23280bf065a) (w 0x234c3ec87fb11d2 0x10cc6458b47103a 0x19542d283a1074e 0x27a09dc6410936)) (q (w 0x4ec09ec4290e26 0x1c09dc6410936 0x5dc0ba817109fa 0x18ca09fc49b0a02) (w 0xe9c0be84330c22 0x50e27e85010742 0x1b3209dc42f0275 0x172c302879f0e1e))) (q (q (w 0x23a4479855b0d02 0x170c4778c8d180a 0x169410e81430276 0x234c32c8655058e) (w 0xe841d3883d0ff6 0x126c27e83f70c82 0x190409e8007027e 0x4f209dc49b09fa)) (q (w 0x4f624d84fd0c82 0x169471f82a7113d 0x322c32a888711d2 0x10cc5a388e70552) (w 0x1c09d817f027a 0x140432083a1074e 0x1f3209dc49b09fa 0x227a09ec16302a6)))) (q (q (q (w 0xcb45d3413f800e 0x5460038bce8287 0x12e433f85d10cdd 0x3a400d843e82ab) (w 0x26143b486b90186 0xd3c18841598ebe 0x2d7448c416b838e 0x143c2b6854882e3)) (q (w 0x34c40238cd68303 0x6162bb8ae48307 0x14ba0c3c2cf0145 0x283c54141898ada) (w 0x6465f98928831b 0x29a0cfc00710f1 0x217a053ccdf17ea 0x16bc08a419f833e))) (q (q (w 0x63c0068c6c834b 0x36c44fa400d8326 0xbdc5e3418f8d0a 0x11940628aee8327) (w 0x6a44e38a848353 0x35bc1af41a9833a 0x152411d8436835b 0x17467141b58a9a)) (q (w 0x70e2bc8a42836f 0xe945e780070eb5 0x7260cf83a9073e 0x2bba0e5c5851435) (w 0x115c07841d1956a 0x191c007854881e3 0x17742bb86250c8a 0x1ae4018400f98b2))))) (q (q (q (q (w 0x10841c540318e1e 0x5a60b482e483d3 0x7cc107821b0be9 0x7042858a0883db) (w 0x15fc2d8852a83df 0x7d612b828a83e3 0x7de0e08349128d 0x290a102c1f3086d)) (q (w 0xaf409242099c3a 0x143c0c4411f823e 0x82e2338b928313 0x60210ac91b0ebd) (w 0xd8210fc50f0a86 0x466001806d0232 0x9c40ad80bd14a9 0x4345fc86e48447))) (q (q (w 0x4fe09f88ac821b 0xfac2e281f30261 0xcf418f835f0a5a 0x143c10480451436) (w 0x34407b4231800a 0x3de613899681a3 0x3da119c23f0401 0x1e0437f81c10546)) (q (w 0x367422640f7932e 0x387a11ac1c10aba 0x1dec548423b884e 0x1c8c5cc423d8dfe) (w 0x186410e8232848b 0xdf210ec2b90c36 0x15fc3194233963a 0x1f1411e87be84b7)))) (q (q (q (w 0x11c0d6423d8cd6 0x15b428781810a96 0x11c52c41ad8e26 0x2d9a023c5490a96) (w 0x60c1af425d883e 0x312c33e41839a62 0x986178866a84bf 0x3012131c42b1929)) (q (w 0xbc4488426b8c8a 0x8f430e8b0284db 0x9d617886810b96 0x26404e817900fd) (w 0xa3e11f84368517 0xa4628785711b3d 0xa601483c5067d 0xba14cc3591129))) (q (q (w 0x2072017c2b90422 0x330205ec7fb017a 0xed411242118df6 0x1fea151c4430882) (w 0x1c44342b7800e 0xaf60ab818e8573 0xb061e483c51841 0xd6c19d8d671841)) (q (w 0xb2e287856d1636 0xb4616181fb0c95 0x16bc69a8b8d0349 0x87e2b6821e834b) (w 0xb4e22c8a670541 0x4ea080c101028d 0x160412e413b8992 0x6de23281b684bb)))))) (q (q (q (q (q (w 0x59210ec02f0439 0x9c4103416588ba 0xb5e22c8dc4840f 0x53a004c5810011) (w 0x15640f7414f84aa 0x4de065813683df 0x33e20d3c319034d 0x31445642d988b2)) (q (w 0xb6414f42dd9012 0x1c47342e184e2 0xbce0b38b8285cb 0x47c09282170059) (w 0xa72016c3bd0776 0x326a08fc2b1055e 0x1c4704125893a 0x30c072421791a6))) (q (q (w 0x320439742b180a2 0xbde35b8a3916ca 0x18217cc00711d1 0xef4462406182ce) (w 0x27b457b85010c8a 0xbc41f3892909a2 0xc060ba846d05ce 0x23a182c2a7027d)) (q (w 0x23e5ac842b0902 0x12342488377155d 0x23843ea89550886 0x3540344307923a) (w 0x276c5b78307011e 0x1ba4378893b126e 0xa040ba80c918be 0x32fa034c82b04e2)))) (q (q (q (w 0x330437e8a39095a 0x1d62047c809115a 0x24422740d592f2 0xdbc0724091926e) (w 0x202415282dd01aa 0x23843ac87510d72 0x1bfc3e08dca81ab 0xc1e17887810efa)) (q (w 0x110c00f851905b1 0x261422c82dd150a 0x247466086f71382 0xa9445682a91196) (w 0xc5644a88f10532 0xbb431182cd1a99 0x25445a0893505d2 0x4cc2b086fd0de2))) (q (q (w 0x134423488e101aa 0x34ec2a988490c66 0x247422c82dd003e 0x22b413882a91196) (w 0x22544788299054a 0x2492174c3151252 0x3a18ac2e91c7a 0x1bf4660892909a2)) (q (w 0x238406a8133122a 0x7c69d8849062a 0xba4492845905ba 0xaa415288ad11e2) (w 0x232c48e88950532 0x117c04a400f90f2 0x12a4182401f80ba 0x2124177801f1012))))) (q (q (q (q (w 0x256256800f09a2 0x336206acc8b1249 0x329c59a41338aca 0x25449484ad060a) (w 0x95c34080708533 0x29c48a8c8b124a 0x29e13882f1001e 0x90c49286810619)) (q (w 0xb1c16a809b181e 0x143425181230272 0x1f94415842500f2 0x5340b1815b118a) (w 0x39c26584cf0162 0x1c14357884906a6 0x17422f8b75003e 0xbc414c8809011e))) (q (q (w 0x21e425680951252 0x1a040a7401f801e 0x108c21289250fca 0x2fc078890a80f3) (w 0xf041e3882b1842 0x3c05b89150946 0x29b416b80d8811f 0x232c48e890b1686)) (q (w 0x2a2a04ac45f06c6 0x34c457689250372 0x113c1a18345012a 0x245422f805d197e) (w 0x24dc3588985016e 0x26e35a868d0d5e 0xd0c0558aed1215 0x18841cd844f0d26)))) (q (q (q (w 0x2dbc14e84bd0982 0x1dbc49d893716ea 0x1ac435781b9037e 0x232c48e80e7127a) (w 0x2dc48a845f00ba 0x7c178807915b2 0x23c007845f075a 0x10943f240799012)) (q (w 0x2ae0a681630a06 0x24a4055809b01cd 0x17422f808f00f2 0x7c00784dd1012) (w 0x21ca03cc2a7075a 0xe6c20085a7048a 0x30c05a834b0d26 0x2d0c07884bd1942))) (q (q (w 0xd8c465891d12b6 0x159c05282f100ba 0x242c340825708be 0x32840018668811f) (w 0x26e50d8327067e 0x159c047850f0ada 0x4fc03c8c8b124a 0x245402e836303a6)) (q (w 0xb62047c00f016e 0x23c0d48951018a 0xbc400788cb123a 0x2c458d89bc811f) (w 0x143c2b686631486 0x245425e84c10686 0x247402a844d089e 0x20ac22b81d31196))))))))) (q (q (q (q (q (q (q (q (w 0x27044c28a3918be 0x242c66086f70dfa 0x9c4178800f09ba 0xa9c4568e1b1092) (w 0x15622b808f1012 0x1ecc06f8ba90b55 0x1ed460d868d1ad2 0x1bdc37d89c10ede)) (q (w 0x159413888cb123a 0x29a052c32d033a 0x1e2405280631986 0x272c05c8b310002) (w 0x4dc02a819d065a 0xa9c45682711992 0x247422b808f1012 0xc0a02ac00f1196))) (q (q (w 0x8245768085039e 0x58c1a187e51486 0x28e4073844f029a 0x2162b6850f0d6e) (w 0x39c6d0814d1a01 0x1d4434086b9124a 0xfac227826106be 0x2bb42a583430b92)) (q (w 0xa74150861f0372 0x15b404286fd0f86 0x2124178865f0a1e 0x1dbc62440858456) (w 0x4ac0fc81990daa 0xa74150862104ee 0xec404a408f8aca 0x28e45368873089a)))) (q (q (q (w 0x1bec37e89850e4a 0x2d41a2808f0dee 0x15940788ca10186 0x2454042890b1686) (w 0x11b440480b700ba 0x2474178805508a6 0x3c0e984dd1196 0x25202ac01f06c6)) (q (w 0x21cc226834513c6 0x144c22b805d1942 0x1bdc4c2832d0aca 0x1bf451c86fb0e4a) (w 0x1ed40bd87b6810b 0x202423683050a02 0x2614536848d010a 0x115c00f84dd0dee))) (q (q (w 0x216196800f0aca 0xa7446282e7196d 0x20ac28081250946 0x212406489ed02ea) (w 0x9c40ce88bf1396 0x7c007846d060a 0xcb422b80551252 0x17ac52f4095810a)) (q (w 0x19e433d8203014b 0x41738991014f 0x2d448a808f0696 0x1740788ca10186) (w 0x21404a8809016e 0x232c48e8565065a 0x24a400f800f10f2 0x159c04d401f80aa))))) (q (q (q (q (w 0x60c155892500f2 0x2454087850f0ada 0x74c06e80b700ba 0x1544948363001e) (w 0x245203cc01f1216 0xc14646827103ee 0x242c03c880908da 0x7e0078457003e)) (q (w 0x7c0928b5911c1 0x1344182830100d2 0x20aa034c46d13da 0x2d6462f85070946) (w 0x7c37b88e11382 0xc140768271117e 0x132446288f108da 0x57c3764079899a))) (q (q (w 0x20ac3db82e70192 0x1f94599819d0cf2 0x10ac4858645024a 0x238409a871316b2) (w 0x3c0768d61003e 0x216478846d060a 0x21426880791091 0x245406f80d480f3)) (q (w 0xa0c68f80b90196 0x1a34389890b16d2 0x1bdc37d88e11382 0x247413888bf003e) (w 0x11b4182800f1196 0x1a4424408591e2 0x1a64788079010a 0x24ec66f897d1229)))) (q (q (q (w 0x128c4158c5f0dd2 0x3c5ac88c50a0e 0xa9c456827108da 0x1e6034892905e2) (w 0x10ac4928b3307fd 0x141409a882b0f6e 0x3c03c84cb024a 0xa9c45680691252)) (q (w 0x1e60ba846d131e 0x1a4494805511c1 0x212202ac07911e2 0x4ba02ac055010a) (w 0x70412b82750b4a 0x342034c55d0b96 0x172c07b406d80da 0x27dc03486fa80f3))) (q (q (w 0x8f4485861f0b0a 0x7042e5855d00f2 0x9a2034c68105e2 0x1d341508b6f0562) (w 0x1e622c86fb0d6a 0x782042c4691919 0x2fa2047c2d3049e 0x2ca04ac3870782)) (q (w 0xc3414e811f0c42 0x1d4438786ff0062 0x6ec04a8343089e 0x242c2b1808f037e) (w 0x1e43468771010a 0x13040bb842b09fe 0x256c42487e5095a 0xa0422c895d029e)))))) (q (q (q (q (q (w 0x24542bc82ab11e2 0x2474178868100d2 0x15440481d31196 0x3c12b846906c6) (w 0x1bf46bc82f68063 0x54c1778ce10dee 0x1a622c80c7069a 0x1f9402b81630d1d)) (q (w 0x704034884904c6 0x154c48a890b08b2 0x18cc4be871311e2 0x232c48e80311252) (w 0x95c23480551012 0x31f4492400f801e 0xa82007c469001e 0x23c2018cae3157e))) (q (q (w 0x3e00788e1003e 0x1abc2b6850f0121 0x3140db890b05b2 0x232c48e82710352) (w 0x15607f875a803f 0x512034c1c107b5 0x1560b6806d00aa 0x113a036c6cb1011)) (q (w 0x1e600788ff08aa 0xcf408c82c10059 0x3ac07780d70462 0x11bc0b682a700aa) (w 0x36ea016c50f0386 0x59c61c8b91171e 0x15625784b308aa 0x24dc35c875d00da)))) (q (q (q (w 0x70c1a180790ea2 0x249428788cb123a 0x23fc61185dd1806 0x1a2a042c895001e) (w 0x30dc56f882b05ce 0xfc365880902ce 0x8242a683270372 0xb2c1ad81cb118a)) (q (w 0x22546018257010a 0x1774492850f021e 0x21600788ff1846 0x40c047c2871055) (w 0x5240a58809029a 0x8242a6803f0d96 0x43c165835b118a 0x123c6f0403f8a1e))) (q (q (w 0x59c1628b91133e 0x22b204ac45505e6 0xb4153882b148e 0x1ae44c280951012) (w 0xd0c03c87510e92 0x232c48e803f0386 0x2494287810f08aa 0x23fc61185dd1806)) (q (w 0xb644a8085001e 0xb4173802700d9 0x95c6018455010a 0x308c2ee8925112a) (w 0x9e470800f11fe 0x59c1558241011d 0x1b2c40484ad10f2 0x231419d8c210b7e))))) (q (q (q (q (w 0x17ac470802709a6 0x43c00788ff1846 0x300c12b8126804f 0x23fc61185dd124a) (w 0x159c0138849001e 0x23fc61185dd124a 0xb62a98895001e 0x1bfc15081db14e9)) (q (w 0x2dd422686af0ea2 0x12b4119880905ce 0x322c5f985dd08de 0x158c2b2892511c2) (w 0x23fc22a802d1216 0xb62a98895001e 0x10b425b8bd11091 0x15c51c87e5089a))) (q (q (w 0x21e4150893d0dfa 0x3c47f816708aa 0xcec0f8403f8382 0x18942428c63118a) (w 0xbbc33d86771092 0x11bc404803f05ce 0x83c120403f8c66 0x231441580f504ba)) (q (w 0x21e425684d3050e 0x19e43128c1680db 0x59c43c806d144a 0x23fc319846f1012) (w 0x12dc1db4079801e 0x99c3f2408588aa 0x24f429880570706 0x289417385b3035e)))) (q (q (q (w 0x214424806d00f2 0x70401f85e30bca 0x23fc22a887902ce 0x18cc2378809001e) (w 0x1b60e082e0807f 0xfc456807985ba 0x2384319846f1012 0x15642af89251216)) (q (w 0x247401689150aba 0xb62a988951196 0xb4047c3ed1251 0x2022016c00f11fe) (w 0xfb447f4095854e 0x114500409b801e 0xfac045823f06be 0xc6e9408b8586))) (q (q (w 0x143c0da8a43073a 0x3940eb8a848157 0x29843a886b90de6 0x2ce13880c5089a) (w 0x3c47f84550899 0x2d546018604818f 0x261416d84431662 0x11cc06387490e9a)) (q (w 0xc9c2d283c3118a 0x143c0c4852d0b92 0x242c087856d1846 0x232c48e8195033a) (w 0x9c470c85f7005a 0x3c47f8455112a 0x101c1068608818f 0xe540ee83390256))))))) (q (q (q (q (q (q (w 0x11dc31e8249087a 0x308c65485c9056a 0x232c48e890b063a 0x37c38c8985122a) (w 0x2cc406580b914e2 0x1bcc16d8289051a 0x1d443a4874d0dba 0x386401688cb123a)) (q (w 0x23fc22a889504e2 0x245449480c7001e 0x232c48e80de818f 0x35607c8cc281a3) (w 0x23fc22a80c70899 0xa408e40c7801e 0x5b44628a1b0206 0x3241cd882b075a))) (q (q (w 0xa3416380b11662 0x35e465891d0512 0x1154374893b0121 0x3661af8a428123) (w 0xf0c06fc33f0006 0x35c0ca81890a5a 0x7c66488090122 0x15b4287802706c6)) (q (w 0x9c444a8455021e 0x12dc42484af0966 0x112a00fc00f11fe 0x2e245988ae714da) (w 0x1b4c4c2893b126e 0x32c05c80d10daa 0x232c48e8d1f16d2 0x23fc259827108aa)))) (q (q (q (w 0x31c00f890b001e 0x22542fb89151252 0x29b43968aee804f 0xccc1b9844e8123) (w 0x2ed41388b311396 0x24dc4ed822d0122 0x9c37486f11382 0x12bc00f890b033a)) (q (w 0x26c49480c70966 0x1154465891d122a 0xb444a800f11fe 0x225200fc5f7115a) (w 0x6c15140279cc6 0x1a344ed8c5d03be 0x1ba437786f11276 0x9440e089cb051a))) (q (q (w 0x964117401b84e2 0x2e461f81df03ba 0x9c00d80c50196 0x94444a81c1005a) (w 0x11544568271003e 0x22540fb800f11fe 0x11544568271003e 0x2252013c00f11fe)) (q (w 0x23fc22a827103ee 0xf4c470409b801e 0x22540ce890b0136 0x26c03c88088137) (w 0x247400f8027033a 0x7e45688951196 0x7dc013c95f11c1 0x1e600788ff08aa))))) (q (q (q (q (w 0x65c48e899119bd 0x26e465819b0002 0x247403680791011 0x242c2bf82711196) (w 0xd24013406d833a 0xc9c29785090a7a 0x28e44968ae7087a 0x1bec37e89850efa)) (q (w 0x2e4598809b0dee 0x242c2bf806d05ba 0x232c48e8195033a 0x70400f8925005a) (w 0x22b41388251112a 0x9e00788ff08aa 0x77406580010055 0x27043468289051a))) (q (q (w 0x232c48e86f70df6 0x94444a81c1005a 0x23fc22a88ad04e2 0x2642036c027001e) (w 0x77203cc91d059a 0x288c377868d1972 0x2474065800100f2 0x36bc5e640799196)) (q (w 0x6a04dc32f0652 0x2784346809b040e 0x272c14686e90dde 0x24740368cdf00f2) (w 0x22540e0802d1196 0x1154456827104a2 0x1b6013800f11fe 0x2e40fb82830035)))) (q (q (q (w 0x704013806d18ba 0x225400788ff08aa 0x6e4568271005a 0x12d41a18a5d1251) (w 0x3174226844f0372 0xa34374893b126e 0x3c47f84550172 0xdca013c57304e2)) (q (w 0x113c22683770966 0x12d40c8406d88aa 0x26e00788ff095a 0x1104247849300d9) (w 0x1ba4378893713b6 0x115448e89cb051a 0x9c138800f11fe 0x32c0ec406d922a))) (q (q (w 0x24740df81bb00da 0x3c47f84551196 0x2454013809b04e2 0xac0ee40c7915a) (w 0x1bec4e0868d0512 0x1e4000829b0dee 0x9c4465891d0196 0xb401380c700da)) (q (w 0x245404d82711c32 0x22b400f89250036 0x3c47f8455112a 0xf0c36580de804f) (w 0x143c08a81890bbe 0x6540ce890b1846 0x26c0598809004e 0x249400d89150ae6)))))) (q (q (q (q (q (w 0x23fc22a88ad003e 0xa9c00dc895001e 0x2f4402685c6803f 0x203c5f985dd0a1e) (w 0x11c41f6842d1252 0x1ae40b287e51916 0x7c4048cbf0ea2 0x23fc43c85730136)) (q (w 0x7e48a8895001e 0x1d7402586930d91 0x123c5b180c3016a 0xbcc1628751126e) (w 0x9e0b38455197e 0x24dc35c875d00a9 0x2d4019402b8ea2 0xac461c80e70416))) (q (q (w 0x26ca019c16708aa 0xabc17382ed014e 0x1da45ad8b95171e 0xcc35b86b90e1a) (w 0x12b425984af0056 0x95c22a8167004e 0x21e4465891d012a 0x225449289150036)) (q (w 0x3c47f801f1806 0x7e00788ff011e 0x124c5d586b91285 0x5ac1ba8c130f3e) (w 0x9c2578311069a 0x1a3c028891d1196 0x7c0e0825702ce 0x3c47f8455005a)))) (q (q (q (w 0x1914595402b912a 0xfdc20a88c50056 0x15c1c6838f0fca 0x12b4173868f0092) (w 0x59c013892915be 0x2474601825707da 0xd0c05b88e11196 0x3c47f84550622)) (q (w 0x2254016801f0382 0x19fc11a4033924a 0xcec0f4404b896a 0x1914081825e80a3) (w 0x40403b820080ab 0x2ae41f985ef012e 0x20ac0b78055118a 0x21e41c58327186e))) (q (q (w 0x286c2e48bd280ab 0x1541fb83830056 0x12402b87e500a2 0x1a3c256884905ce) (w 0x59c013808515be 0x12c4948c0304ae 0x232c48e89250066 0x115418883430a66)) (q (w 0xb40e0800f11fe 0x225405b88e10b0a 0xfc0474027803e 0x3c47f8585004e) (w 0x225405b88e10036 0x31743494027803e 0x35e449d81ff0736 0x70435886af0ede))))) (q (q (q (q (w 0x6640f7402b8a16 0x1b942fe85d904a6 0x453882290f22 0x3174150853b0d26) (w 0x70449d89e11bce 0x13844a140338a16 0x2c341cd8d750882 0xac4019873d0eda)) (q (w 0x5ac25a84af0056 0x70422a8311069a 0x16a45cd402b8a16 0x1b940cc851f03ba) (w 0x1a4c00082290f12 0x35e43be82b10542 0x1abc369876d0dfe 0x1d243a6827904ee))) (q (q (w 0x11345308b750ea2 0x9c485850b0056 0x1154465891d02d6 0x704016800f11fe) (w 0x6c04a8895003e 0x9e2ee82328037 0xae32284d30cf1 0xb12016c3590035)) (q (w 0x31422a8943102e 0x23fc465891d02ce 0x4fa016c02d001e 0x6c0168033854a) (w 0xb622d807a8037 0x3a201fc01b11e1 0x1740e6404983a2 0x18846348aee8097)))) (q (q (q (w 0x169419685650a3a 0x12c40e82df0cba 0x14617881a9113e 0x1443b989db15dd) (w 0x129416f8a7d11e6 0x114c478804b103a 0x37423881a9113e 0x44478405186c6)) (q (w 0x144c0e9803511ca 0x2074062889f0162 0x21445e74055817e 0x119402440578316) (w 0x190402b404980ba 0x144024814d13de 0x227c16f84a500aa 0x2072024c8f10352))) (q (q (w 0xd447280490096 0x227c232851300aa 0x12ec51a40498352 0x290a025c2f502ae) (w 0x18ba01ec03d1636 0x9aa028c0af015a 0xbc30b4055874e 0x13342f184170cf6)) (q (w 0x2c5424d84a1179e 0x18fc42f8b470b5e 0x126c2508bce80af 0x13242668bce80db) (w 0x9c41788be280ef 0x64203806080f3 0x7740f18b99037e 0x844346877105b6)))))))) (q (q (q (q (w 0x6742b180790626 0x9c40388cc30d4a 0x3e447582f104ae 0x279442a87c48033) (w 0x18409685d107b2 0x1c466186a50592 0x78c07c82f104e2 0x158c12b81dd037e)) (q (w 0x260c3544061833a 0xb6c0308017053a 0x158c45a82110d1a 0x23ac178825704e2) (w 0x27941ec40178032 0x2f7438285d112ae 0x169c5fc80170626 0x1c41648cc30032))) (q (q (w 0x22d4475827101f2 0x305a00bc2f104ae 0x234200cc50f0ad6 0x6a030c16714a2) (w 0xadc01f401b800e 0x1ee15b800e80f3 0x216472800711fd 0x23e0a283f10281)) (q (w 0x2d1a04ac00b1a09 0x26e1488185034a 0x2a32053c1a50199 0x171419f852d0362) (w 0x73c1af839d1436 0x4c42a5854903e6 0xf9421840ad8a1e 0x2ce00788fe8163)))) (w 0x2d6324847f1869 0x234a061c4a50cb9 0xc78352 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1823994134176776196),(3,2072663),(4,77078356138427324688670882),(6,127558852608163),(7,2064609),(8,76472970819332340091953300),(9,9335043392732535292066),(10,18777455051247683161416566340153802760),(11,316951037621249192403281551401),(12,1085494519158710445),(13,87),(14,5132014198391907857293818845200484),(15,138549740224599),(16,15237587135461690163238),(17,1139548160517578949),(19,9408924972660920139873),(20,13423386765),(21,140202430939295),(22,1860039978257031199),(23,105016045478050),(24,34154847907997603707797529),(25,1384500),(26,8412530502476195242009),(27,77078356093389130666623135),(28,945862058669541020986854334526),(30,70126220951337324852347017),(31,252),(33,1080989268317118505),(35,1071984270166999217),(36,454910846263697433),(37,38690312250155342844592159),(38,123160269267102),(40,137454121549979),(42,1148549861811667163),(43,9408979020804116979798),(44,10330573038178409807889),(47,1391668916484743209),(48,316946805790544185250068004889),(49,1396185707030372393),(50,92368641335345),(51,131952670801969),(52,4058747622506614882345),(53,122406432757876082136391684),(54,1139534415615606870),(55,89464347903039054343880721),(56,316943177721669130018877734953),(58,1387164214594281513),(59,1148541615004549206),(60,1245208),(61,15100739608),(62,12819210398),(64,1026919681556774933),(65,1148555357825917087),(66,1835104),(67,1148557009375322271),(68,93096623288784281955377193),(69,42207857236281117949029375338597318815),(71,7637807818416556556438),(72,56494340006370119309227486638080696326),(73,123159866572825),(74,1013429226996031635),(77,76473450461726244731166882),(79,9335178533160573698257),(80,9408979010350299783209),(81,572010483016966175),(82,9408970012505484394658),(83,9335137995816191983784),(84,1126024166287753365),(85,5152356033651433625926524126937256),(86,623994324130703677507900080296),(87,1728667),(88,8855513638850856059080),(89,2064480),(90,8523427207879213932722),(91,463918595274252313),(93,10330573038178678284305),(94,702645110525304853),(97,1139540463197847709),(99,7379152540328742166553),(102,1139543212245614760),(103,58492684761830381863098606585945554976),(105,4722938469162600865812),(106,122105677222675294936539177),(108,70126220951337324852347014),(112,76473782548157218990866613),(124,508962286787223593),(125,9408979020254427988142),(126,1400723392122191904),(130,1148557008704381135),(131,4827787959666039078896061309460488),(132,76473781926588441193521193),(133,38687913894178391631069209),(134,3568293477440407831831617144617607838245920800),(135,140203236565199),(136,8302034753246813479057),(137,9335137989765186732189),(139,8892375592454497632431),(144,316943179012909688331753037853),(148,2596405951323471146070956264726560),(149,262463237744544753136515039236),(150,911162558709727160407928733737),(152,8781695141208057561256),(153,89464237222577361335427080),(157,1148557008301678808),(158,86871082541081),(159,1474612),(161,13134568226422474448969),(168,139102852333772),(170,14093884491595690663998),(172,13023815695585320837125),(174,8892393620598513016977),(180,11806492721256757272593),(184,13577884572536724586544),(192,130857387729094),(195,572010482547023901),(196,127008962543780),(197,1013430876934627488),(198,1042379668811759011942982033425),(199,279807698175895001061283725344),(201,1720445434923434043),(207,163),(210,9335137995816192155848),(211,6247229766788497535056872976039942),(214,8781690636508851830944),(217,626467786025566774630070681732),(218,76775645027646455489872070),(222,316946806270231605255845838884),(228,9798992004),(234,130870942619022643610140713),(243,1878056574850080793),(245,5132024103121443053809331965591684),(246,9372031484513433788581),(250,10920981455021548027940),(254,860291444757594268),(256,102266259734690),(258,1144046262788145325),(259,13209201878897367883817),(260,8560329705973257404567),(266,1589824000681746461),(267,1638472),(270,8892375593003582464162),(271,130857387729022),(273,4722645739035448025113),(274,30225949719762040749342724),(275,10330573020586693566469),(285,9335137996364336988305),(286,316951037953331121976131436582),(291,5132024103121443053809331965591687),(301,16175112408),(306,1085469776657326242),(310,11806492737751914717201),(319,102266662445202),(322,8855450553817697746972),(325,4219246330294658315468693994274948),(327,1144046262788145343),(345,8892407117650882560162),(347,16979787800),(348,16979918888),(350,279807698175895001061283725343),(353,1144046262788087982),(360,76776087835077566113988807),(365,3481969),(370,16980410468),(380,16980426854),(382,1148522919883980959),(386,1253428),(387,197370928160878),(395,67),(401,14631461010),(415,112163609419908),(419,13208377720165357969481),(436,170431214927919),(459,2596462899286431431994423353262112),(476,8818584112557280452758),(487,15369699529),(488,1148557008100360354),(497,1139548160047816861),(510,72241878051680066580316293),(525,72845418376549429549342860),(539,1144046262788145326),(552,11806492721256891645981),(579,1013430876397346969),(587,77078356084381928794636447),(648,15436906723),(650,9335097462319832858797),(653,572017632325533727),(659,20669964317),(671,995343898308190228),(720,11806492730052984668201),(747,51509735027119074660946957828498800644),(749,13503584176538181550126),(767,187470289715229),(775,1139543212245450940),(816,436897545923739677),(817,6896281737547436925804364555321364),(838,3481897),(848,8560320698774472663204),(857,3449113),(859,3514649),(864,11342102552),(869,15503794329),(875,3449129),(878,3547433),(880,154487289995334),(889,3547445),(895,3547447),(905,15369773257),(946,3514721),(949,1080983771162443888),(951,3416421),(958,3481959),(966,1148548762434330850),(972,21269940117223320082491742647799644192),(973,316946806196354540473571155985),(978,981897982155882520),(984,29140279615517),(985,107598382910851808959569961),(1014,169880721227796),(1031,140203907670242),(1036,20804157471),(1052,1265544484197122068),(1064,9335065929974206136480),(1068,15053034108739421585474),(1070,1085494517078286505),(1076,140204712763580),(1078,38688873133881270865174548),(1089,9335178533160573698252),(1122,138553096519884),(1126,13208422760010325221414),(1128,12987016787981905764377),(1142,9224412494277410963602),(1178,169328817643545),(1181,3383607),(1183,396350855626096665),(1186,14093884496544566927422),(1190,1144046262788145329),(1192,20804255797),(1193,140204713017564),(1195,3383679),(1205,140204712886460),(1214,15503917257),(1218,3416405),(1219,38689205319405180285091869),(1227,1612349146651205673),(1229,140204713017532),(1230,1720445434923532382),(1236,2596462900193605457090606491222064),(1240,4722938467513333497888),(1241,262470492037476332793191841836),(1248,3416373),(1250,1144006670839177256),(1253,3246933230887956152340),(1254,1148557008703971487),(1255,119307279974472),(1256,2924885),(1261,3514709),(1264,3383655),(1266,14093889002891899527230),(1267,9335137999664684245200),(1269,1040430481714503832),(1272,170427859386399),(1274,911162558709727164257830248496),(1277,2531625),(1279,316944084415979791197355114504),(1287,3449161),(1289,11400542751697301381145),(1290,140204713033950),(1294,1139514621721690274),(1298,9408839372378203242655),(1301,9335097462319832735945),(1302,9335097462319832735908),(1304,1139514621251829917),(1306,2596462902913208890840510437507104),(1310,89464348029142593159110694),(1311,89464680070535919931039782),(1312,170432825565222),(1313,8560329705973257404550),(1315,1531277205525930013),(1318,9335137994716076212392),(1322,38687913894178391631069204),(1323,12544240884267293581337),(1334,1531279404817907785),(1342,1148557008301424797),(1346,169328347742233),(1350,71335183677961894102401192),(1357,10920981453922841731110),(1362,34155733495850322691825672),(1363,12138353934861957496840),(1368,9335097462319832473764),(1374,9335097462319832539309),(1378,572005534744707097),(1379,812122821762973238486863740936),(1384,140204713033918),(1391,576494840385421344),(1395,15053020599040051101762),(1398,127008962560166),(1402,900799093062967305),(1403,1148555359033999519),(1418,1139548160853319868),(1428,86871083065377),(1430,131951059410985),(1435,1148557008301441183),(1443,1139548160853319900),(1444,1441222258025955360),(1446,229254080528404),(1447,140204712902846),(1451,29058547750),(1460,11363649242107862130708),(1462,106390195064580722116984864),(1463,20804255763),(1465,140204712624237),(1471,9335178522162974015650),(1472,15385733114479583625284),(1479,106390195001530327132381216),(1480,10330573020586693566471),(1482,11806492721256891547673),(1484,111225898279994892218925097),(1487,1603340298196131876),(1500,1148557008569860269),(1504,257522057164172478927826354196),(1505,115457138711704185225207870),(1511,119860593524822),(1518,38690312196110496035110944),(1523,1139543212245352635),(1531,197366498344998),(1536,1878051628054192153),(1539,576487143132889119),(1550,106390194929467785225043999),(1552,129757876101316),(1553,130857387728993),(1562,1126026915805282482),(1564,1261061227883470868),(1569,72241878051680066580316294),(1572,13134550210374361751588),(1583,169328347856925),(1593,1148557009375060127),(1594,1148557008301318303),(1598,16175005897),(1601,576494841190826016),(1605,16175128792),(1606,15504023768),(1608,170432825565215),(1609,29059178549),(1629,3726638659792269549588),(1632,20804788277),(1641,71335183677961895713243333),(1642,1071984270166999079),(1645,1071984270166999175),(1647,1396172513494868009),(1648,170431215026217),(1654,1261056276255940628),(1658,31435797822528365793714184),(1659,1878041181351747609),(1666,1013429226996031622),(1667,2596405950114729802901514191421465),(1668,1842030525804879918),(1693,48382068645913),(1714,9335178522162302927010),(1720,1139548706112372898),(1722,1842008533156143110),(1727,8892344074404334141599),(1729,262463237744585288282276012038),(1730,9335183037310225391812),(1753,9408979020254293754028),(1766,15238406791145842393150),(1767,11474370266987869544486),(1769,623994323909329235074046558340),(1780,140204712779966),(1822,16175079625),(1823,486445391383273513),(1839,8892393620597372477615)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2566788 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xada068c0071039 0x31e17282b9018e 0x3a06bc00711dd 0x1c44a40df800e) (w 0x1c48540e5910e 0x4fa074c8e701cf 0xbac03840eb806a 0x2ca076c2730592)) (q (w 0x6c47940ef800e 0x290c1ce824681e3 0x3d628782c3086e 0xb6016875d1839) (w 0x3c207bc2a900f1 0x2d3c05940ff85e2 0x1344077883c8203 0xb9c17781010207))) (q (q (w 0x75207fc0ff010a 0x6fc6c1410184e2 0xb3451f80f916d2 0x95c18b82710592) (w 0xb3c142885081f3 0x2cb41854115858e 0x23ba08cc14d02fe 0x322c003811d8d02)) (q (w 0x1c208fc0f108da 0x2082091c27101f2 0x317c409412598be 0xb6c0b881250246) (w 0x1c2438589c10dae 0x5ec03283130e0e 0x48e138814d02fe 0x40416380f90039)))) (q (q (q (w 0x26743e286dd0de6 0x26a431a86410b2e 0x141c25683f7013e 0x7612b818b0a02) (w 0x206410808101a5 0x20403882cf01a1 0x95c138801d094a 0x47c06b81230572)) (q (w 0x323464582a701e2 0x11b418286330aa6 0x2062508150803b 0x40c03287b101a1) (w 0x27c283848702fe 0x3234645808107a2 0x4ec31f8105060a 0x1c1c08c408188da))) (q (q (w 0xa2404f89c10a0e 0x1dac0ce84a1022a 0x4ec04088931212 0x9c400e81050c7e) (w 0x11b46458c8d060a 0x3dc07f819f0166 0x32ea00ec079010a 0x17b407a40818192)) (q (w 0x62204fc56d021e 0x310c3c640d38d42 0x116c203802c81af 0x6cc2dd8022805b) (w 0xc31f82a703d6 0x323423780d7007e 0x3a407b850f0ada 0x9ec05a87a48047))))) (q (q (q (q (w 0x28746b2820110d2 0x18fc2f582ab157a 0x143c2b68c23021e 0x3dc01187ff1012) (w 0x3732011c19f003a 0x27d43cf87930dfe 0x95c34182f10ace 0x172401180f1003a)) (q (w 0x2f7425a88d281af 0x15b410483b9029a 0x35c46b883b0a1e 0xbc407b82570a36) (w 0x7401180f10d06 0x2f7206bc3eb0b92 0x5340b98065138a 0x3c434182f10772))) (q (q (w 0x172403c801d0046 0x15b41f5850f0412 0x221a032c0f71116 0x22140328833005a) (w 0x3c434180f701ae 0x2ac2016c01d0046 0x2cb404c828b0432 0x12d447740658486)) (q (w 0x211c1dc814d17ba 0xec00180650a36 0x15b457682091486 0x249444989090a1e) (w 0xfcc1f583e5005a 0xbc407b85c90bbe 0x7401180f10d06 0x3a2016c39d00f2)))) (q (q (q (w 0xb600e802d1846 0xa9c5468a4d0409 0x5442dd8c210782 0x1e401180f7007e) (w 0x308c2b6850f005a 0x2312016c01d01d2 0x3234073403b82a2 0x239c016807908de)) (q (w 0x1e4016846f191a 0x35e3658078805b 0x1f62073cc8d01d1 0x1c2446988ef031a) (w 0x1a0c5ee8313096a 0x5340458b2881eb 0x104145806501ea 0x6d44a680b10686))) (q (q (w 0x7ac6108abd0b5e 0x114c01f82b9067e 0x36401e800301ce 0xbc407b84dd01ae) (w 0xe9c03c802301e2 0x15b4287802d0742 0x740748c230b92 0x118406785da8047)) (q (w 0x1d41108885057a 0x27041638a310146 0x1d943848a0f0e0e 0xbbc0ab83130e1a) (w 0x32c03580d4805b 0x32ec03880150172 0x118418b8271033a 0x27944d9401585e2)))))) (q (q (q (q (q (w 0x3c4178815500c6 0x2e642d285a71336 0x24ec4ab879f173e 0xb1c16682c90ede) (w 0x33d436a86d30dba 0xc5c12b819d0266 0x8c2b0801d080e 0x561968014807b)) (q (w 0x482031c4611975 0xc1412b868504e2 0xfc01180f70572 0x18c4694065803a) (w 0x16943ca8b9880c7 0x20f2035c99b1702 0x1ac518802d139a 0x13c07880010f1e))) (q (q (w 0xf400a80b90196 0x1184068830500c6 0x1a1412b8065065a 0x234c47588ef080e) (w 0x14cc15c80430036 0x3dc0cf801d062e 0xfc64580230a26 0x1a0c00b83048003)) (q (w 0x1a3451e40158572 0x254409586fb002f 0xb60768071059a 0x13c30e8bc30121) (w 0x1dd43e2837b1892 0xc5c64987290e8a 0xcb42b2868305e2 0x1dd43d9403d833a)))) (q (q (q (w 0x90c30d8c930b4a 0x32c01e83f7005a 0x4fc13880630172 0x544778573054e) (w 0x234c4758565065a 0xae42298023062e 0xbc407b8001007e 0xfc003801d0d06)) (q (w 0x25ac2468a6c802b 0x1bcc4ed8075058e 0x142462487750ee6 0x8c0ce8565101e) (w 0x27340ab883c805b 0x1ac1638a310252 0x23bc3428257080e 0x7404080d1005a))) (q (q (w 0x540788453033e 0x3dc01f82b90aca 0x6c4698023065a 0x35c03c83050002) (w 0xbc40338ade8003 0x7601a8886802b 0x27404b821300fd 0x117c37080ba8047)) (q (w 0x237c47788290fc6 0xd615c801e805b 0xa942998007003d 0x44068401f827e) (w 0x124473401182b6 0x4021c8d3007b 0x7e4be801f0ada 0x14cc00f8035110d))))) (q (q (q (q (w 0x374a00fc13f054a 0xd628780ad07fa 0x43200fc01f0c65 0x64c3378b95049a) (w 0x1abc35b89570e1a 0x13e0b382f1062e 0x4fc15280a70165 0x15b428780d280c7)) (q (w 0x29416880aa80cb 0x1940d78293186a 0x3401a83a10646 0x143c1528c430016) (w 0xa5432e40358ada 0x19e51685bb0942 0x19642f6864102a1 0x1934476406b8026))) (q (q (w 0xa4c14a806b0936 0x19c19f81891842 0x2c0018035157a 0x15b4006850f1886) (w 0x4f400a400b854a 0x8c61a80af028e 0x425284fb0c9a 0x27fc2b388d2801b)) (q (w 0x2bd4596802d020e 0x52011c07f0132 0x534178802302fa 0x308400681ac802b) (w 0x1cc19f827d002a 0x11c10f84530392 0xd0c0338abd0572 0x152c11c81b9046e)))) (q (q (q (w 0x34141f483e10262 0x2b40c0850f19b6 0x406e84710016 0x4fc2b682a5003e) (w 0x234c3cd87d8801b 0x9404c800711de 0x6242d283270052 0xf8400681b10a5a)) (q (w 0x11c15c8d050472 0x60466d81310a96 0x4fc152800b015a 0x11c42b6850f08a6) (w 0x18c00f800101ba 0x342348084801b 0xa94443400d803e 0x2cc00388d30092))) (q (q (w 0x7c234813f0002 0x36006808501d2 0x221c23480a70085 0x2cc003800111ca) (w 0x5600f813f054a 0xf4340800b043d 0x11a4469888711de 0x5400f800111ca)) (q (w 0x3bc09f800d054a 0x7c04980008017 0x361b1800b09ba 0x2c09f801d0001) (w 0x3842f08d70802b 0x143c611819f0032 0x23bc2b982a5002a 0xfc005813f000e))))))) (q (q (q (q (q (q (w 0x2e446ba80e28033 0xb9c5a74023862e 0x64c4d94025895a 0x554129824b0c02) (w 0x2db45c784ef1692 0x1c1c18b816705e2 0x52014c7bd0ebe 0x10f2016c57b0ada)) (q (w 0x2e441138b8f044a 0x24ec359876516de 0x2d2438287090e1a 0x54443851304ae) (w 0xa44c282f102ce 0xfc00388eb0d0a 0x114c0058019001a 0x2d2014c001003e))) (q (q (w 0x4c100803b04f6 0x2af4515810f0bd6 0xa42878c2301e2 0xb446982a5002a) (w 0x2c09f803f000e 0x2b9a006c19f001a 0x13c5ee84b90046 0x17240b382f104ae)) (q (w 0x5444384931846 0x418b800711d6 0x19fc006801f08a6 0x4e019800b0032) (w 0x17ac611804d1105 0x18fc1e88d65139a 0x123401f801301e2 0x642fb819f001a)))) (q (q (q (w 0x2e09f800b09ba 0xea006c2810555 0xb3c43480d1093e 0xf44173810b058e) (w 0x2c1388001169e 0x11f401d4013833e 0x5631f88690cb2 0x54518898701a1)) (q (w 0x17ac2f48013095a 0x40b3819f0016 0x36cc26a807c8027 0xb9c08582c7002a) (w 0x4c6118ad1142a 0x2c13881670d0a 0x3c422985f70002 0x8741c0885c8027))) (q (q (w 0x14fc31f896b16fe 0x9c155821702ce 0x114c00988ef0ae6 0x3741408007018a) (w 0x3c40cf800b0002 0x85c23488e48027 0x4e0098019800e 0x30e200fc271053d)) (q (w 0x2c06286fd0d6e 0x4c00c8cc10002 0x88a009c4530016 0x33040054019859e) (w 0x239c0f380128047 0x9e000800b000e 0x20f2011c0230dee 0x1b4358803719da))))) (q (q (q (q (w 0x11c40628105004e 0xd8c229802301e2 0x2c003885f0026 0x1da011c00101ba) (w 0x217c4a983d10b76 0xaec04a827e804f 0x2d1c32c8c35036a 0xfbc0a886410906)) (q (w 0x15b428784f7035a 0x4c1b18471004e 0x2c14080070046 0x20f2014c00101ba) (w 0xa3c0a5893b1922 0x11466d80410dd2 0x6d41638d05126a 0x19045a380510cb2))) (q (q (w 0x3c42b6850f02a2 0x4c1b18471004e 0x2c14080070046 0xa6014800101ba) (w 0xb61f58cd5003d 0xb457681b9003d 0xb1c49a86e91276 0x2c2b6850f0cb2)) (q (w 0x27ac2a5401f8002 0x7c32182010bda 0x143c28a885f0052 0xa0400380230ada) (w 0x7e00080dd0016 0xbc434087bd0071 0x79419388ef169a 0x2a3461086550136)))) (q (q (q (w 0x3c400f85bb00ca 0x217c2298515004e 0x1c062856d0a1e 0x374238800b0502) (w 0x8c00983630002 0x143c6698c20803f 0x79404f40298ada 0x24ec0168aed0a92)) (q (w 0x143c0ca8a850dd2 0x400582810ada 0xafc047883c805b 0x1bfc61a8c9104fe) (w 0xc3a2832301b6 0xc9c19f843f000a 0x1934028802d0312 0x1b408280f10052))) (q (q (w 0x126c25084fb034a 0x11c4062801f091a 0x3740058281000e 0x4c1b184530002) (w 0xea001c0230a1e 0xaaa002c49f094e 0x406e86330af6 0xfc001800b0502)) (q (w 0x18cc23488d28003 0x37c46940038036 0xada001c0030b22 0x2952005c00f0552) (w 0x6f2009c27105e2 0x7e12985a90342 0x7d2011cdcf1481 0x132402a40298382)))))) (q (q (q (q (q (w 0x68c5e0402d8002 0xa5c09f4035866e 0xe614082e2806f 0x4fa01fc1af027d) (w 0xb7c09f4041852a 0x11650e813e8087 0x4fa023c497027d 0xa040fe40098012)) (q (w 0x7600e813e8093 0x2b1a008c011027d 0x361458a404d954e 0x274452b404f8afe) (w 0x19642d2848d0286 0x5642eb40518cae 0x71412589b080ab 0x2dbc0c985d680c7))) (q (q (w 0xd467b86f70f7a 0x22d447580c5065a 0x8c0e2850b04e2 0x172c2ad801f05e2) (w 0x276c1a38662803f 0x24d437486f113c2 0x187431b8659058e 0x8e23280c50c6a)) (q (w 0x26145b781a70885 0x7040e386ff0de6 0x251411e87c50f7a 0x6440e84a50046) (w 0x23ac00f80c508ca 0x172c2ad8271116a 0x6647288f105e2 0x304029832b0099)))) (q (q (q (w 0x2dbc0c985d71366 0x9c42ad893b12ae 0x101c1cb84b10972 0x2162011c5cb08ce) (w 0xc3c46886051a12 0x8c382875d0f26 0x63c1cb82530972 0x156c0b3846700c6)) (q (w 0x9c420382f10b96 0x136003883c8047 0x338426680fd0029 0x23bc47482570142) (w 0x1c029c2ef0002 0xc15c800d0022 0x265a008c04d05ca 0xbe4031c1c117ee))) (q (q (w 0x172410d803704de 0x11450a82e71336 0x31d42688af7144a 0xae4172800d0022) (w 0x18fc0018001033e 0x1ec1b18713001e 0x464ed843e801f 0x23c201bc83901c5)) (q (w 0xb1c167881d0186 0x17c2d2807500cb 0x2cdc41e40679c7e 0x29044f882e711e6) (w 0x317c374893b19be 0x447481c104e2 0x23a4033888680d7 0x37400588e70002))))) (q (q (q (q (w 0x1df4466400b860a 0x172c34086fb047a 0x2072033c2f11482 0x23cc01384a500d6) (w 0x96c477855d00ce 0x447488870382 0x1c6236830511e2 0x1ce0e082f10479)) (q (w 0x2e15480710015 0x195c00280831461 0x1c12038c63f0caa 0x2394341826d0042) (w 0xaa444381c10016 0xc12010c00111d2 0x1f640bc881d030e 0x239425d82fb0042))) (q (q (w 0x70460340218016 0x447482570d0a 0xaa4443800b11ca 0xbbc084407591de) (w 0x53403a407991ce 0x234c4e78c7c80eb 0x18cc2bf807880f7 0x221c00088e9060a)) (q (w 0x3cc478863f0552 0x8601088f300ea 0xf3c2a9806f11a5 0x1c2447386d70c66) (w 0x9c412a81690242 0x447481c1059e 0x16c67a88e680df 0x18cc03d85530afe)))) (q (q (q (w 0xb3c037868511de 0x2c472830501e6 0x1f6412a816d103a 0x20f4154888702e6) (w 0x273c1e740218042 0x2d5c3cf405b91a6 0x1a4473805b025a 0x23a40e0800b11ca)) (q (w 0x23bc12b82710002 0x1832034c2a9110e 0x168420382c716e6 0x239c16d870500b6) (w 0x337c08486fb1276 0x1a42e48ad105ce 0x447488ef04ae 0xaa4443800b11ca))) (q (q (w 0x185202dc8f30c7e 0x2952017cad1005e 0x85406484eb004a 0x1794518881d02c2) (w 0x18cc2468453005e 0x15fc06685af058e 0x1a631f885f162a 0x1a4473805f0111)) (q (w 0x23a4479863f00b6 0x221c00588e50002 0x2f3a02dc2710552 0x46c41e82430836) (w 0x28c18683e3093e 0x291c1638651103a 0x18cc229846f0c1e 0x81c473857f019a)))))))) (q (q (q (q (q (q (w 0x1df4382826d0fb2 0x24ec47789850d1a 0x290403386f70df6 0x23a40e0805b05e2) (w 0x221c00588e50002 0x2072010c2a90042 0x17941388a310cc2 0x2c54319802f08a6)) (q (w 0x23bc42f857f0b5e 0x1a0c479863f0d0a 0xbe00588e50042 0x22418480170ddd) (w 0xbc47381c10212 0x8434188f30c7e 0x2c472800111d2 0x5e47882a9110e))) (q (q (w 0x154c2af89cf0c65 0x221c00088e9002e 0x11200bc3050552 0x10bc08840219cbe) (w 0x1660628058805f 0x2a02dc2f108a1 0x2cdc479400b800e 0x34202fc2e705e2)) (q (w 0x155c31f8a7d00a2 0x7e340801e80a3 0x24d42468a131039 0x31d416383d11462) (w 0x23cc41e805109a2 0x23bc3fd801f1a76 0x67c00082f90552 0x132c5e7401f800e)))) (q (q (q (w 0x5dc017823b1afe 0x16415687d904ca 0x1ac41b48b6f0bae 0x23ac18b8cf70dee) (w 0x20f4285803510be 0xcb44e581a11a76 0xbe062855704e2 0x129421f85ff1039)) (q (w 0x20f402f802f091a 0x1c19680c51a76 0x7c154858d056e 0x9c4172800105f2) (w 0x1194360401f8066 0x7e00f8007800e 0xf400080b705f1 0x2c00f80e5056e))) (q (q (w 0x255c46689448017 0x1c1a017c5cb13c2 0x10c18780d11802 0xbc40b38463058e) (w 0xbc36940358d06 0xa6178855d0052 0x12b42f3808d07e9 0x544026837f0706)) (q (w 0xcec02583cf146a 0x123431a86410402 0x33458a8be7009e 0xfc01488ef0c1e) (w 0x417c885f032a 0x5c15b816708c6 0xa60e9868305e2 0x15fc29686250cad))))) (q (q (q (q (w 0x123401a402f8b5e 0x7600e802f019a 0x8201ec1d30019 0x15fc066806d082e) (w 0xbe42f85af005e 0xfe0058e3d11a5 0x74c00b803d005e 0x1cc18388cc805f)) (q (w 0x23bc2ae85cb0d02 0x234a025c00111d2 0x1362bf858b0016 0x7b44f38be70565) (w 0xf401784170042 0xfc2d780cd00da 0x13400b885f0cbe 0xfa010c00103a6))) (q (q (w 0x8601088f300ae 0x1adc02c815d0fb1 0x1c03289350de2 0xc00f85af0066) (w 0x1fec026802101ca 0x31c0754007802e 0x1c472857f0b16 0x7e00b87fb03a6)) (q (w 0x23ca010c0170079 0x18cc238801d0012 0x5c3fd80eb10be 0x840e9800711ca) (w 0xd4014401d803e 0x123442f800911e6 0x5c3fd80eb019a 0x7040e9800711ca)))) (q (q (q (w 0x7400088e90042 0x24020860e8013 0x1fec01080eb003a 0x2600388e5002e) (w 0x21c479868300b5 0x24ec3838819107a 0x1c47286e91382 0x80408b8470803b)) (q (w 0x16dc3198265179e 0x197432086430b6a 0x1c00b885f0cb2 0x7e00480e50b1a) (w 0x2f3c0438ac511e5 0x20f440e84a7093e 0x118c0b38d3b059e 0x1c47280170ff6))) (q (q (w 0x39401982c7003e 0x1fb449a40218012 0x240728033018a 0x239400b87fb08c6) (w 0xa62468021000e 0x59c34182f110d9 0x2f3a017c0bf08c6 0x16d441e801d09a6)) (q (w 0xf441388d3b126a 0xbc479803312a6 0x118c00480e510be 0x1c47280170ff6) (w 0x23ca004c0290042 0x20f442f811318e6 0x2440e80431a76 0x1fec2318029003e)))))) (q (q (q (q (q (w 0x7600388e5002e 0x31400e86830025 0x7c004881d0086 0x1fec0b380210052) (w 0x1e00388e5002e 0x14a004c71311a5 0x1344473883d02a6 0x1fec42f83d1004e)) (q (w 0x70402588f3002e 0x394003800111d2 0x36cc01880088027 0xb9c477825700fa) (w 0x19d42f780451bd2 0x23cc31f84a100ee 0x447481c10096 0x1ac42f806d000e))) (q (q (w 0x1fec00984a5103a 0x3a004c0e5002e 0x18c469826f0152 0x11c47385110016) (w 0x19d417385c90012 0x1dc40e8de900d6 0x4c25084a500da 0x18fc00b885f005a)) (q (w 0x23a40e0804b11e6 0x2607280070002 0x3ac04489fb1535 0x23bc00b87fb11ce) (w 0x70402588f30c7e 0x394003800111d2 0x2a92007c00911ca 0x101c02e8d07004a)))) (q (q (q (w 0x3600b800c8027 0x1a1412b84670025 0xcec02085308027 0xac01d80150b76) (w 0x762c28de9169e 0xbfc17e80451771 0x301c41e401d803a 0x3400988d3003a)) (q (w 0x23943428167001e 0x70402588f30012 0x217c072855d04ae 0x5c3fd800111d2) (w 0x24fa004c00711de 0x23940b3863308a6 0x1fec01983630006 0x360048591002e))) (q (q (w 0x2d3c00a82c7006d 0x59c00682e71bd2 0x239422980c504e2 0x164400186330066) (w 0x2400b87fb06c6 0x1e642d28070801b 0x101c34281670072 0x217c57b88e508ce)) (q (w 0x234c2ad80170ff6 0x7cc47788e9001a 0x18fc33b85c903f6 0x54256800101f6) (w 0x3e6f48007169e 0xb9c00782ef1079 0x2394013800a8027 0x9c4641801d8d0a))))) (q (q (q (q (w 0x5401c82c7000a 0x37a45a781f303f6 0x1c477800101f6 0x54c009800d11a6) (w 0x7e00b87fb107a 0x12464180050039 0x1c4778015058e 0x54c009800d11a6)) (q (w 0x1f400b87fb107a 0x13b2002c271003e 0x239423384070d0a 0x23bc2568005099a) (w 0x54c00688d3000e 0x254437e8765107a 0x1600b87fb0026 0x239425285271039))) (q (q (w 0x141e8848d11a2 0x1bdc37e89c10eca 0x1c477885f12a2 0x1fec009800d11a6) (w 0x443784005802e 0x14c42328935064e 0x16f40d580bd00ca 0x1fec00584a50b0e)) (q (w 0x344698009002e 0xbfc5bf848d05fa 0x18fc002800f10be 0x2dbc1b480548017) (w 0x1843b482c90dfe 0x119c342816711a2 0x9c4246800b11ca 0xbfc17e8b7f0406)))) (q (q (q (w 0x22d44758005001e 0x1fec00088e910be 0x18fc00388ef002e 0xcc009800d11a6) (w 0xcc00440058012 0x23cc003811c8017 0x59c562400d800a 0x5c3fd800311ca)) (q (w 0x1fec00188e508c6 0x14479800b002e 0x8c3fd40038012 0x22d400088e9002e) (w 0x23bc00288f311d6 0xc005800d000e 0x2c00288f30032 0xc00680170ff6))) (q (w 0x1c477800111d2 0x1b11e2 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h11 h27 h32 h41 h42 h58 h59 h62 h92 h107 h122 h123 h124 h128
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2566788 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3933,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 (R Z1075 u69 69) 85),Z2023,Z2869⟩,⟨⟨Z300,Z4020,Z300,Z300⟩,Z1288,(R u101 Z2311 101),(R u32 Z3273 32)⟩,⟨⟨Z647,Z4140,Z647,Z647⟩,(R (R Z1600 u91 91) u96 96),(R Z2484 u128 128),Z3602⟩,⟨(R Z828 u96 96),Z1849,Z2685,Z3792⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3953,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1129,Z2050,(R u57 Z2927 57)⟩,⟨⟨Z406,Z4041,Z406,Z406⟩,(R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59),Z2369,Z3341⟩,⟨⟨Z720,Z4160,Z720,Z720⟩,(R u101 (R u65 Z1698 65) 101),(R Z2565 u58 58),Z3653⟩,⟨Z901,(R u101 Z1891 101),(R u101 (R u85 Z2745 85) 101),Z3833⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3973,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1171 85),(R (R u42 (R Z2140 u41 41) 42) u58 58),(R u121 Z3137 121)⟩,⟨⟨Z473,Z4089,Z473,Z473⟩,(R u85 Z1487 85),Z2399,Z3449⟩,⟨Z771,(R Z1763 u106 106),(R Z2620 u59 59),Z3712⟩,⟨(R u27 Z945 27),(R u101 Z1936 101),Z2799,Z3884⟩⟩,⟨⟨⟨Z163,Z3999,Z163,Z163⟩,Z1218,(R u42 Z2234 42),Z3219⟩,⟨⟨(R Z587 u11 11),(R Z4112 u62 62),(R Z587 u11 11),(R Z587 u11 11)⟩,Z1546,Z2439,Z3521⟩,⟨(R u32 Z793 32),(R Z1817 u107 107),Z2659,Z3760⟩,⟨(R Z1014 u28 28),(R u101 Z1985 101),Z2839,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3938 u62 62),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1081 21),Z2030,Z2882⟩,⟨⟨Z335,Z4025,Z335,Z335⟩,(R (R Z1310 u28 28) u58 58),(R u101 Z2320 101),Z3317⟩,⟨⟨Z671,Z4144,Z671,Z671⟩,(R u32 Z1615 32),Z2488,Z3616⟩,⟨(R u21 (R u1 Z847 1) 21),Z1866,Z2689,Z3817⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3957,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1140 21),Z2054,(R u121 Z2941 121)⟩,⟨⟨(R u65 Z441 65),Z4045,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u124 (R u92 Z1440 92) 124),(R Z2376 u106 106),Z3408⟩,⟨⟨(R Z747 u11 11),(R Z4167 u62 62),(R Z747 u11 11),(R Z747 u11 11)⟩,(R u42 Z1723 42),Z2580,Z3660⟩,⟨Z908,(R u101 Z1898 101),Z2766,Z3854⟩⟩,⟨⟨⟨Z141,(R Z3979 u62 62),Z141,Z141⟩,Z1189,(R (R Z2191 u41 41) u59 59),(R u121 Z3150 121)⟩,⟨⟨(R u42 Z478 42),Z4096,(R u42 Z478 42),(R u42 Z478 42)⟩,(R u32 Z1501 32),Z2411,Z3469⟩,⟨Z775,Z1773,(R Z2641 u123 123),Z3718⟩,⟨Z959,(R u101 Z1941 101),Z2806,Z3895⟩⟩,⟨⟨⟨Z176,Z4003,Z176,Z176⟩,Z1227,(R u124 Z2266 124),(R Z3232 u59 59)⟩,⟨⟨(R Z591 u28 28),(R Z4126 u107 107),(R Z591 u28 28),(R Z591 u28 28)⟩,(R u32 (R u27 Z1554 27) 32),Z2457,Z3563⟩,⟨(R u32 Z797 32),Z1825,(R Z2672 u60 60),Z3764⟩,⟨(R u92 Z1026 92),(R u101 Z1995 101),Z2849,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3942,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1104 85),Z2042,Z2897⟩,⟨⟨Z360,Z4029,Z360,Z360⟩,(R u92 Z1315 92),(R u42 Z2336 42),Z3325⟩,⟨⟨Z687,Z4149,Z687,Z687⟩,(R u32 Z1630 32),Z2537,Z3620⟩,⟨(R u85 (R u65 Z873 65) 85),Z1870,(R u124 Z2693 124),Z3825⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3962,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1156 85),Z2058,(R u124 (R u92 Z3098 92) 124)⟩,⟨⟨Z459,Z4079,Z459,Z459⟩,(R u21 Z1452 21),Z2385,Z3433⟩,⟨Z760,Z1728,(R Z2593 u122 122),Z3666⟩,⟨Z929,(R u37 Z1907 37),Z2791,Z3869⟩⟩,⟨⟨⟨Z155,Z3983,Z155,Z155⟩,Z1195,(R (R (R Z2196 u11 11) u41 41) u59 59),Z3194⟩,⟨⟨Z496,Z4102,Z496,Z496⟩,(R u32 Z1514 32),Z2418,Z3505⟩,⟨Z781,Z1787,(R Z2646 u123 123),Z3724⟩,⟨(R Z983 u91 91),(R u37 Z1960 37),Z2814,Z3900⟩⟩,⟨⟨⟨Z186,Z4008,Z186,Z186⟩,(R u57 (R u27 Z1239 27) 57),(R (R Z2271 u106 106) u107 107),(R Z3237 u59 59)⟩,⟨⟨(R u92 Z601 92),(R (R Z4131 u62 62) u107 107),(R u92 Z601 92),(R u92 Z601 92)⟩,(R u32 (R u27 Z1560 27) 32),Z2462,Z3569⟩,⟨Z807,Z1839,Z2677,Z3780⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1999 101),Z2855,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3948,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1108 85),Z2046,(R Z2910 u128 128)⟩,⟨⟨Z402,Z4036,Z402,Z402⟩,(R u27 Z1352 27),(R Z2353 u62 62),Z3333⟩,⟨⟨Z713,Z4154,Z713,Z713⟩,(R u37 (R u1 Z1666 1) 37),Z2557,Z3641⟩,⟨Z896,(R u37 Z1882 37),(R u37 (R u21 Z2719 21) 37),Z3829⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3968,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1167 85),(R u42 Z2132 42),(R u57 Z3118 57)⟩,⟨⟨(R u42 Z469 42),Z4085,(R u42 Z469 42),(R u42 Z469 42)⟩,(R u85 Z1475 85),Z2390,Z3439⟩,⟨Z765,Z1735,(R Z2615 u59 59),Z3692⟩,⟨Z936,(R u37 Z1913 37),Z2795,Z3880⟩⟩,⟨⟨⟨Z159,Z3993,Z159,Z159⟩,Z1201,(R u42 Z2227 42),(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z543,Z4107,Z543,Z543⟩,Z1536,(R Z2430 u107 107),Z3512⟩,⟨Z788,Z1798,Z2651,Z3752⟩,⟨Z995,(R u37 Z1970 37),Z2830,(R Z3908 u107 107)⟩⟩,⟨⟨⟨Z288,(R Z4014 u62 62),Z288,Z288⟩,(R u57 (R u27 Z1251 27) 57),(R u37 Z2285 37),(R (R Z3260 u123 123) u128 128)⟩,⟨⟨Z619,Z4135,Z619,Z619⟩,(R u27 Z1571 27),Z2472,Z3575⟩,⟨Z814,Z1843,(R u124 Z2681 124),Z3786⟩,⟨(R u85 Z1064 85),Z2016,Z2861,Z3928⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3934,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1076,Z2024,Z2878⟩,⟨⟨(R Z323 u5 5),Z4021,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1293,(R u101 Z2313 101),(R u32 Z3274 32)⟩,⟨⟨Z648,Z4141,Z648,Z648⟩,(R (R Z1601 u91 91) u96 96),(R Z2485 u128 128),Z3613⟩,⟨Z830,Z1855,Z2686,Z3794⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3954,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1130 21),Z2051,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59)⟩,⟨⟨(R u1 Z411 1),Z4042,(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R u27 (R Z1367 u11 11) 27) u59 59),Z2370,Z3351⟩,⟨⟨Z722,Z4161,Z722,Z722⟩,(R u101 (R u65 Z1703 65) 101),(R Z2566 u58 58),Z3654⟩,⟨Z903,(R u101 Z1892 101),(R u101 (R u85 Z2746 85) 101),Z3835⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3974,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1182,(R (R u42 (R Z2141 u41 41) 42) u58 58),(R u121 Z3138 121)⟩,⟨⟨(R u42 Z474 42),Z4090,(R u42 Z474 42),(R u42 Z474 42)⟩,(R u85 Z1490 85),Z2400,Z3460⟩,⟨Z772,Z1765,Z2630,Z3713⟩,⟨Z946,(R u101 Z1937 101),Z2802,Z3885⟩⟩,⟨⟨⟨Z164,Z4000,Z164,Z164⟩,Z1220,(R u42 Z2236 42),Z3225⟩,⟨⟨(R (R Z588 u11 11) u28 28),Z4113,(R (R Z588 u11 11) u28 28),(R (R Z588 u11 11) u28 28)⟩,(R Z1547 u96 96),Z2444,Z3522⟩,⟨(R u32 Z794 32),Z1818,Z2660,Z3761⟩,⟨(R Z1015 u28 28),(R u101 Z1986 101),Z2840,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3939,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1083 21),Z2031,Z2884⟩,⟨⟨Z343,Z4026,Z343,Z343⟩,(R (R Z1311 u28 28) u58 58),Z2325,Z3318⟩,⟨⟨Z678,(R Z4146 u62 62),Z678,Z678⟩,(R u32 (R Z1627 u28 28) 32),(R u57 Z2490 57),Z3617⟩,⟨(R u21 (R u1 Z849 1) 21),Z1867,(R u124 Z2690 124),Z3821⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3959 u62 62),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1142 21),Z2055,(R u121 Z2942 121)⟩,⟨⟨(R u65 Z443 65),Z4046,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R u92 (R Z1441 u91 91) 92) u96 96),(R Z2377 u106 106),Z3410⟩,⟨(R Z749 u11 11),Z1725,(R Z2588 u122 122),Z3661⟩,⟨Z922,(R u101 (R Z1904 u69 69) 101),(R Z2777 u62 62),Z3861⟩⟩,⟨⟨⟨Z149,Z3980,Z149,Z149⟩,(R u32 Z1191 32),(R (R Z2192 u11 11) u41 41),Z3155⟩,⟨⟨(R u42 Z479 42),(R Z4099 u62 62),(R u42 Z479 42),(R u42 Z479 42)⟩,(R u32 Z1503 32),Z2412,Z3488⟩,⟨Z776,Z1774,(R Z2642 u123 123),Z3719⟩,⟨Z969,Z1957,Z2811,Z3896⟩⟩,⟨⟨⟨Z180,Z4004,Z180,Z180⟩,(R Z1229 u96 96),Z2267,(R Z3233 u59 59)⟩,⟨⟨(R u92 Z594 92),(R Z4127 u107 107),(R u92 Z594 92),(R u92 Z594 92)⟩,(R u32 Z1557 32),Z2458,Z3564⟩,⟨Z799,Z1828,Z2674,Z3774⟩,⟨(R u92 Z1033 92),(R u101 Z1996 101),Z2850,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3943,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1105 85),Z2043,(R Z2906 u128 128)⟩,⟨⟨Z396,Z4030,Z396,Z396⟩,(R u92 Z1316 92),(R u42 Z2340 42),Z3327⟩,⟨⟨Z703,Z4150,Z703,Z703⟩,(R u32 (R Z1631 u28 28) 32),Z2541,Z3632⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1874 37),Z2696,Z3826⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3963,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1157 85),Z2060,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩,⟨⟨Z460,Z4080,Z460,Z460⟩,(R u21 Z1455 21),Z2387,Z3434⟩,⟨Z761,(R u42 Z1729 42),Z2594,Z3668⟩,⟨Z930,(R u37 Z1908 37),Z2792,Z3871⟩⟩,⟨⟨⟨Z156,Z3984,Z156,Z156⟩,(R u32 Z1197 32),Z2223,Z3204⟩,⟨⟨(R Z509 u106 106),(R Z4104 u107 107),(R Z509 u106 106),(R Z509 u106 106)⟩,(R Z1525 u62 62),Z2424,Z3508⟩,⟨(R u32 Z783 32),Z1788,Z2647,Z3742⟩,⟨Z989,(R u37 Z1961 37),Z2815,Z3901⟩⟩,⟨⟨⟨Z191,Z4009,Z191,Z191⟩,(R u57 Z1242 57),Z2276,Z3257⟩,⟨⟨(R u92 Z610 92),(R Z4132 u107 107),(R u92 Z610 92),(R u92 Z610 92)⟩,(R u32 Z1562 32),Z2463,Z3570⟩,⟨Z808,Z1840,(R u124 Z2678 124),Z3782⟩,⟨(R u85 Z1060 85),(R u101 Z2000 101),Z2856,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3949,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1109 85),Z2047,(R Z2911 u128 128)⟩,⟨⟨Z403,Z4037,Z403,Z403⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),Z2358,Z3335⟩,⟨⟨Z717,Z4155,Z717,Z717⟩,(R u37 (R u1 Z1672 1) 37),Z2560,Z3645⟩,⟨Z897,(R u37 (R Z1888 u5 5) 37),(R u37 (R u21 Z2720 21) 37),Z3830⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3969,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1168 85),(R u42 Z2135 42),(R u57 Z3124 57)⟩,⟨⟨Z470,Z4086,Z470,Z470⟩,(R u85 Z1478 85),Z2392,Z3441⟩,⟨Z766,Z1750,(R Z2616 u59 59),Z3696⟩,⟨(R u27 Z941 27),(R u101 Z1932 101),Z2796,Z3881⟩⟩,⟨⟨⟨Z160,Z3994,Z160,Z160⟩,(R u32 Z1202 32),Z2228,(R Z3209 u122 122)⟩,⟨⟨(R (R Z562 u91 91) u107 107),Z4108,(R (R Z562 u91 91) u107 107),(R (R Z562 u91 91) u107 107)⟩,Z1543,(R Z2434 u107 107),Z3514⟩,⟨(R u32 Z789 32),Z1801,Z2653,Z3756⟩,⟨Z999,(R u37 Z1971 37),Z2832,Z3909⟩⟩,⟨⟨⟨Z293,Z4015,Z293,Z293⟩,(R u121 Z1268 121),(R u37 Z2291 37),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R Z642 u5 5),Z4136,(R Z642 u5 5),(R Z642 u5 5)⟩,(R u27 Z1572 27),Z2474,Z3577⟩,⟨Z816,Z1844,(R u124 Z2682 124),Z3787⟩,⟨(R u85 Z1066 85),Z2017,Z2862,(R Z3930 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3935,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1077 21),Z2025,Z2880⟩,⟨⟨Z331,Z4022,Z331,Z331⟩,Z1296,(R u101 Z2316 101),(R u32 Z3284 32)⟩,⟨⟨Z651,Z4142,Z651,Z651⟩,(R u32 Z1608 32),(R Z2486 u128 128),Z3614⟩,⟨(R u21 (R u1 Z836 1) 21),Z1862,(R u124 Z2687 124),Z3810⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3955,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1131 21),Z2052,(R u121 Z2939 121)⟩,⟨⟨(R (R Z429 u11 11) u41 41),Z4043,(R (R Z429 u11 11) u41 41),(R (R Z429 u11 11) u41 41)⟩,(R u124 (R u92 Z1435 92) 124),Z2371,Z3357⟩,⟨⟨Z723,(R Z4163 u62 62),Z723,Z723⟩,(R u101 (R u65 Z1704 65) 101),(R Z2567 u58 58),Z3656⟩,⟨Z904,(R u101 Z1894 101),Z2753,Z3840⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3975,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u32 Z1187 32),(R (R u42 (R Z2142 u41 41) 42) u58 58),(R u121 Z3143 121)⟩,⟨⟨(R u42 Z475 42),Z4092,(R u42 Z475 42),(R u42 Z475 42)⟩,Z1496,Z2401,Z3463⟩,⟨Z773,Z1770,Z2636,Z3715⟩,⟨(R u27 Z954 27),(R u101 Z1938 101),Z2803,Z3886⟩⟩,⟨⟨⟨Z173,Z4001,Z173,Z173⟩,Z1221,(R u42 Z2238 42),Z3227⟩,⟨⟨(R (R Z589 u11 11) u28 28),(R Z4124 u107 107),(R (R Z589 u11 11) u28 28),(R (R Z589 u11 11) u28 28)⟩,(R Z1548 u96 96),Z2450,Z3524⟩,⟨Z795,Z1819,Z2663,Z3762⟩,⟨(R u92 Z1017 92),(R u101 Z1987 101),Z2841,(R Z3916 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3940,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1085 21),Z2034,Z2885⟩,⟨⟨Z346,Z4027,Z346,Z346⟩,(R (R Z1312 u28 28) u58 58),Z2329,Z3321⟩,⟨⟨Z681,Z4147,Z681,Z681⟩,(R u32 (R Z1628 u28 28) 32),Z2511,Z3618⟩,⟨(R u85 (R u65 Z862 65) 85),Z1868,(R u124 Z2691 124),Z3823⟩⟩,⟨⟨⟨Z87,Z3960,Z87,Z87⟩,(R u21 Z1144 21),Z2056,(R u121 Z2943 121)⟩,⟨⟨(R u65 Z449 65),(R Z4048 u62 62),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1447,Z2382,Z3418⟩,⟨Z754,(R u42 Z1726 42),(R Z2589 u122 122),Z3663⟩,⟨Z925,Z1905,(R Z2778 u62 62),Z3866⟩⟩,⟨⟨⟨Z150,Z3981,Z150,Z150⟩,(R u32 Z1193 32),(R (R (R Z2193 u11 11) u41 41) u59 59),Z3192⟩,⟨⟨Z480,(R Z4100 u62 62),Z480,Z480⟩,(R u32 Z1511 32),Z2416,Z3491⟩,⟨Z777,Z1782,(R Z2644 u123 123),Z3721⟩,⟨Z972,Z1958,Z2812,Z3897⟩⟩,⟨⟨⟨Z182,Z4006,Z182,Z182⟩,(R Z1230 u96 96),(R u124 Z2268 124),(R Z3234 u59 59)⟩,⟨⟨(R u92 Z597 92),(R Z4128 u107 107),(R u92 Z597 92),(R u92 Z597 92)⟩,(R u32 (R u27 Z1558 27) 32),Z2460,Z3566⟩,⟨Z804,Z1831,(R u124 Z2675 124),Z3775⟩,⟨Z1038,(R u101 Z1997 101),Z2851,Z3920⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3944,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1106 85),Z2044,(R Z2907 u128 128)⟩,⟨⟨Z400,(R Z4032 u62 62),Z400,Z400⟩,(R u92 Z1325 92),(R u42 Z2342 42),Z3328⟩,⟨⟨Z707,(R Z4152 u62 62),Z707,Z707⟩,(R u32 (R Z1632 u28 28) 32),Z2547,Z3635⟩,⟨Z883,(R u37 Z1875 37),(R u37 (R u21 Z2710 21) 37),Z3827⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3964,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1159 85),(R u121 Z2109 121),Z3105⟩,⟨⟨(R u42 Z463 42),(R Z4083 u107 107),(R u42 Z463 42),(R u42 Z463 42)⟩,(R u21 Z1456 21),Z2388,Z3436⟩,⟨Z763,(R u42 Z1730 42),Z2604,Z3670⟩,⟨Z932,(R u37 Z1910 37),Z2793,Z3872⟩⟩,⟨⟨⟨Z157,Z3991,Z157,Z157⟩,(R u32 Z1199 32),(R u42 Z2224 42),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R Z510 u106 106),Z4105,(R Z510 u106 106),(R Z510 u106 106)⟩,Z1532,Z2428,Z3509⟩,⟨Z784,Z1791,Z2648,Z3746⟩,⟨Z990,(R u37 Z1962 37),Z2823,Z3904⟩⟩,⟨⟨⟨Z284,Z4010,Z284,Z284⟩,(R u57 Z1245 57),(R u37 Z2278 37),(R (R Z3258 u123 123) u128 128)⟩,⟨⟨(R u92 Z611 92),Z4133,(R u92 Z611 92),(R u92 Z611 92)⟩,(R u32 Z1563 32),Z2466,Z3572⟩,⟨Z810,Z1841,Z2679,Z3783⟩,⟨(R u85 Z1061 85),Z2009,Z2858,Z3926⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z3951 u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1111 85),Z2048,(R u57 Z2923 57)⟩,⟨⟨Z404,Z4038,Z404,Z404⟩,(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59),Z2359,Z3337⟩,⟨⟨Z718,(R Z4158 u62 62),Z718,Z718⟩,(R u37 (R u1 Z1678 1) 37),(R Z2562 u58 58),Z3651⟩,⟨Z898,(R u101 Z1889 101),(R u101 (R u85 Z2736 85) 101),Z3831⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3971 u107 107),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1169 85),(R (R u42 (R Z2138 u41 41) 42) u58 58),(R Z3129 u62 62)⟩,⟨⟨Z471,Z4087,Z471,Z471⟩,(R u85 Z1481 85),Z2394,Z3445⟩,⟨Z769,Z1754,(R Z2618 u59 59),Z3707⟩,⟨Z943,(R u101 Z1933 101),Z2797,Z3882⟩⟩,⟨⟨⟨Z161,(R Z3997 u107 107),Z161,Z161⟩,Z1214,Z2230,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z565,Z4109,Z565,Z565⟩,Z1544,Z2435,Z3515⟩,⟨Z790,Z1810,Z2654,Z3758⟩,⟨(R Z1011 u28 28),(R u37 Z1972 37),Z2837,Z3910⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4016,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u121 Z1271 121),(R u101 Z2304 101),(R Z3263 u123 123)⟩,⟨⟨(R Z643 u5 5),Z4137,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1595,(R Z2482 u128 128),Z3578⟩,⟨Z818,Z1845,Z2683,Z3789⟩,⟨(R u85 Z1068 85),Z2019,Z2863,Z3931⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3936,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1080 21),Z2028,Z2881⟩,⟨⟨Z334,(R Z4024 u107 107),Z334,Z334⟩,Z1305,(R u101 Z2317 101),(R (R Z3285 u60 60) u62 62)⟩,⟨⟨(R Z670 u69 69),Z4143,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u32 Z1609 32),(R Z2487 u128 128),Z3615⟩,⟨(R u21 (R u1 Z842 1) 21),Z1865,(R u124 Z2688 124),Z3816⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3956,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1133 21),Z2053,(R u121 Z2940 121)⟩,⟨⟨(R u65 Z434 65),Z4044,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u124 (R u92 Z1436 92) 124),Z2375,Z3388⟩,⟨⟨Z724,Z4164,Z724,Z724⟩,Z1712,Z2568,Z3658⟩,⟨Z906,(R u101 Z1895 101),Z2765,Z3841⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3977,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1188,Z2175,(R u121 Z3144 121)⟩,⟨⟨(R u42 Z477 42),Z4095,(R u42 Z477 42),(R u42 Z477 42)⟩,Z1500,Z2406,Z3467⟩,⟨Z774,Z1771,Z2639,Z3716⟩,⟨(R u27 Z956 27),(R u101 Z1939 101),Z2804,Z3892⟩⟩,⟨⟨⟨Z174,Z4002,Z174,Z174⟩,Z1224,Z2241,Z3231⟩,⟨⟨(R (R Z590 u11 11) u28 28),(R Z4125 u107 107),(R (R Z590 u11 11) u28 28),(R (R Z590 u11 11) u28 28)⟩,Z1553,Z2456,Z3525⟩,⟨(R u32 Z796 32),Z1822,Z2666,Z3763⟩,⟨(R u92 Z1020 92),(R u101 Z1988 101),Z2842,Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3941,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1103 85),Z2035,Z2886⟩,⟨⟨(R Z349 u69 69),Z4028,(R Z349 u69 69),(R Z349 u69 69)⟩,(R (R Z1314 u28 28) u58 58),(R u42 Z2330 42),Z3322⟩,⟨⟨Z683,Z4148,Z683,Z683⟩,(R u32 (R Z1629 u28 28) 32),(R u121 Z2516 121),Z3619⟩,⟨(R u85 (R u65 Z868 65) 85),Z1869,Z2692,Z3824⟩⟩,⟨⟨⟨Z88,Z3961,Z88,Z88⟩,(R u21 Z1145 21),Z2057,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u65 Z450 65),Z4049,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u21 Z1449 21),Z2383,Z3432⟩,⟨Z757,(R u42 Z1727 42),(R Z2591 u122 122),Z3665⟩,⟨Z927,(R u37 Z1906 37),Z2790,Z3868⟩⟩,⟨⟨⟨Z151,Z3982,Z151,Z151⟩,Z1194,(R (R (R Z2194 u11 11) u41 41) u59 59),Z3193⟩,⟨⟨Z491,Z4101,Z491,Z491⟩,(R u32 Z1512 32),Z2417,Z3495⟩,⟨(R u32 Z780 32),Z1785,(R Z2645 u123 123),Z3722⟩,⟨Z981,(R u37 Z1959 37),Z2813,Z3898⟩⟩,⟨⟨⟨Z185,Z4007,Z185,Z185⟩,Z1235,(R u124 Z2269 124),(R Z3236 u59 59)⟩,⟨⟨(R u92 Z599 92),(R Z4129 u107 107),(R u92 Z599 92),(R u92 Z599 92)⟩,(R u32 (R u27 Z1559 27) 32),Z2461,Z3568⟩,⟨Z805,Z1834,Z2676,Z3776⟩,⟨(R u21 Z1044 21),(R u101 Z1998 101),Z2852,Z3921⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3947,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1107 85),Z2045,(R Z2909 u128 128)⟩,⟨⟨Z401,Z4033,Z401,Z401⟩,(R Z1339 u122 122),(R u42 Z2347 42),Z3331⟩,⟨⟨Z709,Z4153,Z709,Z709⟩,Z1659,Z2551,Z3637⟩,⟨Z894,(R u37 Z1878 37),(R u37 (R u21 Z2716 21) 37),Z3828⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3967,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1166 85),(R (R Z2112 u106 106) u107 107),(R u57 Z3117 57)⟩,⟨⟨(R u42 Z466 42),(R Z4084 u107 107),(R u42 Z466 42),(R u42 Z466 42)⟩,(R u21 Z1462 21),Z2389,Z3437⟩,⟨Z764,(R u42 Z1732 42),Z2610,Z3680⟩,⟨Z934,(R u37 Z1911 37),Z2794,Z3875⟩⟩,⟨⟨⟨Z158,Z3992,Z158,Z158⟩,(R u32 Z1200 32),(R u42 Z2225 42),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z539,Z4106,Z539,Z539⟩,Z1533,(R Z2429 u107 107),Z3510⟩,⟨(R u32 Z787 32),Z1797,Z2650,Z3749⟩,⟨Z992,(R u37 Z1969 37),Z2829,Z3906⟩⟩,⟨⟨⟨Z287,(R Z4013 u62 62),Z287,Z287⟩,(R u57 (R u27 Z1248 27) 57),(R u37 Z2284 37),(R (R Z3259 u123 123) u128 128)⟩,⟨⟨Z613,Z4134,Z613,Z613⟩,(R u27 Z1566 27),Z2468,Z3574⟩,⟨Z812,Z1842,Z2680,Z3784⟩,⟨(R u85 Z1062 85),Z2011,Z2859,Z3927⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3952,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1112 85),Z2049,(R u57 Z2925 57)⟩,⟨⟨Z405,(R Z4040 u107 107),Z405,Z405⟩,(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59),Z2365,Z3339⟩,⟨⟨Z719,(R Z4159 u62 62),Z719,Z719⟩,(R u101 (R u65 Z1692 65) 101),(R Z2563 u58 58),Z3652⟩,⟨Z899,(R u101 Z1890 101),(R u101 (R u85 Z2742 85) 101),Z3832⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3972,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1170 85),(R u42 (R Z2139 u41 41) 42),(R u121 Z3132 121)⟩,⟨⟨(R u42 Z472 42),Z4088,(R u42 Z472 42),(R u42 Z472 42)⟩,(R u85 Z1484 85),Z2395,Z3446⟩,⟨Z770,(R Z1760 u106 106),(R Z2619 u59 59),Z3708⟩,⟨(R u27 Z944 27),(R u101 Z1934 101),Z2798,Z3883⟩⟩,⟨⟨⟨Z162,(R Z3998 u107 107),Z162,Z162⟩,Z1215,Z2232,Z3211⟩,⟨⟨Z576,Z4110,Z576,Z576⟩,Z1545,Z2437,Z3517⟩,⟨(R u32 Z791 32),(R Z1813 u107 107),Z2657,Z3759⟩,⟨(R Z1013 u28 28),Z1983,Z2838,Z3911⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4017,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1282 u91 91),(R u101 Z2307 101),Z3272⟩,⟨⟨Z645,(R Z4139 u62 62),Z645,Z645⟩,Z1599,Z2483,Z3579⟩,⟨Z821,Z1846,(R u124 Z2684 124),Z3791⟩,⟨(R u85 Z1073 85),Z2022,Z2868,Z3932⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
