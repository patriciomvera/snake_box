import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2566788 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12080930868) (lf 57349) (lf 57349)) (lf 8486322024707295297670) (lf 1925339) (lf 16980598971)) (node (node (lf 92918464454789) (lf 15033983072) (lf 92918464454789) (lf 92918464454789)) (lf 16040452239) (lf 5973401673) (lf 3211559)) (node (lf 99516339658901) (lf 12416639129) (lf 1062977070777794724) (lf 3473749)) (node (lf 999903581552459918) (lf 1614019) (lf 7449927759) (lf 85771570872336))) (node (node (node (lf 1409359877) (lf 876579) (lf 1409359877) (lf 1409359877)) (lf 8560118009301034123428) (lf 5436465223) (lf 17114816703)) (node (node (lf 95118293049477) (lf 15772221512) (lf 95118293049477) (lf 95118293049477)) (lf 97318390276241) (lf 14967070931) (lf 3457327)) (node (lf 5838921747) (lf 1548349) (lf 8781695141208057757862) (lf 3473761)) (node (lf 1368227) (lf 918844288368394372) (lf 7449944113) (lf 10200834072))) (node (node (node (lf 7231862348606289805445) (lf 11275165736) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1417261) (lf 6510223439) (lf 3260675)) (node (node (lf 7674566190327676371080) (lf 126459138850916) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 33538661834773) (lf 123710025195679) (lf 3350935)) (node (lf 972878684850651272) (lf 1564735) (lf 15638257893) (lf 3342697)) (node (lf 99517145063557) (lf 1646665) (lf 2056439) (lf 86871887822876))) (node (node (node (lf 22541666164741) (lf 12214362166) (lf 22541666164741) (lf 22541666164741)) (lf 4228259887) (lf 1008921229322190992) (lf 3211543)) (node (lf 1946329107) (lf 4228309031) (lf 106993846205060452603936802) (lf 3408201)) (node (lf 10478164998020038557708) (lf 140200551866527) (lf 1941739) (lf 3539315)) (node (lf 56628540137479) (lf 8560226109437932765320) (lf 2023607) (lf 139648446742556)))) (node (node (node (node (lf 286739) (lf 1597475) (lf 286739) (lf 286739)) (lf 57727649128487) (lf 7315529805) (lf 16980599021)) (node (node (lf 110512261111941) (lf 15436636262) (lf 110512261111941) (lf 110512261111941)) (lf 3288719401) (lf 6510288969) (lf 3375401)) (node (lf 810731505810817156) (lf 12416524441) (lf 61029808365639) (lf 3408215)) (node (lf 123705863954585) (lf 1613893) (lf 7449731119) (lf 98965710602256))) (node (node (node (lf 4630683653) (lf 2064547) (lf 4630683653) (lf 4630683653)) (lf 385069) (lf 12322920481182758518798) (lf 140204578824383)) (node (node (lf 43432789811215) (lf 15301640278) (lf 43432789811215) (lf 43432789811215)) (lf 3959857203) (lf 1810525) (lf 3391797)) (node (lf 10256632915856673882118) (lf 4094074909) (lf 1908841) (lf 3342691)) (node (lf 29140078370853) (lf 47834058006599) (lf 1657385143260479536) (lf 100065759117336))) (node (node (node (lf 319495) (lf 100067638165556) (lf 319495) (lf 319495)) (lf 4094009381) (lf 6510223433) (lf 3350935)) (node (node (lf 7674638256168252833928) (lf 139653278580836) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11363716799950764785684) (lf 1585320401323098192) (lf 3473729)) (node (lf 10404369013426366930962) (lf 4228309039) (lf 15638257833) (lf 3285391)) (node (lf 125905692565637) (lf 44535120437257) (lf 2056419) (lf 98966515908636))) (node (node (node (lf 40134926016521) (lf 123157516910646) (lf 40134926016521) (lf 40134926016521)) (lf 4228243471) (lf 5973254165) (lf 3375385)) (node (lf 29138736029701) (lf 105015642841255) (lf 59930162520101) (lf 3539273)) (node (lf 8117288054694580748428) (lf 140200551768223) (lf 1941613) (lf 3219847)) (node (lf 88859811120685952352403462) (lf 647245) (lf 2023609) (lf 100066161770526)))) (node (node (node (node (lf 1335429) (lf 704547) (lf 1335429) (lf 1335429)) (lf 10920940892388331929636) (lf 7315496973) (lf 1139548160517701820)) (node (node (lf 110512261243017) (lf 2064579) (lf 110512261243017) (lf 110512261243017)) (lf 26941055115281) (lf 15101272265) (lf 3506473)) (node (lf 5838675987) (lf 8254906427) (lf 13208337187768711561254) (lf 3539287)) (node (lf 123705863938193) (lf 4899512325) (lf 110621361574202983892762670) (lf 123154966773776))) (node (node (node (lf 11074084997) (lf 100066832859176) (lf 11074084997) (lf 11074084997)) (lf 1433773) (lf 14966972615) (lf 2072801)) (node (node (lf 113810124972175) (lf 2064470) (lf 113810124972175) (lf 113810124972175)) (lf 12282405043) (lf 6510321741) (lf 3359031)) (node (lf 1261056275853246472) (lf 139100906021045) (lf 7047274569) (lf 3506533)) (node (lf 55528088969221) (lf 56630687883271) (lf 1657384043480219696) (lf 10201251864))) (node (node (node (lf 13355786375) (lf 12080300084) (lf 13355786375) (lf 13355786375)) (lf 15906250925) (lf 101553310987325458780586000) (lf 3514795)) (node (node (lf 12013707411) (lf 139653412798566) (lf 12013707411) (lf 12013707411)) (lf 101716973625493) (lf 1585320401323098192) (lf 3178821)) (node (lf 102814874558611) (lf 8523341871) (lf 128108474212521) (lf 3441009)) (node (lf 8412526040113556504708) (lf 99135754527527676485861384) (lf 1859763) (lf 109961632350236))) (node (node (node (lf 79791760605864921497911300) (lf 15772074038) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12819243183) (lf 1531287651155116100) (lf 3490073)) (node (lf 1946329093) (lf 1107986675685277862) (lf 107598678076773038304280644) (lf 3293515)) (node (lf 8117414157133615890572) (lf 175926021685296) (lf 139104127590605) (lf 3359103)) (node (lf 100616656707719) (lf 1695949) (lf 135255501242552) (lf 125354929586206)))) (node (node (node (node (lf 1335443) (lf 15301640227) (lf 1335443) (lf 1335443)) (lf 101716168335525) (lf 13758931085) (lf 210015244730430)) (node (node (lf 86321394720901) (lf 123158724870216) (lf 86321394720901) (lf 86321394720901)) (lf 401449) (lf 123159866572952) (lf 3244331)) (node (lf 3691192327) (lf 16845889723) (lf 127008828350631) (lf 3318163)) (node (lf 319523) (lf 125907840344261) (lf 1144045712696787118) (lf 16912613392))) (node (node (node (lf 13221601413) (lf 11274993704) (lf 13221601413) (lf 13221601413)) (lf 1925295) (lf 16040714383) (lf 3195139)) (node (node (lf 10035389090457605750792) (lf 15033262176) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 12282388627) (lf 123709890977949) (lf 3506487)) (node (lf 119307817394313) (lf 139100905971869) (lf 7047258153) (lf 3424615)) (node (lf 88255274378863047984037892) (lf 127007083520135) (lf 1007715) (lf 10201423896))) (node (node (node (lf 1122313) (lf 12080472116) (lf 1122313) (lf 1122313)) (lf 15906349229) (lf 123709085556937) (lf 3293449)) (node (node (lf 945853788618653843) (lf 17047576702) (lf 945853788618653843) (lf 945853788618653843)) (lf 828761849185206420) (lf 15101206689) (lf 3211591)) (node (lf 981886983818403986) (lf 69823216672799) (lf 893035) (lf 3539313)) (node (lf 30239321546759) (lf 119310502125705) (lf 7852564533) (lf 126454307012636))) (node (node (node (lf 92919001325703) (lf 13423370312) (lf 92919001325703) (lf 92919001325703)) (lf 11745419407) (lf 12544308438262711091220) (lf 3522845)) (node (lf 86321931657363) (lf 101717107974297) (lf 107598678076773038304034852) (lf 3342673)) (node (lf 855771900802187406) (lf 21475328048) (lf 1067481769849749676) (lf 3473791)) (node (lf 127005338427527) (lf 1695939) (lf 8255135803) (lf 139648580960286))))) (node (node (node (node (node (lf 155653) (lf 12214255651) (lf 155653) (lf 155653)) (lf 1384489) (lf 1053962173398220994) (lf 17114816731)) (node (node (lf 110510650499205) (lf 15301640259) (lf 110510650499205) (lf 110510650499205)) (lf 1450033) (lf 5973401625) (lf 3227943)) (node (lf 99516071190661) (lf 101716973658265) (lf 1892455) (lf 3490133)) (node (lf 88521357631641) (lf 1630403) (lf 7449927727) (lf 86871082516496))) (node (node (node (lf 2483101701) (lf 1925155) (lf 2483101701) (lf 2483101701)) (lf 8560118005452542083208) (lf 7449747535) (lf 17114783983)) (node (node (lf 918828891648401540) (lf 16913072200) (lf 918828891648401540) (lf 918828891648401540)) (lf 97318457409704) (lf 14967070875) (lf 3522863)) (node (lf 5838725127) (lf 4094124085) (lf 9076843046387410583718) (lf 3490145)) (node (lf 1466531) (lf 1026930679425286276) (lf 7449747505) (lf 10939990040))) (node (node (node (lf 1105927) (lf 15771959336) (lf 1105927) (lf 1105927)) (lf 3288703013) (lf 53331750395977) (lf 3293443)) (node (node (lf 7674638247921714299016) (lf 15301697636) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 33538661720085) (lf 123710025097375) (lf 3375425)) (node (lf 972878685320454280) (lf 4228341815) (lf 128108608659657) (lf 3178861)) (node (lf 125906229469349) (lf 57729259987013) (lf 2023651) (lf 10469269532))) (node (node (node (lf 40133852209157) (lf 13087719478) (lf 40133852209157) (lf 40133852209157)) (lf 7449485359) (lf 14698569875) (lf 3277079)) (node (lf 3556941843) (lf 1396149973036711974) (lf 15504023779) (lf 3424585)) (node (lf 88521223397525) (lf 105015642808479) (lf 1958123) (lf 3252619)) (node (lf 88858040197222780681601030) (lf 8560262138234951729288) (lf 17114783927) (lf 10603487262)))) (node (node (node (node (lf 9518817198302440767492) (lf 1335363) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 26940786647049) (lf 6241755205) (lf 16980599005)) (node (node (lf 92919001391241) (lf 1925187) (lf 92919001391241) (lf 92919001391241)) (lf 3288719377) (lf 6510288921) (lf 3408169)) (node (lf 810733704834072708) (lf 833265998702641304) (lf 61029808136231) (lf 3424599)) (node (lf 123705863954577) (lf 5167980613) (lf 69826438291535) (lf 100065222246416))) (node (node (node (lf 4630814725) (lf 17046683683) (lf 4630814725) (lf 4630814725)) (lf 483373) (lf 14027448519) (lf 9408965512754617893054)) (node (node (lf 87420906365063) (lf 15435874390) (lf 87420906365063) (lf 87420906365063)) (lf 3557187603) (lf 6510321755) (lf 3473717)) (node (lf 10256777044239291924486) (lf 4094009373) (lf 7047274597) (lf 3375461)) (node (lf 55528357437477) (lf 56630687899719) (lf 13577299093589848621104) (lf 10201096216))) (node (node (node (lf 581639) (lf 12080144436) (lf 581639) (lf 581639)) (lf 7315365933) (lf 53331750363153) (lf 3416479)) (node (node (lf 1204243) (lf 15435915366) (lf 1204243) (lf 1204243)) (lf 11363716796102272647188) (lf 193520556802136) (lf 3506497)) (node (lf 87421711769747) (lf 4228309023) (lf 128108608430249) (lf 3342703)) (node (lf 125906229436549) (lf 99135754527527676485877828) (lf 2056403) (lf 100066027552796))) (node (node (node (lf 40134926082057) (lf 125356540198966) (lf 40134926082057) (lf 40134926082057)) (lf 7449600047) (lf 7852466197) (lf 3408153)) (node (lf 1677893637) (lf 855785096552530086) (lf 55531981545509) (lf 3195211)) (node (lf 8117414157133615939732) (lf 1144019321196298414) (lf 7315693645) (lf 3244411)) (node (lf 100617059377319) (lf 745549) (lf 1908953) (lf 109961766567966)))) (node (node (node (node (lf 1597573) (lf 1335382) (lf 1597573) (lf 1597573)) (lf 10920940888539839889416) (lf 14027432133) (lf 2089087)) (node (node (lf 7379454313395251101828) (lf 17046683715) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3288703017) (lf 123709622395033) (lf 3522857)) (node (lf 2080579591) (lf 12819341499) (lf 13208364209916567142438) (lf 3440987)) (node (lf 123705863905425) (lf 6778626117) (lf 140203773452495) (lf 125353990062096))) (node (node (node (lf 13221568645) (lf 11274838056) (lf 13221568645) (lf 13221568645)) (lf 1532077) (lf 16040714439) (lf 17047716064)) (node (node (lf 96217938911367) (lf 17046683734) (lf 96217938911367) (lf 96217938911367)) (lf 12550840499) (lf 6510321693) (lf 3408183)) (node (lf 119307817394325) (lf 139100906021021) (lf 7047274537) (lf 3539301)) (node (lf 55528894341157) (lf 98530627489893313900199942) (lf 1007733) (lf 123155503644696))) (node (node (node (lf 11208351879) (lf 123157382692916) (lf 11208351879) (lf 11208351879)) (lf 12684992677) (lf 123709085573321) (lf 3547567)) (node (node (lf 14161191059) (lf 2064491) (lf 14161191059) (lf 14161191059)) (lf 103915996881045) (lf 15101321437) (lf 3227973)) (node (lf 120407060603027) (lf 8523341855) (lf 15638012073) (lf 3457393)) (node (lf 1368103) (lf 119310502125765) (lf 1728691) (lf 10469687324))) (node (node (node (lf 84122371432583) (lf 16912924726) (lf 84122371432583) (lf 84122371432583)) (lf 11879702671) (lf 1531274456746983444) (lf 3522841)) (node (lf 3557007381) (lf 1107989974287311014) (lf 107598678076773038304280612) (lf 3342667)) (node (lf 1302559) (lf 21475344444) (lf 139104127590573) (lf 3383707)) (node (lf 127005875314855) (lf 1679555) (lf 2056315) (lf 126454441230366)))) (node (node (node (node (lf 1597587) (lf 15302156388) (lf 1597587) (lf 1597587)) (lf 92919941079177) (lf 15906480269) (lf 210015244632126)) (node (node (lf 95117487743109) (lf 125357748158536) (lf 95117487743109) (lf 95117487743109)) (lf 3288670225) (lf 1794139) (lf 3260715)) (node (lf 5838675975) (lf 12550824091) (lf 131407143297191) (lf 3375457)) (node (lf 417827) (lf 125907571875973) (lf 7449976913) (lf 139647641436176))) (node (node (node (lf 11074183301) (lf 123156577386536) (lf 11074183301) (lf 11074183301)) (lf 1532067) (lf 1712209) (lf 3219847)) (node (node (lf 10035389090457605734408) (lf 15772418144) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 6863008549520194945170) (lf 139103053766813) (lf 3522871)) (node (lf 828750302635262088) (lf 139100905906333) (lf 57731139051561) (lf 3457383)) (node (lf 99517413531813) (lf 127007486173319) (lf 1007667) (lf 15771828248))) (node (node (node (lf 22541666164743) (lf 15772057652) (lf 22541666164743) (lf 22541666164743)) (lf 15906218125) (lf 114912724066449) (lf 3326217)) (node (node (lf 1220629) (lf 17047715966) (lf 1220629) (lf 1220629)) (lf 846776247694688404) (lf 8302034753247350751392) (lf 3227975)) (node (lf 981886983952621714) (lf 96114251522628260181950494) (lf 909419) (lf 3359091)) (node (lf 56628540153895) (lf 119310502109321) (lf 958517) (lf 10469859356))) (node (node (node (lf 110511187370119) (lf 704579) (lf 110511187370119) (lf 110511187370119)) (lf 16040452263) (lf 188022394642502) (lf 3359007)) (node (lf 99516071190675) (lf 12416639157) (lf 1062977070778040516) (lf 3375445)) (node (lf 999887088878043278) (lf 565315) (lf 1135037413930401964) (lf 3506559)) (node (lf 127005875298439) (lf 1794255) (lf 13946306040904549089338) (lf 11274616867))))) (node (node (node (node (node (lf 286725) (lf 12215148598) (lf 286725) (lf 286725)) (lf 22542605918217) (lf 1679437) (lf 17114816699)) (node (node (lf 92919001325701) (lf 15302418532) (lf 92919001325701) (lf 92919001325701)) (lf 3288719401) (lf 53332287348809) (lf 3309863)) (node (lf 99516339626117) (lf 12416622761) (lf 61029942616135) (lf 3539285)) (node (lf 88521357631633) (lf 1728707) (lf 8523735119) (lf 9663963152))) (node (node (node (lf 4630585349) (lf 1925283) (lf 4630585349) (lf 4630585349)) (lf 8560118009301034123400) (lf 7449731143) (lf 17114718431)) (node (node (lf 918828892453707908) (lf 139651399532616) (lf 918828892453707908) (lf 918828892453707908)) (lf 1466419) (lf 14698569883) (lf 3277107)) (node (lf 5838921759) (lf 4094124061) (lf 9076870068535266164902) (lf 3514795)) (node (lf 1859747) (lf 1026932878448541828) (lf 7047094321) (lf 92369177608216))) (node (node (node (lf 73735) (lf 16912810024) (lf 73735) (lf 73735)) (lf 4094042157) (lf 5436448841) (lf 3318163)) (node (node (lf 7674638256168252850316) (lf 15772450916) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11363464594523139899412) (lf 1144037465621479630) (lf 3408193)) (node (lf 7969822190145161560200) (lf 4228341791) (lf 128108608659625) (lf 3309933)) (node (lf 125905424130181) (lf 40136939708425) (lf 2023635) (lf 10940022812))) (node (node (node (lf 40134925950981) (lf 109963377180726) (lf 40134925950981) (lf 40134925950981)) (lf 4228243495) (lf 119860928987282) (lf 3293463)) (node (lf 29139004497941) (lf 101717107957927) (lf 8634112179769926238370) (lf 3457353)) (node (lf 88521223348365) (lf 140200551833775) (lf 1925347) (lf 3449251)) (node (lf 88859811084653856798556166) (lf 8560262142083443769480) (lf 16577781943) (lf 92369580261406)))) (node (node (node (node (lf 1106053) (lf 13422362659) (lf 1106053) (lf 1106053)) (lf 57727649128457) (lf 7315497029) (lf 16980484317)) (node (node (lf 110511187435657) (lf 1925315) (lf 110511187435657) (lf 110511187435657)) (lf 401455) (lf 5973286937) (lf 3424553)) (node (lf 2080579603) (lf 4228358203) (lf 13208364209916567371846) (lf 3473751)) (node (lf 88521223381137) (lf 55530505183301) (lf 69826438291503) (lf 109960827043856))) (node (node (node (lf 9463472261) (lf 17046986878) (lf 9463472261) (lf 9463472261)) (lf 876603) (lf 16040730831) (lf 2089213)) (node (node (lf 113809185431687) (lf 876630) (lf 113809185431687) (lf 113809185431687)) (lf 3959873587) (lf 53332555816989) (lf 3506485)) (node (lf 1253401) (lf 11658617006051033448476) (lf 57731273498697) (lf 3391845)) (node (lf 29139809902597) (lf 47833655336967) (lf 1657385143260282928) (lf 13087473688))) (node (node (node (lf 4765048839) (lf 13087703092) (lf 4765048839) (lf 4765048839)) (lf 11879686309) (lf 5436416017) (lf 3449251)) (node (node (lf 172051) (lf 15772467302) (lf 172051) (lf 172051)) (lf 11363716799950764670996) (lf 193520556802128) (lf 3522881)) (node (lf 102815008792731) (lf 8523341879) (lf 15638241481) (lf 3375473)) (node (lf 6641602578041397330052) (lf 99135754527523827993837576) (lf 2056371) (lf 10469531676))) (node (node (node (lf 79790579942186610048679940) (lf 126456051843126) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 91277957943850287122137102) (lf 6241689621) (lf 3424537)) (node (lf 3556974613) (lf 9076653869361651925158) (lf 57731139018789) (lf 3244363)) (node (lf 8117414157133615939724) (lf 1144019321196232862) (lf 7315693613) (lf 3342715)) (node (lf 96218610196615) (lf 745551) (lf 1908921) (lf 10603905054)))) (node (node (node (node (lf 1204359) (lf 15033172003) (lf 1204359) (lf 1204359)) (lf 10920940892388331929608) (lf 15906513101) (lf 210015244730478)) (node (node (lf 15944059559941) (lf 17047249022) (lf 15944059559941) (lf 15944059559941)) (lf 401453) (lf 15101272217) (lf 3162411)) (node (lf 3691241497) (lf 12685107355) (lf 13208364209366475784230) (lf 3277149)) (node (lf 1335331) (lf 6778560517) (lf 140203773452463) (lf 126453501706256))) (node (node (node (lf 10000375941) (lf 13087604776) (lf 10000375941) (lf 10000375941)) (lf 1925293) (lf 13893165199) (lf 3162371)) (node (node (lf 927837190414786694) (lf 125359358771296) (lf 927837190414786694) (lf 927837190414786694)) (lf 12148170899) (lf 6241755165) (lf 3424567)) (node (lf 101715094446217) (lf 103915996946589) (lf 57731273269289) (lf 3359079)) (node (lf 55528357404677) (lf 98531217785703672605851654) (lf 958563) (lf 125354526933016))) (node (node (node (lf 13356032135) (lf 125356405981236) (lf 13356032135) (lf 13356032135)) (lf 11611185293) (lf 114912858284177) (lf 3383707)) (node (node (lf 12013756563) (lf 2064619) (lf 12013756563) (lf 12013756563)) (lf 846777897163571364) (lf 15101321425) (lf 3293509)) (node (lf 102815008776339) (lf 69823216705591) (lf 1049465172316979368) (lf 3482023)) (node (lf 30239724216359) (lf 110514274869385) (lf 1126035161941164210) (lf 123155772080156))) (node (node (node (lf 92918464454791) (lf 139650191573046) (lf 92918464454791) (lf 92918464454791)) (lf 16040468655) (lf 1531287651155116052) (lf 3244315)) (node (lf 3556941829) (lf 1107989974220161190) (lf 107598678058756990325784612) (lf 3359055)) (node (lf 4228112399) (lf 175926021685296) (lf 130307497500845) (lf 3408255)) (node (lf 127004935774343) (lf 1794253) (lf 8523833435) (lf 15771877406)))) (node (node (node (node (lf 873787397950718084) (lf 15435874339) (lf 873787397950718084) (lf 873787397950718084)) (lf 101716705222823) (lf 8707854109071898083468) (lf 1720444884832075838)) (node (node (lf 95118293082253) (lf 126457259802696) (lf 95118293082253) (lf 95118293082253)) (lf 401425) (lf 8255152219) (lf 3309867)) (node (lf 5838921753) (lf 16845856923) (lf 9076870068535266394310) (lf 3408225)) (node (lf 811043) (lf 125907840311429) (lf 7449976881) (lf 85772107743256))) (node (node (node (lf 13221666949) (lf 125355600674856) (lf 13221666949) (lf 13221666949)) (lf 1925307) (lf 53331750412361) (lf 3227907)) (node (node (lf 114908697059465) (lf 16913268832) (lf 114908697059465) (lf 114908697059465)) (lf 1482805) (lf 123709890863261) (lf 3277117)) (node (lf 972865490711117960) (lf 1135011022429913260) (lf 7047028777) (lf 3506535)) (node (lf 95119098552453) (lf 927851487757353094) (lf 811059) (lf 16912678936))) (node (node (node (lf 40133852209159) (lf 16912908340) (lf 40133852209159) (lf 40133852209159)) (lf 1433647) (lf 123709085524113) (lf 3490065)) (node (lf 1677893651) (lf 846777897163456660) (lf 1859683) (lf 3342663)) (node (lf 1286173) (lf 105015911309471) (lf 876643) (lf 3391859)) (node (lf 56627600613383) (lf 8560262142083443769540) (lf 2089207) (lf 15771861020))) (node (node (node (lf 110512261111943) (lf 1597526) (lf 110512261111943) (lf 110512261111943)) (lf 12819226767) (lf 1777753) (lf 3178789)) (node (lf 99516339626131) (lf 101717107875993) (lf 1062977070778040484) (lf 3391829)) (node (lf 999903581619609754) (lf 581699) (lf 1957999) (lf 3539327)) (node (lf 6715398561535624495238) (lf 1925327) (lf 17114833147) (lf 11275624488))))) (node (node (node (node (node (lf 286727) (lf 548899) (lf 286727) (lf 286727)) (lf 26940786663433) (lf 6241787981) (lf 9372081034554964132026)) (node (node (lf 110511187370117) (lf 15435874371) (lf 110511187370117) (lf 110511187370117)) (lf 26941189333009) (lf 53332287348761) (lf 3326247)) (node (lf 702645114753925252) (lf 12416622745) (lf 57731273252903) (lf 3359063)) (node (lf 88521357598865) (lf 1859779) (lf 8523735087) (lf 92368640737296))) (node (node (node (lf 2483200005) (lf 2064419) (lf 2483200005) (lf 2483200005)) (lf 8560118009301034107016) (lf 5302181903) (lf 17114718399)) (node (node (lf 1171471) (lf 15033172054) (lf 1171471) (lf 1171471)) (lf 3691421747) (lf 9224371956933029675162) (lf 3375413)) (node (lf 5838921735) (lf 4094074925) (lf 9076870067985174806694) (lf 3539297)) (node (lf 1351717) (lf 1630279) (lf 1657385143260479568) (lf 98966247473176))) (node (node (node (lf 122887) (lf 139649252048936) (lf 122887) (lf 122887)) (lf 7315267629) (lf 6510223437) (lf 3326211)) (node (node (lf 7674638256168252850312) (lf 16913301604) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11363716799950764785700) (lf 1843297) (lf 3440961)) (node (lf 10404224882845128286226) (lf 8523341883) (lf 15638257865) (lf 3342701)) (node (lf 125906229502117) (lf 44535120453641) (lf 2023603) (lf 92369446043676))) (node (node (node (lf 22541666230281) (lf 12214517814) (lf 22541666230281) (lf 22541666230281)) (lf 7449468967) (lf 6241853461) (lf 3326231)) (node (lf 1946361877) (lf 105015777091751) (lf 1876069) (lf 3490121)) (node (lf 6936696433977169445004) (lf 140200551833759) (lf 2056427) (lf 3187075)) (node (lf 88859811120682653817520134) (lf 8560262142083443753096) (lf 2023641) (lf 98966650126366)))) (node (node (node (node (lf 1204357) (lf 13423108168) (lf 1204357) (lf 1204357)) (lf 10920688686960707141640) (lf 7315628109) (lf 16980484285)) (node (node (lf 110512261177481) (lf 2064451) (lf 110512261177481) (lf 110512261177481)) (lf 3288703017) (lf 53332287234073) (lf 3457321)) (node (lf 3691192339) (lf 8254890043) (lf 13208364209916567371814) (lf 3490135)) (node (lf 123705863938201) (lf 6778593349) (lf 69826438094895) (lf 9664380944))) (node (node (node (lf 10000343173) (lf 98967321215016) (lf 10000343173) (lf 10000343173)) (lf 10994736881380318609442) (lf 14027448463) (lf 2089185)) (node (node (lf 96217938927759) (lf 1925206) (lf 96217938927759) (lf 96217938927759)) (lf 92484965266054652776169490) (lf 6241869853) (lf 3522869)) (node (lf 1677893641) (lf 103916399665309) (lf 57731273498665) (lf 3457381)) (node (lf 55528894308389) (lf 56630687948871) (lf 1657385142991847472) (lf 109961363914776))) (node (node (node (lf 11208302727) (lf 109963242962996) (lf 11208302727) (lf 11208302727)) (lf 12685025453) (lf 6510223377) (lf 3482023)) (node (node (lf 10403094675) (lf 16913317990) (lf 10403094675) (lf 10403094675)) (lf 103916265447589) (lf 193520556769360) (lf 3547567)) (node (lf 120407194837147) (lf 4228243487) (lf 15638241449) (lf 3408241)) (node (lf 8412490009117514285188) (lf 99135754527527676485877768) (lf 1859795) (lf 13087506460))) (node (node (node (lf 79791760533807327459983364) (lf 12214689846) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11879702695) (lf 7852498965) (lf 3473689)) (node (lf 29139004465157) (lf 1107989974287311026) (lf 59930162274341) (lf 3260747)) (node (lf 8117414155484147122316) (lf 4228358193) (lf 13429720636300764741676) (lf 3416479)) (node (lf 127005338443943) (lf 12175328519692063703106) (lf 1777849) (lf 123155906297886)))) (node (node (node (node (lf 1597575) (lf 15033720928) (lf 1597575) (lf 1597575)) (lf 10920940892388331913224) (lf 15906480325) (lf 1720444884832075838)) (node (node (lf 42333143965709) (lf 13422477384) (lf 42333143965709) (lf 42333143965709)) (lf 3288670225) (lf 14564270233) (lf 3195179)) (node (lf 5838725145) (lf 12819325083) (lf 128108608413863) (lf 3342685)) (node (lf 303139) (lf 97926681079912863791333380) (lf 131407143362735) (lf 9664552976))) (node (node (node (lf 11074117765) (lf 109962437656616) (lf 11074117765) (lf 11074117765)) (lf 1532079) (lf 16040845519) (lf 3187075)) (node (node (lf 927837191354310790) (lf 126458870415456) (lf 927837191354310790) (lf 927837191354310790)) (lf 12550856883) (lf 12839366271999406604316) (lf 3473719)) (node (lf 119307280490633) (lf 139100905971885) (lf 7047258185) (lf 3408231)) (node (lf 55528894275589) (lf 127007486189767) (lf 958515) (lf 126454038577176))) (node (node (node (lf 891803995215036551) (lf 126455917625396) (lf 891803995215036551) (lf 891803995215036551)) (lf 15906218149) (lf 123709085573265) (lf 3178761)) (node (node (lf 14161240211) (lf 17046683755) (lf 14161240211) (lf 14161240211)) (lf 846777897163571348) (lf 15101305041) (lf 3342661)) (node (lf 120407194820755) (lf 69823216672815) (lf 1925227) (lf 3506545)) (node (lf 56628003282983) (lf 119311039013063) (lf 958565) (lf 125354795368476))) (node (node (node (lf 110510650499207) (lf 13422362691) (lf 110510650499207) (lf 110510650499207)) (lf 12819226791) (lf 1531287650886516756) (lf 3326235)) (node (lf 83417800140907063963435012) (lf 101717107974313) (lf 107598678076771388835266596) (lf 3457359)) (node (lf 1288063580369010702) (lf 21475344432) (lf 139104127393965) (lf 3441023)) (node (lf 127005875364007) (lf 1925325) (lf 8523833403) (lf 16912728094)))) (node (node (node (node (lf 1089541) (lf 15436374118) (lf 1089541) (lf 1089541)) (lf 6789194545579406164104) (lf 1695823) (lf 17114816751)) (node (node (lf 112710479126669) (lf 13422649416) (lf 112710479126669) (lf 112710479126669)) (lf 97318524493969) (lf 1558312547454246938) (lf 3326251)) (node (lf 5838725139) (lf 9224227824150620029082) (lf 9076870068535266394278) (lf 3440993)) (node (lf 1351843) (lf 1026932878649893058) (lf 7449944145) (lf 86871619387416))) (node (node (node (lf 13221798021) (lf 126455112319016) (lf 13221798021) (lf 13221798021)) (lf 1053944579064430754) (lf 5436465225) (lf 3252619)) (node (node (lf 6493974569610265067656) (lf 139653010145376) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 33538661834789) (lf 139103053652125) (lf 3211583)) (node (lf 972878685320454292) (lf 1135011022429847708) (lf 13282128667113555558440) (lf 3539303)) (node (lf 125905692598437) (lf 1035941177349128326) (lf 1666398940121808946) (lf 139648178307096))) (node (node (node (lf 40134925950983) (lf 139650057355316) (lf 40134925950983) (lf 40134925950983)) (lf 3288719399) (lf 1008921229322191048) (lf 3178773)) (node (lf 29139004465171) (lf 1499191) (lf 6913040483) (lf 3375433)) (node (lf 51129237069845) (lf 140200551866551) (lf 1007723) (lf 3424627)) (node (lf 56628540203047) (lf 7969930299079227113608) (lf 2023655) (lf 16912711708))) (node (node (node (lf 84122371432581) (lf 15033172035) (lf 84122371432581) (lf 84122371432581)) (lf 16040583343) (lf 6510288983) (lf 3309861)) (node (lf 86321931657349) (lf 12416639145) (lf 1044961022799544484) (lf 3424597)) (node (lf 999903581619609742) (lf 811075) (lf 8523735143) (lf 83572547584016)) (node (lf 8486285992611741450374) (lf 1794243) (lf 16980599003) (lf 12080021539))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11ea2fdc55f0bf5 0x11ea46ec3ab090a 0x171c17948df875e 0x1d9438f42eb85d6) (w 0xbba470c66d05e7 0x70416e48e38562 0x152c1f048e5820a 0x1ec043801c91cf)) (q (w 0x1cb63b7872c91d3 0x3b416448eb8e9e 0x1c1a476c2a70bb6 0x23c636f88ef8ee6) (w 0x19a4479c7730d61 0x16c030800a91eb 0xd5c0ea82e291ef 0x19f434c81b9045e))) (q (q (w 0x18d431e86370c7e 0x174428f48f98016 0x15fc30b48fb8b8e 0x5c418a815a91fb) (w 0x120423a48ff82d2 0x3ec081801c9203 0x24163b987709207 0x2174483c62d10bd)) (q (w 0x242e0c481429213 0x243624b84951131 0x24343d784910f65 0x243e318885c921b) (w 0x1dcc37d491190a6 0x11cc48ac7071227 0x245423d491788f6 0x246e3b786c49233)))) (q (q (q (w 0x1dc448ec7730e35 0x11da490c4cf123f 0x1d6c2df4923922a 0x18b445e475b8caa) (w 0x1d543864925917e 0xd9c17549278e76 0x178c1b382ee9253 0x24b63b786fc9257)) (q (w 0x2474383492f8e3a 0x1c94391493188f6 0x133c49ac6cb1267 0x1aa249cc375126f) (w 0x1d9437f493b9236 0xc1c184882e8dff 0x70c462823e927b 0x186249fc19f0376))) (q (q (w 0x1dcc3614941869a 0x251633081289287 0xb8c4a3c8f30d85 0x171c16b494986ee) (w 0x253624b87d09297 0x5ea4a7c497109d 0x106c30849518306 0x255635882e292a7)) (q (w 0x18424abc57f0c35 0xd6a4acc4a90ad2 0xd6e2dd82a90c2a 0xb1616685b70589) (w 0x1d32166c5dd1165 0x257639a895b8ee6 0x17842f8495f8b5e 0x13d24b1c55312c3))))) (q (q (q (q (w 0x191433249658b72 0x19964a383768c8b 0x1bc24b3c71b099d 0x8bc1f7869d0e32) (w 0x25ae0f882f092d3 0x11ea4b6c2b505ad 0x154c2f8496f884e 0x8bc324869e92e3)) (q (w 0x25ce2f182ee8d3f 0x13d24bac1f100ad 0xd041bb49778b7a 0x4f24bdc6c712f3) (w 0x60c3f2497d8306 0x260649a837692ff 0x5d60ba8983899e 0x104e1f1841307c9))) (q (q (w 0x8fa333c6490ccd 0x1dbc3544985849a 0x1c0c39286ac930f 0x11dc4c5c2cb1313) (w 0x263e2ed82a7131b 0x1c024c8c497112d 0x11dc4c9c72f0eaa 0x24bc268499589ea)) (q (w 0x266615c801c932f 0x266e0f985e50a49 0xbaa4cec33905ad 0xd7c11f499f83d6) (w 0x250e4a187709343 0x11e24d1c93b06f1 0x1c943814479932e 0x269e2ed898c934b)))) (q (q (q (w 0x26a60c781830fdd 0x26ae0cf81a10445 0x1cac4d6c7730e69 0x26c62fa8618935f) (w 0x17162e285d305e1 0x8ba2e9c4bb0805 0x256c3b8469d8d3a 0x26ce0fa822492b7)) (q (w 0x54c25349b58a96 0xac44ce415388c6 0x26761db8896894f 0xb124dbc94706e5) (w 0x26e60d782991346 0xb224ddc62d1161 0x23409e49bd9276 0xd3414c8948937f))) (q (q (w 0x270631688b31293 0x20e40e989c39162 0xc241808867054e 0x177c2f8830710a2) (w 0x145c24587b108fa 0x270e15389c2938b 0x228a4e3c18702fd 0xbec3d449c98912)) (q (w 0xc1c42449cb8f4e 0x1eba4e5c9cb0602 0xd3417149cd8912 0x3fc07c801c939f) (w 0xd344db82e293a3 0x274e3b7868a936f 0xb1c10889d58d52 0x275e0d782990a72)))))) (q (q (q (q (q (w 0x1b1a4ecc0ff0289 0x15ea4edc68d0eca 0x11fc4e249dd882e 0x10c425184c4938b) (w 0xde2251c17f02f2 0x69c10849bd937a 0x1944387847a93bf 0xb8c4f1c6b913c3)) (q (w 0x1d9438549e5869a 0x279e23d87770e17 0x27964f285bb1282 0xdda4f4c32906f1) (w 0x1d9437149eb86a6 0xf3c4f7c71f13db 0x1ad24f9c4cf13e3 0xb8c35ac7770eca))) (q (q (w 0x1d8c31e49f58c32 0x27e6005869913ef 0x13ec27f82570af5 0x94412b822693f7) (w 0xcdc11f49fd8af6 0x1954383847a93ff 0x844501c6891403 0x1d943464a05835e)) (q (w 0x16c41088751140f 0x13ec27f8569034e 0x27fe19889fe9413 0x27dc3764a0b85ae) (w 0x1ac24fbc3ef0016 0xa9c163491d923a 0x283e3b186ec941b 0x1b82508c2b105b1)))) (q (q (q (w 0xf2c509c6fd0ede 0x1c1c32a8966942b 0x112450bc47b12cf 0x286e4e283a71433) (w 0x2876268892f08e1 0x13f250fc57109f5 0xa9c1714a218ae2 0xccc19d823e9447)) (q (w 0x174e25f85d28667 0x742bb803d0839 0x5340678403047e 0xccc0b8816d029e) (w 0x17fc0a94a258ba6 0x27c04c8403003a 0x289e0c285d3144a 0x1862514c1af09e9))) (q (q (w 0xd4c2678a2b923e 0x5ec18b836a945b 0x1924323431782fe 0x192615a80d88c8f) (w 0x89c27f825113b9 0x277618281c309fa 0x28be32586fd08e1 0xb5c1ae8253047d)) (q (w 0x28c615888e305b2 0x1752519c0fd0039 0x286c3d84a35856e 0x1c3e392870e9437) (w 0x7451bc0fd12d9 0xe9c4f24a3991ca 0x28f607e84a69477 0xddc51fc34105dd))))) (q (q (q (q (w 0x61405a4a418572 0x1e7c0a5816b0302 0x2812521c37706a6 0x13ec502c7b50a72) (w 0x11dc2ea83890c12 0x176c52180db01a6 0xae452089cb05ce 0x195437d86c303a6)) (q (w 0x18b43df847b0e0e 0x6843dd83330f52 0x13fc5024a418532 0x842502c03d0076) (w 0x291629c8a43835e 0x100c0b784a50ba9 0x13ec2b880370c12 0x1ed41cd8a4789fe))) (q (q (w 0x272c1728a05148a 0x1eec0e983a70706 0xadc11f4a498f52 0x13ec2b98a471497) (w 0xe0c5028a450f6a 0x291e3dd8333074e 0x1e9a526c105094d 0x17c41e98a4d148e)) (q (w 0xa64520801d1492 0x7cc0fb87a50666 0x12cc3ce8a3b0f52 0x1a2438d84cb0952) (w 0x1efc23d87070caa 0x6841c187bd0c5a 0x146428b805503a6 0x1ebc3d883b70f76)))) (q (q (q (w 0xe9c2ef89c51436 0x29061a68a229437 0x291e32a871b0995 0x1ec4524c47b0e0e) (w 0x238a527c3a7138a 0x29463d487a71396 0x95c1ec83d30081 0xa643088a050142)) (q (w 0x294400e823f0be2 0xadc17287a50666 0x7cc0fb82e90572 0x12842ff87a90baa) (w 0x1ec41de84c51476 0x1e743de862d0f7e 0x10c452784a90966 0x177c1d383831436))) (q (q (w 0x1540e981a1098e 0x1eec4e285190a2e 0x12842ff85d4940b 0x3cc23a44a1898a) (w 0xdca50dc5db0966 0x132a51dc4cb126a 0x24ec1b94a4f925e 0xa641bb4a518592)) (q (w 0x9bc10e81fc94a7 0x1816302823e843b 0x1a4452ac7250dcd 0x112410a83cf14af) (w 0x19ca52cc2990a7a 0x113c26746738ca6 0x29761c7847094b7 0x2a52fc0e70f91))))))) (q (q (q (q (q (q (w 0x298e31f8a618c7a 0x11d24aac65512a9 0x274c37e4a659232 0x299e37e847493a7) (w 0x5f2534c53b0799 0x294c41c4a6b829a 0x732536c9e5069a 0x1ac5344a6f807e)) (q (w 0x213c1c7885494d3 0x21ac1c7886494e3 0x7dc52582ee94e7 0xfc1d14a758342) (w 0x29e615882d494ef 0x1344179c2f30d19 0x29f618c85d494f7 0x68411f8a75056e))) (q (q (w 0x194c3494a7f83ee 0x1aee32986ba8d27 0xad400e4a8185c6 0x2a160f7823e9507) (w 0x2a1e224853d079d 0x2a2607682a70595 0x8ba357c6530d5d 0x71c53c49f993f2)) (q (w 0xcc20b83a09517 0x70c4ee84fd09fe 0x2a3e17d8a10951b 0xf2a548c9ef09a1) (w 0x1a641174a938892 0x2a5e2de82e2952b 0x8fa54cc6ed07dd 0x2a0a197c335065e)))) (q (q (q (w 0x2a0e16e82d70382 0x1c843a9c7550ea5 0x134454ec5b11537 0x13444f783ca953f) (w 0x2a86224838f0a6e 0x2a8e1c785370795 0x2a96463862d1191 0x2962553c4491545)) (q (w 0x12cc23c4aa980d6 0x1aa43b7866a9557 0x2ab639686e08d53 0x11da557c2991489) (w 0x1d62558c5db0dfa 0x2ace36685b10ca6 0xb5a55ac03b05ad 0x3b41654ab784a6))) (q (q (w 0x12cc5504ab98bb6 0x199633289ce9543 0x1d543724abb869a 0x297a55fc66f157b) (w 0x35415d4a5f81da 0xaee55f813081ab 0x29e255fca1308ed 0xaec5434ac185f6)) (q (w 0xbec47142bb80d6 0x2b0e2b984fc950f 0x13fc562c38908ed 0x288c47a8130958f) (w 0x16ec30c48f581da 0x2b2e25884709593 0x2b3631b86350015 0x299a51cc3051471))))) (q (q (q (q (w 0x4744394acf8c96 0x2b4e2eb8a6495a3 0x12cc23a4ad5918e 0x7cc5684ad78fbe) (w 0x2b6e29c88c695b3 0x39c16b832f0fbd 0x28ca56ec8d501b6 0xcbc56082d70076)) (q (w 0x2b52519c2b105f6 0x740698a7f038e 0xe9c56082d70076 0xbec15889c50a32) (w 0x28cc3ef84b30bbe 0x68402a88d503ee 0xc4c5434ad58706 0x231c27f81c7047e))) (q (q (w 0x1f7c2598ad515a6 0x12641e98add1466 0x7dc17d82b10be2 0x131c2ef83a70706) (w 0x146428b80550342 0x23544588a05138a 0x2b4e4588a0515a2 0x19bc56ac7550d1d)) (q (w 0x2b7e1d3847a95bb 0x2abc1cb4ae1938a 0x2c31a86370da2 0x1ac02d8ae38222) (w 0x2ac409884b1004a 0x192c334868914ce 0x2b8438387090caa 0x47443981f3108a)))) (q (q (q (w 0x223c41389c503a6 0x2b4c42e80ed0bb6 0x2b8a558ca051162 0x4c423b805b00c2) (w 0x176c33486890df6 0x2ae2569c4b101da 0x159c3024ae18d5e 0x65c0cd8ab88c0b)) (q (w 0x6840fb8a3295c7 0x3b42ed8a669467 0x192c38e84ca94cf 0x2b964e28a6794ce) (w 0x11d2573cacf0d65 0x2b8c5694ae9949e 0x1bec23b837b0d4e 0x1c2569c0ed0bb6))) (q (q (w 0x18dc32b8ad3089e 0xdec1e4800b0c6a 0x133c088811b004a 0x1c6c0988ae308ee) (w 0x195433486a70df6 0x74c1d3847b0e0e 0x2b9407685db138a 0x18fc0118a608c6b)) (q (w 0x8bc35386991512 0xc8c193828d0caa 0x2aec358810f0232 0xa9c4e788f5136e) (w 0x11da34cc5db069a 0x1a5431b86d1072e 0xd1c1a88327045e 0x1bec557837706f2)))))) (q (q (q (q (q (w 0x3b42ed86890d86 0x100a31bc0610532 0x28940b6845b029e 0x19b247ac333030a) (w 0x29863638a258eca 0x26447a810d0fd9 0x2b4e45780cb003a 0x110421481750255)) (q (w 0x198437683ef0b0a 0x18e431e863b0c7e 0x195437a8ad311ee 0x16c033878f0c6e) (w 0x204445686990706 0x2aa444b829910f6 0xadc18f4175874e 0x1824201823f029e))) (q (q (w 0x1fb427e8a211586 0xd041a981a71152 0x1a3c1bb820f155e 0x19bc326864f0d8e) (w 0x26740ba81310cda 0x20e41998aa90532 0x1a6443381f303ee 0x22b445788b30fa6)) (q (w 0x12ac31a887b1022 0x2b9425484b30962 0x6841d3838301da 0x146428b805503a6) (w 0x12820bac62d138a 0x23d451380991332 0xedc3f387c90f12 0x12a4259843b089e)))) (q (q (q (w 0x132c267884f06a6 0x1c6c554829906ee 0x7dc32a882f0d86 0x11ec424870703e6) (w 0x214442f885b13ca 0x68426383a70706 0x18d628c805503a6 0x18de51e8a4d0039)) (q (w 0x1b0c1bb8341150d 0xa6423d87070caa 0x7cc17d86370f8e 0x6842ef83a70706) (w 0x1f8231bc9c500aa 0x128a31dc7cb13ca 0x133c227878b030a 0x1fa438386550e36))) (q (q (w 0x131c1d389e508f6 0x18fe08e88748c7b 0x9e413b81170c7a 0x18ec19c8a3903fa) (w 0x6841d383830c6e 0x5d431a805503a6 0x27145028ab10c5a 0x194c38246378bbe)) (q (w 0x12cc524463d88ea 0x27141d386370c9f 0x167c4ef84fe8c6f 0x16cc2eb86171152) (w 0x1a34391847509a2 0x192c32686510dfa 0xddc36286c70d96 0xd0414c849907a6))))) (q (q (q (q (w 0xbec54388390be2 0x145c0e984c703e6 0x27140ba86350a32 0x18dc31688b30bbe) (w 0x281407384b31562 0xddc2d184d08ca3 0x1bf432586c50e3a 0x16dc2dd84750c2e)) (q (w 0x1944433834d139e 0x18b445989c503a6 0x39c2598ab10c6e 0x16de3b886b1140a) (w 0x16da325c1a7041d 0x16de4e284b3148e 0x1e3c16d80670c95 0x5fc0c0818502c6))) (q (q (w 0x128434681150fda 0x1b1c4ce82a50c9a 0xa644e0827904ee 0x20e40fe8a6d1552) (w 0x28cc19c88671472 0x22bc45985b70fa6 0x18b40ba86350c6e 0x131c2ef83a70706)) (q (w 0x146402a81d30342 0x58e5028ab1138a 0x8720bac63d0d99 0x246c37e421d8342) (w 0x12861948a1b06f2 0x1fa22dbca1b0fc1 0x182451a4635822e 0x10ec1f34637847e)))) (q (q (q (w 0xc144ff8a828c7b 0x282a325c1a103de 0x19360d081fd0562 0xb5c2e6862b0c65) (w 0x7bc1978a388ca3 0x3a409846538342 0xb8c1a084a28cab 0x1a360a5816a8cdb)) (q (w 0x32234cc1850f15 0x1bb60c2809d0542 0x133a37ec4491339 0x52c06c47238e3a) (w 0x23de49a84d091eb 0x18b442f89e510a1 0x74c4e5830710ba 0x58c09689c5074e))) (q (q (w 0xf2c1c48a089237 0x2a8c14c853d10aa 0x1dcc0f986df105e 0x11244f287071092) (w 0x2144316885f08f6 0xe9c0e9894f10ba 0x246c2f889c50a32 0x26660b185170bbe)) (q (w 0x26764f28a1910c9 0x31c0c381250ff1 0x296402c80690f36 0x21d44528847140b) (w 0xa9416c4a0b933a 0x63405280371382 0x1a43c780c70186 0x20e44338a5900b2)))))))) (q (q (q (q (q (q (q (w 0x18b424b8a0b1322 0x1934118826f03ee 0x27141d381d30c96 0x10d421583f107fa) (w 0x177c2f88497077a 0x1540d089030a2e 0x31a052c38302c6 0x1a419f8799031a)) (q (w 0x9dc52c865100b2 0x2114118823704de 0x240c26381d303fa 0x2a8446342378342) (w 0x8dc3298a8d0fbe 0x1541c183a70bbe 0x271428d85190a2e 0x238a11bc8a302c6))) (q (q (w 0xb5c129823f0626 0x8dc15881f7151e 0x10d44cc8903014a 0xef41fe84310856) (w 0x68448d85f1092e 0x145c02a83830bbe 0x12cc53240a582c6 0x20e450c8836846f)) (q (w 0x19461c489fa8c97 0x2a8a11bc5db046d 0x12cc3ef46538dbe 0x1c9439884f89207) (w 0x2666386847a9237 0xf2c372c6e50eaa 0x282e1c7853b1383 0x231c328853d1381)))) (q (q (q (w 0x271428c83a71416 0x7cc42288b10a2e 0x270603f80c08ca3 0xfc445184490ca1) (w 0x194602a8383077a 0x13f456184650c6d 0xe7c1d0803f001e 0x18de23285d4873f)) (q (w 0x8fc0e682b7001e 0x13ec27f86090ae6 0x8de07982369433 0x282a513c8a90fae) (w 0x8dc3e3894d0892 0x25360348a58846f 0x2922505c9910f1e 0x56c0b78a338952))) (q (q (w 0x5be09982370306 0x5bc44d894d0f25 0x94c12680c31416 0x4cc09c800f0082) (w 0x8dc50541338466 0x4cc050809b144e 0x10d4215864b14fe 0xfc41cf8a190be2)) (q (w 0x74c1d383010ca2 0x11940d082bd03ee 0x7cc1de83fb001e 0x14644e28163014a) (w 0x1541c185df0a2e 0x4ce50588388137 0xc0401680350275 0xba4251815a805b))))) (q (q (q (q (w 0x5c430585d5056e 0x68419989d102ce 0x289a01ac0550706 0x4cc01a8139846e) (w 0x119404d802d1382 0x10d421584c7001e 0xe7c50c862d0be2 0xe9c180865107e2)) (q (w 0x1541de83fb03a6 0x7cc0fb89c502c6 0x145c28c80a5057a 0xb60d085df0706) (w 0xd60a5815106d9 0x22a45518a57155d 0xe9c4c888390dfa 0x15e451986108137))) (q (q (w 0x3641b685cb0466 0xccc4e8803512a2 0xae4177809b0272 0xe7c50c802d003a) (w 0xaf40d086510c5a 0x10c41fd83f103ee 0xe0c1de85f1086a 0x2940f9851900aa)) (q (w 0x177c0e983a7138a 0xb60b183010a2e 0xc0401ac4970be1 0x26e2ef851702c6) (w 0x26c01683fd0779 0x13ea016c0550706 0x26e2b88a2114de 0x1b9c5208aa710c9)))) (q (q (q (w 0x1a443aa87250d6e 0x1a2206ccaaf0d1e 0x4e635881338ee6 0x54641889e51071) (w 0x56e1d381d31339 0xa743c7808b018d 0x1e3a0b7c3770506 0xca414e87d3031a)) (q (w 0x1b0c0b789b706ee 0xd3452086b10ee6 0x10ac0ad8867054e 0x1541c183bd086a) (w 0x2940b189c503a6 0xd4c49c415b805a 0x61c31d87e90652 0x1a43c580c7031a))) (q (q (w 0x219452c844900b2 0x5be14c861313ca 0x30c50480390741 0x1a406c878f1152) (w 0x1bf452c853d00b2 0xe9c14c816f112e 0x10d421583f10706 0x56c0fe815104de)) (q (w 0x145c1d381a103a6 0x2940b189c50a32 0x1541c183bd005a 0x19b41a587f881b3) (w 0x1fe20adc2a71446 0x22cc43a8125062e 0x18ec0c187f882df 0x1c0c50d8237824a)))))) (q (q (q (q (q (w 0xa744f442e990ea 0x61c0c1879b0c76 0x1ae4511834b0ff2 0x5bc17487250d96) (w 0x27141d381d303de 0xb443a80a502c6 0x9bc502416f9166 0x22940b781fd108e)) (q (w 0x74c31688b310ea 0x58c4e283a70342 0x10d42158431005a 0x36402a8383077a) (w 0xe9c4f1815a81b3 0x8da0adc8b3098e 0x21d414c815b0942 0x56e1d388471166))) (q (q (w 0x63438d8a5b0f15 0x1284383863b0ee6 0x219a0b7c9e508f6 0xa640b782379386) (w 0x2940e9823682df 0x53c0b54237805a 0xde41a983210fd2 0x174c4e8840306ee)) (q (w 0x286c435863b0136 0x1b0c34486fb155e 0x279423d87070ee6 0x54414c816f046e) (w 0xaf428c8383074e 0x8e4118815b076e 0x1540d081fd04f2 0x125c2f883090c5a)))) (q (q (q (w 0xb406c85170bbe 0x74c4e28163014a 0x74c4f288b08137 0x288a06cc873074e) (w 0xddc36187730d62 0x1e643fb829d0696 0x5e20a8c18d0306 0x4f43fb88e90296)) (q (w 0xe0c02a89d1024a 0x31c3cc415b8342 0x29644a6842b00b2 0x9dc0ad88a3077a) (w 0x8740fe884504f2 0x6840e985f10612 0x58c02a8383074e 0x21cc2ef8517138a))) (q (q (w 0x56e04d88b1005a 0x3540a586210c6d 0x1fdc4a8817f029a 0xfec2188435024a) (w 0x6840ad8497077a 0x236c15e80550706 0x14644e2816301b2 0x29401688730bbe)) (q (w 0x74c0a8809b1162 0x294016809b10e6 0x265c50d402d82c6 0x54622480d98966) (w 0x12820adc7df1146 0x17c418488450532 0xb43ef815b092e 0x27140b180a50136))))) (q (q (q (q (w 0x50a016c5df0a2e 0x296046809b830e 0x11d20adc0cf02f5 0xc6c2ea416381b6) (w 0x16409d416f863a 0x87618a833c82f3 0xc2411bc0910289 0xa5c1bc42e9892e)) (q (w 0xc7618385f0862b 0x236a19ec253067d 0xe7e01688bf0c62 0x842250c4950639) (w 0x1dcc39545178d26 0x174e31788bc8a33 0xb41cf860b8c5a 0xd740aa8180873f))) (q (q (w 0x18de1a9861882ab 0x13ca31dc30105dd 0x4c2325c2cb0b7a 0x1ac29e821515ba) (w 0x19b61db84988ca3 0x1a3e29e806b0429 0x187628685b90c39 0x1852358c0e70f95)) (q (w 0x14643b846e78afe 0x1bf64ad85ae8a33 0xa8a474c7650eed 0x24e6138836d0466) (w 0x2536118823306d9 0x177c2a084e30a45 0x270650983d0933b 0x270e1588ab51581)))) (q (q (q (w 0x27162eb838f08ed 0x17c2383c1330e0d 0x281624889d18a9a 0x8cc15981cf05a9) (w 0x282e02a82f09413 0x25a2509c4330b31 0x143250cc58b0b1a 0xf32513c5a912ba)) (q (w 0x138c28f4a3391e2 0x12442a385f09473 0x29963b28750948f 0x16ba536c7390b52) (w 0x29b42874a6f8e9a 0x29fe027814294db 0x13c2541c8eb0b51 0x23a439c49939326))) (q (q (w 0x1dc6489877091d3 0x11da39dc7550e75 0x244e1e08a710902 0x2762099c1330e69) (w 0xe9c2934735810e 0x1c0a4ecc1d30afa 0x1d5439747039236 0x50c017813e8e5f)) (q (w 0x177c2a085f09237 0xb5c189833c951b 0x40416e433d85b2 0x1b8e53286e29543) (w 0x1a422683d10b62 0x2a9e0fb82ec94cb 0xb72554c14d063d 0x1472017c02f0062))))))) (q (q (q (q (q (q (w 0x9c44c24ab18afa 0x2616028852284e3 0xf4255ac5d105a9 0x174416c4ad3889a) (w 0x191e323800a95cb 0x5fa575c1fb05e1 0xc4c1b64aed815e 0x26861b289a095df)) (q (w 0xbb2578c1cb05b1 0x9dc1784af384f6 0x186a57ac2b111c6 0x15fc1ba89439286) (w 0x180457a823e95ef 0x1b8c1e74af98b82 0x1b8e226857f0b5e 0x238a57dc4df0a1d))) (q (q (w 0x2bd45774afd8bca 0x2adc16c4aef91c6 0x2bfe14c8af6956f 0x2bda580cabf0799) (w 0xd041754af786a6 0x186c582c1d31607 0x2c2631888b0960f 0x5fa366c6cf0d99)) (q (w 0x9e61b182eb04f2 0x1442585c9a111c5 0x2bba586c3ab09be 0xac416b8af51462) (w 0x2c2e2f18b0a961f 0x1752588c29b0f31 0x340834b1381a6 0x23a430d4b15802a)))) (q (q (q (w 0xeac2bf8513162f 0x1ce63b287389633 0x2ac258dc6310f79 0xeac23d4ab1874e) (w 0x1c0e3818470963b 0x1b4a58fc3a707bd 0x1b4e1cb83ef141e 0x21ca507c2b11255)) (q (w 0x2c8e3fb8b21824a 0x2c963f9812510d9 0x2c9e451838f118d 0x67c01b8255039d) (w 0x181e2b386069653 0x13921dfc383077d 0xe0c1de44e5870e 0x11961c28464877b))) (q (q (w 0xe821d2c3810749 0xe041d143a18702 0x7f60d081fc8747 0x7fa100c1a10401) (w 0x158c2cc41ff8342 0x15e62b085788b33 0x73a2bdc5610af5 0x67c0e641cf833e)) (q (w 0x7460cf81d0839b 0x29da543c5e1150d 0xc6c06a4a778702 0xc6e17c8a0e81ab) (w 0x284a138c19f04e1 0x15642b74a0f8ac6 0x79e0cc81e68adf 0x7a20f1c19903c5))))) (q (q (q (q (w 0x6640f241e98332 0xabe0cd82ae83cb 0xeca1cbc37b072d 0xdf41da43b386fa) (w 0x16462ad8590876b 0x6e2270c55d09c1 0x1f44da41b9832e 0x284e2ed8a88936b)) (q (w 0x11ea4e1c2fb1385 0x178431d4a8988fe 0x291e2ef8a468c77 0x258a586c52d1619) (w 0x179453a496385fe 0x27f62b089fc94eb 0x36211dc23b1411 0xa6c53240d988fe))) (q (q (w 0x29962988b189413 0x28c250cc55b1431 0x14c43714a3195ea 0xd6e153835a8dc7) (w 0x2a47cc19711f1 0x18e400546438c86 0x2e320800a8c73 0x8ba320c695045d)) (q (w 0x1a6c11746958d2e 0x1a5e350826c845f 0xaba136c6a304d9 0x1bac1f742af8d4a) (w 0x1a8637783ee8d37 0xfba351c6f107dd 0x1bd421443ef8de6 0x10a637b84288d4b)))) (q (q (q (w 0x138224fc713093d 0x1d742df44e18e52 0x1bbe3af85be8dd7 0x17ea2dfc7610b7d) (w 0x1dac2fd46f18eda 0x19ee3b9867a8bf7 0x1baa352c7730d49 0x1d5434b46eb8ede)) (q (w 0x10a63aa84288d2f 0x1972377c7650ddd 0x1c94338465d8e4a 0x19e636786788ce3) (w 0x1902136c6cf04d9 0x1da431c46418ece 0x1a563b486948c73 0x1a0a34dc7690d35))) (q (q (w 0x1d8c36d46838ec6 0x2e3a4800a8d9f 0x1a82117c749045d 0x1c6432c46a18e92) (w 0x1b5638c86d48cb3 0x1a8a321c7190c85 0x1b0433b46a38e32 0x1a1e36086868cef)) (q (w 0x7232dc6c10cb5 0xfe400e46c1911a 0xe161c2801c87f3 0x721c0c3810039) (w 0xe0c00e46db9012 0xe1e1c3801c8707 0x721f9c3f30039 0x20d400e43ff87fe)))))) (q (q (q (q (q (w 0x1bd6442801c8de7 0x7237bc8790039 0x225400e47139122 0x1c9643e801c8e33) (w 0x72394c8630039 0x1eb400e47499112 0x1d76440801c8eab 0x723afc84d0039)) (q (w 0x6c201401d8f9e 0x4e00984028037 0x1b0200bc0170805 0x6942724403904a) (w 0x3560d180d489cb 0xe1a360c1950db5 0x67427041a5834a 0x13863fe86f2870f))) (q (q (w 0x1bda36dc81b0de9 0x20a438946f3901e 0x1bde41687188deb 0x1ca2389c8130e49) (w 0x207c3a44719900a 0x1ca63d187548e4b 0x1d7a3a4c8170eb9 0x1f1400e47559002)) (q (w 0x1d7653a82ea803b 0x28223afc5d913ad 0x153c4ee47618a7a 0x192e0d7864a8ec7) (w 0xb1a3b2c1af09f1 0x1f7a3b3c1af12ee 0xaa44fc47698652 0xb240d6876b8556)))) (q (q (q (w 0xc40e7476d858a 0x1d9a3b7c2d9156e 0x1d9e2ec89870e5a 0x7cc3b9c5e50a45) (w 0x15fc5838afa8f5b 0x70c15a82d88f9f 0x20964d089729013 0x20d642783ab10ad)) (q (w 0x2292426c57f10ad 0x21d2431c8c9071e 0xe121a5c3530696 0x13ca1c2c5c503e2) (w 0xb522e2c6ab0e5e 0x8ec15988798076 0xb7459481708477 0x220622483d090fb))) (q (q (w 0x85a442ca9107a1 0x111c54f48898d26 0x24b42eb8470911b 0x39c0ba83789123) (w 0xce43e982990966 0x5d645885d70642 0x27e244ac92d08ed 0x8424b9c1d703ba)) (q (w 0x43c531497783a6 0x15fc0ed850e93af 0x111c1f749dd89be 0x17343084a098882) (w 0x27404f82db0af2 0x169a53ac1711652 0x76c57d4a918ad6 0x13444ac85b0953f))))) (q (q (q (q (w 0x2c1e1598aa892b3 0x16a258cc29906f1 0x842595c5590ab6 0x1d62596c199032e) (w 0x12ac1f74b2f8ce6 0x2cce39384ce9663 0x198e095800b0cc5 0x1d1635187450add)) (q (w 0x2cd6030805b0c8d 0x12ac4d8891f0995 0x15ac2c283ee966f 0x191a59cc5b10b5e) (w 0x8540d881d9021e 0x2cd60878b35042e 0x1c7259dc4ab0995 0x12a45744b3d959e))) (q (q (w 0x36c0d382da967f 0xcb411786bc9683 0x4c45a08216845f 0x2ce2196ca07144a) (w 0x1af659a89b11412 0x186a256c4ad0995 0x2640644b3586b2 0x2d062dd82e29673)) (q (w 0x16142fb84b112d1 0x26c430d86190992 0x1ac1c783d09687 0x4c00b86f6968b) (w 0x15a42d34b4791b2 0x137c2bf850c9693 0x4c22a80c89697 0x2fa5a6c0990106)))) (q (q (q (w 0x13425a7c0ab013a 0x13cc40c4b51888e 0x275a5a9c197033a 0x98c30b49d78232) (w 0x97c5a08b5584c2 0xd541714b5784c2 0x199c1f74b59855a 0x2d760fb89fe96b7)) (q (w 0x23425afc55d09e5 0x2d760d088d916ba 0x6842b1827b13fd 0x2d8e2de851096c3) (w 0x2d960cc81970425 0x2bea5b3c04b0a21 0x4c2131c26304be 0x2d9a5b4c06101d6))) (q (q (w 0x10f454c4b678092 0x102c20784f896d7 0x157c2ad861496db 0x2dc620784f096df) (w 0x2dce26784230c29 0xe025afc55916bd 0x37423a4b75807e 0x6c4030821696ef)) (q (w 0x4c456e821696f3 0x2dee1a0861895bb 0x13c25bac19f16e9 0x185a5bec5590aba) (w 0xa3c34e4b7f8bee 0x5c3894b81850a 0x2e0e457801b0026 0x27be26789ef07a1))))))))) (q (q (q (q (q (q (q (q (w 0xddc5c2c9db0429 0x27c64f884d0970f 0xdda530ca610261 0x180430849439286) (w 0x2e2e12384f29713 0x73a5c6c57d0c29 0x2e3e17d8a791386 0x298a5c8ca6106ed)) (q (w 0x2e4e089810d16d2 0x2e3a5cac3890799 0x25365438aef129a 0x1cfa577c01716e9) (w 0x39c5744b978d76 0x25543444b998966 0x236400d8b4692ab 0x2e6e3be861a968f))) (q (q (w 0x18aa5cec57d0c35 0x7fc178462b8866 0x68c0cf82d4973f 0x4c447084ce9743) (w 0x18f61c4863c9747 0x2e9620983a507c5 0x148c28e827b03f9 0xf942098460974f)) (q (w 0x13962b284e48827 0x2ea61f2803307b9 0x2e1a5d5c3a507b9 0x281c4ef4bad83b6) (w 0x29e419c810693bf 0x21e416b4baf951e 0x2ec612b861090f3 0x1852565c92d1595)))) (q (q (q (w 0x126248fc4cb123e 0xd8c5534bb3898e 0xbec2f0894c954f 0x1c4c05580be929b) (w 0x2ba25daca3d030a 0x2ed43e98bb78966 0x93459480db129a 0x2e3c4e18ac105ae)) (q (w 0x80c31681750bae 0x219c17d82b11152 0x19c3c780591162 0x2ee61a98942976b) (w 0xa64196897b11c5 0x22a45da81750a72 0x219c17d82b10bc2 0x1d4c35e41758916))) (q (q (w 0x1b1c3648905140e 0x22cc1a683770d86 0x204429c82991376 0x5d445488ad10f6) (w 0xcb608a87ec82eb 0x126235ec42d0b31 0x1341d9497b825a 0x1cc44d28470809b)) (q (w 0xd240ef82e28767 0x108c210850c8e63 0xe9c1e549bb899e 0x74c1418224976b) (w 0xdec1e588769777 0xe7c28f4bbd86fa 0xe7e2ee86130a3a 0x2d25dfc10105ad))))) (q (q (q (q (w 0x9f60be817b04fa 0x1dd25e0c3fb0982 0x2340a24bc38dd6 0x3e403d84e0978b) (w 0x2f1e39a813f0286 0x186a5e4c495027d 0x17945754bcb8ef6 0x1b8e1d586e2979b)) (q (w 0x7fa4c2c04f1309 0x146e02a827b0a36 0x23720a2c07f0289 0x6343c34bcf91de) (w 0x1cc04d4bc7978e 0x2f461a989568137 0x16bc5e9ca9b09a1 0x2f5e57284fe97ab))) (q (q (w 0x1b4656686d1072d 0x10942c385f712d1 0x241423d861b0c32 0x16cc30c4bd991de) (w 0x1c0e1c7870297b7 0xb628e802d0a3d 0x23742bf870f1795 0x2f761b1863a9797)) (q (w 0x211a52ec5d714b9 0x1fc09d4bdf8c5a 0x138c27d407f81fe 0x9bc05f4be18a82) (w 0x2bca5f1c1fd015e 0x3f42704af384fe 0x2f960fd899c89c3 0x132a586c9ad1619)))) (q (q (q (w 0x138c0164a2b9456 0x1a925f3c5df0a82 0x23bc2c283a912de 0x249e493850c8d4b) (w 0x26524b7c95b0b4d 0x137c2968be9871e 0x10ec2d74beb8bae 0xf3e36f83ce97db)) (q (w 0x11da5f7c8e90c2d 0xcd454549939326 0x2fc614e85ae9517 0x2fce244838f08e5) (w 0x2fd626f852b09e5 0xb8a270c10509c1 0x17525fbc1990336 0x18c44474bf989c6))) (q (q (w 0x3b42ed847697f7 0xdf42948a9297fb 0x223a5ffcabd06f6 0x2f9a600c8930c5a) (w 0x186c4418c038afa 0x2af43bd88871546 0x12cc2654c059796 0x26241644c0788fe)) (q (w 0x302e0e182dc9813 0x10bc0bf4c0d8606 0x304607982c8981f 0x2eaa609c2570399) (w 0xc244b84ba99752 0x2eae23f887a92e3 0x28a61bf837b1451 0x186a28bc5170e65)))))) (q (q (q (q (q (w 0x1dec1bb84cf0b46 0x23bc38786cd0e36 0x3056544847f0e22 0x26fa60bc6af0e65) (w 0xc1c16b49bf830e 0x1d6c35382c89833 0x3076045813a9837 0xa5c1bb4c1f830e)) (q (w 0x23f4474850c9843 0x23a61bf837d0afe 0xdec1be84891525 0x23a629988e89527) (w 0x15fc1a68b170a19 0xdfc1be862d1126 0x28841d084fe9847 0x13c447585a6984b))) (q (q (w 0x12145ff8998984f 0x26661be854710ee 0x212c41985391451 0x2f9c18e83091106) (w 0x16cc08e857d0f56 0x1dec1a689410c36 0x17c4384870f0e5a 0x28a654489990bbe)) (q (w 0x273a5fec37b17f9 0x16ec39f8bff8d76 0xdf42bf88e90a2a 0x23a61a681db06fe) (w 0x15fc614c34d0c35 0x25c624b89709857 0xb8411282831285 0x1ddc39c851503a6)))) (q (q (q (w 0xdfc1be857f1856 0xa9c3754c2b8612 0x30be12d857a985b 0x136a618c4e309fd) (w 0x302423b4c338986 0x30d639d8b4a9813 0x16ba61bc5490be1 0x2446154c398532)) (q (w 0x2f2c29988771066 0xd342ef88871846 0x184c319811d0f56 0x30ae4308bfb10fe) (w 0x221a61dc7530b59 0xc2441988e91452 0x4743d5837d0be2 0x30ac4308bfb10fe))) (q (q (w 0x1c3c2248c0491d3 0x125c23d88770e1a 0x221a514c37d08fa 0x23a429489991846) (w 0x18cc08e87ab1452 0x2fec43f8613069a 0x23c45de486190c2 0x112424288dd0a62)) (q (w 0x218460048e990ee 0x26664d6851090c3 0x186a5cdc6bb1735 0x218443d4bbd9242) (w 0x3006048876e90c3 0x88a602c07b0279 0xc042f84c2383ea 0x30f60e982149857))))) (q (q (q (q (w 0x13ea61fc2b105e1 0x2182620c4ff1826 0x7cc1114c438602 0x311e03d8142988b) (w 0x25864308c4312c1 0x310e31888e910fd 0x223a624c6cd06f1 0x15fc4a14c439886)) (q (w 0x221c621887a9897 0x25864b08a8d0a9a 0x2582621c97905e9 0x1d724b0c8610602) (w 0x2184445880b1342 0x313412b84fe989b 0x2184180854117c2 0xd045144c4d89c6))) (q (q (w 0x21fc43d82570eba 0x12542a08be109fe 0x21844b0888b0602 0x28a6626889309c6) (w 0x125c43f88e910f5 0x25845148887092a 0x14dc3728a9291d3 0x258623f888306fa)) (q (w 0x11ec4438c350e19 0x18b42f888930a8e 0x1784441837d111e 0x258443b847f10c2) (w 0x30d629485f09453 0x258443b84971452 0xc0447488610bc2 0x21fa474c87b10c2)))) (q (q (q (w 0xbc2474c8e917f6 0x2eac43f496183e6 0xa941644bab97f6 0x2a4e549887e989b) (w 0x2eac627c37d08f5 0x2af45fd8a929757 0x21ec43b8bab0e1a 0x2a4c24b8a289527)) (q (w 0x28a65fd887f10f6 0x125c2f0854d1855 0x21845498a291757 0x21842f08c351453) (w 0x2fee62288329527 0xe8c53b853b0066 0x14a447488611106 0x125c43b8531110e))) (q (q (w 0x2fea1d1ca291526 0x2184019803f0a7a 0x9fc11f4a778a52 0x6fc17882eb056e) (w 0x2184445880b03e6 0x202c29e88329017 0x29dc1d0841709fa 0x221c1d18be709c6)) (q (w 0x125c43f88770a62 0x28a42948a93092a 0xe8e47488610bc2 0x202e0e180fb05b1) (w 0x50243bc0910285 0x1a0c0f448879802 0x95612a81cc91d3 0xe8e43083010745))))))) (q (q (q (q (q (q (w 0x28a617b81c31421 0x29de45184811161 0x1662549c361160d 0xacc16a4b0784ea) (w 0xebc5444bfb8386 0xd62ef80349803 0x30d62598a4f1435 0x73251ac5e51469)) (q (w 0x99c0f14c51807e 0x1eb2629c50d0a22 0xccc5c44c5589c6 0x3d43234b89847e) (w 0x6c3944c5781c6 0x31663dd8013002e 0x316e2298459002d 0x2ada3b5c76b0591))) (q (q (w 0x151462a4c5d8206 0x1a74093864298ab 0x318621083b498bf 0x318e4e781391659) (w 0x3196415862d104d 0x20641c7853709e9 0xd3430d857d17ce 0x1acc396819d032e)) (q (w 0x2502633c6bb0efa 0x237440e8c670b66 0x1aec3be86b90e1e 0x6545874c6798ca) (w 0x2d6a634c5e11046 0x12c425581290b0a 0x1ddc26489410c2a 0x66c3ad86ef0e36)))) (q (q (q (w 0x201c0ce8009000e 0x200a5adca2d1042 0x1324587872717fe 0x6642ed846f0ffe) (w 0x36c41181950336 0x2d943fd446f8c26 0x20641e283c318aa 0x2d961d38a5d08e2)) (q (w 0x20641a98b9d17cd 0x15a433084f70252 0x12c423686110d36 0xb1c1908b650952) (w 0x200c40e8c690ffe 0x1a944e78a8911ba 0x24b439688ef120a 0x1c6c35d86930d5e))) (q (q (w 0x66c0cc87270e3a 0x6740cb8009000e 0x184c06d8821100e 0x11245ad85f50be6) (w 0x11242378009899e 0x179c24b880d1022 0x209c096847d0bde 0x209c096800888df)) (q (w 0x318a004c44908fe 0x1fec401853d0532 0x66400483090602 0x252440140098336) (w 0x66418483010ff6 0x260452d44f78336 0x1e141a985e7853a 0x19860c1818d0fc6))))) (q (q (q (q (w 0x1f0c10782f3180d 0x2443fd86610532 0x66423f8009101a 0x50402c813f032e) (w 0x1ffa004c0db09ee 0xca41a08803150e 0x1aec1bc8377139e 0x25260cd81990d9a)) (q (w 0x1e14224808d1019 0x25243938a5b099e 0x1fea330c6610f86 0xa7414c87850116) (w 0x2423586609293 0x4fc0a089491022 0x319406d846f09ee 0x205431888268013))) (q (q (w 0xbcc26740098012 0x125c633880c85e7 0x1bbc3bb861888d7 0x95c30885f308df) (w 0x293451e8339175e 0x2e6425487c3104e 0x28c411f80db15d2 0x2bd43f1834106ba)) (q (w 0x175c2458117150e 0x67441181950336 0x204409682fb0bc2 0xcdc41344f79032) (w 0xd7411f81c71582 0x45c5438af50fc6 0xbec2f08823032a 0x18c440a433789ee)))) (q (q (q (w 0xcde19b817489ef 0x198617d85e115e9 0x1394377c3191625 0x7c40f9823f0d82) (w 0xac441181950376 0xcdc27b49498bc2 0x1b0407d83378f42 0x20ac17889490ff6)) (q (w 0x270c16b85e10c5a 0x208c33089ff05aa 0x2c4e17d82b1032a 0xac416b89c3020d) (w 0x11f45744b5b85f6 0x113c4af8afa96cb 0x26c3c282990afe 0x205425985d716ca))) (q (q (w 0x6643e18b5b0c62 0x7ec40e852f01b6 0x541b688190ff6 0xbc44a4823b1626) (w 0x270c16a85e11056 0x208c33089ff05ae 0x18b417d82b1032a 0x8ec08083368477)) (q (w 0x20ac17889490ff6 0xb5c4e185e10c5a 0x208c33089ff05aa 0x8ee17d82b1032a) (w 0x2f945dc857f1039 0x270c51e86c11416 0x2684415835d0fc6 0x1fec0e3823f0532)))))) (q (q (q (q (q (w 0x19844ff82d50386 0x8ec15881951046 0x41a19bc5e105f6 0x14cc40e8bf901a6) (w 0xddc3638a07165a 0x24145e847858532 0x132c40e871b1293 0xbc4259848903f6)) (q (w 0x2eac40a86c1101a 0x1f0c3c2863101f6 0xc6441587e3066e 0x8fc4d087fb06ba) (w 0xb5411d81c70386 0x19844ff89c305ae 0xac441181950682 0x65654382fb0bc2))) (q (q (w 0x8ee03382971721 0x59606381650185 0x6740cc83ab0a21 0x19861a0863a866f) (w 0x13d20cac195104d 0x6740cb86c1871e 0x1f0e0fb8a388f0b 0x2b0a3f1c0670261)) (q (w 0x2c5c2874823838e 0xd3451cc57f12bf 0x273a51ec19d0332 0xd340cd81991736) (w 0x1992589c1951006 0x200c1a6819b0332 0x2f9c5a9859d032a 0x18c440a8b130afa)))) (q (q (q (w 0x1ccc35d8bf68ccb 0x654401834d0cca 0x18b44158a3d103a 0x2fda332c1951006) (w 0x27d24a3c377128e 0x664316882b069a 0x16cc0ca88030336 0x4743d046658cca)) (q (w 0xc142f8881108d6 0x177c2948631102a 0x1aec3be8957103a 0xd340cc819b139e) (w 0x11ae33281951006 0x11ac3fd8299128d 0x20ac0ca8803069a 0x105c1d041958c5a))) (q (q (w 0x199622584d088d7 0xef20cac195104d 0x4ea4a3c51f0866 0x251c3d64a3d80f2) (w 0x1e164d787849627 0x26be2f082ff0be1 0x206211bc493046d 0x2d425a9c81d18aa)) (q (w 0x1e1419b4b5b8962 0x154c40e8819101a 0x176c29485490a9e 0x1e8219bc1950ffe) (w 0x66c57182cb0012 0x6543ff85db032e 0x3b456283e08f0b 0x2eac0fb87a10d7a))))) (q (q (q (q (w 0x20744068be7133a 0x14cc29e881900b2 0x83c40183a70a52 0x29045448b2d148a) (w 0x23cc4778ad5134a 0x1e1435386ab0d5a 0x176c0cb81990532 0x206641581950ffe)) (q (w 0xf04038865b1411 0x17d40988a5b099e 0x1d6c33889330932 0x200c35386ad135e) (w 0x1e84076811d0596 0x65c00380050336 0x176c4108807033a 0xcdc41581950ffe))) (q (q (w 0x18c440a88190ff6 0x2d4a002c8270c5a 0x25c4406838f11ba 0x11dc40183a70bc2) (w 0x23bc4d28a411512 0x2435386ad11e6 0x1ffc2ed81990f0a 0x20643fd8005032a)) (q (w 0x18c431688151056 0x11fc27b4005904e 0x30aa002c005104e 0x17d437540078bc2) (w 0x656210847a8013 0x2aa20cbc5e50f85 0xe245f04199856e 0x6764c484748337)))) (q (q (q (w 0x28d201fc03f0741 0x181c2ea43378c02 0x13de0b780d5029e 0x1eaa002c0051021) (w 0xdfc1c343a38746 0x106e20d8c2e870f 0xb2303cbfd0745 0x1794553402d8bbe)) (q (w 0x1e862ef8bf88f0b 0x202a01ac5470069 0xbf451e47ab8606 0x1fee29989dc8f87) (w 0x1d923ffc52b1695 0x176c44a47658bb2 0x201e29d8b449007 0x192a3a2c5590e89))) (q (q (w 0x170c292464b8bb2 0xad43d545218a42 0x1eae2978a9e8a4b 0x1a92403c48d100d) (w 0xf45d246a5887e 0x2cc4238480b87c6 0x110c21e805f18ae 0x110e00283cb079a)) (q (w 0x203625584b107dd 0x137c0d785d909e9 0x205600d8aee9023 0xc340668b6713f1) (w 0x84416582c704c2 0x1aec34986af1446 0x98600281db054e 0x9841088245058d)))))))) (q (q (q (q (q (q (q (w 0x76c15386930d5e 0x9ac4aa8210848b 0x1eac0ed852f04c6 0x2d9c066864284c3) (w 0x1cb416584f50052 0xa9c2ec868b130e 0x6bc26f82df10c2 0xb2a131c0050a5e)) (q (w 0xa9c35782450042 0x13ca122c2df10c2 0x91612287330b3a 0x1a7413182130422) (w 0x137c0ed852f0bb2 0x156c0d782a704c2 0x912130c0050f56 0x8443d5855b0bb2))) (q (q (w 0x137c0ed852f0426 0x98e0db82ca848b 0x12041c789c108e1 0x167600286d084d7) (w 0x297423b8c571019 0x13d2368c0050bb6 0x20662ec82cb182e 0x185432185870d39)) (q (w 0xb2c2dd82ab0552 0x2076002856d09de 0x143a410c54f0441 0xeac2864827952e) (w 0x17524aac4df1057 0x1fda4e0c5fd0bc6 0x1ef443988db0636 0xc0c5df431b90ba)))) (q (q (q (w 0x1e40f8822293bb 0x54006810a93f3 0x4441d789f68217 0x5624fbc00508f6) (w 0x5660bf81810306 0x14566865f01ed 0x516081814481ef 0x175232fc5950a41)) (q (w 0x3da311c6230c3e 0x2a5e08e8121024e 0x2a7e12f82670b5d 0x1d12553c72d0c95) (w 0x91e2d385af048e 0x186a571c9210dcd 0x15b44b446fd8dfa 0x1427a84f3081a))) (q (q (w 0x2cb62fa861495df 0x2862598c6dd0769 0x145a14a19800a 0x1db6002876c9687) (w 0x2b324b9c00512e5 0x140054acd800a 0x18e600286388017 0x298a323c0050c8d)) (q (w 0x143214a63800a 0x1a76002869c8c87 0x2a5234fc0050d3d 0x143204a95800a) (w 0x1a5600286948c83 0x25a2331c0050cc5 0x145c04969800a 0x8be002822e968b))))) (q (q (q (q (w 0x275a5a5c0051725 0x145ec49d7800a 0x1dae002876a96a7 0x317a5b2c00518ad) (w 0xd4c1b94005800a 0x2e062a789ae96cf 0x2e4603c81f10449 0x2e4e2a4854f1181)) (q (w 0x17c45ccc5df10d9 0x22c3ca4baf935e 0x20345744bbf8f6e 0x2b245284bd98b0a) (w 0x2fde1a986190b66 0x2fe6321868503c9 0x37c0bb80470c8d 0x5da06fc0ef02be))) (q (q (w 0x11e5b28149008e 0xfbc33b80df01c6 0x132c2678b5b0846 0x24cc361867b0ab6) (w 0x1a140f140df8d96 0xfbc33b804681df 0x3cc2668423088e 0x18642fb855b08ce)) (q (w 0x19ec066861b1362 0x24cc07683a306a6 0xd4c1b986c30d96 0x24b4303404797ee) (w 0x11c1b986c501be 0x26c430c85f717ee 0xbc2023c3530c36 0x3b452840df91f6)))) (q (q (q (w 0x57e18080348293 0x138c0f985450a3d 0x108e07687a882ef 0x119e45481af1071) (w 0x13362a98091044d 0x19de451844b0f31 0x19ee3be86cd06e5 0xfba023c353008e)) (q (w 0x7ac11f4bf796ca 0x17042e6860105e2 0x15fc295895e97fb 0x2b3432b4bff89be) (w 0x6bc615c071182f 0x19fa617c2cb04c6 0x8c33fc1b90c86 0x176c55c8c2f0416))) (q (q (w 0x22c0a1420b81da 0x1a0c0f14c57831a 0x112437e4683952a 0x318e22485ae98bf) (w 0x2fa2632c4ab15d1 0x5c3a44be989be 0x319e45d801b0026 0x1084634c64707dd)) (q (w 0xa41c980cd0096 0x11d4238847b0992 0x1dec496870b1266 0x31ae2eb87750eee) (w 0x31b625f84bb18b1 0x31be21e83a90795 0xb5401782b50e51 0x31ce0d782ca98e3)))))) (q (q (q (q (q (w 0x26d411280890e51 0x152c28f4c758a96 0x5c263bc5d10b8e 0x2a1263cc25b04b2) (w 0x9c33f4a858342 0xe1a33fc2c70592 0x31ee1d583ad16ca 0x29e24a2c6391289)) (q (w 0x33407b4c7d85ee 0x292e0f58a4a98ff 0xbfc2f082eb05de 0xbac52588249903) (w 0x176c1948c109497 0x320e1c58c689823 0x13f24b0c5e512c1 0x15841fb84fb007e))) (q (q (w 0x17940bb403f8aca 0x321602883bc87ef 0x85a643c1af042d 0x1b3c1da4c8982f2) (w 0x171c43c4c8b9532 0x323e0ed8a22991b 0xb1c1aa824b04c1 0x23cc4c382a7191e)) (q (w 0x1cb42798689135a 0x14bc26f81af0d16 0x145e28b84f284c3 0xf2a648c2610421) (w 0x191c5984c938756 0x325631888d49663 0x314627e8c5109f5 0x8d62b28561046a)))) (q (q (q (w 0x4fa64bc0ff0275 0x14c0ac4c9981f6 0x325445d4159802a 0x3fc07c8382992b) (w 0x32760c68c9b827a 0x8e4462893f09f9 0x24fe2b28561047a 0x327e4828ac905c5)) (q (w 0x11c2650c2fd05d5 0xac41764ca38952 0x329e31688d4994b 0x1cda654c5e1187d) (w 0xc9c34f4cab9006 0x24ec1b84cad8646 0x6bc2ec8c909277 0x25ca648c52f03b6))) (q (q (w 0xbd2657c2a90556 0x305c0374cb18682 0x305e07c8c1e80df 0x27925b1cb6305c5) (w 0x171c16a49e583b6 0x32d603582169967 0xefa65bc9730421 0x1a7c3a54cb980aa)) (q (w 0x32ee1a383708e97 0x13f265ec58312d1 0x2bea65fc5650ac2 0x330e5218cc18266) (w 0x237446288f11545 0x228401f84490756 0x1ec201403f88fe 0x4fc0a1891b019e))))) (q (q (q (q (w 0x1f743fa818302fa 0x1dec4998c07024a 0x21c41b5834d0c36 0xfc24b85f10bc2) (w 0x23342bf823d0472 0x13142b28563005a 0x2364457840107fa 0xfe31888bb0c5a)) (q (w 0x216c14c8c911189 0xc1c4388843046a 0x236401f83010612 0x22ec01688cd0c5a) (w 0xfe2b285630c62 0x1c6c2dc89ad1055 0x112429884cf15c6 0x2ffc49f44038afe))) (q (q (w 0x2a1c00a834103fe 0x32a42ea81d308ca 0x100411c85670562 0xb4466862d11b2) (w 0x15942b186311176 0x296c61747dd8bc2 0x19cc35789330262 0x1f3c2dd873f0e7a)) (q (w 0x27da49fc52b0dce 0x1c2c2588477072a 0x1dd43bb8c6b125a 0x100c4458557127e) (w 0x44408d85db18ca 0x1b9a49fc48701da 0x1abc4828ab90b76 0x69c23b87050df6)))) (q (q (q (w 0x231427d8cbf0712 0x216c07685db127e 0x121c08e88710fba 0x158c01688cd0ac2) (w 0x1eec31688d90aca 0x22bc31888bb007e 0x26541ca89728fbb 0x6bc0888323064e)) (q (w 0x23144dc8cc309be 0x3b42ed82990a66 0xbfc42d8843046a 0x155c08e887105f6) (w 0xb4466857f1116 0x18b446c85650ac6 0xfc3dd848b0fba 0xfe45786311176))) (q (q (w 0x1a1211ac1d31481 0xfc46a45578c86 0x112424284c8807f 0x15964ae882a8ac7) (w 0x13c43eecaad0795 0x30be24284029117 0x18c445d8c91915e 0x154c4508549119a)) (q (w 0x329c46c803f1086 0x24fc42d484391aa 0x250c4388341150e 0x23144218299023a) (w 0x151c466857f0a9a 0x1f3c43848bb807e 0x1c6c4d689050ff6 0x5640ff47cf8996))))))) (q (q (q (q (q (q (w 0xd343fa887105d6 0xc8457f8af70682 0x1eec3e784a90c22 0x236431984c51176) (w 0x8e42b388af194e 0x158420083fd047a 0x210c14c82030a52 0x23142a388cd098e)) (q (w 0x22bc23f803f0a9a 0x74c557885a82b3 0xd3443882eb150e 0x329c46c88430682) (w 0x112417988c51306 0x210c14c81591142 0x228464888cc8473 0x8f665388d902b2))) (q (q (w 0xfc11e85410471 0x15b42b589688473 0x22842448238847b 0xde20accc9502b2) (w 0x279c373423994c2 0xb1a1fec3ab05e7 0x2eb2200c1af0bb2 0x2a6c63144c5869a)) (q (w 0xfc2f681588ac3 0x5661558662807f 0x159e0d5828f042d 0x1eee0d8839509e9) (w 0x298a3e7c69f1411 0x191a3faca9503b2 0x298a421c1110236 0x1a54340485b80c2)))) (q (q (q (w 0xd1c34e487183ca 0x15fc28948a186a2 0x1a3607c868c915f 0x1b9c45dc5b90a1d) (w 0x21464b48c58afe 0x2356220880c919b 0xf7a0ecc1d90c85 0x1a7246cc3890876)) (q (w 0x260e351893f8356 0x11c2530c1270c8d 0x1d6a57fc39316e2 0x27dc2af822d055e) (w 0x12da005c8ef0016 0xefa116c6a10e2a 0xf8406384350156 0x1a861f684b6855f))) (q (q (w 0x203238acc6108f5 0xa6410a4b719086 0x941e2859c975b 0x31864b98aae878b) (w 0xbc42f285e311a1 0xc9c0d982c48bc7 0x178c0d08b0a9923 0x325601f82f90562)) (q (w 0x325e0fd80fb0e91 0x32542f18c5d156e 0x22dc45f82f90562 0x325603d86f48bc7) (w 0x2cb41da85090eb5 0xfb648283ed093a 0x142608082f9094d 0x329e1c883a918d1))))) (q (q (q (q (w 0x21d2474c8e91529 0x1d6a654c7e10a12 0xc0944cbf861e 0xe8c40686d30cce) (w 0x255a094c4ab0816 0x2be2333c8c5160a 0x7ec2914af9807e 0x17cc5bd82ee960b)) (q (w 0x12d46344b7b8b82 0x85a662c0f1095e 0x21ca663c021004e 0x1efa17cc7bd05f2) (w 0xe2c1f74cc99952 0xa1e1438a949997 0x33360d483270589 0x186421285f507dd))) (q (q (w 0x17d43ad44258c36 0xe3c1c58ca718f6 0x6a447c4c7b81c6 0x15a667c1af054e) (w 0xc3430c4cd18156 0xa2454a4cd38bee 0x103c2b742898526 0xa1e14882868527)) (q (w 0xa461938323196d 0xa1c12f806f0425 0x32de1d18a63152a 0xd161a2834f1529) (w 0x842350c3e90d41 0x25ce1d18973196e 0x17e654a85f90eb5 0x11d423b840b0b39)))) (q (q (q (w 0x127418786f0996f 0x1bc66658470893b 0xc4617183110eb5 0x329a665c2e106e1) (w 0x1f02653c38b075a 0x1141094cd58312 0x10342d84cd78092 0x95601b825499b3)) (q (w 0x33665048cd907dd 0x25ca3adc2bf0eb5 0x17c1e64cdb8552 0x67c58543cd875a) (w 0xbe41588a11156e 0xfc42e887311b6 0x28460708cc485f3 0x8fa66ec5730399))) (q (q (w 0xfc3ae423f807e 0x28c601f8a308ebb 0xcca3b1c03f0ec5 0xfc1974333807e) (w 0x27ee01f89fa865f 0x9c2326c03f0c99 0xfc4d04271807e 0x27fe01f89fe9343)) (q (w 0x2c2a587c03f161d 0xfc4124b0b807e 0x4e01f8012904b 0x6a00bc03f002d) (w 0xfc5a6401b807e 0x316e01f8c5a969b 0x20525c4c03f1711 0xfc6404815807e)))))) (q (q (q (q (q (w 0x2a1601f8a849903 0x2ff2525c03f1495 0x2d64143403f807e 0xe8c531806f040e) (w 0xc461568310850f 0x2512156c2ad197d 0x31fa5acc3a3019a 0x16c25fec3a30246)) (q (w 0x9944744cbf8532 0x337e1a4869c91d3 0x338628481830fd1 0x4c671c01b0de9) (w 0x316e22c845318b6 0x298a49fc643127d 0x1d4c2d44ce58762 0x33a626f84f299cf))) (q (q (w 0x21221b4c369047d 0x3b43f344238846 0x2640204ceb8f3e 0x70c2a88bd68083) (w 0xa542b685b097af 0x33be045878c99db 0x30c2678c08f07c1 0x5c6714c318a8a)) (q (w 0x90c1b84ce38026 0x1a72121c2c70cfe 0x8da33fc323064e 0x3b44294237831e) (w 0x67c16c4cf38f66 0x137c27a4cf58346 0x1e7407987a699ef 0x3b43da4a5f94be)))) (q (q (q (w 0x27c2bc4cf990aa 0x33ee0b88611013a 0x33f622a83b711cd 0x4600c80110e31) (w 0x52c11f80a10e31 0x440b8816b029a 0x28614e806c8023 0x33564d48cd50fa9)) (q (w 0x33fe0c181870f01 0x33fc3e0818d0f05 0x340e2e885229a03 0x30c24bfc97f0f8d) (w 0x124c0a04d058386 0x315441a4d078122 0x3fc3a44d09874e 0xccc0084d0b81f2))) (q (q (w 0x53411f4011900a 0xccc0b8816b013a 0x34360e18c7c900b 0xd761b1835d047d) (w 0x33ea50aca1508ed 0xb5c16e85cd0386 0x3d45ac4d0f8672 0x292e4d08a4a9a23)) (q (w 0x20c43e38509105d 0x34560dd8c7c9a27 0x3240b8829f0665 0x1ea268bc45b013e) (w 0x41439446b18d62 0x242a68cc79d01fa 0xac65b4d1b8926 0xc9c0d982c69a3b))))) (q (q (q (q (w 0x2fc62268bf09a3f 0x27da690c39518d1 0x129c3f04d23804a 0x4c2692c0db01ce) (w 0x107c2cc4d239a46 0x34a615889609a4f 0x152c4b085d10f59 0x210c21083ee9a57)) (q (w 0x3ac2678b3b16b6 0x17344a94d2d86fa 0xb5c68781bb0146 0x254e47282dd02e2) (w 0x8fa687c1f105d5 0x191c3784d2f863e 0x1bc607880e11422 0x792698c95710ad))) (q (q (w 0x124c6234d3384ce 0x124e2498c049a6b 0x3432602c3911905 0x230440f88cf13fe) (w 0x267e1b1899e9907 0x34de0fa85450445 0x2268dc0911a35 0x137c57f4d39870e)) (q (w 0x5da69dc72d125a 0x5de2f28c55141e 0x4269ecd0914e1 0x4ea008c1ef03ea) (w 0x34fe06d80f319aa 0x29ae1ae8a6b047d 0x16a25aacb5506e1 0x28cc23d4d418b0e)))) (q (q (q (w 0x68c4b0881e9467 0x351603c86f29a87 0x186a0f1c26503c5 0x34e2699ca231a66) (w 0xe441c78c050c8e 0xac275859c9a73 0x13ae23b82cb0816 0x200211bc101046d)) (q (w 0x148a547c19f151e 0x17c24a3c549128e 0x147a6a3c5530922 0x63c5e44d49941e) (w 0x352e31788da9793 0x16ba6a6c38907c1 0x39c3df4a9b9536 0x36c5874d4f8fc2))) (q (q (w 0x231c59384f49aa3 0x1f0460387ee9aa7 0x1f5407387b29aab 0x2a3c2f08b0e9aaf) (w 0x243c6acc61301b6 0x27cc69e89ee9ab7 0x213c0c1813b00b2 0x8401488809abb)) (q (w 0x133c38f8bfd13da 0x213c2248d5d0fce 0x178406d812d12e2 0x152442b402982ba) (w 0x213c24c84030be2 0x9fc5074bfd90a6 0x258463b82eb1abb 0x11ea63bc1f31a56)))))))))) (q (q (q (w 0x34ae38789331a5a 0x34ac3bd873d0ccd 0x1e9c5fe8c7710ae 0x184c6ad88530052) (w 0x11c2014cd590bc2 0x292449689711a7a 0x214c60384b30e3a 0xa43e48a5f121e)) (q (w 0x236a014cd590bc2 0xcbc0f582ed06ca 0xac425385e105ae 0x2adc5858d5086cb) (w 0x242406d82b10bc2 0xa606d8a8f0052 0x3452487c40b0459 0x2ff61b1835d065e))) (q (q (w 0x2cf660384b31679 0xebc05485810851 0xe140d28a7c8153 0x2ff407e810506da) (w 0xbc40d081f1161e 0xac43098a8715ea 0x2a3c1b2436d8bc2 0x2b040dd8b0a86cb)) (w 0x6840f8832f0dee 0x3f40828af505e2 0x1784158836d06ca 0x6cb))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,2150150839503328814783444000325636),(3,127557845835929),(4,15385156578404693925938),(5,2531769444425202400342798142821355091977703584304671539204),(8,344404141244948788531710383740337301651510),(9,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(20,30575956002469329370880668267425726485),(22,1071984270166999137),(23,846777897163235461),(26,127007083397273),(31,76473819184913245789298850),(32,59243416400319521383055493),(35,572010483016966175),(38,12027664488512367419431),(55,178283313818643190094904737796),(63,6789122481387425898629),(77,7969822189595405721735),(80,79790912055641928905048068),(82,7969898764533369086097),(84,128452168755190687328362513),(106,100067639189659),(108,436896997979889693),(111,74357719601440899483492518),(119,14905212431228647825414),(123,163423802254450952530827460612),(133,98966516703367),(148,144296340892049231935111367403284035993606),(153,2941225),(156,2548009),(162,65288783476248604302254213),(164,4279923881266418958361),(168,436897547265941533),(169,9224371956933029240979),(170,8191196642473344655502),(172,212945636025596127444474052612),(173,8191075032088595030158),(175,127007083389081),(177,1531305794707619928),(178,62870636581021727692275848),(183,1108009767241474203),(186,8412530502476195242009),(187,9371986446864738533545),(188,828750302635261961),(202,1540279456911466575),(203,8781695141208258961583),(204,75564874335441879613825181),(205,129757876101189),(206,1391676062706630676),(210,124804368744580),(220,10773348923201055662084),(230,810742502202318980),(231,1026915284316102788),(232,1026919682631049348),(236,122406174453919455710953476),(241,10846969271807239315462),(242,10847144907794660253702),(243,10847144912192706764806),(244,10847144912193109417990),(254,819750800968704134),(255,1035923583082487942),(256,1035927981531652230),(261,3434412772862595250817342449118050543902728198),(270,1135011022027194523),(278,262472305979671133941301526556),(279,32038784983802034472189980),(282,1396207702229049397),(283,68009493773202370898141337),(284,3246897199340480266248),(285,3246906202691444310033),(286,269902968825080357342314709038),(287,102266259734690),(289,3568538478916780642101172875009921033351348230),(290,886454532439467932373360123940),(291,7464199112388218563836118896836674),(298,98967322140813),(304,735374771010397199157640470569),(305,93091568209844249846513669),(309,287233524912174886024311808008),(310,130870278536229392593764366),(312,105015844151461),(316,8191183131675536392351),(318,67102983767833649421090950),(323,3456788386828373837507289138230258900228161540),(324,1783483730447704105),(328,3300654586388159899675400504979053442463055876),(329,1639370194458222636),(342,15237533076321028497463),(343,38552277347015212295478140490153599112),(349,29319698081412988824395796),(354,1387141674136010772),(358,16576921686),(372,905316444572688532),(373,104465954168998),(377,4686022490507520434246),(380,9297825615167321702424),(392,124833028379007599015026726),(394,175925887311889),(395,76774980719648480066527374),(397,9297726496392966553624),(398,1108013066178961561),(406,86867190407193),(407,851279847053607069),(409,1139514621251829917),(411,9335092957069864034487),(414,76169374120719644240347284),(418,1783483730783207455),(421,139650191056927),(429,945882303675257345175426809886),(430,860288145685758111),(434,6789226077374068793396),(436,9408699767386824523935),(448,887298196832829572),(449,896305396087570564),(451,224307217989731),(459,11953940561512800755716),(463,1148548762434330850),(464,112163609419908),(465,548888),(466,125358017388676),(473,1607848844820414532),(474,12027736546106405347334),(478,113263121064070),(479,126457663250566),(482,247610980067397176060280905734),(486,812120101089538250969568321543),(487,124523196739434889154707464),(502,68628007662398904641976925224587116550),(503,15053020595190753755202),(505,923326993851793540),(507,1071983720276615337),(508,932334193106534532),(510,4686022490507520434249),(511,986377388634980484),(512,11363649245956354228265),(513,4685936918816065511497),(521,574471886044236158666949132424),(525,16913375373),(529,819754098428919829),(530,1010274529158593919472804315198),(545,254448167103716382031002808170874315576725133909630997),(562,14631461010),(563,1026913079789002789),(565,130305551278212),(567,4686022497655016898610),(572,35062427851554095318466580),(585,8301940144665598787719),(590,1837537925454864445),(591,1891578919879663642),(592,1108013066782941337),(593,76775054583194764663054478),(595,9334881264245931221140),(598,1585320401255989277),(610,38387232159432809294143496),(614,7416419876731041906841),(624,6678478045741919027240),(626,15436906723),(629,31060344265949730062037376926387542830872711544838),(635,42208100642526010571310295726876237979),(644,1139511323186667673),(651,2353026940507877404979661744947236),(652,3137893),(653,131404995559591),(656,1071984270166769830),(658,1031423831812808851),(683,1328598175166021636),(688,13023896769179068997680),(689,1585320401323089993),(690,111527465611576750140743753),(691,10920940921525658525704),(695,1639370194458083372),(700,130307430383788),(701,138554371571884),(712,13503584176538181550126),(716,139654017433774),(718,247610980104290664207699984388),(731,102768066315863741914873909),(735,1945622117018779698),(738,93393799696301145501483044),(745,17114824800),(753,67706598221985865129574496),(755,53332220035089),(764,8377615649882013826238601996124204),(765,1783494729926393914),(770,1148555905367113890),(771,186922882850869),(773,2089056),(782,945894393560854487196821405758),(785,1148549311787319474),(789,77078245480477032680317118),(794,819741999438938137),(795,210015244730399),(796,1769950938648330244),(797,104465887019161),(798,8560262138230790037573),(799,1144014369366663193),(800,1751958533056086060),(801,1823994134176776196),(802,3318039),(803,1842008532686258180),(804,945855437886095507),(805,881506399244266231986032812052),(806,626453277144609765429198618758),(807,436897548205604893),(808,26599061472351928090566676),(809,15200572028682915881030),(810,10330573027183293431813),(812,3318025),(813,3350793),(814,3514641),(815,9408884439712303276198),(816,100617260572735),(817,25994340335143130677428228),(818,12986944727638820331537),(819,115465624470716807497187431),(822,8523404687681248616600),(824,3514649),(825,3547417),(827,1135017066924613713),(828,3547421),(829,25703202876),(831,1819512527668027438),(833,262460819745340580137078677510),(835,3350823),(838,66497856775239681491280019),(839,10920801280799883444249),(841,3547433),(842,1769972931565568044),(843,128452426897000134244352014),(844,6715340009791994380304),(845,14499618272979467206722),(846,1819512527466643500),(847,1842030525603495980),(848,1567305453124837404),(849,14942340130748496445506),(850,15237582610421116428361),(852,2531609),(855,3547445),(856,819740904289386517),(858,3137847),(861,3547447),(862,139654017458350),(864,107598678058756990325825572),(870,3547457),(871,3252551),(872,462801633332184017381191570540257448730630),(873,2150183033198643116711202311913476),(874,3318085),(877,1026900988382969956),(881,314467903065360476801484333064),(882,180875569061958),(883,210015244730471),(885,1878068122608222258),(886,62870525954605979326881928),(887,74357276694911356073320595),(888,462803294968573465383741057093868472934406),(889,900800198816596040),(890,138548264091780),(891,1143994578694602878),(894,4685968447861210726448),(895,3449173),(897,287234733948715500241706098724),(899,2810153),(901,3449175),(903,3514711),(905,80273342496854),(906,846849518089030855946888871942),(908,819735405523927094),(913,228704928858192),(914,1035908187637710950),(916,684627416702812184),(918,3416421),(919,3481957),(920,1396172513025081391),(922,65289410679057909577621637),(924,3449191),(925,3481959),(930,32946918338680239438708780),(932,1008886589873487968),(933,1652879341253935148),(937,3481969),(938,810728206269186100),(941,124826092403235884357820453),(942,1040435979876753580),(943,3726512548007385571366),(944,3984893076825209905169),(945,9298190461721243885704),(946,107598382910851808959569961),(947,126034354072493372836585513),(948,138548934582325),(949,419247152002633912475140212974032112369668),(950,419247152002633912475140212974033521770502),(951,68915560935102388437680265),(952,3137877),(953,8560329705973257527462),(962,8523224525002509770911),(976,1126026915805282482),(981,13208364209366676987945),(982,8560329705973257527465),(989,107598678058756990325563397),(993,6752269527285920596103),(999,262472608100405034161413668908),(1006,107900466719733738002497604),(1009,10330573020586223763473),(1018,17613609726801645310645872814238875652),(1021,13208440770560342286377),(1023,1612358492500041798),(1025,1878049427688955924),(1026,5131994375935408803559223275454609),(1027,12101519019901194674201),(1028,8449437547607555735699),(1029,70126110225834137407889544),(1030,15053020599040051101762),(1032,107598235332395619655786537),(1034,981897982156251301),(1036,257522057164172478927826354196),(1038,34896786078918599300897513215550120766471017644036),(1040,8449437544858776813732),(1041,9335097462319832539309),(1042,9408668240540568223906),(1043,886458763938104537795170590758),(1045,108202919607636519910301769),(1050,8486403092793753395252),(1057,1842020080779730948),(1062,1035926878865449012),(1069,119988322751631005075972102),(1072,1491011),(1073,1144039663100477509),(1080,262474118076930293647676858374),(1083,7969898764534040232089),(1084,846777897163571333),(1086,4624934140076169162931527503552660),(1088,99135754568064471178706952),(1090,257520848017082022251635179528),(1091,564565947324812474809859645588),(1092,15975348768584749056008),(1093,19275996696640531701773554442528407620),(1094,32644834489262066599829552),(1096,1878056576125435972),(1098,1878064822194044948),(1104,1819524075560099884),(1111,13208440771110232440870),(1117,13208422760010325221414),(1122,14094924830806664601638),(1126,6789163015433608175749),(1130,15053020599040051126338),(1132,7969898772228406386757),(1134,1540287703919812681),(1135,1540287703315832911),(1136,2892057),(1137,1107989974287311029),(1138,6936804533563372576901),(1139,69823140833611887920095368),(1140,262474118261451783078127394822),(1141,3023205),(1142,1387141674270367769),(1143,3383639),(1144,2810185),(1145,3383607),(1146,7748434239113395339411),(1147,1445708812874612816),(1148,28318010464902690997973752619012672195767316824068),(1149,1071984270166614182),(1150,1720444884832018494),(1151,544759509646406076895413289100),(1152,12544308438262644023316),(1153,138548934877277),(1154,3383679),(1155,139100301541428),(1156,12080627764),(1157,8302007711854551572616),(1158,119303454654488),(1159,262472305979671133940831764508),(1160,12080382004),(1161,841868142127126952720231464980),(1162,2810197),(1163,3394597274163220086804),(1164,187472638828614),(1165,972878685320454277),(1166,2892087),(1167,4686022494356415152216),(1168,210562986999888),(1169,1544798449768628244),(1170,15033417824),(1171,12654961887705280823366),(1172,1148519072331514015),(1173,1148519072331612319),(1174,3416405),(1175,2892117),(1176,194069708595270),(1177,3514721),(1178,2892097),(1179,176478126538832),(1180,1144019320592203934),(1181,169878707732528),(1182,101715093651496),(1183,17614319630945720442027993338986151940),(1184,210015244730423),(1185,69826370846768),(1186,19949268407122526182883332),(1187,74357461319985226348544134),(1188,227057674805279),(1189,1112492474403037332),(1190,9371972910776954716318),(1191,977380085454143540),(1192,8191070527389791625358),(1193,5131994380167460923530758541516948),(1194,108202919607636520111628361),(1195,210015244574782),(1196,61151627840759840220136887035982643248),(1197,3137905),(1198,3023207),(1199,38387453524891685070815270),(1200,1040432681274720425),(1201,118760746180777),(1202,107598936367218867256721444),(1203,188572754444368),(1204,262470492037476332793191841836),(1205,9076626847213796270215),(1206,846777897163325587),(1207,1724939137671037008),(1208,135253420482713),(1209,27038962371691806019827908198121344988148683292676),(1210,7305734904839054360711),(1211,10921224649951651635236),(1212,21476401200),(1213,123159866572825),(1214,7969709598505209856136),(1215,6198831172421740118044),(1216,23689936944),(1217,17614319690372888063741565640026431525),(1218,9076843046387410083975),(1219,3416373),(1220,2793781),(1221,12581201904967103053844),(1222,35062095702055134022631444),(1223,3246933231987669106708),(1224,119307279974472),(1225,287234733948715503540240941076),(1226,287233524912201908171026235412),(1227,1535780805422022736),(1228,15237479035876762239014),(1229,8781695141206178586793),(1230,127008962560166),(1231,828762948495548575),(1232,1148522920622260386),(1233,20737130544),(1234,3514709),(1235,3246933230887956152340),(1236,725165861937872926),(1237,1044936279962443912),(1238,3383655),(1239,127557845835945),(1240,210015244476478),(1241,70126220762169645747732615),(1242,8523301086745796616327),(1243,571990141716283430),(1244,454896551270359060),(1245,886471457437845056170933026895),(1246,4279914870218672177172),(1247,7969898750789071044753),(1248,9408979012556504359090),(1249,103366375415941),(1250,1531279404549349396),(1251,8191210140077684564110),(1252,138551887667289),(1253,101708449873944),(1254,900803494868099096),(1255,1396185707164614694),(1256,1108011416911683768),(1257,2793769),(1258,2531625),(1259,1787965339640995844),(1260,9076838540031285583911),(1261,2629929),(1262,6936791021115223023769),(1263,15532901661179784798246),(1264,235851150450758),(1265,170979964411974),(1266,38387195198408261127036969),(1267,210562383011910),(1268,175925417607197),(1269,175930383663135),(1270,3449161),(1271,31435650374691410768592904),(1272,257520848017082022251635195912),(1273,31435650374691410768609288),(1274,4686022467965317169190),(1275,465523892308099013135983967826780899819524),(1276,70124486763719268796407943),(1277,9298203974172413624516),(1278,76171071437359852419358856),(1279,1139514621721690274),(1280,227055057428550),(1281,163283383017542),(1282,1108011417515663544),(1283,3449129),(1284,15053020599039849799746),(1285,9076694401758298259591),(1286,11363716799950899028004),(1287,139654017376430),(1288,32039965665502439871258630),(1289,1387138925356941337),(1290,287233524432505489215082496020),(1291,436897548205686854),(1292,314470321470415540720478142508),(1293,1531277205525930013),(1294,4280081524847912026180),(1295,9335097462319832735940),(1296,9335097462319832735908),(1297,1396149973036736550),(1298,3449113),(1299,33249445004553216240173104),(1300,1031424932129874068),(1301,4686022487209253994558),(1302,4686022487208985493535),(1303,1878064822462644292),(1304,74355727132377067843477652),(1305,31435318328790635877269512),(1306,9224412492627606724791),(1307,846777897163399315),(1308,4685941425714898649126),(1309,436899747295903804),(1310,6789163015433339699335),(1311,1107986675685277759),(1312,1396185707164639270),(1313,89464348029142593159110694),(1314,10920927384338698674214),(1315,127008694149304),(1316,436899747296108614),(1317,9408668240540165546146),(1318,9334881264245931221125),(1319,187473242849368),(1320,4279923881266418958356),(1321,21475344425),(1322,3514697),(1323,2695465),(1324,29319698081412988824502280),(1325,193520556769297),(1326,1531279404817907785),(1327,98966516727829),(1328,15089828501749569306628),(1329,1787965337157812228),(1330,4685936913317500534822),(1331,436899747295830041),(1332,812119194395110487953636663321),(1333,549700692219197857197966221469),(1334,33249445004553216239992870),(1335,1855543526596149296),(1336,1026930678283411508),(1337,1026930678417629238),(1338,42041460300838040539006814173208412305),(1339,16913072217),(1340,846777897297813668),(1341,1337622421817720912),(1343,7969822193993922060423),(1344,1950092727203282982),(1345,1607845547359404080),(1346,1040433780048076967),(1347,12752183477),(1348,188022998622278),(1349,8449437548707872874653),(1350,127008962707640),(1351,100616253898804),(1352,13577299091390624038989),(1353,77078245219249011094184093),(1354,1783483730447679532),(1355,26296571794562482897592324),(1356,14610298737421724516418),(1357,1589831148581290032),(1358,1589830049069662256),(1359,1657381842846081063),(1360,6936804533563037032601),(1361,12101519024299711209542),(1362,15301853284),(1363,1032535084037082625523725967380),(1364,75564874335441879278280861),(1365,35062427833535297956847636),(1366,2924873),(1367,1333121018595975206),(1368,9076843046387409870919),(1369,1445714860993806384),(1370,1022420481855627428),(1371,828761849185280148),(1372,1387137825643986969),(1373,571987392601653286),(1374,3481929),(1375,1481748054985441300),(1376,103366375415972),(1377,9335097462319832473764),(1378,1531332182986653716),(1379,841869352861222924866036629524),(1380,210015244238899),(1381,15385107028362761183300),(1382,1751936540138848260),(1383,1878064822462644244),(1384,138550679625753),(1385,99135754527523827859202056),(1386,3481897),(1387,102767992528881949518528532),(1388,9298199437583477039129),(1389,138553766780969),(1390,257518126310462717474587705352),(1391,188029843734615),(1392,1950087779065298969),(1393,4686022490508124422224),(1394,1022418282630906004),(1395,1400683261961371668),(1396,522470889263661076),(1397,9076838516946374115463),(1398,8191210148874247463057),(1399,3969690553971082799482829887041415022196932644),(1400,8449437547608159715461),(1401,9076874545743393079471),(1402,1107986675685302447),(1403,572013781551808543),(1404,76473819184913246393303202),(1405,13208364209916567396390),(1406,1040435979876753589),(1407,881516070945971054201803571277),(1408,287233524432473962368288849928),(1409,101167352037439),(1410,74357498236005667501957255),(1411,139654017433777),(1412,1843286),(1414,15237474531176885067814),(1415,76775866172376166591381652),(1416,138548129177641),(1417,4990047236500344252625270697410694),(1418,85772108734599),(1419,197370860912702),(1420,21475328041),(1421,15100739608),(1422,1540287703315832905),(1423,7969930299079092404295),(1424,138550679625759),(1425,138550680207447),(1426,1035927980457377879),(1427,138553767559237),(1428,125355601207437),(1429,202317321011248),(1430,210015244632155),(1431,3023129),(1432,252563344724350999821138575364),(1433,237501021880400),(1434,1720444884026318879),(1435,572010485097627710),(1436,62870636594536924620849285),(1437,193520556793944),(1438,4280081522648821243924),(1439,995359295833571348),(1440,1396183508611162150),(1441,520009945263137000742232925061962292117548),(1442,1819512527466668073),(1443,1144034165945630846),(1444,1657454962383061072),(1445,119996218169786276782530585),(1446,539803519761609985081052635269),(1447,435807185773826451725500874887),(1448,1585320401323098189),(1449,68623971410886438107263640149265203244),(1450,115464222261428487344062511),(1451,14094708658021262041135),(1452,1992383481145001558020),(1453,193520556769357),(1454,628950011488757323055085109350),(1455,13134604256868827963428),(1456,1139542110049312935),(1457,886458763716739087169086742566),(1458,1842008535035191302),(1459,175930383761439),(1460,1261056276927029253),(1461,980480551227314684194674253890),(1462,107598678058756989990314020),(1463,25636626539),(1464,262472608211112526799041667076),(1465,115465402853049207104405583),(1466,108312969494662),(1467,12544308438262710738963),(1468,89464348029139843910148101),(1469,14094442976987919564927),(1470,13134604256868827963460),(1471,1720444884026376251),(1472,125908578394281),(1473,119860593524822),(1474,11843278096073809510408),(1475,3837202016899514548232),(1476,76473265944715673285705885),(1477,881448370657337264747552546852),(1478,210022760964218),(1479,8412562074958963245224),(1480,70124486763723117422649479),(1481,128104446869604),(1482,99139185693987378546917384),(1483,2941239),(1484,135801900679222),(1485,170982581846078),(1486,210022760964158),(1487,609136019352261012153051709574),(1488,103366442524835),(1489,3579064711049004613640),(1490,70126110225834137407783044),(1491,609136625549358428175966994566),(1492,70126110225837986101665990),(1493,125907571761305),(1494,1333122667058085896),(1495,8560262128887155966006),(1496,9335178522162772680869),(1497,119310434631777),(1498,99139259480963673854910532),(1499,522470888994742292),(1500,69826370732063),(1501,8560118005450527875111),(1502,4685968444013457047614),(1503,8486263457566811160592),(1504,68010157747890537750462598),(1505,1724945735277625394),(1506,65289410679057909309145233),(1507,534850852282878424056894652432),(1508,1013411081765462164),(1509,4685936918815998287934),(1510,1040432681274720391),(1511,1860043277463117897),(1512,210015244574751),(1513,1661881594988396624),(1514,33249297399069381187207216),(1515,69218419646861845674139796),(1516,8275537590122804443003805210525716),(1517,210015244689470),(1518,824256600089026713),(1519,139099496235048),(1520,129757876101316),(1521,3691814546196360548097185681571974),(1522,1040457421293019271),(1523,130857387728993),(1524,287233524986002395265082097684),(1525,3800484191129942917140),(1526,1657439569220272176),(1527,1616862093402554430),(1528,1657385142991790097),(1529,12544240887017348079636),(1530,13134604257418516668452),(1531,262470492037476332792856092678),(1532,252559716987521837668862312452),(1533,8449455565305607004329),(1535,572013784303386662),(1536,1540287703919812687),(1537,127008961847393),(1538,262470492037462823644113813510),(1539,193520556761117),(1540,35062095702058982514769940),(1541,8449455563656138137748),(1542,8449455562006065258644),(1543,8191295734861366821023),(1544,169328347856925),(1545,1067452079008948356),(1546,572010484829044798),(1547,55616823417928518548480145),(1548,846776247694598292),(1549,36876517584257042832834580),(1550,6789163015433339699345),(1551,6789163014883583885457),(1552,175926021529617),(1553,70126220762165797121491079),(1554,76473118411324069437014148),(1555,287235338559212775893325447236),(1556,210015244632119),(1557,178283314408939000453610389508),(1558,15385134060406556778549),(1559,572013784035156041),(1560,1040457421158686884),(1561,68010194893607205894095007),(1562,53332219961373),(1563,1108012516423172265),(1564,1657385142991847465),(1565,1914090322020401200),(1566,10921224649951651635208),(1567,1107986675685302438),(1568,70126147164355531113824388),(1569,11807024193299706855472),(1570,70126220762173494038659208),(1571,7969898764533436194951),(1572,29058629680),(1573,69825901084720),(1574,11364000557514084491284),(1575,188022394642499),(1576,71335183677961894102401192),(1577,7261830578286269596025549368918022),(1578,1040457421293019305),(1579,7969822195093232361617),(1580,981897982155882520),(1581,1135030815786934473),(1582,6789217068525815013509),(1583,38387453524888384858210352),(1584,402911936794673563889425295793762731180036),(1585,13577299091390355546160),(1586,522470889196552212),(1587,1008926177124515936),(1588,262470492037476332790507159556),(1589,7768425352015874300990411818852418),(1590,9335047910074916995096),(1591,812120101421584155593287475268),(1592,465521072037465284897932361752),(1593,93091568209844249846685716),(1594,4685734325956410308188818986123288),(1595,9371986431471642927273),(1596,8744747577974843482260),(1597,37726427268832670557712095669331400419815276584966),(1598,846777347407683748),(1599,19949194611139032291262468),(1600,855784546058444962),(1601,69519986951419356649406564),(1602,113263121064073),(1603,89464348029142593159110664),(1604,6004048852978029620291194046455844),(1605,2150187984958800258232302042628102),(1606,1112492474403037317),(1607,11437445230550093045801),(1608,1387164214124453908),(1609,812120101642945084477869203524),(1610,9298064320797154025604),(1611,4685791270896170439204197865914464),(1612,7969822201690503454867),(1613,534850247008275848702068850822),(1614,534850247008262335703626612870),(1615,15238406790591724052518),(1616,855784545857093785),(1617,1531345377126187076),(1618,9076653869361651949734),(1619,262470492369504218070599090194),(1620,76776124413265903276703772),(1621,1616840649301467156),(1622,1842030525804879918),(1623,2150190453584401461496005454520324),(1624,1107986125593821247),(1625,1112492474403037348),(1626,89464347903039054343864345),(1627,56494542827987555073916949950638374916),(1628,126457663250599),(1629,1441221703773937712),(1630,2251609940426824538008949281472556),(1631,1657384043480219689),(1632,10957861432924002099238),(1633,272378244514577812723161440294),(1634,262471398731795987425350795270),(1635,10920940892388331790341),(1636,76776124413251055037677592),(1637,1441184869798772775),(1638,1387137825308483604),(1639,3456788386828252150479121295447848218536230916),(1640,7305658338148032249991),(1641,210015244230715),(1642,725163659088871452),(1643,1333122667058069511),(1644,67798091974239577311694488451628417072),(1645,221503179748899274914328829243059228672316329710108676),(1646,76473302878739515617616004),(1647,14905446627756328017964),(1648,76471236537145840095379486),(1649,138553096519884),(1650,119989688017883334430572548),(1651,1914090322020597808),(1652,107598678076773038438522916),(1653,810734804546076693),(1654,1657381844255637549),(1655,7379458821942680289296),(1656,70125372288515545213771921),(1657,1008905282778824725),(1658,101167217795220),(1659,107598678058758090038738980),(1660,1026919681288339477),(1661,5132068668660404439587100711616657),(1662,69823103940122639177228424),(1663,725166961448943632),(1664,725163654659670032),(1665,9076843046385531379878),(1666,1040457421158785193),(1667,8301940157860812103828),(1668,567036991036003969187728384052),(1669,8264848494286016135264),(1670,1031427681043259561),(1671,855785096552456327),(1672,1992487067235167412230),(1673,76470756885714495001133084),(1675,344402313252265481938918461655029602459784),(1676,6678405983748827086872),(1677,8301940157860812152985),(1678,462803294846874051165638541636100983767046),(1679,11363716822490753155117),(1680,2150185509078721687470102641000454),(1681,31242719746572683374401985672708547968410339934214),(1682,628950011304289882315237302293),(1683,139654017171535),(1684,1040432681274745001),(1685,129661205300310153617416213),(1687,619027450555899340452879679642),(1688,14094348399192962482228),(1689,63476925073653995206979621347039444998),(1690,8301940157860208124039),(1691,69823915520285844989608071),(1692,4649878256611986888612248649553380266400169990),(1693,126034796807881184953172045),(1695,55616233018501826596814869),(1696,13577375654783513657391),(1697,828762948092846182),(1698,60452526669359389095264328),(1699,1108009216881655977),(1700,628947897455209185316324098214),(1701,16913277054),(1702,8560226109437932273733),(1703,1144000077460652053),(1705,881489478710442558681867108388),(1706,12987516721079943618590),(1707,1008892088639291413),(1710,139654017376447)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2566788,get4 s2566788 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2566788 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2cf4633863119c5 0x741ff83f307f2 0x11da00ec10301f6 0x2994451436d980a) (w 0x233c59e88bd1a8e 0x17521c2c5e10fbe 0x6ec27280d315f2 0x270c5608d0d020e)) (q (w 0x2c3c00e838513fe 0xd040e981a103e2 0x34a45438af505e2 0x178415880290c26) (w 0x27fc19e401d86ca 0xf6c24c433d85ae 0x18bc28085f1044e 0x45c3fb43858a9e))) (q (q (w 0x1752532c7bd0853 0x236c1c284e50c42 0x178415880fb01a6 0xbc40f886f48c43) (w 0x236c1b38a6494fb 0x9643108a7d0206 0xc4c4ff823f049e 0x68419e8d2905a6)) (q (w 0x2a1c2f08af505e2 0x1bbc37b46218562 0x6ec2728a4b047e 0x18844e18ac11a1a) (w 0xbc40d081f1067a 0x746948a8715ea 0x7615885e106ca 0x1c3c39d877b1189)))) (q (q (q (w 0x60c3e1433d8e1a 0x1886642822486cb 0x152447d8d5d0f59 0x178417885d105d6) (w 0x10ec67887888ddf 0xe241d384cf14b6 0x1c2c499847708f6 0x1ddc3bd8553125a)) (q (w 0x2f2c4ab884f0eea 0x1f0e31888528f5b 0x215c42e83410f5a 0x7401486130dde) (w 0x189c47d4a6585d6 0x74532890894fb 0x21de24b887694cb 0x1c3c3188a8910a5))) (q (q (w 0x74c41a85130e7a 0x2be60f9884d10ae 0x1d54450801f0c85 0xbbc64082b90482) (w 0x44408d87ad0682 0x25c46a387a710a6 0x212c014885d15f2 0x215c0f885e11002)) (q (w 0x242400e8a6503e6 0x18c453b401d803a 0x17842f885531132 0x74240847f08fa) (w 0x320c0e98a38803b 0x2a1c57a82f10682 0x178415885b51a52 0x4dc1c240298bae))))) (q (q (q (q (w 0x236c1278259044e 0xc4c4ff832f067e 0x28a40e18d0d0be2 0xbc40d08aa50a9e) (w 0x17841588a8715ea 0xa62eb8029049f 0x1b9c30a8c0310ad 0xe160df8ac2867f)) (q (w 0xbc4175835d0ba2 0x143c08b81d30fce 0x25c442b884d0f4e 0x11ec1d38d0918aa) (w 0xcfc3bb870b0e72 0x18c4316885310be 0x17842a785f108fa 0xa4400885d10aa))) (q (q (w 0x742d985b50bae 0x36c4ca401d85fe 0xa616a82d7034e 0x1d5611f86051525) (w 0x8b23d6c3a711b1 0x1bc423b49098726 0x1b14352892d024e 0x28a61a683750d86)) (q (w 0x265a0abc1571781 0x10924cbca5d0892 0x31ac524871d1a76 0x12cc1a68c07166e) (w 0x1cb457f84249473 0x1c742dc8647125a 0x31ac524861901e2 0xd3459e8c07166e)))) (q (q (q (w 0x6344a94a658966 0x2d3a4a9c3390202 0xea41e74a9380ea 0xce455043cf8d4a) (w 0x2be6561823e9543 0x202a2a5c54b1845 0x2ad457c4aff8772 0x89c13789ff17f6)) (q (w 0x2442a88af98446 0x242c3fb45518386 0x40c37a8079024a 0x2c5c3ff4b0b81f6) (w 0x2c5e1a683ab0afe 0x2c2c5918189027d 0x2c2e00e849510e6 0xe7a5a7c01d10e5))) (q (q (w 0x8925e0c5490b2a 0x29841f74bfb853e 0x1e437a4bfd91be 0x184c3194c83810a) (w 0x13d40138a9699e3 0x1b84496872d08ee 0x9e26f83ab0796 0xb745728bc1065d)) (q (w 0x8fc15989dc9a13 0xe9c3ee4d15865e 0x7bc26e865f1aa6 0x69c0dd8d151782) (w 0x9c46785491a12 0x40467888db0892 0x228c414886102ba 0x9e45e84e7164e)))))) (q (q (q (q (q (w 0x1c743eec4b30ac5 0x2f062598a5d125a 0x228c45e80270fbe 0x9e00e8b0b169e) (w 0x964585c4170af5 0x303457284ff09fa 0x13f25a7c1c30a9e 0xcbc16e4c0d88d6)) (q (w 0x170c3b14d098202 0x1d8a694c54f0942 0x1bec4d6851109ba 0x34a445e84b308ea) (w 0x1bd469b88cf0756 0x1f7c5a780db0206 0x88c0e9826f1a12 0x70c2928c83044e))) (q (q (w 0x20a445188c70a9e 0x278439e4027804e 0x233c1d5851113c3 0x2d3c08186f51a6e) (w 0x1494641822303a6 0x228c463854f0386 0x9e01385b50bae 0x18ca5a7c3a507cd)) (q (w 0x1541004237846e 0x88c16c826f1016 0x125c0488553099a 0x13364b885df0b8e) (w 0x2e941f8842b169d 0x13641c483e6969f 0x2cf426f88bd132a 0x1f7c46388cf0bae)))) (q (q (q (w 0x69c443814301b6 0x177c3b18237099a 0x125c2e185c70bba 0x9c2a989710122) (w 0x30bc4344027803a 0x22da11bc86510da 0x265a58bc899162e 0x34b63ec8d298966)) (q (w 0x2374386873b0ffd 0x255a69bcd2d0756 0x12cc1a68b3718d6 0x2c5c69b87d1113a) (w 0x21a211bc861046e 0x2c5e43287cb1a52 0x1f8269bc62d117d 0x35462598d3d8c5a))) (q (q (w 0xeac6a8891914b9 0x18b44524d519a5a 0x8dc69b8d511aa7 0x35663188aa10a92) (w 0x7bc1118079128d 0x34dc6a888a49ab7 0x18b46ad82371a6f 0x27fc2e386311ab2)) (q (w 0x33d416e8ae505b2 0x2c1c28e4d519542 0x7d41c183f9034a 0x4dc4d582270446) (w 0x2a8411b8549063a 0x3566309810301f6 0x2a846ac85df046d 0x34b669688b69ab3))))) (q (q (q (q (w 0x2554278859b0795 0x1cbc69684df0756 0x1bec38089ad157a 0x354c2eb838f08ee) (w 0x7d437b44f181b6 0xc7409b862d0446 0x3ec55084f10a92 0x177c69b44f18206)) (q (w 0x18c46ac84f10bba 0x2302278caa11aa2 0x23bc46e8b931ab6 0x12cc22484d10e36) (w 0x27fc2e38631116a 0x226c16e8ae505b2 0x166e55087d71036 0x230269bc6cd0eb1))) (q (q (w 0x1c6a611cb931846 0x11242688d51979e 0x18c445a84b31ab3 0x1e46118aa10fae) (w 0x166c07d81030db6 0x2a8a278c4f11136 0x137c1d584f5155a 0x1e4112459b8bae)) (q (w 0x147c4a38aad84ea 0x34544ee81ef0ba2 0x152458b8d5b8672 0x21a4224859b10da) (w 0x166e318886514e6 0x13e24bec97d1649 0x12c43968b530ada 0x265c59b871d0e36)))) (q (q (q (w 0x89414f879514b6 0x21841a6897d0bd6 0x7b403c838f0bae 0x25f431688d092fb) (w 0x34544ee82b50e4a 0x67c45b8d2d0672 0x25f60e081bb034e 0xeac27a8a010e55)) (q (w 0x2c961c785d709be 0x69c013801d12fa 0x17d446f8aee92fb 0x1bac396870b0bee) (w 0x97415287750eee 0xce468a89dd0c36 0x218411b857f069a 0x175c0dd81a7033e))) (q (q (w 0xecc27a423789be 0x8dc6a943b38bae 0x67c0d381bb0b36 0x25f444e863109e2) (w 0x69c0dd859b0c62 0x7401384f1033e 0x6ec0cf8d5a846f 0x49c662497d8a92)) (q (w 0x265427a872b0d4a 0x251c3a484dd0196 0x28a2662c38f0bae 0x331403c82250506) (w 0xe3c2a485d7095e 0x185c2be851e9453 0x16e426e8905198b 0x28a452e83b30df6))))))) (q (q (q (q (q (q (w 0x69c1908331150a 0x1f541c781c10376 0x18b445f834d12fa 0x892514c6310a92) (w 0x2ab447d4d1584ea 0xad411f8a850e92 0x67c51482d70566 0x152431881c10376)) (q (w 0x2ab64978a5c9453 0x1cb45a9874f19d9 0x1b7c5da4ced8e56 0x15b426e8b530a46) (w 0xd3467684f909ea 0xe3c2eb84b10956 0x24bc2b144f98892 0x13e45daca5d125f))) (q (q (w 0x34b669487e089f3 0x69c1988a8509f1 0x188429144f98376 0x8fc54282750b2e) (w 0xb5c2e882b3005a 0x67c5148d2d09f2 0x25f42a4862d0376 0x3840938a6489f3)) (q (w 0x22644528b3d0c43 0x18b44be84f90fa2 0x2184318859b046e 0x13c40dd81a7033e) (w 0x8de2eb801d004e 0x1f643188bc1116d 0xce42ef81a7164a 0x226227cc0271296)))) (q (q (q (w 0xec43234a298c62 0x28e452480f101c2 0x1f4451484b3167a 0x13e4432889d114a) (w 0x17742ef894b0672 0x9c2788861046e 0x22da11bc5d7003a 0x331227cc7d90fba)) (q (w 0x22fc3a4834d03ea 0x28e65c6802c8fbb 0x13e42a487dd1a5a 0x1bec49689050e3a) (w 0x265423b85b909ba 0x1f762eb838f17d2 0x2c963e88b3d1131 0x175c2cd862d0fba))) (q (q (w 0x2cf445b459b8c62 0x177c2eb8be90fb2 0x3ec318859b164a 0x175c11b80db0202) (w 0x7040dd81a7033e 0x67e00e802709e2 0x18b44608c2f1191 0x18c445a889b12fa)) (q (w 0x166e4988562846f 0x30142398bdb0de1 0x2cdc090892d120a 0x158c1a6871d0e36) (w 0x166c1d483ad154a 0x8dc3eb46f18966 0x226c31888b50de2 0x18c432788b4846f))))) (q (q (q (q (w 0xeac4a583390fae 0x166a378c5df1182 0x1f5c31888b50966 0x23041d586f10202) (w 0x226c43582370bbe 0x7443084f1033e 0x183c27e419f804e 0x2be2278c2dd15ca)) (q (w 0xe82378c1c31356 0x69461247dd9442 0x1494378808500f2 0x9c0cf854f0386) (w 0x1d345f683e6833f 0x15fc4ca89ad0712 0x22dc45f84df0ffe 0x1ffc3ec49318bae))) (q (q (w 0x292438684b30e76 0x10ec4ac4af988f6 0x24b41f387530e3a 0x265423a83890e02) (w 0x23443f084df0966 0x18c42eb893115f2 0x22d432787d69263 0x40416989310c9f)) (q (w 0x894443828301b6 0x2d3c1d383bf00aa 0x18c40d381c1174a 0x171c2ee86f1099a) (w 0x24424b80350b82 0x9c0cf855312e2 0x2146a24027803a 0x1cac4d687fe833f)))) (q (q (q (w 0x175c46784df09ea 0x13641f3838911b6 0x22f404881430aa6 0x7045d283a7118e) (w 0x177c3b184cd034e 0x25c404885c30bba 0x11fc23e8a770aa6 0x13d431e85ae85a7)) (q (w 0x894396874d0506 0x1ffc02a8737135a 0x2e945a783a7077e 0x7042eb84df0afe) (w 0x22d445f88b7034e 0xd43788631099a 0x18b451485530122 0x11f423f848105a6))) (q (q (w 0x1ef2013c01d004e 0x170643982d3823a 0x264a31ec027003a 0x15245d749318bae) (w 0x21d4617895990da 0x18c424c88690c5a 0x2c962ef8c369327 0x1efa5c6c11d0f6d)) (q (w 0x2e3408e87b3185e 0x18c424c862d164a 0x18f4013801d1326 0x2e3608e87ae9327) (w 0x9c00e899310ca 0x2f0608e87b49327 0x13fc27e803d08d5 0x170c2e382d9007b)))))) (q (q (q (q (q (w 0x74318887285b3 0x171e5cb8afa88d7 0x18c43de811d08d5 0x1f42a5446b804e) (w 0x2e5e01387bc8a97 0x27fc5b082750441 0x88657282dd005a 0x31d2310c5d70c41)) (q (w 0xb411f8a8504ea 0xb5c2e882b3056a 0x6ec310879d0672 0x1e8c2a980db0442) (w 0xfc41d288e697b7 0x148413a8b070d7a 0x1f40fa89b50772 0x1ca468c896c874b))) (q (q (w 0x1e7419c88e5074a 0x154c5ed8b3d11cf 0x25b630987b50bae 0x13d42fa846d18d5) (w 0x255c3ba872d0dd6 0xb7416b81a7054a 0x36c310879d0672 0x2f6e1a684df0bae)) (q (w 0x12ac1ca812117f9 0x34ec385847508ee 0x255c3ba8777125a 0x1ed42eb834d17b6) (w 0x1efa4b6c96d0f6e 0x1ecc5cb896d0c5a 0x9c00e88610f52 0x8fa4b6c46b1326)))) (q (q (q (w 0xb5c16e82b30376 0x2b425cbc32f0567 0x2a4a5edc96d003a 0x23bc5fe4be98542) (w 0x309608e886897db 0x190c43680ef1189 0x1c6412e8043074a 0xce44728a37172e)) (q (w 0x154c43082030d62 0x47406d8cf50c26 0x3094695877b0e7a 0x1d22077c0dd01d6) (w 0xce44728a37074a 0xe4c2078930985f 0x31d62a983a4986f 0xf8434383a718a5))) (q (q (w 0x26ec1c4843b101a 0x1cec38d8477099e 0x1c2438688ef125a 0x6d44508b5298a7) (w 0xe5423b89950df6 0x314c60089f70d46 0x137c2eb8c650962 0x1f463a886d15d2)) (q (w 0x239451b87190086 0x175c59e87cb0672 0x154c430820310d6 0x3bc612811d0c26) (w 0x25b45ed862d0c7e 0x264c013801d08d6 0x160c0ef850e8087 0x1ecc2598a3a81df))))) (q (q (q (q (w 0x20241908d19069a 0x1ea43df872918e2 0x20241c0446b8386 0x1f2a31fccf517ae) (w 0x25b608e871901fa 0x11cc04b80950b39 0x46c33c892d02c2 0x1e2c60387270e3a)) (q (w 0xc8408e84b310c2 0x41c06582b505aa 0x18fc06d896d02ba 0x23c318846b184a) (w 0x1bc4316807d0112 0x10c27381c30c7a 0x744c983c10aa6 0x2c6c3d94095804e))) (q (q (w 0x9c04a848308fe 0x12e425e801a804f 0x25e69b8376812b 0x18c40b0c02710b9) (w 0x12f6637880c88e7 0x2bba31ec02113dd 0x8ac11481b50b72 0x1bec4828b531282)) (q (w 0x2034323863d1226 0x49c0908a710bae 0x213c22484ab19da 0x11cc42984b1069a) (w 0x218401388551092 0x1b7c63741b5803a 0x6d45da422b8d4a 0x215423988530456)))) (q (q (q (w 0x241c0138a71109e 0x5020dac02702c2 0x1c2c54483a71016 0x217c1a689570eee) (w 0x125c01a862d10ae 0x21240da85530122 0x11cc4298161003a 0x91a0dac0270f4e)) (q (w 0x12c42558be70afa 0x1c6c1e58563106a 0x1c344778abd0ea6 0x213c115844909ce) (w 0x61c14e8788848f 0x10e41a6831718be 0x7bc2be8599086e 0x4944ce8be70fce))) (q (q (w 0x212454483a7106a 0x20aa31ec85f109e 0x2d2233cc857109a 0x19e45f38be10afa) (w 0x1dec1c4833f0b72 0x1c3c123873b0ea6 0x218442f863d0e1a 0x1f9a123c84f0892)) (q (w 0x4943e481430306 0x255c3bd8933180e 0x125c01a8857069a 0x18b442f82470122) (w 0x7442487a7036a 0x9c239885302c2 0x6d608e884882c3 0x58600e802702c2)))))))) (q (q (q (q (q (q (q (w 0x9c0b0847f1221 0x11da0b0c305004f 0x4743d34247804a 0x21241018027127a) (w 0x1872013c161003a 0x1c34387873b0ef6 0x11ce1d7858b08f6 0x2d522c5c1b7131d)) (q (w 0x32440db876b06a2 0x1dd438286af058a 0x176c23b88030d8a 0x18f61468d408c3b) (w 0x19e61c7811b0c39 0x36c0798bc90fbd 0x202c1d382f2906b 0x228c2a980911a0e))) (q (q (w 0xe3c6558954927b 0x2c94467857f127a 0x24f624a88db106a 0xf8a4aacd471145) (w 0x2c9c2a9809115be 0x23bc4d284770712 0x20d416486a70d5a 0x24f42dd84950bb6)) (q (w 0x3e46414835804e 0x63c24a81431792 0x9c41a8769127b 0xf9c21583be906b) (w 0x19e44aa499387c6 0x9c07688db111e 0x2c9a33cc5e10c5e 0x1ab44d284771a8e)))) (q (q (q (w 0x176c33c85bb0592 0x20d43de802701da 0x1bba33cc5e10c5e 0x1d6c37d495583e6) (w 0x1d6e2ed8477132a 0x2a5251dc5e11a8d 0x98c2748a630c7a 0x16f435787530596)) (q (w 0x44408d87050e02 0x28ec59384770eb6 0x3b446d888f0bb6 0xc9c31788350f7a) (w 0x13a601386790646 0x1a9433cc84307dd 0x24c437d81b70ad6 0x228c59384771032))) (q (q (w 0x351c076888f0bb6 0x13a42dd85b90bea 0x20d43de88db0bc2 0x1ef456880270c5e) (w 0x1702274c62f106a 0x231c27482ff0612 0x170668d8b2289d3 0x11f453b87bd12c6)) (q (w 0xc243de48198906 0x13a42418819106b 0x1b34357824289d3 0x16fe35785be8487) (w 0xdb240cc35d1901 0x26940938121165a 0x228c35386ad120a 0x3cc608857f08e6))))) (q (q (q (q (w 0x233c153834d0b82 0x24f454688730fbe 0x176c1848495000e 0x24f6447854f004e) (w 0xff42dc89e11055 0x228c4f0c57f0756 0xbfc4aa8a05119e 0x1ef456888db0bc2)) (q (w 0x13a431788db127a 0xc242e08a76927b 0x1ef423e854f135e 0x13a6274893d0906) (w 0x25842e0ca7d05d5 0x25c4451493d83e6 0x176c0798b3c92c3 0x29c627486329477))) (q (q (w 0x133a53ec5491279 0x2a8c55e8b1b8e42 0x233c4b084490756 0x22f42f08a7114fa) (w 0x258618488c709d2 0x19dc02c83a913e5 0x2d9460f813b101a 0xf04447802701b6)) (q (w 0x286c4c48c108cef 0x12f25a4c2a71313 0x1c040db8abd0c8e 0x60c33b8477131e) (w 0x176c5918121024e 0x21cc5a487df111e 0x12f64cb838f004e 0x2440a181831645)))) (q (q (q (w 0x12f44cbc8a3092e 0x25844398b490fbe 0x231c27488bd004e 0x248c46e44bd8612) (w 0xeac50a4923871e 0x27da4b0c38f0892 0x1bd400f808918a6 0xd9c4958d0f0572)) (q (w 0x12c408b87f70236 0x3b4632888f0406 0x137c16f80270bb6 0x2584451855315d2) (w 0xbfc5388a7d119e 0x9c07688c70bb6 0x13a445e84bd0f7a 0x12f625e87bd15a2))) (q (q (w 0x2332478c8f10795 0x11943d049618306 0x5f406a814f0296 0x35442674a158306) (w 0x228c45e844914e3 0x24f44aa4b559756 0x12f42a78b55119e 0x1bd249ec2ff09d2)) (q (w 0x174415c84ff0736 0x6fc1b3892b1a1e 0x18cc21488291496 0x26bc49e87bd0932) (w 0x13a425e854f05fe 0x60c09386768853 0x19de0138b490fbe 0x1249ecbcf0d4d)))))) (q (q (q (q (q (w 0x24b439884770722 0x237438887090d76 0xb2409083270646 0x9c15385db0cee) (w 0x27c2002c88f127a 0x1bea33bc13b00b2 0x58c33b493d979e 0x1f7c2ed8183000a)) (q (w 0x24f41d580271692 0x189c50a40058892 0x2f9c31986250c3e 0x12f45a487df057a) (w 0x10a443981250fee 0x12f601384e9117a 0x1fdc25e8005119d 0x10a44398309024a))) (q (q (w 0xc244cb84e9117a 0x10a44398b490fbe 0xb4c01384e9117a 0x22f2002c42910e6) (w 0x16274800508fe 0x10a621d82830b5d 0x17c225ec58512d1 0xba467744e98a9e)) (q (w 0x1614598461f8276 0x23742dc89268cef 0xff62bf83fd0756 0x13424cbcc350fbd) (w 0x1dec33349f1889e 0x2856386870f0e76 0xd125aac5db1811 0x1c542644bdb94c6)))) (q (q (q (w 0x30261b182f48e2b 0x9c2567c4a9159d 0x177c4a3427186be 0xec41d78c68928f) (w 0x31c62e8852698a7 0x31bc55183ad0da1 0x32ae14683769547 0x2904090812717f2)) (q (w 0x6dc38286cd0d76 0xe3c2ed898f08ee 0x2afc4404cc5869a 0x23f41a08ca0957f) (w 0x20ac28985b903a6 0x15fc1d589ad120a 0xeac50a847a8a27 0x5dc13f82ea9057))) (q (q (w 0x34ca0bbc1f307ee 0x18e447989050d02 0x263c16583910d4e 0xfde1a682a70bb6) (w 0x23f611288f30469 0x1c2c13185f517f9 0x1ddc3578d3b0dd6 0x176c4ab877d0eea)) (q (w 0x1bae09084df054e 0xb2c65b802b08ed 0xae2ed8987125a 0xaa50ac29d06ed) (w 0x32861538bfd8242 0x32aa559cab306e1 0x27d43be8bf90d9a 0x34ca677c34d1282))))) (q (q (q (q (w 0x2a7a683c6b30eea 0x34cc5fc87790ea6 0x18e4340834d1482 0xf4405085b09a5b) (w 0x34b435b8abd0ea6 0xfbc238840f080e 0x24b415385db1a72 0x3d4566865716ca)) (q (w 0xea44f18d2c8143 0x49c10180a1087e 0x28601380f50242 0x101e1d589e712ad) (w 0x1a042fa80a11a0d 0x80c07a863919de 0x4840938027054e 0x6e2050c34d080e))) (q (q (w 0x6e616482cb064e 0x11d4207c4ab194d 0x1ab447789a508f6 0x2b3433e81b90d4e) (w 0x11dc484847493cf 0x176c4c3892d1822 0x33be1c98d209213 0x255c1f780090ee9)) (q (w 0x162a004c4df08e6 0xa7c11f458b872a 0xa5454a4d078542 0x2a2425884249a43) (w 0x24b4387877d08e2 0x350635986b90d76 0x11cc21289e31a65 0x9c10183ef18d6)))) (q (q (q (w 0x137c0ef85f888e7 0x1c741718d1f0e2a 0x24b435d86af11de 0x77e15387050df6) (w 0x2a2430d850b1a65 0x290434088ef120a 0x1bec0db86bb0c72 0x176c23b898f0e0a)) (q (w 0x142e0908127069a 0x133a2fcc1df08e9 0x1a7c63287159412 0x18724f1c5db064e) (w 0x18762de85bb0eb6 0x18f23adc2ab19de 0x298c1f78a950ad6 0xc8c35782630c8e))) (q (q (w 0x11dc5aa8705064e 0x11d2635ccef0bb6 0x2282487c477121e 0xe545b84cef8c86) (w 0x16c268fc47708ea 0x1d3c6354d45851a 0xde2484c75b1212 0x261c45086c5052a)) (q (w 0x12dc1948c1114a2 0xe5442186430e2e 0x3b42ed847708ea 0x16ba25bc11b0222) (w 0xb240ca861b06de 0x1abc47789050ea6 0x12dc38286fb0e02 0x24242c283e90bb6))))))) (q (q (q (q (q (q (w 0x9c07681110236 0x79c146826c832b 0x27dc34e88a1084e 0x1c2c3408c9108f6) (w 0x1ddc31c86430d5e 0x187430a83950efa 0x16140ca85bb0552 0x3b4101890907d2)) (q (w 0x46c088811d004e 0x13ac450846e832b 0x190c1c784751922 0x79e2ed8477072a) (w 0x1a9c47783ed08f5 0xe5442186dd03ce 0x176c23b8475071e 0x17d408d811101da))) (q (q (w 0x98c677861883cf 0x1bec35789051922 0x3b42ed81e70e0a 0x79e2fa811b0222) (w 0xa34136c5871285 0x17121f6c69d1142 0xfb464881b30ada 0xaa430e83950c86)) (q (w 0x46c0ca81e70b7a 0x9c07685db0222 0x98c5b884ca832b 0x1c1449686af0e3a) (w 0x109e07685db1a3e 0xc8c2778d450d39 0xb2455c84770c86 0x24b43a98c9104c6)))) (q (q (q (w 0x1c9c38e87210d5e 0x176c2138441099e 0x109e08d811101da 0x210c23d8a0912cd) (w 0x46c0888025078a 0x5cc17e8d3e878b 0x12de5b2880c88df 0x255c0048d3b0ee9)) (q (w 0x28246a08d2c8013 0x176c10184ab08da 0x2d941a680f501c6 0x12fc68b44eb804e) (w 0x186c35a8d2c8b8b 0x12ac4068a090b0a 0x191c1a680270406 0x11d40ef84728d03))) (q (q (w 0x160449388de83bf 0x12c4255880d18a6 0x1b761a18cde88e7 0x161422089210c29) (w 0x319421385bb0eb6 0x109e076811b0bb6 0x24b44018d1d0589 0x22d2490c5db130e)) (q (w 0x17ac1c78227037e 0xa84237814308ee 0x2fc43c8808b030e 0x144c2bf86fb0e9a) (w 0x255440c8899116e 0x22fc40b85db12e2 0x22da237c5e105fe 0x22641a9840712aa))))) (q (q (q (q (w 0x22fc23789710fde 0x257a237c5e105fe 0xbbc178834103a6 0x15fc56185d109ba) (w 0x255440c88b7037e 0x45c45a87ef0a9e 0x178423787b3032a 0x21fc40b802705fe)) (q (w 0x14318862d117e 0x34fc0488898832b 0x1ecc184887f0142 0x1f72050c027023a) (w 0x69c45a8c3109c6 0x22dc1fb8cc51726 0x258443b8899080e 0x49c43f82030306))) (q (q (w 0x4743d983090242 0x22fc1a681250fde 0x2942237c6310c5a 0x11bc3ea85138652) (w 0xa9c1a681250142 0x176c45f819510d2 0x143168631004e 0x65618488768143)) (q (w 0x25543ca446f8306 0x1c3439d8667183e 0xf2a3eec70f0ef6 0x1c6c52d4927875a) (w 0x12c23d88ef0fba 0xc2406d81731a22 0xff44aa87f28fbb 0xa345dc49678fd6)))) (q (q (q (w 0xc8c321869d0b0e 0x2dc60238123064e 0x17843ee897112cd 0x307c3c547dd8612) (w 0x36c18487dd0fd2 0x11ec477871b14b6 0x25523eecd110096 0x1edc211895585fe)) (q (w 0x1cec3bd88c50fba 0x12423d870d0e1e 0xaf45b88d110096 0xe8c05080050c5a) (w 0x1f7601380f501c6 0x12641fe8b250f6d 0x329c4f94b938f5e 0x16406589ef18ca))) (q (q (w 0x176c1b2813b0e4a 0x255444e80a1004e 0x178400289710c5a 0x307e17f89610306) (w 0x17ac5c8824d13f1 0x1c94635c0790286 0x25842248c1f01f2 0x20643ec889d0306)) (q (w 0x2843168d4312aa 0x1784002897105fe 0xae433086fc983f 0x187c379844f053a) (w 0xbfc4b0818306ca 0x3e463586f28cc3 0x20640c189610cc2 0x15fc415880f0fa2)))))) (q (q (q (q (q (w 0x9c0508a3b183e 0x19862f0897105fe 0x1a7c1ca87450c79 0x133c50484410c8e) (w 0x1bec38d874d08ee 0xc9c19184b116a6 0x48c08f8c6515d2 0x9c2ed804706a6)) (q (w 0x19844b3463d8142 0x284002862d12e2 0x296a330c5e105fe 0x20ae227829d1536) (w 0x1ca4636814b02d9 0x89c06481bd08aa 0x23c04e82a11526 0x15fc415877f030a))) (q (q (w 0x20642a987b70676 0x1e743cf8b9312aa 0x18c417f86610f46 0x28ec1d180050c5a) (w 0x30120dec0270142 0x27cc0658c650096 0x16438c83cf13de 0x25842ed813b147a)) (q (w 0x60c43b88650892 0x1fa40138a3b0f96 0x198605083090c7a 0x2f9c4ce83bb160d) (w 0x894111824d03a2 0x3e409b871903ea 0x21b44ac85490cc2 0x258443b886507fa)))) (q (q (q (w 0x1f2c3f483090306 0x28ec31e81bd0f52 0x143168027057a 0x6f63ee83a30142) (w 0x11244aa8a7111a1 0x21d42f08971114a 0x1431681bd0f7e 0x34e46a041bd8142)) (q (w 0xff41e78d2d0d66 0x2d9415385db0892 0x484566865700da 0x2842f381270746) (w 0x3d410181bd069a 0x36c30f83cf804e 0xd342f38d010612 0x49401380a11476))) (q (q (w 0x1aec47c463d837a 0x1c1419383230046 0x11dc2858b55157e 0xff41fb82a70bb6) (w 0x18f432bc1210142 0x9c1d181bd024e 0x1a0457346618406 0xff433083911a5a)) (q (w 0x2842ed82030892 0x6f409081270746 0x2f9a330c63d004e 0xa8414f81d1141e) (w 0x7d4112822300ae 0x1bac015877480af 0xa7e1a682a712ae 0x1bcc44e80ab00ad))))) (q (q (q (q (w 0x17ac14f87eb12c2 0x1e3407c808b18ae 0x18f4330861f0fa2 0xc242f38d0110ee) (w 0xe8c002862d057a 0x28ec0908127024a 0x6f41a680270142 0x1bec4828d3280af)) (q (w 0xd342ed84711a82 0x34b448e84c88c7b 0x33f462c849b1412 0x1edc275863d0712) (w 0x190c3428b650406 0x4841d1812701ea 0x1e7c0c2808f0b8a 0x1dfc1e787af024a))) (q (q (w 0x36c0de834d0bce 0x9c0508a3b0f3a 0xf3e00280570f46 0xc9c19187310d39) (w 0x243be82430d76 0x2d9432183cf12ae 0xe8c2ed820301ea 0x9c0908127054e)) (q (w 0x195c004c1bd069a 0x9c1d181bd024e 0x30c43da43cf8406 0x69c1e78389071e) (w 0x80c1fe87b707ee 0x49c1d180a1004e 0x2402b81bd0242 0x1aec11a8222879f)))) (q (q (q (w 0x11dc4c78705034e 0x1b640ef44eb8bb6 0x191c53186810d0a 0x162c1c986430c72) (w 0xf3c14f834d0bb6 0x6f409381210012 0x77e01380a10746 0xac5f387751739)) (q (w 0x142a2e2c3a30f6a 0xa7c3db85c503be 0xd3402b8009079e 0xa9c1d180a10406) (w 0x6f40908127004e 0x4ec02c89ee8013 0x229422481830612 0x1efc09287f908de))) (q (q (w 0x9c0de8b490fc2 0x28400280090c5a 0x86c4a3405781b6 0x23442718c310276) (w 0xe2423688631ab2 0x36c51e846f114a 0xc245a487e10306 0x28409287f90f7e)) (q (w 0x18b40048027037a 0x132202bc057000a 0x1c743238c6f101a 0x1c044968023157a) (w 0x176c23b898f157e 0x8e2248121024e 0x8c1c8838f13cd 0x229402b81270242))))))))) (q (q (q (q (q (q (q (q (w 0x4943f087f908de 0xa9c00487bf1692 0x176c10183a3037a 0x284002862d004e) (w 0x1a94303836c8013 0x133c38e871b125a 0x8e2ed8c650892 0x322c46281e312ad)) (q (w 0x2d6c50484410d0e 0x241438e8a89099e 0x1bec49688ef135a 0x6f61a889e280af) (w 0x241439383231592 0x19a433989210056 0x32dc01281310cd6 0x80c213805708ee))) (q (q (w 0x8c2ed8c65023a 0x2407681110236 0x181a02bc0270142 0x15c0efc37d1232) (w 0x248c5524057804e 0x26bc592854f11a2 0x78e17f83c10932 0x1fe43cd86ed1031)) (q (w 0x45c02c843b089e 0x19cc38e8131099e 0x86e4168705125a 0x614150808f055d) (w 0xa7e21d844f0f36 0x1c6c33988ef1a45 0x206414f84cf0e4e 0x45c4aa87f911a2)))) (q (q (q (w 0x22942a98893105a 0x11d4258811b0712 0x1f840f1821b08ee 0x474632805710ea) (w 0x1431686310bb6 0x2461a80ed025a 0x22da002c0270142 0x111411640098c62)) (q (w 0x1bec36f83cb08e2 0x2af449386d080af 0xe3c384870d125a 0x78e32383868143) (w 0x2d5460d8391071e 0x17e41f7421b8bb6 0x298c1c986d9101a 0x162c28586390c8e))) (q (q (w 0x484093834d0bb6 0x44408d8022853f 0x2d6c59d8c52855f 0xdb6384871d08f6) (w 0x1f821e7c631117d 0x69c56345f981e6 0x1a9c4d682448c0f 0x176c0d782610596)) (q (w 0x6b46674261854e 0x6bc1c7898c8c73 0x329c23d463d8bb6 0x86c35385f511de) (w 0x86e2ed82c916aa 0x11ec23a840f08ed 0x1a9c35688ef134a 0x1aec1568638881f))))) (q (q (q (q (w 0x11d2156c7050df6 0x78c15646579316 0x1abc16482cb035a 0x1f620f1c2a70e0a) (w 0x91a156c7d1006a 0x84c3568287134a 0xd5431c82cb0422 0xac359868b191e)) (q (w 0x76c15385db0746 0x10e418b428784c2 0x267231cc597086e 0x9fc330c2810946) (w 0x199a340c59904f6 0xbca333c9ad120a 0x1a1e2dd82ab18a6 0x132233bc04b0ced))) (q (q (w 0x1c742b146ed955a 0x1b445b2892d101a 0x8ac050847b075a 0x2b4a050c38f0892) (w 0x24bc23a487780d2 0x21942a6886a918b 0xc46479831091f3 0x246623d8b2d18a5)) (q (w 0x247642b83fd10a5 0x24662bf81211231 0x6942e885cf11e9 0x173e31c8680834b) (w 0x15cc5618b7509f5 0x10dc4a88a6b0296 0x138c2a085970872 0xef413d899c8c73)))) (q (q (q (w 0x18e631c86818b32 0x2f941758363141d 0x246231cc63903f6 0x34ec38787790f76) (w 0x1cdc39e873b0e5a 0x1cf626f85d70ff6 0x1fee52d88e10fc5 0x12c465b891513ed)) (q (w 0x176c6328ae916d2 0x16f44ca48e181da 0x267231ec63d11eb 0x11ec10983a703a6) (w 0x1a9c35588ef15aa 0x6bc1c7863c922b 0xdec602463d8bb6 0x1abc397864a9233))) (q (q (w 0x11c2325c7050e02 0x66e254860d0336 0x230c491c38f1261 0x24be2ed8c2c924f) (w 0x29aa498caa9047d 0x7dc3304967886e 0x19844b385988cc3 0x1dc430d466186ba)) (q (w 0x1e9424b88368ee3 0x3d40ce826292cf 0x18340b8419d8bb6 0xde27f84fb006e) (w 0x672306c2810945 0x176c07a839511ea 0xe6c07f8036833b 0x13ec66e84fe806f)))))) (q (q (q (q (q (w 0xe6c0e584fe91eb 0x203c04889aa9317 0x27be07c86f693cf 0x1adc56a873b0489) (w 0x9d40cb49f3835e 0x2a4e6a4852294e3 0x24c2554c0b10181 0x24c62f282f503ee)) (q (w 0x23ec11f860d0a45 0x11ca172c2b705ca 0x6bc4ca83950c8e 0x11ce29985db09be) (w 0x18f2306c6a90589 0x13b4162463d8a76 0x1c4438486af1006 0x287e1cc8a1e95a7))) (q (q (w 0xfe2e48385007d 0x24c2573c42508f5 0x179406f4b7586ba 0x23bc4828ae681bf) (w 0x162c16586470d4e 0xd3409082a70bb6 0x6660cc823e95cf 0x306e4528491117d)) (q (w 0x27ce1a689f3191d 0x26ea60fc52f19d1 0x2a6438d870d0e76 0x2e531800b13ee) (w 0x2c0d883951329 0x2ba408d81110962 0x137c29785d718ca 0x1a9c2558bec8017)))) (q (q (q (w 0x263c16586570726 0x2fb615385db0b16 0x13f2616c00d0399 0x1842635cc51049a) (w 0x1c0a636c5ff0976 0x1c0e29d85db035e 0x27921b0c36106d1 0x82422143698756)) (q (w 0x1b344968abd06e2 0x11ec38887090e1a 0x20346a083a9139e 0x2d941a685db08da) (w 0x49c09083690436 0x74c2904209854e 0x186c1d389cf0afa 0x23bc482847b1592))) (q (q (w 0xd3438286fb0d76 0x31bc1e686d08437 0xe3c29d8a55134a 0x1b46666876c8887) (w 0xe8c524804b1661 0x224c46b8c60994f 0xb14191862d11a2 0x1abc6668693035e)) (q (w 0x31862ed84750e0a 0xaac63085390339 0x31862ed81af0cae 0x1442662c5db15d1) (w 0x192a099ca450266 0x192e2ed84750a72 0x19cc4968b69196d 0x28e2667c77d0eea))))) (q (q (q (q (w 0x1b1251cc5c90be6 0x337e1bc8cdd9242 0x2d94674c69319ad 0x11042c28bd499fb) (w 0x329e29c8299194e 0x34f268bc34d1a21 0x1abc0d782c50652 0xa644f44d1d8e0a)) (q (w 0x1c143668d1d0fae 0x2a0e5418bf493d3 0x11ec17a83a71a05 0xccc569835d03ee) (w 0x29b2569c3210676 0x2c45a34bf583a6 0x9440b680bf029e 0x340e0c28579013a))) (q (q (w 0x32406082730545 0x116c04f85770547 0x2aa2681c1851a06 0x1af411f8599013a) (w 0x116c5a34aa9830a 0xa0413a8597018e 0x1724300802d1552 0x6146818c6d0c22)) (q (w 0x1fe2063c547105a 0x16fc55c4275822e 0x17cc26f84730556 0x340c063861111a2) (w 0x1e6c53384a904ea 0xc8402c805b00ce 0x22942ed89b915ba 0x14e414c88d71126)))) (q (q (q (w 0xee464d40c7835e 0x2b5410b805907c6 0x1fe41c486ab0306 0xa9c092898f0596) (w 0xd42a3830110ea 0x11ce24b882d0bb6 0x1cd462389ef027d 0x60c24b83010b7f)) (q (w 0x6bc0908bec93df 0x25a40548720968f 0x179c227834f099e 0xc8c2df818d0f36) (w 0x27bc3fc89b9064e 0x12ac5a388750602 0x11cc4688c610962 0x6bc06387bf092e))) (q (q (w 0x224c46b82990a72 0x18c455288bf114a 0xd743ae40a98c5a 0xd742e882e4818f) (w 0x7dc5c442e5818e 0xb945ba82f50c12 0x2dbc28c8b5e869f 0xdec1bf899488e7)) (q (w 0x6bc29c8473084e 0x2d34084437f8bb6 0x96c0b680cf029e 0x33e0c2857704a2) (w 0x184406782e516e9 0xc84067c18519f6 0x1e4c51c8cdf0fe2 0x206c441886b199e))))))) (q (q (q (q (q (q (w 0x151c14c87fb06fe 0x18b431885db0bbe 0x12a408e8117025a 0x426088811b14ce) (w 0x1b9c33585bb0055 0x220c4608ccf11c2 0x46c2ed837f1186 0xdfc44d42518222)) (q (w 0x2b9a084c2510212 0x6bc66284b1024e 0x20ac1a884bc84a3 0x12a4067425b8bce) (w 0x6f44a142e58f46 0xb43bd857d1266 0xb9419185c91472 0xc9c191825b0efe))) (q (q (w 0xa641d189b90642 0x12c42ed853908e6 0x177c0d78cc50956 0x2d4c36142e58a8e) (w 0x11c4f58353064e 0x57c172879e8a33 0x331425884ab0a32 0x176c0d7853908e6)) (q (w 0x1c62172c3a30532 0x3fc07c880b0772 0x96c3c5808d027a 0x125c0c183270646) (w 0x151c17287a90fd2 0x26e414c851904a2 0x14e423984b10956 0xe8c0d78cc50bb6)))) (q (q (q (w 0x2aa42f588fa85cb 0x7ec039809b05e2 0x5c407f80f90de6 0x31c1188233013a) (w 0x1fac3c683010306 0xb9440787af10ca 0xc84193832304b6 0x18b431885df1372)) (q (w 0x12ac28c82510952 0x14e42398cc50962 0xe8c14c85db035e 0xd1c577425b8212) (w 0x23bc5a9872f1802 0x1a1c16586a70d56 0x2a0c1ca81d70ada 0x137c2bf89951986))) (q (q (w 0x176c29c84730532 0x6bc66284ab0962 0x311c07c872485cb 0xc0424b813f1236) (w 0x1fcc4368183113a 0x146412d82e50f6e 0x11cc25884ab04a2 0x176c0d78539198a)) (q (w 0x96e08482990746 0x23407c8aff0db5 0x16743c989bf003e 0x11dc2f381210962) (w 0xd3409387f108ea 0x57c43581250436 0x226c24b85db0a8e 0x1a1e18081428aef))))) (q (q (q (q (w 0x21ac0938121050d 0x1e4c680808d0d0e 0x14cc2bf8bb91056 0x1ed424b85771182) (w 0xa6412d889b1186 0x4260ae81090746 0x187435789051039 0x195c0ce87050df6)) (q (w 0x6bc2ed84750c96 0x1a4c557419d8a72 0x2dec178877d03a6 0x19c56e425b8b9a) (w 0x46c32183ec80cf 0x274c23b42878222 0x32421f6c39516f2 0x1c4414385778d5e))) (q (q (w 0x2cc40f3847b0552 0x67438b86a11212 0x21fc08d81111086 0xa6429c83ed1172) (w 0x228437e41e78bb6 0x2a0c35084510ada 0x190c37c8717186e 0x210c26f857f033a)) (q (w 0xfb40f3811b0222 0x22e443f85db00ce 0x67629c81af0532 0x7540f3c6430cfd) (w 0x29040908cd706e2 0x261c4798ad50d8a 0xd3416586a70d56 0x6bc2ed82a70b16)))) (q (q (q (w 0xb2c1558cda850f 0x199c228c6890d4e 0x2a0c1ca81dd0ada 0x137c2bf89951986) (w 0x21a40af8301116e 0x14e40ce87b3050e 0x21fc45c8299035e 0x2a40848899116a)) (q (w 0x2a631885db02ba 0x4264f485b7117d 0x1e743ec815f0f95 0x1f6c1bf82e504a2) (w 0x28ec3e687d10fae 0x1f5419489b8833b 0x2a4084819d116a 0x288a054c62d0c62))) (q (q (w 0xd240ea8aaf0272 0x261c3628cca8213 0x190c33f82c70ebe 0x6bc14c85db024e) (w 0x3d409cc109054e 0x67607683a301c6 0x179c5248ce50689 0x13cc3cd846d0ada)) (q (w 0x137c0c6872d09ea 0x1fe446885bf06da 0x21d44f7815f0602 0x6bc29c8497033a) (w 0x1f8445288d70f7e 0x18c42ed8aa5117e 0x38c07a80f30c5a 0x3442128c0ed0746)))))) (q (q (q (q (q (w 0x1a2c66b428781da 0xdb6674877c85cb 0x18541bfc5870979 0xc9c19185b906da) (w 0xb94396876709ea 0x12c42558519050e 0x11cc09c829908da 0xe8c2ed8539035e)) (q (w 0xdb607a80e301da 0x15fc1d88bb91a21 0x4e41b68ca71492 0x38c07a85db08e6) (w 0xa640d780ed0746 0x19fc65d44738a72 0x75c2b689730c86 0x2a0c361868903ba))) (q (q (w 0x22dc2bf86671986 0x4e4434815f0602 0xa640d783a30bb6 0x18c445c88990a72) (w 0x3b4318847319e6 0x1e4a239c0e301ea 0x20ac3f885b7937e 0x2304299857f1772)) (q (w 0x16fe24b829902be 0xd343f885e70b6d 0x125c2df886b024a 0x11cc44d88b519f2) (w 0x18c405480db04a2 0x1c9c2bb88a08153 0x28242c284cf1286 0x299c4218643101a)))) (q (q (q (w 0x44408d85db18ca 0xde41a381bc84a3 0x24b4366871d06ee 0x9441ca84770e0a) (w 0x241451c41bd8bb6 0x133c3c3871b019e 0x2b4c0de85a5053a 0x14a429584a9107e)) (q (w 0x45c2138a670fca 0x20cc3fe8841025a 0x20ec51d87c7107a 0x2f1a067c5e1108e) (w 0x20fc295857f1056 0x1e944b3815f0602 0x1f1c41e8837019e 0x33e423883b1476))) (q (q (w 0x1df437586bb1a59 0x1614573861b09da 0x49c09083e90882 0x162c1a6829f0a16) (w 0x20cc42080cf1062 0x33e423883b107a 0x1e1c128c18d1789 0x20fc295857f1056)) (q (w 0x1e1a213c15f0602 0xd343f285e7137e 0x109c239c831024a 0x36c07687a512ce) (w 0x211c51d87c7019e 0x2a441b883d1076 0x1b12054c6310c5a 0x337c1bc837b1006))))) (q (q (q (q (w 0xac33587e2819f 0x24c40c282a50f36 0x22fc2738be70cc2 0x46c416835d1126) (w 0xf1410b44278222 0xac56a8477057e 0x2384335866f125a 0x44421388d10a66)) (q (w 0x235c44984e70236 0x30d43f085db18ca 0x44406742bf917e 0x15cc15f80cf8236) (w 0x21d414c84e70c22 0x299c25884a9023a 0x2da442142bf917e 0x107c382880d0ce6))) (q (q (w 0xe241cc881508ee 0x17fc30484fb09fa 0x299c13a82bf0b92 0x153446b88930bb6) (w 0x22fc0678321114a 0x139c14c86310c5a 0x15cc1ae819884eb 0xd244f141998c22)) (q (w 0xc8c362871d06ee 0x176c4de82a717fa 0x224c15fc127054e 0x2eac43a829911ae) (w 0x22fc45282750f7e 0x2a427386310c5a 0x179c4df879a84eb 0xb1a213c1250ff2)))) (q (q (q (w 0x19fc34e81a91346 0x190c21383490686 0xa6446b85db024e 0x8cc1b54427854e) (w 0x109c43a40a38146 0x22943df8bab092e 0xe8c318862d117e 0x36c07680f501c6)) (q (w 0x9d65ef80a904ea 0x15f42bf8be70f6d 0xddc5b48cee86d7 0x109e33986cd0532) (w 0x15de45c887f0e0a 0x7741d8833d08f5 0x1c1c107433d8a66 0x12c024804508f6))) (q (q (w 0x162e5dc82868093 0x1c422dbc047050d 0x16fe025847b1892 0x182614c82df0b6e) (w 0x75430d86b51481 0x11ca30ec67f0b0e 0x11ce3d289671756 0x192e64786b512ad)) (q (w 0x110456e85331915 0x11ec26783c5035a 0x1c443938477196e 0x333c5b784270e0a) (w 0x33c2588111064e 0x176c533811b18ca 0x250a213c29903be 0xa4c61d465786d6)))))))) (q (q (q (q (q (w 0x1d0c50482938e42 0x1a7c4f18c6515d2 0x77c2ed83510c82 0x1b42320c323064e) (w 0xa6432b83511346 0x139c21387b90bb6 0x195c32085bf03be 0xa645d587b906d6)) (q (w 0x2f9a2dfc4e7084e 0xa6462546618b9e 0x19845dc87e88d43 0x1a844368be70afa) (w 0x184c2f3878b031a 0x2f6235ac2990c62 0xd44368c6410d3e 0x176c19383230d6a))) (q (q (w 0x21bc14c81df09ce 0xf8a375ca3b0f96 0xe9c1c4878b011a 0x24cc23d847714b6) (w 0x1a9c35688ef134a 0xd6c40187748df3 0x1b5435f8585072e 0x228434a89690002)) (q (w 0x1be466682c90eda 0xd4466284b10956 0x1bac02386b5068e 0x1ea443787cb092e) (w 0x77c51d85db0b7e 0x627384270a9a 0x161434f880d08e9 0xc9c19181d503c6)))) (q (q (q (w 0xdc45208b6f0c36 0xac36286b30eea 0xd34093864b0242 0x176c14c8001054e) (w 0x11da000c1df09ce 0x19a437d8131078a 0xc9c528435b98ca 0xf164828b531592)) (q (w 0xc9c1b784bd0c81 0xdbe1a8834703be 0xa5438e869f0e29 0xd441b780cf1242) (w 0x4441ad83c5068e 0x299c63284b10236 0x255a1adc1df0bb6 0x1984015883f0eea))) (q (q (w 0x1f944bf8121024e 0x20c41538125069a 0x21041ad87a51756 0x18c430984e70002) (w 0x1faa000c1df1476 0x2f9c2be86391772 0x1a843c6889d031a 0xa6440786130bce)) (q (w 0xc9c368436f8602 0xd441a381df0bb6 0x227431c8be6878b 0x11ec02581291802) (w 0xb2466286a711de 0x18ec15283c516aa 0xd041a987eb0306 0x176c16f830106de))))) (w 0x1f44407889f0c26 0x109c3d782991476 0x12989ce 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,344403808552549384815956454663190315704340),(2,761166618121928791),(3,127557845835929),(4,139103656788064),(5,1182079708640765511568200572247299334122709012),(8,344404141244948788531710383740337301651510),(9,119860593524869),(11,119860593524871),(13,119860593524883),(14,6752269497595817812020),(17,21103644608690493758870431399520911366),(19,761166618121920564),(20,31240590312500690620991037716359217220),(21,69288037739148315056342265448676605958),(22,1071984270166999137),(23,846777897163235461),(26,127007083397273),(27,42041541452770861386071528828487016581),(30,8560320698774136848533),(31,626473528533903912762921525410),(32,59243416400319521383055493),(33,4624845006277166691098761167036468),(35,572010483016966175),(36,3247018796531493142535),(38,12027664488512367419431),(43,37634960748789270405644383685800465950979744350236),(51,257518126310462717474587705361),(55,178283313818643190094904737796),(63,6789122481387425898629),(74,1013431426018943123),(75,24763678768),(77,7969822189595405721735),(80,172881056776401581562117791389965275799573),(81,628935202221249512693071716484),(82,7969898764533369086097),(84,626466575291704972619102617653),(99,8523224525002107011231),(103,2028458864108874447333024021553172),(106,100067639189659),(108,436896997979889693),(111,8781695141205239062694),(119,13208337187768711438383),(123,163423802254450952530827460612),(132,454893802491338793),(133,98966516703367),(148,2821355999496635297083255567544238392484372500),(153,2109625644956859334816091282415654),(156,2150185508171584506316971785207812),(162,65288783476248604302254213),(164,4279923881266418958361),(168,436897547265941533),(169,9224371956933029240979),(170,8191196642473344655502),(171,68010157747890537280700550),(172,212945636025596127444474052612),(173,8191075032088595030158),(175,127007083389081),(176,6678482521300979605556),(177,1531305794707619928),(178,62870636581021727692275848),(183,1108009767241474203),(186,8412530502476195242009),(187,9371986446864805716137),(188,828750302635261961),(202,110512261300377),(203,8781695141208258961583),(204,42041906536141913247771881717579899037),(205,102768029760202199719116888),(206,32040260853933970167242773),(207,7379458821943284801608),(210,8375537968126484332676),(218,819754094066827289),(220,6247705149970195509013553187291140),(222,172881056715544446510728414868272767508500),(230,810742502202318980),(231,1026915284316102788),(232,1026919682631049348),(236,122406174453919455710953476),(239,48384350642229),(241,31149669900843607730098505227330751819672327438342),(242,10847144907794660253702),(243,262463237855265752722788368388),(244,10847144912193109417990),(254,819750800968704134),(255,1035923583082487942),(256,1035927981531652230),(260,1416241615949044978285014889780261618457157673),(261,3434412772862595250817342449118050543902728198),(269,103069486451798677192892471),(270,1135011022027194523),(272,42041541457709927084151767179805753441),(277,314468205628861285083839537220),(278,262472305979671133941301526556),(279,32038784983802034472189980),(282,1396207702229049397),(283,1551069587239133283506119694055957919223750815774964990007),(284,3246897199340480266248),(285,3246906202691444310033),(286,269902968825080357342314709038),(287,102266259734690),(289,589388335341408687189638689899076500209670),(290,886454532439467932373360123940),(291,12544308436059123949573),(295,6789226077374068539492),(296,65289410679056260041703569),(298,98967322140813),(301,621520255448393245376295378985),(304,38387195256937462955843604),(305,93091568209844249846513669),(309,287233524912174886024311808008),(310,69823149506607),(312,1148522920622301349),(314,626452067738958588115627343925),(316,8191183131675536392351),(318,67102983767833649421090950),(323,243223518949580806),(324,1783483730447704105),(328,3300654586388159899675400504979053442463055876),(329,901327040362071938462728454188),(335,11601851323299758946843751361809011269608214429716),(337,62870489056614781230874760),(342,6789104464786470010908),(343,2576128492271788788924613207990292),(345,56826302738953897734586516),(349,29319698081412988824395796),(351,144296340892036855254801594223203105243156),(354,1387141674136010772),(358,16576921686),(361,138548666359863),(364,74659729681887830950191268),(370,1873554622342529031),(372,905316444572688532),(373,104465954168998),(377,4686022490507520434246),(380,9297825615167321702424),(392,15237533076320894246950),(394,175925887311889),(395,76774980719648480066527374),(397,9297726496392966553624),(398,1108013066178961561),(406,86867190407193),(407,851279847053607069),(409,1139514621251829917),(411,9335092957069864034487),(414,4685936913868195700743),(415,115460865192700605262209076),(418,1783483730783207455),(421,139650191056927),(423,1557204809069011250796284813198982042487538300415705866397),(429,21103644616120854114633394954336149524),(430,860288145685758111),(432,1148522919883980959),(434,55314591963024861254811783),(436,38387195198408261328363561),(437,8449293402728773197848),(438,2576116112871580407073897521160213),(447,314470321581096005162735452204),(448,887298196832829572),(449,896305396087570564),(450,9335097462319832473769),(451,224307217989731),(459,11953940561512800755716),(463,1148548762434330850),(464,112163609419908),(465,548888),(466,5152306513329631407497292928835716),(473,31435797993686594795110436),(474,12027736546106405347334),(478,113263121064070),(479,126457663250566),(486,812120101089538250969568321543),(487,139654956302432),(502,2353017036080388916696743489470469),(503,15053020595190753755202),(505,923326993851793540),(507,1416236169935387045340462212260761958183223302),(508,932334193106534532),(510,38387232159455901723058249),(511,986377388634980484),(512,11363649245956354228265),(513,4685936918816065511497),(515,4685936913868195962942),(519,51343784359179007211323808897644527634),(521,574471886044236158666949132424),(525,16913375373),(529,819754098428919829),(530,1010274529158593919472804315198),(532,1657439573716615272),(545,71282001459477308395322872580345864233),(552,308305598454081704325748117426933275605515304930689028),(562,14631461010),(563,1026913079789002789),(565,23203892232876892279743852128923277796909769228312),(567,905316444505612441),(569,311732048360785010595840789823774328684568),(572,35062427851554095318466580),(585,8301940144665598787719),(590,1837537925454864445),(591,1891578919879663642),(592,1108013066782941337),(593,76775054583194764663054478),(595,9334881264245931221140),(598,1585320401255989277),(603,262472608211071987804453117958),(610,38387232159432809294143496),(614,564561413225790614244471111833),(624,6678478045741919027240),(626,15436906723),(628,1108011416911544489),(629,38551344259594473663763190226732097556),(632,76473118411300978417762452),(635,42208100642526010571310295726876237979),(636,106393958637253359051661385),(644,1139511323186667673),(645,172880225866895159300061600270764493570068),(649,4279923877417926762516),(651,2353026940507877404979661744947236),(652,172881056634397476935571782891778609643551),(653,131404995559591),(656,1071984270166769830),(658,1031423831812808851),(677,8523301086745326813319),(680,626466878297995236099029745817),(683,1328598175166021636),(688,13023896769179068997680),(689,1585320401323089993),(690,111527465611576750140743753),(691,10920940921525658525704),(695,1639370194458083372),(699,56662886894549044501682218951459880966),(700,130307430383788),(701,138554371571884),(709,38387453299684212555816966),(712,13503584176538181550126),(716,139654017433774),(717,3579082729849721790534),(718,247610980104290664207699984388),(731,38386973711360443963056134),(736,77077581330115492394197158),(738,172868607332188642691646571633166758980396139753390086),(739,11474370266987869544486),(743,628945781798122363267941925023),(745,17114824800),(753,67706598221985865129574496),(755,53332220035089),(764,1144000075715223573),(765,1783494729926393914),(770,1148555905367113890),(771,841869352861222898475878096916),(772,3711995423557932318630058217775125),(773,2089056),(774,1265544484197007380),(782,1000293939048349026936907276329),(783,55616823422429918816436240),(784,172881056776401581562117791386116246708245),(785,1148549311787319474),(789,77078245480477032680317118),(794,819741999438938137),(795,210015244730399),(796,23204159862244026830273392373835324557315603144857),(797,104465887019161),(798,3726638659792269549588),(799,567037293304356864596162691204),(801,1823994134176776196),(802,3318039),(803,1842008532686258180),(804,945855437886095507),(805,4685936899572397154345),(806,626453277144609765429198618758),(807,68917036561995408194854982),(808,26599061472351928090566676),(809,15200572028682915881030),(810,10330573027183293431813),(811,69216611555146411106762776),(812,3318025),(813,3350793),(814,3514641),(815,9408884439712303276198),(816,628943363872673616625396867169),(817,25994340335143130677428228),(818,12986944727638820331537),(819,15237839367829363425383),(822,8523404687681248616600),(824,3514649),(825,3547417),(827,314470321433440985030986973188),(828,262470492369526738817313349636),(829,25703202876),(831,1819512527668027438),(832,76775608129653607589544070),(833,262460819745340580137078677510),(835,972878135564640392),(838,66497856775239681491280019),(839,10920801280799883444249),(841,3547433),(843,128452426897000134244352014),(844,6715340009791994380304),(845,14499618272979467206722),(846,1819512527466643500),(847,1842030525603495980),(848,69825901084713),(849,14942340130748496445506),(850,15237582610421116428361),(852,2531609),(855,3547445),(856,819740904289386517),(861,3547447),(862,139654017458350),(864,107598678058756990325825572),(870,3547457),(871,3252551),(873,2150183033198643116711202311913476),(874,3318085),(877,1026900988382969956),(878,1819512527802261548),(881,314467903065360476801484333064),(882,180875569061958),(883,210015244730471),(886,3726679202636625477705),(887,9371986422125726867622),(888,76473118411300978417803400),(889,900800198816596040),(890,138548264091780),(891,1143994578694602878),(894,4685968447861210726448),(895,3449173),(897,32644723786277426175582249),(901,3449175),(903,3514711),(905,80273342496854),(908,819735405523927094),(913,228704928858192),(914,1035908187637710950),(916,684627416702812184),(918,3416421),(919,3481957),(920,1396172513025081391),(922,65289410679057909577621637),(924,3449191),(925,3481959),(926,21103644626026188297265716860576784425),(930,32946918338680239438708780),(932,1008886589873487968),(933,1652879341253935148),(937,3481969),(938,631406246227570903356657623197),(941,1416241617112281738825708064998346019639033862),(942,1040435979876753580),(944,3984893076825209905169),(945,9298190461721243885704),(946,107598382910851808959569961),(947,126034354072493372836585513),(948,138548934582325),(949,419247152002633912475140212974032112369668),(951,68915560935102388437680265),(952,187475256262718),(953,8560329705973257527462),(962,8523224525002509770911),(976,1126026915805282482),(981,13208364209366676987945),(982,7969898738139854856261),(989,107598678058756990325563397),(993,139100301295668),(999,262472608100405034161413668908),(1006,3428041691827482327156514149826581),(1009,10330573020586223763473),(1018,17613609726801645310645872814238875652),(1021,3579064689608527872017),(1023,1612358492500041798),(1025,1878049427688955924),(1026,5131994375935408803559223275454609),(1027,12101519019901194674201),(1028,8449437547607555735699),(1029,70126110225834137407889544),(1030,15053020599040051101762),(1032,107598235332395619655786537),(1036,824253301151514783),(1040,8449437544858776813732),(1041,9335097462319832539309),(1042,9408668240540568223906),(1043,886458763938104537795170590758),(1045,495453140125679633),(1050,138550881624088),(1057,1842020080779730948),(1062,1035926878865449012),(1069,119988322751631005075972102),(1072,1491011),(1073,1144039663100477509),(1080,262474118076930293647676858374),(1083,99135754527523827859398673),(1084,846777897163571333),(1086,4624934140076169162931527503552660),(1088,99135754568064471178706952),(1090,257520848017082022251635179528),(1091,564565947324812474809859645588),(1092,15975348768584749056008),(1093,19275996696640531701773554442528407620),(1094,32644834489262066599829552),(1096,1878056576125435972),(1098,1878064822194044948),(1104,1819524075560099884),(1111,13208440771110232440870),(1117,13208422760010325221414),(1122,35062427851554095788269588),(1126,6789163015433608175749),(1130,15053020599040051126338),(1132,7969898772228406386757),(1134,1540287703919812681),(1135,1540287703315832911),(1137,1107989974287311029),(1138,6936804533563372576901),(1139,2832539044521010807642478231593503470498578456),(1140,262474118261451783078127394822),(1141,3023205),(1142,1387141674270367769),(1143,3383639),(1144,103669226351082535891025988),(1145,3383607),(1146,626467786025566774630070681732),(1147,1445708812874612816),(1148,1049438775446929462),(1149,1071984270166614182),(1150,8377209626103450018907768112996405),(1151,544759509646406076895413289100),(1152,12544308438262644023316),(1153,138548934877277),(1154,3383679),(1155,139100301541428),(1157,8302007711854551572616),(1158,119303454654488),(1159,56494542842845254061162640242181898260),(1160,12080382004),(1161,841868142127126952720231464980),(1162,6267836565041356498756154597605384),(1163,3394597274163220086804),(1164,32039854985041848588976134),(1165,972878685320454277),(1166,4665508860383831871946803288547380),(1167,4686022494356415152216),(1169,32644834507279763644162068),(1170,15033417824),(1171,564533302859334660358784229396),(1172,1148519072331514015),(1173,1148519072331612319),(1174,3416405),(1175,1878068121399910453),(1177,3514721),(1178,2892097),(1179,176478126538832),(1180,1144019320592203934),(1181,169878707732528),(1182,1535784104292442185),(1183,17614319630945720442027993338986151940),(1184,210015244730423),(1185,69826370846768),(1186,19949268407122526182883332),(1187,8523413685532104114310),(1188,227057674805279),(1189,1112492474403037332),(1190,9371972910776954716318),(1191,977380085454143540),(1192,8191070527389791625358),(1193,626464157587698287280504643729),(1194,139653480374441),(1195,210015244574782),(1196,7969822202240862830646),(1197,3137905),(1198,3023207),(1199,38387453524891685070815270),(1200,6789163014883852361861),(1201,118760746180777),(1202,107598936367218867256721444),(1203,977373482948296728),(1204,262470492037476332793191841836),(1205,9076626847213796270215),(1206,450664883690949270922556833817),(1207,1724939137671037008),(1208,135253420482713),(1210,7305734904839054360711),(1211,10921224649951651635236),(1212,21476401200),(1213,123159866572825),(1214,42041825411449214021550671344788807833),(1215,6198831172421740118044),(1216,23689936944),(1217,17614319690372888063741565640026431525),(1218,9076843046387410083975),(1219,3416373),(1220,436897545923739677),(1221,8560320698774204096645),(1222,35062095702055134022631444),(1223,3246933231987669106708),(1224,119307279974472),(1225,70126184012810432111771782),(1226,287233524912201908171026235412),(1227,1134992874514612277),(1228,15237479035876762239014),(1229,8781695141206178586793),(1230,127008962560166),(1231,828762948495548575),(1232,1148522920622260386),(1234,3514709),(1235,3246933230887956152340),(1236,725165861937872926),(1237,1044936279962443912),(1238,3383655),(1239,127557845835945),(1240,210015244476478),(1241,70126220762169645747732615),(1242,8523301086745796616327),(1243,571990141716283430),(1244,454896551270359060),(1245,886471457437845056170933026895),(1247,7969898750789071044753),(1248,9408979012556504359090),(1249,103366375415941),(1250,1531279404549349396),(1251,8191210140077684564110),(1252,138551887667289),(1253,101708449873944),(1254,900803494868099096),(1255,1396185707164614694),(1256,1108011416911683768),(1258,2531625),(1259,1787965339640995844),(1260,9076838540031285583911),(1261,2629929),(1262,6936791021115223023769),(1263,15532901661179784798246),(1264,4685941425714227765321),(1266,38387195198408261127036969),(1267,8560118005452340666440),(1269,175930383663135),(1270,3449161),(1272,1585320401323098129),(1273,4685936921012873895977),(1274,4686022467965317169190),(1275,465523892308099013135983967826780899819524),(1276,70124486763719268796407943),(1277,9298203974172413624516),(1278,76171071437359852419358856),(1279,1139514621721690274),(1280,227055057428550),(1281,163283383017542),(1282,1108011417515663544),(1283,3449129),(1284,15053020599039849799746),(1285,9076694401758298259591),(1286,11363716799950899028004),(1287,139654017376430),(1288,32039965665502439871258630),(1289,1387138925356941337),(1290,21475344401),(1291,436897548205686854),(1292,314470321470415540720478142508),(1293,1531277205525930013),(1294,4280081524847912026180),(1295,9335097462319832735945),(1296,9335097462319832735908),(1297,1396149973036736550),(1298,3449113),(1299,33249445004553216240173104),(1300,139101643472968),(1301,4686022487209253994558),(1302,4686022487208985493535),(1303,1878064822462644292),(1304,74355727132377067843477652),(1305,31435318328790635877269512),(1306,9224412492627606724791),(1307,846777897163399315),(1308,14094443003379419439201),(1309,436897548205465629),(1310,6789163015433339699335),(1311,1107986675685277759),(1312,1396185707164639270),(1313,89464348029142593159110694),(1314,10920927384338698674214),(1315,127008694149304),(1316,436899747296108614),(1317,9408668240540165546146),(1318,9334881264245931221125),(1319,187473242849368),(1320,4279923881266418958356),(1321,21475344425),(1322,3514697),(1323,2695465),(1324,29319698081412988824502280),(1325,193520556769297),(1326,1531279404817907785),(1327,98966516727829),(1328,15089828501749569306628),(1329,1787965337157812228),(1330,11601962833832562276570626782182031966823715586054),(1331,436899747295830041),(1332,812119194395110487953636663321),(1333,549700692219197857197966221469),(1334,33249445004553216239992870),(1335,1855543526596149296),(1336,8560329707621518287023),(1337,1026930678417629238),(1338,42041460300838040539006814173208412305),(1339,16913072217),(1340,846777897297813668),(1341,1337622421817720912),(1342,1148544910922014889),(1343,7969822193993922060423),(1344,1950092727203282982),(1345,287235338559212776993038139428),(1346,1040433780048076967),(1347,12752183477),(1348,188022998622278),(1349,8449437548707872874653),(1350,127008962707640),(1351,100616253898804),(1352,13577299091390624038989),(1353,76775866388575340004229286),(1354,1783483730447679532),(1355,26296571794562482897592324),(1356,14610298737421724516418),(1357,1589831148581290032),(1358,1589830049069662256),(1359,1657381842846081063),(1360,9334881263145278742681),(1361,31060567259791251621210183903854513452605956964405),(1362,15301853284),(1363,1032535084037082625523725967380),(1365,35062427833535297956847636),(1366,1589826199973724233),(1367,1333121018595975206),(1368,9076843046387409870919),(1369,3984965138267136032816),(1370,1022420481855627428),(1371,828761849185280148),(1372,1387137825643986969),(1373,571987392601653286),(1374,3481929),(1375,287233524764582911338738778120),(1376,103366375415972),(1377,9335097462319832473764),(1378,1531332182986653716),(1379,841869352861222924866036629524),(1380,210015244238899),(1381,15385107028362761183300),(1382,1751936540138848260),(1383,1878122548433715220),(1384,138550679625753),(1386,3481897),(1387,102767992528881949518528532),(1388,9298199437583477039129),(1389,138553766780969),(1390,257518126310462717474587705352),(1391,188029843734615),(1392,1950087779065298969),(1393,4686022490508124422224),(1394,1022418282630906004),(1395,1416241616613557561650249685001384154911375366),(1396,522470889263661076),(1397,9076838516946374115463),(1398,8191210148874247463057),(1399,3969690553971082799482829887041415022196932644),(1400,8449437547608159715461),(1401,9076874545743393079471),(1402,1107986675685302447),(1403,572013781551808543),(1404,569499570864167808608221454406),(1405,13208364209916567396390),(1406,1040435979876753589),(1408,287233524432473962368288849928),(1409,101167352037439),(1410,74357498236005667501957255),(1411,139654017433777),(1412,1843286),(1413,138554371514540),(1414,15237474531176885067814),(1415,76775866172376166591381652),(1416,138548129177641),(1417,4990047236500344252625270697410694),(1418,85772108734599),(1419,67707225415789618471305270),(1420,21475328041),(1421,233102975369296),(1422,1540287703315832905),(1423,7969930299079092404295),(1424,138550679625759),(1425,138550680207447),(1426,127008090030249),(1427,138553767559237),(1428,125355601207437),(1429,202317321011248),(1430,210015244632155),(1431,3023129),(1432,252563344724350999821138575364),(1433,237501021880400),(1434,1720444884026318879),(1435,572010485097627710),(1436,62870636594536924620849285),(1437,193520556793944),(1438,4280081522648821243924),(1439,995359295833571348),(1440,1396183508611162150),(1441,520009945263137000742232925061962292117548),(1442,1819512527466668073),(1444,436897546057981981),(1445,119996218169786276782530585),(1447,70126110225837436143992964),(1448,1585320401323098189),(1449,68623971410886438107263640149265203244),(1451,14094708658021262041135),(1452,1992383481145001558020),(1453,193520556769357),(1454,628950011488757323055085109350),(1455,13134604256868827963428),(1456,1139542110049312935),(1457,886458763716739087169086742566),(1458,1842008535035191302),(1459,175930383761439),(1460,1261056276927029253),(1461,980480551227314684194674253890),(1462,107598678058756989990314020),(1463,25636626539),(1464,2576128492271751800849877021376516),(1465,115465402853049207104405583),(1467,12544308438262710738963),(1469,14094442976987919564927),(1470,13134604256868827963460),(1471,1720444884026376251),(1472,125908578394281),(1473,119860593524822),(1474,11843278096073809510408),(1475,3837202016899514548232),(1477,881448370657337264747552546852),(1478,900803494196871223),(1479,8412562074958963245224),(1480,70124486763723117422649479),(1481,304926235193437322909059146752905798410264),(1482,99139185693987378546917384),(1483,55617266207346879662104724),(1484,135801900679222),(1485,170982581846078),(1486,210022760964158),(1487,609136019352261012153051709574),(1488,103366442524835),(1489,3579064711049004613640),(1490,70126110225834137407783044),(1491,609136625549358428175966994566),(1492,70126110225837986101665990),(1493,125907571761305),(1494,1333122667058085896),(1495,8560262128887155966006),(1496,9335178522162772680869),(1497,119310434631777),(1498,3726679202636625535049),(1499,522470888994742292),(1500,69826370732063),(1501,8560118005450527875111),(1502,4685968444013457047614),(1503,8486263457566811160592),(1504,1026904284635783223),(1505,1724945735277625394),(1508,1013411081765462164),(1509,4685936918815998287934),(1510,1040432681274720391),(1511,1860043277463117897),(1512,210015244574751),(1513,1661881594988396624),(1514,33249297399069381187207216),(1515,69218419646861845674139796),(1517,262463237929012188374643032068),(1518,824256600089026713),(1519,139099496235048),(1520,129757876101316),(1521,3691814546196360548097185681571974),(1522,1040457421293019271),(1523,130857387728993),(1524,52292277418492987725455495),(1525,3800484191129942917140),(1527,1616862093402554430),(1528,1657385142991790097),(1529,12544240887017348079636),(1530,50476711739052925419012144),(1531,262470492037476332792856092678),(1532,252559716987521837668862312452),(1533,70124486727690471911596168),(1535,572013784303386662),(1537,127008961847393),(1538,262470492037462823644113813510),(1539,193520556761117),(1540,9076622340865188479135),(1541,8449455563656138137748),(1542,70126147164357731277897860),(1543,8191295734861366821023),(1544,169328347856925),(1545,1067452079008948356),(1546,572010484829044798),(1547,55616823417928518548480145),(1548,846776247694598292),(1549,1144033610820223048),(1550,6789163015433339699345),(1551,107598678076772488547999780),(1552,175926021529617),(1553,564556274737573840324605558884),(1554,1008906378532282393),(1555,287235338559212775893325447236),(1556,210015244632119),(1557,178283314408939000453610389508),(1558,810742502202318983),(1559,2832539044521010807649430182259103491471679584),(1560,1040457421158686884),(1561,68010194893607205894095007),(1562,53332219961373),(1564,1657385142991847465),(1566,10921224649951651635208),(1567,1107986675685302438),(1568,70126147164355531113824388),(1569,11807024193299706855472),(1570,70126220762173494038659208),(1571,7969898764533436194951),(1574,11364000557514084491284),(1575,188022394642499),(1576,71335183677961894102401192),(1577,2150190460839210870385628521054212),(1578,1040457421293019305),(1579,7969822195093232361617),(1580,981897982155882520),(1581,1135030815786934473),(1582,6789217068525815013509),(1583,38387453524888384858210352),(1585,13577299091390355546160),(1586,522470889196552212),(1587,1008926177124515936),(1588,262470492037476332790507159556),(1589,71335183677961894102442152),(1590,1139540462795194525),(1591,812120101421584155593287475268),(1592,9076870067983295602854),(1593,93091568209844249846685716),(1594,628943363835676546786663653508),(1595,9371986431471642927273),(1596,8744747577974843482260),(1597,37726427268832670557712095669331400419815276584966),(1598,846777347407683748),(1599,19949194611139032291262468),(1600,855784546058444962),(1601,1135000025098764425),(1602,113263121064073),(1603,89464348029142593159110664),(1604,6004048852978029620291194046455844),(1606,1112492474403037317),(1607,11437445230550093045801),(1608,1387164214124453908),(1609,812120101642945084477869203524),(1610,9298064320797154025604),(1611,4685791270896170439204197865914464),(1612,7969822201690503454867),(1614,534850247008262335703626612870),(1615,15238406790591724052518),(1616,69288037739152848749585298738745868294),(1617,1531345377126187076),(1618,9076653869361651949734),(1620,76776124413265903276703772),(1621,21475344431),(1622,1842030525804879918),(1623,2150190453584401461496005454520324),(1624,1107986125593821247),(1625,1112492474403037348),(1626,89464347903039054343864345),(1627,56494542827987555073916949950638374916),(1628,126457663250599),(1630,2251609940426824538008949281472556),(1631,1657384043480219689),(1632,10957861432924002099238),(1633,272378244514577812723161440294),(1634,436899747295830036),(1635,10920940892388331790341),(1636,76776124413251055037677592),(1637,1441184869798772775),(1638,1387137825308483604),(1640,7305658338148032249991),(1641,210015244230715),(1642,725163659088871452),(1644,67798091974239577311694488451628417072),(1646,53337301789729324581528107571971506182),(1648,76471236537145840095379486),(1649,138553096519884),(1651,1914090322020597808),(1653,810734804546076693),(1654,3980855898994492632343572209274800741999460414),(1655,314468808947960346194156240900),(1656,16913268863),(1657,1008905282778824725),(1658,101167217795220),(1659,107598678058758090038738980),(1660,1026919681288339477),(1662,1072179690523414947942558367765),(1663,725166961448943632),(1664,725163654659670032),(1666,1040457421158785193),(1667,837766848812695697),(1668,55617266207344130883035289),(1669,8264848494286016135264),(1670,1031427681043259561),(1671,855785096552456327),(1672,1992487067235167412230),(1673,76470756885714495001133084),(1674,72241877839982844467003528),(1675,38385719301225038236262406),(1676,6678405983748827086872),(1677,8301940157860812152985),(1680,1783483730447704110),(1682,628950011304289882315237302293),(1683,139654017171535),(1684,454916894584545309),(1685,129661205300310153617416213),(1687,619027450555899340452879679642),(1688,14094348399192962482228),(1690,8301940157860208124039),(1691,3023169),(1694,139098690928668),(1699,1108009216881655977),(1701,16913277054),(1702,8560226109437932273733),(1703,1144000077460652053),(1705,139101643718728),(1706,12987516721079943618590),(1707,1008892088639291413),(1708,3800466178931463741513)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2566788 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa6409482bf10c9 0x77c000889f106e 0x7c47a400189ce 0x4a623b8cb70712) (w 0x46c43f84e70aee 0x2fd417a42bf9076 0xd8c2b485330afe 0x12a40cc8611116e)) (q (w 0x17242e884dd09c6 0x1f542bb82bf08ea 0x176c1908329064e 0x20ec08d8299102e) (w 0x33c08881170fde 0x139c2f08bab0f66 0x22642a6883b0532 0x78c2718128857f))) (q (q (w 0x49c3258121116e 0x176c15f8869069a 0x22e443f883b09ce 0x1d12094c8990a9a) (w 0xafe61c85a90812 0x631880010251 0xb0c5dc8049050d 0x3b45d5860906d6)) (q (w 0x162a094c2df0532 0x3d4321867f0b0e 0xa1e07683a301c6 0x12614c82c30092) (w 0x12c5ac4363913e 0xdc436188ef08f6 0x3d40768363008e 0xc427f404b8532)))) (q (q (q (w 0x13c2f586f30066 0x4fc17585d10572 0x1fac0c1863b0276 0xc04025834106a6) (w 0xb7c09487d10f5e 0x12e07980ed01b6 0x4a614c80ed0cad 0x3d4321861d050d)) (q (w 0xa6407683a301c6 0x340433087e8850f 0x15f45dc43638c62 0x49c4368be706c6) (w 0xd8e14c8613067a 0x157c2ae8bc316dd 0xb040948363050e 0x4a62f380f30bb6))) (q (q (w 0x11ec30d89570ced 0xdc436188ef120a 0xe8c07180f50252 0x4a6025829901da) (w 0x21b2024c86f0091 0xa1e2be857f17ce 0x16dc19e866110d9 0x1f2c3f481830092)) (q (w 0x4a41a5834d0f52 0x3cc07686310c26 0x60c33040498096 0x12423988368097) (w 0x12600080ed01b6 0x147404383d511e9 0x173c09e84e30bbe 0x20ec309864b116e))))) (q (q (q (q (w 0x4943f7834d0a9a 0x49466a8bab10d2 0x22644868bab10d2 0x3b4079804919e6) (w 0x9d4318800101b6 0x210c46a40018152 0x24cc5b484cb099e 0x12636386cb144a)) (q (w 0x2a657485b3123d 0x7a2094c34d0d41 0x92410782170a66 0x190c1a886851142) (w 0x46c097837706f2 0x37407586cb0d22 0x4be14c8d2b023a 0xd3a107c9bf0f11))) (q (q (w 0x1f2411781850482 0x216440084a90966 0x215213ac32110a6 0x2a42eb857d17ce) (w 0x214c2a3827515d2 0x1784316885f0c62 0x18447789f684eb 0x9242d48add0e9a)) (q (w 0x12ac117c22f0496 0x2a429984b30962 0xd4413a884d10ae 0xddc1bc8341068e) (w 0x46c02487e70f12 0x21640da81170ff6 0x18c442982991096 0x1f2213ac62d10be)))) (q (q (q (w 0xee42eb8c9d167a 0x26fc330880b10aa 0x1f9c3c4808d030e 0x272c1a681250bce) (w 0x20042a3803502be 0xb063d3885f10a6 0x61c34381291091 0x1f9c4158789011a)) (q (w 0x213442b8bb90a66 0x9d43d3894f0582 0x18c44298299109e 0x1f9a13ac62d10be) (w 0x4942f3820f841e 0x20ac10742c1869a 0x17c442685291772 0x21244e585e102be))) (q (q (w 0x4bc3d3894f0582 0x2164427827501b6 0x18c442982991096 0x4417862d10be) (w 0x83e0358ba28003 0x1c443a286af1999 0x23742c084b10956 0x83c1d1863d1ab2)) (q (w 0x155c0f442758892 0x2abc10b8a9f00be 0x67422186910eae 0x3d446488d7035e) (w 0x14f407683a301c6 0x23c20cec2990892 0x35641d588dd08da 0xe3c55141e98892)))))) (q (q (q (q (q (w 0x1c7449684490a6e 0x83a160c71f13da 0x33344b4433d8892 0xafa1a5c6af0d4a) (w 0x1c043578753199a 0x302215fc2990e0a 0x1ac11c434f83ee 0x26740e9868e8473)) (q (w 0x2c0438283a70d26 0xd8e035853d08ee 0x157459585651195 0xdb45da436f8ab6) (w 0x31ec1538d1086db 0x1b3449689eb08e2 0x1c9c38e871b075a 0xe8c2ed85630b36))) (q (q (w 0x1b941e643c581da 0x8ac1f78b65075a 0xf1423684b10956 0x3b41d1836d1186) (w 0x127a115c2990a7a 0xc8c1f78675028e 0xb1c31b8b6514c6 0x107c357890505ca)) (q (w 0x1bfc2b585bd0b72 0x319c38286fb125a 0x12ec52e87030766 0x3cc2ed84a9097e) (w 0x3b41d180e301ea 0xe3c0d788b90a7a 0x10920a3c22b116a 0x34442b6856b068a)))) (q (q (q (w 0x11ec3b28b6514c6 0x23bc482872f05ca 0x14f437d8701125a 0x3d409c838f035e) (w 0x8ae07180ed0746 0xea421f86a50ca5 0x1abc131806c8767 0x114382865b0eb6)) (q (w 0x2afc23b8a5b101a 0x14dc1c782c10766 0x1b62ed88c50956 0x2342050c5370141) (w 0xe9c1d581d3133a 0xb0614c82bb0ca2 0x1d5c204c933099d 0x2f9c2be84279872))) (q (q (w 0x110e3168631117e 0x1d4c63182750b61 0xa6429e8b1d0e1a 0x232422188d10892) (w 0x22fc224853d0c7a 0x2fda13ac62d0c62 0x12c425583cd18de 0x24cc264844388da)) (q (w 0x14f43a8875713da 0x2f9c0ce44738892 0x7a4468419d8a06 0x11cc631857d033a) (w 0x235c29e829904ea 0x18b431888bf1126 0xc040c18638833b 0xd1c1a8834a83d3))))) (q (q (q (q (w 0x318c37e87590e9a 0x1ee43da836b04eb 0x112410782990a7a 0xa6429e82748697) (w 0x228455942758892 0x31c120849f8e8a 0x19fc104886b0602 0x9d42c385850d46)) (q (w 0x230c40d85190fe2 0xd2c22482990a7a 0x176c46284b10956 0x2dba25ec63d03be) (w 0x318c13a874d120a 0x12f213ac2990a7a 0x12ac13a857d17ce 0x77c2ed88c50962))) (q (q (w 0x127e351849e897b 0x1aac1758ad512ed 0x9040d48ccd06ba 0x1fcc4368301093e) (w 0x19fc10484bd103e 0x161c2c285190d46 0x12ac1a582750ab6 0x11241fe88c50962)) (q (w 0xa6429e85db03be 0x69c56e42098c7a 0x1ac1b1838909fe 0x150414c853d0bb6) (w 0x18f431888b509c6 0xd2e596890e84eb 0x1d3449689050d4a 0x222438243638e9e)))) (q (q (q (w 0x69c064847700b2 0x31ac0c6809d0712 0x1e445f084fd18a2 0x16a45f8843b0ad2) (w 0x14f40ae83631872 0x150445c887f0532 0x2cb44b4436389c6 0x24143528ccd0716)) (q (w 0xd1c1a886af1006 0x1bf43ac874f0e9a 0xe2e14c853d0b5e 0x13fc0d389150589) (w 0x138c2a083890792 0xafc3ba8b2c8793 0x10fc1e484771006 0x18f429e85db0716))) (q (q (w 0x176c1b187d50652 0x82445a88b910fe 0x181c10842bf8c7a 0x1c443848693125a) (w 0x29ac0e48ac286c7 0x52c13b83f9062e 0x57466a89510946 0x10d42188055102e)) (q (w 0xd8c23d42778fde 0x147428f83a703a6 0x9d43d982bf0afa 0x176c2ef854109c6) (w 0x82445a82990a7a 0x9d631e8631033a 0x82413a89e1116d 0x82629e819d0c62))))))) (q (q (q (q (q (q (w 0xfbc37481a919f9 0x12ac22185850e8a 0xf1461c85b10962 0xe8c14c853d08e6) (w 0x9d61b6844901da 0x9d45b7895b1655 0x32fa13ac2990a7a 0x15ac2228b6d11d6)) (q (w 0x96c30842bf8a7a 0x33bc1b8425b8642 0x96c3b386c505ca 0x22e414c85690ada) (w 0x18dc688425b835e 0x1cac396890505ca 0x8b42fa825b0eca 0x29742ef8301057e))) (q (q (w 0x4e411588b710d2 0x3d429e85db13c2 0x22e407683a301c6 0x51c1d9838f035e) (w 0x3cc13a87d509ce 0x161453741398c62 0x31420a3c43f0d4a 0x11142b487450482)) (q (w 0xa6429e8c390b52 0xeb41a98d168457 0x23bc482847b0c36 0x3b41d1822b0e9a) (w 0x8ae29e8299028e 0x15c10a805f1809 0x11ec38888ef0d26 0x147428f83a703a6)))) (q (q (q (w 0x3cc2ed822b0afa 0x9d407683a301c6 0x138c29e8299028e 0xf1c61e899c80af) (w 0x1d4c23d8c39074e 0x1ddc3bc86930e16 0xa6429e8b2d0efa 0x1dec31b82768457)) (q (w 0x15423d83bd0e1e 0x15f428e851f074e 0x138c02b85f50456 0x278445b85df0a82) (w 0x33cc45c853d0782 0x9d445a80f30faa 0x82413a8cf30272 0x15e3168631033a))) (q (q (w 0x3423b838911e9 0x107c35286810df6 0x18b442385db0782 0x18c441d8be70a52) (w 0x20f4298883f09c6 0x198209cc0570a6e 0x1ff43f2897f03d2 0x67641d8be70f8e)) (q (w 0x2ee40f4c28d0cfd 0x4e4351819d008e 0x20f441f8be70afa 0x20cc1e085370a62) (w 0x231425584b11476 0x20ec15787a50bb6 0x210431688470c62 0x48c011413980ae))))) (q (q (q (q (w 0x20f441f819d023e 0x1e9409c806d07fa 0x20cc42083c1055e 0x20ec31688471476) (w 0x20fa036c0570c62 0x20f45b8819d0806 0x3d407180a10f4a 0x20ec51d806d01da)) (q (w 0x15c4208833108e 0x15e1e086310c5a 0x1b627385d71225 0x2860008057120d) (w 0x161c2b688a11685 0x1d4c38e8c63197e 0x1c0449686a3120a 0x1b425884ab0df6))) (q (q (w 0x51c4258859176a 0x1b622482990a7a 0x272c60386390f91 0xd340c389331092) (w 0x317c3c487e70eae 0x15f44158bb918c6 0x1e9c036885517ce 0xa6440083c1041e)) (q (w 0x131c48e84490c26 0x272c063406d8a7a 0x27aa08fc8011092 0x2d4c36f4139926e) (w 0x90402c88a11102 0x21644e5811f0276 0x220208fc7a71096 0x84663819d94ae)))) (q (q (q (w 0x1a8c0c1811f152e 0x12cc25884ab0f92 0x212c42c838f176a 0x1e9c06d853d028e) (w 0xa6422481390fce 0x11ec1d68b588043 0xd3434988ef198e 0x318c62f87590e9a)) (q (w 0x8442a8be70afa 0x2164036812f0272 0x247422482991096 0x1092010c53d098e) (w 0x190c42184451142 0x201c53485670222 0x175c14c806b07da 0x1b61c7853d079a))) (q (q (w 0x1ba463f8693198d 0x175c13583d11422 0x843e1411f871e 0x402b882f0142) (w 0x15e2c08cbc8043 0x12fc22d809f0839 0xa4204fc5710732 0x2ac44a140a18586)) (q (w 0x24ec1624209982a 0x4f401d84fe841f 0xd3a01dc0870736 0x1294232422d8bca) (w 0x2b2416440d781ae 0x1b0c3628905130e 0x35c18f425b86e2 0xb2213ac2b7146a)))))) (q (q (q (q (q (w 0x9de153834d1276 0x2042148c2fd13f1 0xbf45c842bf8a5e 0x3de1d180f68593) (w 0x1672131c5d904c5 0x1214637431786f6 0x1be1d1806e863f 0x31fa1a7c3a31289)) (q (w 0xdf459843638746 0xe2e2eb87ba86db 0x55a1d6c32f0ea9 0xbfc53e4157802a) (w 0xc0e18185508767 0x21da1e2ccf5172d 0x2e8415943c78a7a 0xf2667a8a308567))) (q (q (w 0x1b4a135c5d704d5 0x11fc59e440386f6 0x8f62ac823c883b 0x187a20fc37d18a5) (w 0x156c02b443f8612 0x110e67a8b0e80af 0x330a222c5d71329 0x176c0a4445b8a5e)) (q (w 0x11ce2e68b7a8293 0x278224fc4851ab1 0x14ac54144a58a62 0x9160d78244897b) (w 0x421bec37d0849 0xc14110401183e6 0xdee1bd8cd88443 0x282212cb5f15dd)))) (q (q (q (w 0xce451b40a1998e 0x14660c28be88993 0xff22a8c47f18c9 0x2dbc1be4557890a) (w 0x8862a4822086fb 0xdea0ccc3330331 0x2bac37b437b9656 0x293415885df0c5a)) (q (w 0x22fa2b1c2fb0992 0x1f842eb8a47176e 0x158c31688c9114a 0x34c19b456585f6) (w 0x2eac5798107047e 0x18b460d88a517ce 0x159427181c7151a 0xb5c43c8a791742))) (q (q (w 0x158c15882fb0bbe 0x159e316882c866f 0x27fc2a08af3032d 0xac42ef83370aca) (w 0x2b7219bc2fb0ace 0x34a42f1456580d6 0xa642b287bf0c62 0x69c31688c90fc2)) (q (w 0x159629e82fb14f2 0xd0438286cd06e9 0x218c2eb82ed08ee 0xac428188c916ba) (w 0x159414c862d0642 0x158c17d85df0a06 0x158426843758782 0x2f9c25984490afa))))) (q (q (q (q (w 0x1f8445f853d0532 0x158c1ba862d0c62 0xcde010833717be 0x1efa1bac3070069) (w 0x21d44528375023a 0x40409d45618c5a 0x49402c8d010fc2 0x22fc44083c71a52)) (q (w 0x4743df83070c62 0x175c23b8701157a 0xf0446488630a76 0x22fa2b1c8750ac2) (w 0x177c2a084a10096 0x159e25984d08acb 0x4943fc85650fc2 0x15f461c87571266))) (q (q (w 0x22fc2248be70a7a 0x150408e87bf0942 0x15842ef88750ac6 0x158658b886a8943) (w 0xcdc5ef862d0941 0x2c45f43378042 0x235c44982df057a 0x12845db8cc88943)) (q (w 0x211c16f88c90bae 0xbba250c631117e 0x29e40e3856386ba 0x159615885e105f6) (w 0x15942b5caf513fd 0x1efc08b87f90acb 0x20b445284a11756 0x12862f082fb11a2)))) (q (q (q (w 0x2c0437d82051619 0x8162eb89c517d6 0xeac1e088c910c6 0xb041e745778a6a) (w 0x12cc24f42c18f7e 0xb043188ca9117e 0x234442384a10aee 0xcdc01082df0c5a)) (q (w 0x1a2c56786108583 0x173428b82110ad2 0x4045508c19034e 0x128618385d70672) (w 0xf3a28bc38b127d 0xa6425087e1176e 0x137c297811d0f7e 0x12860ed88c90bae))) (q (q (w 0x15de19c81011295 0x26c49989f10f35 0x3ec10886f70d22 0x162e659894b034e) (w 0xde427e89df0d8d 0x1fe42c583210c1e 0x15dc3f084b3024a 0x14cc14c88bf1316)) (q (w 0xc1c18e86310b86 0x153408e87bf092e 0x12860ed88a50942 0x4042c5c18d0275) (w 0x266438d459b860e 0x12cc48084d10b6a 0x1a43cd859b0fc2 0x112452c893d00b2)))))))) (q (q (q (q (q (q (q (w 0x14d41d581db117e 0x18c4250811d0f7e 0x1286468884710ea 0x84409380ef0a2d) (w 0x26b4188872f0242 0x1c1437d87010d26 0x3be26f85d703b6 0x1282188c9330acd)) (q (w 0x8419b82c10c5a 0x133c210836c8583 0x1c2c4998b691512 0x1df43bb877b0ce6) (w 0x12a45d88b8e866f 0x15f42d98ae917ce 0xcdc30d84730c32 0xd040d089ff14f2))) (q (q (w 0x44457a8afd05e2 0xac42f082fb0236 0x2bac68c44218a06 0x175c20e879d094e) (w 0xac42f082fb0f6a 0x145e2eb841c8943 0x57c284889b055a 0x159e28182fb0942)) (q (w 0x180451a80d307f1 0x19345b0823f1386 0x16645f2899d0342 0x2f9c4118af3141e) (w 0x10842b3854109c6 0xbec15885e10c26 0x2b5436483768843 0xbc41a081d30422)))) (q (q (q (w 0x27fc53c81a715fa 0x22d414c85390f0a 0x178431888170fde 0x1fba2b3c2fb0562) (w 0x208c3188817018e 0x45c2b3854109c6 0x22622b3c42105f6 0x24342f886310a8e)) (q (w 0xbec16084210ace 0x1e5a210c5e10042 0x133c20f843b0186 0x24cc5b48a8916b6) (w 0x1dec19b86730e16 0x1754239877d0eee 0x93412b8c6d08ca 0x13c2728b8f1652))) (q (q (w 0x2a1c1a08b3700a6 0x41c0d089ff14f2 0x184c221812d002a 0xac417881ff001a) (w 0x7fe2f082fb15ea 0x71c1ae86a10fe5 0x27fc11d8a7903fe 0xbc454381a10682)) (q (w 0x45c08d811115ea 0x7fe15885e105f6 0x175c284841d0559 0x8ee17d88c10f6e) (w 0x282c1f085eb07bd 0x10ec68c838900ee 0x30e425384770efe 0x1e7437d874d1056))))) (q (q (q (q (w 0x14bc20e86670afe 0xbec3d787b50bae 0x1f42272c2b10bc2 0x2be22b3c89b0a2e) (w 0x2341c4843b163e 0x1d343c084771872 0x15fc333882b0df6 0x301a2cdc5d7083a)) (q (w 0x1f5c2cec6670e36 0x125c2f885290b36 0x8ec27285090ace 0x1eda11dc5e105f6) (w 0x592272c89d1756 0x1dc056835d1272 0x31b468c8c59150e 0xce42538a8b013e))) (q (q (w 0x30e43ce85690876 0x1d343bf8c070b52 0xdac333882b0e36 0x1ebc3d185330532) (w 0x167204fc2fb0c26 0x2eac28487d10a66 0x7fc11d84e5013e 0x3304108409f85f6)) (q (w 0x29e417881a703a6 0x2e7a056c2b10672 0x2e3c0838231002a 0x178417d89c305ae) (w 0x15fc056856b0562 0x205c45a85330532 0x4b42f082fb0c62 0x1fba056c09f0012)))) (q (q (q (w 0x178417d88170aca 0x45c0568631020f 0x257457d40ad813e 0x10ec0b2c1d31872) (w 0x282c03d83df05e2 0xa407d83890e92 0x14a415889c305ae 0x153445a84df0bae)) (q (w 0xa617d85e10be2 0x27fc5ee8af70fdd 0x15fc01481ff8642 0x226440b87b30532) (w 0x24056890d0c62 0x841588421013e 0x2a7426740298582 0x14e41f688431412))) (q (q (w 0xce430885690532 0x2ba42a887cb0952 0x21bc43085d7083a 0x19843fd8698813f) (w 0x15f405484b30f96 0x28e404f886b17ce 0x46c3f48111066e 0xdd443487a9022e)) (q (w 0x184c28185470c62 0xd44117409f90ca 0xde425884ab068e 0x15fc02480a91286) (w 0x46c0ae85330532 0x12615e886f10c2 0x2b625982870151 0x2c43580490f96)))))) (q (q (q (q (q (w 0x21b44378861057a 0x9443c5400b813e 0x1f2c080857f1056 0x125c2eb852f083a) (w 0x15fc25980a88093 0x23e418e85770f96 0x1ea44e584970092 0x21b443282bd0016)) (q (w 0x18c4434400b813e 0x474005c00b0093 0x28242c286fc813f 0x191c40682990a72) (w 0x11d423b84ab072a 0x822117c7b90bae 0x8bc3da84e30532 0x1ecc10d81270242))) (q (q (w 0x177c2a3863106ea 0x1f62104c34d10c2 0x8be45b88c10a2e 0x1ed411dc52f0e79) (w 0x2ffa128c7b70f72 0x2a0219bc1db069a 0x255c4af877d0b7a 0x2943ca43df8afe)) (q (w 0x1fcc2f38307092e 0xfb61a688b70f6e 0x82431881250d42 0xa404f800b069a) (w 0x1bca104c0210582 0x86c23a442180e6 0x21f409f84a90bd6 0x159c2eb83390202)))) (q (q (q (w 0xc1c30986611136 0xd342f3878d030e 0x4943f586311132 0x129c350889c894f) (w 0xd3404f82090f5e 0xb0401080290016 0x1f1c0fd84e08017 0x175c5ff841d107e)) (q (w 0xd7453c81c7107a 0x2a1c4ff81d30682 0x20ec57a844305e2 0xbec2f082b10c62) (w 0x20c2014c7fd0c26 0x45c3f28029023a 0x20ec28b883c8053 0x20c468986311756))) (q (q (w 0x179c0528786813f 0x4943f286311076 0x259c183809f069a 0x2c41b80290f4a) (w 0x2e1608021057a 0x2712014c33d10d1 0x2af4036409f925a 0x1bec3808693120a)) (q (w 0x21fc45a89c50e0a 0x41a036c33d1172 0x45c014806d067a 0x812014c11d0c62) (w 0x8bc1d5864f071e 0x317464b406d8a12 0xac4063844305e2 0x12843d940a5902e))))) (q (q (q (q (w 0x11cc4ff8610820f 0x12a465f8bdd0ad2 0x27ac22487c50f82 0x14241588d29176a) (w 0x2944a642058532 0x1b344828753040a 0x271438286fb0e02 0x41c29e85e10c26)) (q (w 0x25e431d42058052 0x301c104c7270d9a 0x81445a87d70532 0xac401481070a12) (w 0x17c40368498820f 0xf0429e81070aaa 0x28fc62f406d8bc2 0xac42f08be70afa))) (q (q (w 0x23bc56f851c820f 0xddc4a186c30afa 0x41c05287ef06a6 0x2a3424c853d0532) (w 0x184c1e0854109c6 0x155a036c06d0bc2 0x2963d987b70a6a 0x41e2ab820909f1)) (q (w 0xa6408384a50011 0x1b405285090a7a 0xa415e89cb0562 0x21f42548bb480db) (w 0x3384080866110d6 0x21a4252886d0672 0x1582052c7e90c26 0x4e405287cb015a)))) (q (q (q (w 0x1ea443484490532 0xaf44e583c100da 0x191a036c6310052 0x2ed455f880d00ca) (w 0x1ed4056c38f0bae 0x49c09086fd06d6 0x112429e8299028e 0xd341d187b90f66)) (q (w 0x4fc2f5802c820f 0x179c62f8d010afa 0x1a4c6444139869a 0x22d466a89c50e0a) (w 0x69c2e882990272 0xce40808aa11832 0x41c183812502ba 0x4e6014806d0a7a))) (q (q (w 0x8163eb8981180d 0x49c090855b015a 0xa640a3834d18be 0x17d411e89228413) (w 0x186c30c85870b72 0xcf64e286fb120a 0xcf2239c06518d1 0x1c143668371064a)) (q (w 0x82445a87d5138a 0x14f409c8299028e 0xa4036834d0746 0x8266018c5e8273) (w 0x26a43a489850275 0x72c29e82990412 0xc1c0808aa10992 0xc9627185410bbe))))))) (q (q (q (q (q (q (w 0x1df428f869312ed 0x8ac0d389410afa 0xe2448c84ff0bea 0x51c27185410bbe) (w 0x48409382990a7a 0x12d425784728457 0x14741d389171466 0x48411589430afa)) (q (w 0x15042ef834d024e 0xa6429e814709c6 0xa6410488b90faa 0xe8c09c83250a7a) (w 0x1b40838125069a 0x48405641398052 0x2b61b488c1024e 0x22d445b80ef1389))) (q (q (w 0x14f40a3836f015a 0x1cc39240ad8532 0x2a84264813b0396 0x260427c40ef8202) (w 0x1fcc3ca818701de 0x4941a683690bce 0x101c45b40ef8532 0xc1c09c80ad01de)) (q (w 0xd3401483a3020e 0xdf423d402980da 0x23bc482864700db 0xdc436181270242) (w 0x18c401440ad869a 0xea42fb833c8053 0x23bc482847b0c32 0x1c72083c9c50df6)))) (q (q (q (w 0x133c41e8139813e 0x20ec1e08499151a 0x20f460180a88457 0x8ac6898d290966) (w 0xaf4318883b0892 0x8ae014883105f6 0x8ac19ec4a5107d 0x14dc083422b8052)) (q (w 0x1e1c0c38661107a 0x4943d287e50bce 0x20cc309883b023a 0x8ac1a682df0052) (w 0x2c014833d0c62 0x21d2005c0210582 0x41e17f80298c5a 0x8ae316895510e9))) (q (q (w 0x206401f82310331 0x299c61a84a90fc2 0x232408b87f9105a 0x1efc00285530a56) (w 0x229443a88bf11a2 0x8ac31688d710be 0x227c0024107820e 0x234429580048583)) (q (w 0xcf63168aa511ae 0x18b44528bab10e9 0x41e1158107067a 0x41a115c5290009) (w 0x1efa083c00b0c62 0x177c31688a512e2 0x1efc23787f8867b 0x154c160436f914a))))) (q (q (q (q (w 0xdbc69e42c18a52 0x47445f8b49024a 0x41c316885f0c62 0x16ec10541078016) (w 0x1abc48281310c2a 0x133c393871b0ce6 0xa7414a85a50b42 0x46c088835b037a)) (q (w 0x21bc0028861037b 0x1ea4424804906b7 0x121b7c30905fe 0x23c6a641bd837a) (w 0xe9c496879708ee 0xbcc3ba843b089e 0x157c4658b6f15c6 0x126463b81bd05e7))) (q (q (w 0xb041ad81df135e 0x6f62ed812d0c26 0xbbc23a83410ee1 0xe140cc85d10952) (w 0x176c40c803f0462 0xe1411f403f8bc2 0x6660cc85c90c02 0x22d42bf8817007d)) (q (w 0x1fbc63b88b70a56 0xb043098899022e 0x206201fc8b9000a 0x1e440478227037e) (w 0xca40678283053a 0x14ac45a803f0faa 0x1fbc0028c77116e 0x21a444c88b9102e)))) (q (q (q (w 0x45c30982c1037a 0x33e3098c76807f 0x6f60cc82311031 0x12cc3f387c91002) (w 0x2a442a84a9022e 0x33c42b884d0a56 0x21644278849004e 0xdbc318803f10a6)) (q (w 0x12a4662403f8582 0x28ec3ce87a3037a 0x33c3db852b0f6a 0x17844b887b9000a) (w 0x1dec2d28408837b 0x6f43cf8bd11772 0x1406787b70afe 0x6f62f089710f72))) (q (q (w 0xe9c3bb870b1511 0x12fc1d0850083bf 0x226c0cc81bf0ae6 0x206444e82310a56) (w 0xd6e407896112aa 0x3e405389750de5 0x141c09d88cd0d2e 0x11ec09183a7076a)) (q (w 0x1b643bb87790e16 0x25a430d808b031a 0x167c2d2878d0d36 0x1c6c2678a5b0882) (w 0x154457484b116a6 0x11c1a983270646 0x1f44002835b0fd6 0xb040de889f0f5e)))))) (q (q (q (q (q (w 0xfc1d1836f0c26 0x50a053ca3b0bb6 0x1eb426741238306 0x1c2c499847708f6) (w 0x1dd43bb877b125a 0x21b409187e917a2 0x1f2c01a84970122 0x28ec05388650f52)) (q (w 0x29e2ed803f06de 0x48e434890d135d 0x213c424894f12c5 0xfc09180a70f4e) (w 0x41c00582c10c62 0x13b41f48ae6807f 0xb7c430829f0a16 0x141c3db40a7824e))) (q (q (w 0x1c242e28a2308f6 0x140538ca10d66 0x21841a682030f72 0x48409382a705be) (w 0x6542f38d00837b 0x1dd44ab889c853f 0x29c44d8ca10cc2 0x1f443f580050306)) (q (w 0x49c0de829f113e 0x184c10184c71476 0x49416f8861069a 0x6f631887b2814f) (w 0x118214fc0a70612 0x10ac2b883bf0136 0xe241f183e709f6 0x1429584eb116a)))) (q (q (q (w 0x1fbc3d988b70122 0x18c42e188991172 0x243414f8b250be2 0x4741608125014e) (w 0x29e0058107007e 0x301c52d8d010329 0x186c092877b1266 0xc244888035109a)) (q (w 0x47405387a7109e 0x2c083803f069a 0x14ac63b88d0807f 0x229443a8027049e) (w 0xc1431682bd11ae 0x1f437883a4814f 0xce426488e50e32 0x2a4143886a820f))) (q (q (w 0x1f2c20e84b30bae 0xc143168c77020e 0x17844b58724849f 0xc142648a4d0562) (w 0xdbe40c87f0853f 0x175c29582f30039 0x6ec14f811706de 0xce463e8ba11a1a)) (q (w 0x1f5a14fc305057a 0x15fc29580a90966 0xf6c28042f3845e 0x343437881c30c1e) (w 0x2a425987da86df 0x8bc179857f003a 0xaf44d7829f06de 0x25b431f401d860a))))) (q (q (q (q (w 0x12cc378807d0112 0x15fc29580a910d6 0x74437886d004e 0x7618282bd049e) (w 0x2a64328499135d 0x22d429589550011 0x22e44d7802706de 0x29c054801d10d2)) (q (w 0x18c431682bd025a 0x1eda00ec2c1060a 0xdbc3da852b18ee 0x1ea43dc89af004e) (w 0x29e182862d057a 0x21bc127c52b004d 0xc0c2f0895910d6 0x29c4f38971092e))) (q (q (w 0x1bc2053c305057a 0x14242b38b0f026e 0x21943d785e1135e 0x7409180a7101e) (w 0xc14160862d0c62 0x47400ec00b007e 0xc0c2958aa4814f 0x29c19e87bf11a2)) (q (w 0x20b446b88a5004e 0x2c01f862d057a 0x1f4044846a814f 0x107447387b6853f) (w 0x1ed401385d70a56 0x255a179c2bd0f72 0x7041178ba503be 0x125c04884cd0aee)))) (q (q (q (w 0x18b4179803512e2 0xa7a0efc4c7060a 0x18b40ef86f10122 0x77e26383050582) (w 0x15dc4be852b1139 0xc142b3889b1542 0x8be15e889f004e 0x8bc3788525033d)) (q (w 0xc1416081df0f5e 0x77e29588b4833f 0x1ecc45b80270606 0x18c444c88b9102e) (w 0x4740cf890d164a 0x7416f80a7069a 0x2c01f82bd060a 0x26bc46b822a803b))) (q (q (w 0x1574493403f8c5a 0x1262053c0050ab2 0xa401f819f8c62 0x12014c12d0782) (w 0x474014403f96fa 0xc2417f87a88053 0x8be29b80048457 0xbce316829f91ae)) (q (w 0x14298895511a1 0x18b419ec8d710ea 0x2c179801c86df 0x1fe402587e085e7) (w 0x18c41e781251692 0x23243df853111a2 0xb7c002862d10be 0x2c00e802906de))))))))) (q (q (q (q (q (q (q (q (w 0x18b446b402985e6 0xabc02440298052 0x2eba024c2ff1092 0x1240cf804b8a62) (w 0x12609683c1000a 0x124437819f135d 0x29a024c12d0782 0x122053c5290a9e)) (q (w 0x2302024c0a7023a 0x184c43584a512aa 0xbce4968722855f 0xdbe23b83c3142d) (w 0x242ed844905e6 0x184c298895510ae 0x21a422482f286fb 0x176c224836f076b))) (q (q (w 0x18c41be884910d2 0xdf61fe88ca86df 0x21bc31888b912aa 0xdbe309836f000a) (w 0x1c043978537007d 0xfe1c785d7138a 0x1ecc09381210045 0x12418487a70f72)) (q (w 0x2c00e802906de 0x2c9429887b68047 0x1b6a1e7c3c10932 0x22c0d383e99846) (w 0x1e4c4b083f7182e 0x1fc43eb81270242 0x21540928a3b0bce 0x30c21fec34d0406)))) (q (q (q (w 0x6e2203c21b158a 0x13ac1c88acd0cfa 0x101c4658bbf081e 0x49c09083f7034e) (w 0x80c15385db0bce 0x19820dcc34d0746 0x296c60383f79a02 0x186c3f3877b1266)) (q (w 0x101e5f3857d024a 0x29c1fe81b910ae 0xd3416f83a30c26 0xe8401984ea8373) (w 0x138c6188a210712 0xf0c50086a687fb 0xff40d3898f0596 0x214c45b82a70bb6))) (q (q (w 0xf3c29881b9116a 0x12405383c10046 0x74014803f06de 0x1dd45b740238016) (w 0x157c2ae8859125e 0xa41b78023000a 0x8e318800b003a 0x13c42f88137033d)) (q (w 0xc1437881c305b2 0x12614f88c88053 0x40c07d813707d1 0x177c59282370442) (w 0x206c46183051182 0xf3c29881379106 0x230c00282af023a 0xa4024803f116a))))) (q (q (q (q (w 0x29c31683050782 0x2c00e80230c62 0x11fc31889248017 0x17d4212401d8016) (w 0x250419185850b72 0x14e414c825b0c36 0x24143978a4103aa 0xb2c35386ab11e6)) (q (w 0x1c434834d054e 0x11fc3d983a308fa 0x8e0d785db0906 0x26a46238d0b027d) (w 0x1cb41c58450807f 0x6bc2ed8775120a 0xd0410740a789be 0xfc3ea82eb0652))) (q (q (w 0x7742b680a717a2 0x116c25e830103a6 0x9842bf829910d2 0x8c2948547116e) (w 0x120444c847d035e 0x11fc45c84830f66 0x342c09e40238bb6 0x15f428e83b907aa)) (q (w 0x29e35d877d0c36 0x67e271854d0bbe 0x29040e985cf0a3d 0x6e627185df0c26) (w 0x335401b88f5033e 0xc84271834d0fde 0xa6413b83290faa 0x2eac43485db1076)))) (q (q (q (w 0x21a409288530a9a 0x192c45b40379756 0x2eac434834d006e 0x214c3d98023116a) (w 0x120423e883b1132 0x74318847f0906 0x2b54122401d8016 0xb2c35386ab135a)) (q (w 0x11fc24181bc8047 0x7fa0cfc00b006f 0x16ba0ffc2b1102e 0x1cb43a684f511b2) (w 0x74c57d8737135a 0x1d24505807b05e2 0x270c16b81a701f6 0x178415881ff14f2))) (q (q (w 0xc1c31688bf0afe 0x7fe1ba88b709be 0x175c0ff833710d1 0x14cc23e862d117e) (w 0x226414c8375116e 0xf7a0ffc47f0902 0x2eac43481db069a 0x22dc29981ff116a)) (q (w 0x22fc240889906ea 0x11fc41d847f0c5a 0x740cf863103ff 0x8d4112401d8016) (w 0x1a9c14188fc841f 0x1f541948c1104ee 0xa9c09287ef08de 0x24942a980910246)))))) (q (q (q (q (q (w 0x176c18484831132 0x120400e819f1222 0x67e318800b08fe 0x22dc37881df004d) (w 0x18c42a980911172 0x6f45148305057a 0x67c18281bd964a 0x1204241847f003a)) (q (w 0xdb2005c00b08fa 0x29aa00ec5850afe 0x310a0cfc35d15da 0x1d2c2c841df83a6) (w 0x92c1a183490752 0x237423d8c63197e 0x23bc3a9837906ee 0x1c9c38d87210d9a))) (q (q (w 0x112414c853d099e 0x8de0a7817c846b 0x2a3c2f082fb161d 0x415e800b01b6) (w 0x2a5c3e542458782 0x39e07380eb10c2 0x21d4437812f1061 0x7e44ce412f90c2)) (q (w 0xe5465141f98772 0x3dc19c818514ea 0x14e410d86210f3a 0x36c3da82510bae) (w 0x49c06687b9057a 0x179c3bf81250f3e 0x195a10dc7a5069a 0x1ea43df834d0532)))) (q (q (q (w 0x9442a3821a84c3 0x11fc3d9421b84c2 0x47409742518906 0x1efc10d87a8825f) (w 0x2184128812f0f4a 0x98661287b28437 0xf0400082450436 0x110a000c2510016)) (q (w 0x86e06d85e105f6 0x34a408f806501ed 0x14f40a382090f6a 0x33409384490532) (w 0x1ea41b4834d0f6e 0x1ee43d787a50f7e 0x218415e8251025e 0x8410d82610436))) (q (q (w 0x600582510002 0x2c06d84430041 0x4be00085e10602 0x1f543958949007d) (w 0x2442980f3057e 0x7fc41d88bf116a 0x57c097847f08d2 0x125c00583011756)) (q (w 0x113c18840098002 0x8543cd87e10d22 0x1fe402c808d0306 0x14cc0928141027e) (w 0x21d4468829903b6 0xc1c24b80db108e 0x2340a0403f86ea 0x14cc2bf882b0f16))))) (q (q (q (q (w 0x250a104c83110da 0x16414c84c50a0a 0x4941f6814113ca 0xd341838497025a) (w 0x1e1c0c3813e8437 0x86c09285e70fca 0x36c01f8209069a 0xfe1ba8307092e)) (q (w 0x14cc0a080590989 0x22fc43488b70532 0xc1c1ba803f1076 0x125c00580db0042) (w 0x23d201fc0090002 0x125c27181b9014e 0x192c45b85df0a8e 0x214c41d8869069a))) (q (q (w 0x19fc3b3868a814f 0x6bc29c8109042e 0x16404380a7116a 0x1fbc66a8643027a) (w 0x4b41d18125024e 0x214c43488b9092e 0x29e41d82990faa 0x42455781d90cfd)) (q (w 0x22fc06d80a683b3 0x214c07980e301ea 0xfc23f846903fe 0x26000800b0012) (w 0x36c01fc5e10885 0x120444c40a78602 0x235c11a41ff88fe 0x7fc42388a510ea)))) (q (q (q (w 0x28b467689648413 0x12ac25881a706a6 0x2ed42248aa1014a 0x29cc29e85d7162e) (w 0xe8c432886f10d6 0x86e0ff8307025a 0x7c19c8a370841 0x33fc1b182ad0276)) (q (w 0x14e42f38a650f1a 0x227c3f5889b0bae 0xaf409683a301b6 0x49c0668125060e) (w 0x11244424235869a 0x73c12b86110952 0x7c1c880650b9a 0xce455083631832))) (q (q (w 0xaf409680db02ba 0x73e29e8127060e 0x34a408f806506c5 0x81414c84490746) (w 0xa6437e81470ab6 0x4b429e81cf0892 0x1961a68127057a 0x227c44d823b0469)) (q (w 0x4b41d1821b00ca 0xce453a406583fe 0x179c25487c70f0e 0xd345da8d2912fe) (w 0x20dc418883d024a 0x1960ff80db00ca 0x2944998c070f95 0xa646318bb90eae))))))) (q (q (q (q (q (q (w 0xc1c43282870a7a 0x14cc1ef40a583fe 0x198444e81db023f 0x1fac2f3878d030e) (w 0xfdc6aa41cf869a 0x1b344998c21180e 0x15f430d877d0ef6 0x73c077832517ce)) (q (w 0xc1c052834d024a 0x61c3c340a583fe 0x1f9441f85e70cc2 0x20c409284a5069a) (w 0x82403280a5106e 0x331c07b406583fe 0x49c448868b0242 0xce44d4887d0952))) (q (q (w 0xaf409680db02ba 0x284452e40a5871e 0xddc362892d024e 0xe8c45a80a50faa) (w 0x29641d88b9025a 0xa0413f81870945 0x267428f8791141e 0x84410b81d300d2)) (q (w 0x138c2a084f1034e 0x3be29e83070bbe 0x22dc1d581db115d 0x1b1c4d68a0701de) (w 0x1fbc05283770d86 0x14f414c8125028e 0x20ec45f8869069a 0x4bc18380651132)))) (q (q (q (w 0x400481ff0042 0x327a000c00b01b6 0x18b4000400991e6 0x860ce82168003) (w 0x19622788f71429 0x138c2a08593073d 0x212407987ca814b 0x1f44079884e81df)) (q (w 0x4be2fc885e81ef 0x51e42b80f30fb1 0x2d8a000c6310001 0x1c4438686bb0e76) (w 0x1efc076885e833b 0x2b2a0e7c00b0c5a 0xdc405686c50726 0x1cc2056c34d0bae))) (q (q (w 0x8161a6858d1736 0x2164013852b10ad 0x1eda104c0ed019e 0x1ee43ee80cf0a56) (w 0x421182ff0412 0x3b40da42098016 0xdb46938520836b 0x288c23d81d3074e)) (q (w 0x1df43bb86bb0e16 0x184c12e85870c36 0x2b42fb8d208437 0x86c0f2867f13ea) (w 0x49c53186430d0a 0x3d4153852b0f6e 0x1ee43d3800501c6 0xb7c1a68861036a))))) (q (q (q (q (w 0x33cc10181cf0412 0x4160800b19f2 0x1ebc076884e815b 0x9a056c00b015a) (w 0x73e00088590a6e 0x73c07687b9045d 0x40058cf9015a 0x298c1208a94815b)) (q (w 0x255c08d83511032 0x33c19f88570bee 0x6d469582ff0ef6 0x2164400862d10be) (w 0x3ac07680dd1096 0x90a06ec0010016 0x255c102877d0cfe 0x2d9432187410a7e))) (q (q (w 0x80c153834d024e 0x38c3dc83a30002 0x1e9c2ed800b01ea 0x11ec1d8834e81d7) (w 0x79615b8d06839f 0x2d42104c2ed044a 0x14540cc841f0952 0x23c10481d303d6)) (q (w 0x2cb43bf85b90682 0x1dec52d861512ae 0x23bc387873b0e36 0x1edc1b581cf0e1a) (w 0x108c11585e1019e 0x38c07a87bf01d6 0x1ee43d3862d000a 0x297c1e080dd0f46)))) (q (q (q (w 0x153c27381730016 0x61433040dd8002 0x2f2c2f387b70efe 0x6d43d787bf069a) (w 0x12644d784230c5a 0x4056854f01ba 0x2b60058cf314be 0x3d43168b710f7d)) (q (w 0xe8c3dc87a701c6 0x2c67980ad19d6 0x33c3bd8d3081bb 0x217c17f8d2b06a6) (w 0x2b4675862d036a 0x3b442c800119e6 0x6d2056c00b01ba 0x14a40568499135e))) (q (q (w 0x3740768859004e 0xdc31880010016 0x125c0488140806f 0xc2400580db015b) (w 0x2292067c001006e 0x234206ec62d067a 0x1fe429881830cc2 0x235c0248125000a)) (q (w 0x354c31688bf025e 0xdc00580dd05be 0x1faa06ec0cf0002 0x2194002835b16e2) (w 0x226407b889f0582 0x4b41d180010612 0x3d407180cf006e 0x3ae06e86130016)))))) (q (q (q (q (q (w 0x60c0088a3d128d 0x3bc1da87e90336 0xc2406d895509c6 0x2c0678001006e) (w 0x3ac06e86130bb6 0x25840d283848023 0x207c3f983651032 0x36c008814710da)) (q (w 0x401b83090016 0x22dc4aa88688023 0x14dc157801116e2 0xdc09683a30002) (w 0x184c00580f501c6 0x21ba008c0eb01ba 0x400888cb12aa 0x3ac29880dd0c26))) (q (q (w 0x11244b78b6e8023 0x142ac855b1172 0x3bc294801081df 0x4606e800101d6) (w 0x1fac2f38183087d 0xd3406d889901ee 0x1e0c330879281d7 0x340409d808b177e)) (q (w 0x184c184812d0bce 0x5aa07bc34d05be 0x24b4199814d0336 0x251c35981ef150a) (w 0x138c0dc8a3d070a 0x22dc3ea88b50fde 0x14dc07b881719aa 0xb7c2ed80f30a62)))) (q (q (q (w 0x36c0008309024a 0x2f0c30b40f78016 0x4be2af855b0aba 0x4bc002852901ed) (w 0xa9c1a6812501d6 0x2c2ed80dd0022 0x4606780370002 0x213c298895510ad)) (q (w 0x101c42a40dd8c5a 0xd34298853710ae 0x18b442f80dd1092 0x214c42c8027109e) (w 0x401b80cf0022 0x49466a40118c62 0x7fc2a982e90246 0x120448880f30c62))) (q (q (w 0xdc096801108fe 0x46000800b01b6 0xde3df8d2510e9 0x2c06d8305007d) (w 0xfe00080110c5a 0x21b40e1824f10d5 0x21bc19c810705ba 0x36c054803f0d62)) (q (w 0x18b418282bd0016 0xfe00080110582 0xe94464852b11a1 0x239416e86f70386) (w 0x235c19c84c9004e 0xaf400580db1a9e 0x4008862d060a 0x49c00e861a8153))))) (q (q (q (q (w 0x12cc38d8a49120a 0x1e74078801d980e 0x4741a680cb0992 0x70c63a87288197) (w 0x1edc11081c10196 0x36c1828cf5023a 0x4008862d0016 0xce46058c2e8197)) (q (w 0x36c0658d57116e 0x18b405483050016 0xfc00082c10022 0xe6c03e83808153) (w 0x32e5eb88090de2 0x14ac021811d0f71 0xaf405480cb1782 0x2c06d830519ea))) (q (q (w 0xfc00080110582 0x12a01fc03f171a 0x2c01b80ef0a52 0xfc1e084990c5a) (w 0xde0008011060a 0x14dc6ab80e71725 0x1245e0894b0672 0x2c06d80290be2)) (q (w 0xf0424c862d057a 0x40088305007e 0x22e201bc03705be 0x153c021804906fa) (w 0x18b459280370a52 0xaf401f83c10932 0xde0008011060a 0x7201fc3050159)))) (q (q (q (w 0x25f43e880f101c2 0x14ac44e85df0442 0x9c44d8865069a 0x227c6a98029014e) (w 0xb04316803f1132 0x41828cf5057a 0xdc008800b01b6 0xabc29b80ee803b)) (q (w 0x741e080290092 0xfe00080110c5a 0x1f6c2ef897d0441 0x14dc69480431196) (w 0x36c67a82bd026e 0xf04014803f0016 0x4401b801d060a 0xfc1a68bcb0002))) (q (q (w 0x741e080290092 0x2e00080110c5a 0x22e445a853702c1 0x4415e80290016) (w 0x2e00e83c10002 0xeac2eb838f1115 0x22e446588c30892 0x153c00285590aba)) (q (w 0x7400585290a92 0x6f2005c6310002 0x11f4241847f0902 0x400883050016) (w 0x2e4ff82b28003 0xbba008c4531865 0xf1200ec5c30ba2 0x9b434e40298202)))))))) (q (q (q (w 0xde19183271142 0x324416281b70ed5 0x7a401b403f8bb2 0x10e4c38aa6806f) (w 0x133a024c3a71729 0x684178404b9536 0x7a41bb40a78346 0x31a054c8a106e6)) (q (w 0x1bba053c5e5014e 0x2b60f982ff0766 0x31e35e842b0a4d 0x32e0f985e51625) (w 0x2282067ccb106e5 0x313406740dd852a 0x19fc01f40cf8652 0xdcc06e8378807f))) (q (q (w 0x374114867e81bb 0x1d466840a98152 0x3862ec8c7281bb 0x39e193829504ed) (w 0x226a075c2c306e1 0x2d12077c53d0a72 0x3c61bc8373068e 0x79a07bc1530035)) (q (w 0xb0c10b410784ca 0x4be08e86348247 0x2daa09bc1851009 0x51e5ad84cf095a) (w 0x54e1ab81d51445 0xb0c3a701b9 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2072663),(2,761166618121928791),(3,127557845835929),(4,1860056469253578790),(5,76471347307691621823561876),(8,68010194893606655735627935),(9,119860593524869),(11,119860593524871),(13,119860593524883),(14,124807321944247),(16,2109610785746456650291613693935624),(17,2353014560199092883350275873865748),(19,761166618121920564),(20,6789217066326523355289),(21,69288037739148315056342265448676605958),(22,1071984270166999137),(23,846777897163235461),(26,127007083397273),(27,1819524075560083509),(29,574473397570490594421332189317),(30,8560320698774136848533),(31,8194856082979735404881305390972934),(32,59243416400319521383055493),(33,126034501659974902867107860),(35,572010483016966175),(36,99139259899807235830259720),(37,4058752123909568069680),(38,12027664488512367419431),(43,33551491928950896100589612),(50,436899747295903761),(51,257518126310462717474587705361),(54,1010274537090788453358229880894),(55,21761550277852453192908804),(63,6789122481387425898629),(74,1013431426018943123),(75,24763678768),(77,7969822189595405721735),(79,1878056575856877588),(80,402911936814960925253344788205450859552786),(81,628935202221249512693071716484),(82,140203236565199),(83,1040432681274671263),(84,1819630179841818677),(86,15503646889),(99,628947897418293169825456177318),(101,70126220951334025176621190),(103,6491133718588424492204443587289108),(106,100067639189659),(107,1728667),(108,436896997979889693),(110,7305671852796144656519),(111,8781695141205239062694),(112,11363649242107862130708),(115,4685995442519127990292),(117,11806195459491289669653),(119,125357748199465),(120,14906410433264178659369),(123,75566055071188231870718099),(131,2150098845115095135554319323021316),(132,454893802491338793),(133,98966516703367),(143,4685936899572397056038),(145,732891937578996597262670536712),(148,69825901027369),(151,100066162040857),(153,2109625644956859334816091282415654),(155,626464157218677831915835392145),(156,1589826199705165844),(162,65288783476248604302254213),(163,980554900497293906261171519517),(164,279256165802983449),(168,436897547265941533),(169,11437553313092724973609),(170,8191196642473344655502),(171,8302021209459294101648),(172,212945636025596127444474052612),(173,8191075032088595030158),(175,127007083389081),(176,6235747181872878248007),(177,1531305794707619928),(178,50476711721037977019351081),(183,1108009767241474203),(186,8412530502476195242009),(187,9371986446864805716137),(188,828750302635261961),(202,110512261300377),(203,8781695141208258961583),(204,42041541452769047333196274784535830685),(206,103669226418631032005124134),(207,549700692145365843807275557009),(230,810742502202318980),(232,1026919682631049348),(236,49183586029543711836926760661895233540),(239,11807024193299705888807),(241,31149669900843607730098505227330751819672327438342),(242,6752314572629116993681),(252,1040457421494280327),(254,819750800968704134),(255,123158724812887),(256,1035927981531652230),(258,572013781216280623),(260,40878466859887042547746730854682075272),(261,3434412772862595250817342449118050543902728198),(263,6288121436927327965241201230536757),(270,1135011022027194523),(278,1040432131183337631),(283,8191340761509778415773),(284,26599061526398972111036436),(286,32946955232168386186657838),(287,102266259734690),(291,12544308436059123949573),(298,98967322140813),(301,38387674696645742715863060),(305,11363649242107861958661),(309,31435797966662247714988040),(312,1148522920622301349),(314,75566387139594359240351927),(315,38387674687635794682052628),(316,8191183131675536392351),(318,67102983767833649421090950),(324,1783483730447704105),(328,8560113501852780404871),(329,901327040362071938462728454188),(337,62870489056614781230874760),(345,6936804533563708219540),(349,29319698081412988824395796),(354,1387141674136010772),(356,8560113505701406646407),(358,16576921686),(361,138548666359863),(370,1873554622342529031),(373,104465954168998),(377,187473242816592),(380,9297825615167321702424),(385,76473007604734096521314457),(394,175925887311889),(395,30225949719762040749342724),(397,9297726496392966553624),(398,1108013066178961561),(399,99135754568063921825587268),(406,86867190407193),(407,851279847053607069),(418,1783483730783207455),(421,4259905138042208961322044174833729171271942164),(430,860288145685758111),(432,1148522919883980959),(442,127007083372697),(445,1010270297069634516180458315824),(447,314470321581096005162735452204),(449,896305396087570564),(450,9335097462319832473769),(451,224307217989731),(453,13134550210374361489413),(459,11953940561512800755716),(463,1148548762434330850),(464,112163609419908),(470,77075699505508196780597405),(478,113263121064070),(479,126457663250566),(483,12101460469257412616209),(484,9076626847213997514900),(486,812120101089538250969568321543),(503,15053020595190753755202),(505,923326993851793540),(508,932334193106534532),(511,986377388634980484),(512,11363649245956354228265),(513,262473514794756239832910438404),(521,574471886044236158666949132424),(525,16913375373),(526,522470888927633428),(530,484581366410975945541715262899996965847076),(531,4058752123909568069673),(532,1657439573716615272),(545,9372053976120137523348),(546,31435797993684394429415444),(557,33249260523574189116170278),(562,14631461010),(563,1026913079789002789),(567,905316444505612441),(572,35062427851554095318466580),(585,8301940144665598787719),(590,1837537925454864445),(591,463924094107836489),(594,572013783431176265),(603,262472608211071987804453117958),(606,35062907538965853551067172),(610,38387232159432809294143496),(612,1139511872942481555),(628,1108011416911544489),(635,42208100642526010571310295726876237979),(649,4279923877417926762516),(652,6383334645262242160775),(653,131404995559591),(656,1071984270166769830),(658,1031423831812808851),(677,8523301086745326813319),(680,522470889196544020),(689,74355727132375419247149215),(695,1639370194458083372),(700,130307430383788),(701,138554371571884),(709,6789108968389184987272),(716,139654017433774),(736,77077581330115492394197158),(739,11474370266987869544486),(745,17114824800),(755,53332220035089),(765,1783494729926393914),(770,1148555905367113890),(773,2089056),(774,1265544484197007380),(785,1148549311787319474),(789,77078245480477032680317118),(795,210015244730399),(797,104465887019161),(799,567037293304356864596162691204),(801,1823994134176776196),(802,3318039),(803,1842008532686258180),(804,945855437886095507),(808,26599061472351928090566676),(810,10330573027183293431813),(812,3318025),(814,3514641),(815,9408884439712303276198),(817,25994340335143130677428228),(818,12986944727638820331537),(819,15237839367829363425383),(822,8523404687681248616600),(824,3514649),(825,3547417),(828,262470492369526738817313349636),(829,25703202876),(831,1819512527668027438),(833,262460819745340580137078677510),(835,972878135564640392),(838,66497856775239681491280019),(839,10920801280799883444249),(841,3547433),(845,14499618272979467206722),(847,1842030525603495980),(849,14942340130748496445506),(852,2531609),(855,3547445),(861,3547447),(862,139654017458350),(864,107598678058756990325825572),(870,3547457),(871,3252551),(874,3318085),(878,1819512527802261548),(881,314467903065360476801484333064),(883,210015244730471),(886,3726679202636625477705),(888,76473118411300978417803400),(890,138548264091780),(894,4685968447861210726448),(905,80273342496854),(918,3416421),(919,3481957),(922,65289410679057909577621637),(924,3449191),(925,3481959),(930,32946918338680239438708780),(937,3481969),(942,1040435979876753580),(944,3984893076825209905169),(945,9298190461721243885704),(947,126034354072493372836585513),(948,138548934582325),(951,68915560935102388437680265),(953,8560329705973257527462),(976,1126026915805282482),(981,13208364209366676987945),(999,262472608100405034161413668908),(1009,10330573020586223763473),(1018,17613609726801645310645872814238875652),(1021,3579064689608527872017),(1023,1612358492500041798),(1029,70126110225834137407889544),(1030,15053020599040051101762),(1036,824253301151514783),(1040,8449437544858776813732),(1041,9335097462319832539309),(1042,9408668240540568223906),(1043,886458763938104537795170590758),(1045,495453140125679633),(1050,138550881624088),(1057,1842020080779730948),(1069,119988322751631005075972102),(1072,1491011),(1080,262474118076930293647676858374),(1086,4624934140076169162931527503552660),(1088,99135754568064471178706952),(1090,257520848017082022251635179528),(1091,564565947324812474809859645588),(1094,32644834489262066599829552),(1098,1878064822194044948),(1104,1819524075560099884),(1117,13208422760010325221414),(1134,1540287703919812681),(1135,1540287703315832911),(1137,1107989974287311029),(1138,6936804533563372576901),(1140,262474118261451783078127394822),(1141,3023205),(1142,1387141674270367769),(1143,3383639),(1145,3383607),(1146,626467786025566774630070681732),(1149,1071984270166614182),(1151,544759509646406076895413289100),(1152,12544308438262644023316),(1153,138548934877277),(1154,3383679),(1157,8302007711854551572616),(1165,972878685320454277),(1172,1148519072331514015),(1173,1148519072331612319),(1174,3416405),(1175,1878068121399910453),(1177,3514721),(1178,2892097),(1179,176478126538832),(1181,169878707732528),(1184,210015244730423),(1185,69826370846768),(1189,1112492474403037332),(1192,8191070527389791625358),(1193,626464157587698287280504643729),(1195,210015244574782),(1201,118760746180777),(1204,262470492037476332793191841836),(1205,9076626847213796270215),(1208,135253420482713),(1213,123159866572825),(1217,17614319690372888063741565640026431525),(1218,9076843046387410083975),(1219,3416373),(1220,436897545923739677),(1221,8560320698774204096645),(1222,35062095702055134022631444),(1223,3246933231987669106708),(1224,119307279974472),(1225,70126184012810432111771782),(1227,1134992874514612277),(1229,8781695141206178586793),(1230,127008962560166),(1231,828762948495548575),(1232,1148522920622260386),(1234,3514709),(1235,3246933230887956152340),(1237,1044936279962443912),(1238,3383655),(1239,127557845835945),(1240,210015244476478),(1241,70126220762169645747732615),(1242,8523301086745796616327),(1243,571990141716283430),(1244,454896551270359060),(1245,886471457437845056170933026895),(1247,7969898750789071044753),(1248,9408979012556504359090),(1250,1531279404549349396),(1251,8191210140077684564110),(1252,138551887667289),(1254,900803494868099096),(1255,1396185707164614694),(1256,1108011416911683768),(1258,2531625),(1259,1787965339640995844),(1260,9076838540031285583911),(1261,2629929),(1262,6936791021115223023769),(1269,175930383663135),(1270,3449161),(1272,1585320401323098129),(1273,4685936921012873895977),(1277,9298203974172413624516),(1278,76171071437359852419358856),(1279,1139514621721690274),(1281,163283383017542),(1282,1108011417515663544),(1283,3449129),(1284,15053020599039849799746),(1285,9076694401758298259591),(1286,11363716799950899028004),(1287,139654017376430),(1289,1387138925356941337),(1290,21475344401),(1292,314470321470415540720478142508),(1293,1531277205525930013),(1294,4280081524847912026180),(1295,9335097462319832735945),(1296,9335097462319832735908),(1297,1396149973036736550),(1298,3449113),(1299,33249445004553216240173104),(1301,4686022487209253994558),(1303,1878064822462644292),(1312,1396185707164639270),(1313,89464348029142593159110694),(1314,10920927384338698674214),(1315,127008694149304),(1317,9408668240540165546146),(1319,187473242849368),(1320,4279923881266418958356),(1321,21475344425),(1322,3514697),(1324,29319698081412988824502280),(1326,1531279404817907785),(1328,15089828501749569306628),(1329,1787965337157812228),(1331,436899747295830041),(1334,33249445004553216239992870),(1336,8560329707621518287023),(1339,16913072217),(1340,846777897297813668),(1341,1337622421817720912),(1343,7969822193993922060423),(1347,12752183477),(1350,127008962707640),(1352,13577299091390624038989),(1353,76775866388575340004229286),(1354,1783483730447679532),(1356,14610298737421724516418),(1359,1657381842846081063),(1365,35062427833535297956847636),(1366,1589826199973724233),(1367,1333121018595975206),(1370,1022420481855627428),(1371,828761849185280148),(1372,1387137825643986969),(1373,571987392601653286),(1374,3481929),(1376,103366375415972),(1377,9335097462319832473764),(1379,841869352861222924866036629524),(1384,138550679625753),(1386,3481897),(1387,102767992528881949518528532),(1388,9298199437583477039129),(1389,138553766780969),(1390,257518126310462717474587705352),(1392,1950087779065298969),(1394,1022418282630906004),(1396,522470889263661076),(1400,8449437547608159715461),(1401,9076874545743393079471),(1402,1107986675685302447),(1405,13208364209916567396390),(1406,1040435979876753589),(1409,101167352037439),(1410,74357498236005667501957255),(1411,139654017433777),(1412,1843286),(1413,138554371514540),(1416,138548129177641),(1418,85772108734599),(1420,21475328041),(1421,233102975369296),(1422,1540287703315832905),(1424,138550679625759),(1425,138550680207447),(1426,127008090030249),(1427,138553767559237),(1428,125355601207437),(1431,3023129),(1433,237501021880400),(1434,1720444884026318879),(1435,572010485097627710),(1436,62870636594536924620849285),(1437,193520556793944),(1439,995359295833571348),(1440,1396183508611162150),(1445,119996218169786276782530585),(1447,70126110225837436143992964),(1451,14094708658021262041135),(1453,193520556769357),(1458,1842008535035191302),(1459,175930383761439),(1460,1261056276927029253),(1465,115465402853049207104405583),(1467,12544308438262710738963),(1470,13134604256868827963460),(1471,1720444884026376251),(1472,125908578394281),(1473,119860593524822),(1474,11843278096073809510408),(1475,3837202016899514548232),(1477,881448370657337264747552546852),(1484,135801900679222),(1486,210022760964158),(1489,3579064711049004613640),(1491,609136625549358428175966994566),(1492,70126110225837986101665990),(1493,125907571761305),(1494,1333122667058085896),(1497,119310434631777),(1499,522470888994742292),(1500,69826370732063),(1501,8560118005450527875111),(1502,4685968444013457047614),(1508,1013411081765462164),(1510,1040432681274720391),(1511,1860043277463117897),(1512,210015244574751),(1513,1661881594988396624),(1514,33249297399069381187207216),(1517,262463237929012188374643032068),(1520,129757876101316),(1521,3691814546196360548097185681571974),(1522,1040457421293019271),(1523,130857387728993),(1527,1616862093402554430),(1529,12544240887017348079636),(1532,252559716987521837668862312452),(1533,70124486727690471911596168),(1535,572013784303386662),(1542,70126147164357731277897860),(1543,8191295734861366821023),(1545,1067452079008948356),(1547,55616823417928518548480145),(1550,6789163015433339699345),(1551,107598678076772488547999780),(1552,175926021529617),(1555,287235338559212775893325447236),(1556,210015244632119),(1557,178283314408939000453610389508),(1558,810742502202318983),(1564,1657385142991847465),(1567,1107986675685302438),(1568,70126147164355531113824388),(1570,70126220762173494038659208),(1575,188022394642499),(1578,1040457421293019305),(1579,7969822195093232361617),(1581,1135030815786934473),(1585,13577299091390355546160),(1592,9076870067983295602854),(1596,8744747577974843482260),(1600,855784546058444962),(1601,1135000025098764425),(1602,113263121064073),(1603,89464348029142593159110664),(1606,1112492474403037317),(1607,11437445230550093045801),(1608,1387164214124453908),(1609,812120101642945084477869203524),(1610,9298064320797154025604),(1612,7969822201690503454867),(1618,9076653869361651949734),(1621,21475344431),(1622,1842030525804879918),(1623,2150190453584401461496005454520324),(1625,1112492474403037348),(1626,89464347903039054343864345),(1628,126457663250599),(1631,1657384043480219689),(1635,10920940892388331790341),(1637,1441184869798772775),(1638,1387137825308483604),(1640,7305658338148032249991),(1641,210015244230715),(1646,53337301789729324581528107571971506182),(1649,138553096519884),(1651,1914090322020597808),(1656,16913268863),(1658,101167217795220),(1659,107598678058758090038738980),(1666,1040457421158785193),(1667,837766848812695697),(1668,55617266207344130883035289),(1670,1031427681043259561),(1671,855785096552456327),(1674,72241877839982844467003528),(1677,8301940157860812152985),(1684,454916894584545309),(1687,619027450555899340452879679642),(1690,8301940157860208124039),(1691,3023169),(1699,1108009216881655977),(1701,16913277054)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2566788 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb12055c0ab0181 0x16406d821713aa 0x2c920b5c143027e 0x24ec200419b8612) (w 0x6962f08b988347 0x3940dac60d0261 0xfc41d041b78652 0xa141bb41b991ea)) (q (w 0x1cc09d41bd86a2 0x313c0908a60839f 0x7a6030865483cf 0x86e195828f06f1) (w 0x8862ac855b0b4d 0x33a114c2630c85 0x24144ab40cf81ca 0xbdc2f28ca48457))) (q (q (w 0x13bc10b41f383e6 0x112414c8881197e 0x8be3a98abd15aa 0x290c1e589d918c5) (w 0x112434586e10e9e 0x1b2c0ef868e846b 0xa64337867115aa 0x17dc1aa861883bf)) (q (w 0x9061c689688477 0x1112110c4490441 0x90e0d7853b071e 0x662122c38f16f9) (w 0xbfc4cf81998a9e 0xa642998a26849f 0x95e183885c84a3 0x147a0eac1d50fe9)))) (q (q (q (w 0x236c52081d3173a 0x22f446784e30c5e 0x68c2f685e9118e 0x23cc6478905054e) (w 0x1da414c83710d86 0x95e184884504ae 0x95c1a685d311b5 0x130c60784da84af)) (q (w 0xc0412b887284c3 0x9960798a5084af 0x143c0d384dd09f9 0x9b656a873b0422) (w 0xa161088caf058d 0x147c28e805503f9 0x6b41c8898c80ab 0xa7e69b85ac850f))) (q (q (w 0x2e0a156c00110a1 0x161430d42af8002 0xb062988c92857f 0x177c27185410a39) (w 0xb6600088668587 0xba634f87470add 0x13fa176c4471521 0x9fc06f42f78a82)) (q (w 0x37e11881f70eba 0x8c609880db0791 0x20a2188c03313f9 0x1c4a192c8130002) (w 0x25c631432b8002 0xcce1aa8b7e812f 0x143219bc0ed1389 0x2b72026c50f009a))))) (q (q (q (q (w 0x123419b433d8532 0xcfe14e8378866f 0x148c28e827b0b31 0xa2402d885a8687) (w 0x290c10982ab0552 0x1321a4c1af01c2 0x2e9a1a7ca990d9e 0x2740b343558a8e)) (q (w 0x2e0c00086f482cf 0xc941ff83f307f2 0xd6e2a689fa86af 0x27ea1aac5df06a9) (w 0x40c38943638a9e 0x214389436581f6 0x1dc055407980f2 0x151c1db8ba8810b))) (q (q (w 0x1d603a89b28157 0x5c21b4c4e30ee5 0xbda0b4c169043a 0x3cc12d421d89c6) (w 0x96e2ed87df0ed2 0x4f2156c2ad10b9 0x2fbc3d542f781fe 0xdb607c8bc886d7)) (q (w 0x1b6434d85f50dcd 0x2d6c4dd834e86df 0x76c5a0836a869f 0xdae3d5873f0d76) (w 0x2ef21bec2991771 0x15e21c0c4490afe 0x112461c438d87e2 0x1aec39c88268723)))) (q (q (q (w 0x13fc20b83108747 0x5ba188c1c509fa 0xe8c3bb43a581ae 0x1321d1c6170efa) (w 0x35c27b404d86de 0x18c02e8a6286df 0xece1a6861680bb 0x121c4f88935067d)) (q (w 0xd3e59d834e876b 0x30821e1c0811671 0x16e453643c5869a 0xf261a6857f0746) (w 0xdda1e5c27f0b31 0x15141c243cf869a 0x10641d0438589c6 0x20d442240398072))) (q (q (w 0x442608ce287bf 0xef4218862a8023 0x4340898bda87d3 0x11d4205831687db) (w 0xee458243f388ee 0x96456043f78bca 0x147a1fec1c709fa 0xb5c17389a10796)) (q (w 0xffe15885e504ea 0x7dc0cb827f05e9 0xc4c1ff427f8bca 0x17943b982f50866) (w 0x8cc00c82b109c6 0xb5a1ffc0d30b96 0xb9e158831305ce 0xc4e27f8b0b09f9)))))) (q (q (q (q (q (w 0x9d457e8331059e 0xb3e2e5823309c6 0xb3c17383ff0a3d 0xb3e27185e501a6) (w 0x192457e82d10625 0x17540b786010632 0x138c2f28233059e 0xff411f416f8562)) (q (w 0x5bc00c84e303ee 0x175431483ca8467 0x10cc15880d305ea 0x138c119851f0ee6) (w 0x96416d40d38bca 0x2bca12cc1c709fa 0x34c12c823f05f6 0x640b782330a3e))) (q (q (w 0x6615884e30bca 0x72c4c5803d15e1 0xeec13f859881a7 0x17940fd87730a3e) (w 0x6419584e30562 0x165c1de877282df 0xb6c4ff81f7032e 0x340e5898b007a)) (q (w 0x5be15884e302de 0xb6c2bd8331047d 0x13f401e839d04b2 0xe0c0e5898b09fe) (w 0x14740cb81a103f6 0xac427185e50a3e 0x27fc69741978032 0x17f42ca89a101ae)))) (q (q (q (w 0x138c411816f1382 0x282a0b7c1970562 0x17940fd877305f6 0x6437a82b109c6) (w 0xbec069401982de 0xc9415884e30032 0x34e0ef81308033 0x110a0b7cbad1071)) (q (w 0x65e1588ab7104a 0x3f607e810506ad 0x1ec2069c06b01a5 0x441c41058002) (w 0x662a080188343 0x211445183911179 0x8746098be08397 0x15042e08a0a83bf))) (q (q (w 0xd5c0fd85e50602 0x77e00c81de8467 0x21744d380ed0f79 0xa940d388b103fe) (w 0x18bc316862309fa 0x11942718541073e 0x77c20b83890032 0x8cc1ab83b9002e)) (q (w 0xc941814017815a 0x7fe2eb824483bf 0x1b02119c55905d1 0x6140cf42458bae) (w 0x2ae1f880aa833f 0xaea0cbccf5032d 0x26ac1044259891e 0x19e14b80668413))))) (q (q (q (q (w 0x662127c325049d 0x3d41434199864a 0x8be29d822e84ff 0x2da11ac5390469) (w 0x2de06480c104e6 0x3063de80ed10b9 0x9540b4825302e1 0x106c63c81688193)) (q (w 0x4600884da82e3 0x32c00a800d002d 0xfd41f884e318aa 0x34140e18c0c802b) (w 0xd645de401789c6 0x94e00088a88197 0xedc2cb86bd07b9 0x13fa139c547005a))) (q (q (w 0x228a143c5430736 0xeca15dc8970002 0x2c92167c34d0cf6 0x445542d1860a) (w 0x8de0c1823685b7 0x52c64183090275 0x93411242e782fa 0x22c400285290446)) (q (w 0x234c1ef81951392 0x14c6418203025a 0x3fc37a80b3047e 0x20a40bf814b05ce) (w 0x242a0a6c17d029a 0x53445e83df092a 0x52c09682031906 0x149c467414d82fa)))) (q (q (q (w 0x2a3409488ce85cf 0x21144f988ce8253 0x15342a98547118e 0x1f7c3b4826485d3) (w 0x2712132c2a7031e 0x14c400242f58902 0x228c53b88cf0607 0x234c24a8d1b0336)) (q (w 0x228a189c8b1108a 0x351c467847d0606 0x21cc2f080ad135e 0x234c18987bd023a) (w 0x12181c8b1108a 0x154c53b884511a6 0x22c442283030a52 0x236c53b84a48607))) (q (q (w 0x351c467862f1146 0xc0c59185e1015a 0xf3a181c8b1108a 0x4741ef4313853a) (w 0xc0c17f88731162 0x4943fb4303908a 0x2af41e387988633 0x11dc37a870100e6)) (q (w 0x246c09f80db01f6 0x231c59385d71216 0xc0c15683070252 0x125431788db0782) (w 0x4a624083190312 0x2a2195c53b190d 0x1b21acc8d30d86 0xd341ac88ef120a))))))) (q (q (q (q (q (q (w 0x338c202862f11b6 0x190c18c84c10986 0x223c09381210c8e 0x4a415385db04fe) (w 0x2c72036c3030902 0x76c29a83ab033a 0xa640d141298902 0x676153834d0606)) (q (w 0xc62036c06d05a5 0xd5a18cc4db0312 0x4943fb809b1932 0x75204dc193028a) (w 0x85c10a8cd30362 0x1a4c48283710242 0x1ba436f856d0d9a 0x231c59383d10ec2))) (q (q (w 0x113437188cf151a 0xf0444788d30a7a 0xc0c14b8069069a 0x5161e08a77092a) (w 0x236c0a2809b0f31 0x26e24a83070c5e 0x25445d384350779 0x138c2a0836f130a)) (q (w 0x4a446741938bbe 0x3cc09e87df0326 0xf0416f820301b6 0xc620c9c85d0c26) (w 0x12a45f089fb082a 0x150423b89010712 0x4a446781e309c6 0x223c46981210326)))) (q (q (q (w 0x120442e81270bb6 0x1b446381890606 0x26c09287f7069a 0x762036c11d0f7a) (w 0x1acc35b876715aa 0xe3c29d888f11a6 0x54c33f819c8327 0x269c07186430326)) (q (w 0x9fc03681af071e 0x217415385db024e 0x120408e87bd0136 0x1b6181888f11a6) (w 0x1b6036849505a5 0x21ca04dc18f0ed1 0x2d20a9c30100da 0x2c4410b40b5817a))) (q (q (w 0x13c6388bcc8327 0x233c64286f50afa 0xdb448d86fd0bc2 0x14f459184a50286) (w 0x12544518a7702a6 0xc0c14c862f11b6 0x67645884d90876 0x3dc0d8c91b0de9)) (q (w 0x21cc2f983011a6a 0x1b0c48281250c6e 0x116422e87991842 0x135c24a8303033a) (w 0x236c0b984d909aa 0x231a07bc8b10c5e 0x24b406d82c3138a 0x1294362813f119e))))) (q (q (q (q (w 0x228c53b8c2102a6 0x10ac21684530f32 0x136424a80f708ae 0x18bc46d88b104b6) (w 0x6c207bc3030532 0x5ce24a83011a6a 0x25440b680b30145 0x9dc0a782370642)) (q (w 0x1bd424980db0216 0x21cc0ab82bd11b6 0x9f40a782568147 0x5cc051800d1236) (w 0x316c22c845d02ae 0x131c14c862f092a 0x136426a84d70606 0x24c05e815a8147))) (q (q (w 0x174417340938dea 0x13c3cc82f10dc6 0x9e435e809300e6 0x21cc02c8c850bc2) (w 0x1b40a1813f1236 0x28c4518a7702a6 0x18bc46d84950406 0x136426a83030532)) (q (w 0x174406340939162 0xfe413c804f179a 0x4fc48d887302b6 0x1b446781a50286) (w 0x29dc03486e302a6 0x115c22987991146 0x3dc3fb8093085e 0x236c24a88291162)))) (q (q (q (w 0x135418182990c5e 0x2d2049c5db09b2 0xbac0bf826114fe 0x1fdc180868704f2) (w 0xd041a6835310e6 0x135c31788db092a 0x30fa051c4d909aa 0x5143718873034a)) (q (w 0x22c44518a770f32 0x1bd403d8073009e 0x4fc48d805901f6 0x18bc46d84950286) (w 0xab418383030532 0x136405180930167 0x28e09288b08127 0xa641e4856904d9))) (q (q (w 0x2d6299857f03b6 0x1bd205ec08705ed 0x4f41f280f90772 0x1a343fb40c7817a) (w 0x1ec37a8095024a 0xc843b480bd018e 0x125446380ab0346 0xa9c04983030532)) (q (w 0xba42ed834d04ca 0x236c458806d1146 0x25406440ab8c5e 0xd541ea83b7043a) (w 0x31c03d81350dea 0x281427182570076 0xc0c10185df0156 0xb7c15e8093092a)))))) (q (q (q (q (q (w 0xba42ed834d04ca 0x236c458806d1146 0x231a01dc4c70c5e 0x323c4f986b7016a) (w 0x228c174803b119e 0xc0c1a688b100da 0x5ca01dc62f11b6 0xa9415c81a30136)) (q (w 0xa6417582f10682 0x231c18085e10606 0x1b24529406d9756 0x1b40e98aaf15aa) (w 0x1b65d588c70606 0x1fdc15c818902e5 0x1b41a0835305de 0xc042f0862f11b6))) (q (q (w 0x246c53f86f480db 0xbac3fb82b90312 0x24e1a0835305de 0x231c59381af134d) (w 0xa9437188cf17ca 0x1e6417888b114ee 0x1784039804f00a2 0x36c0a180591146)) (q (w 0xdc2028c301027e 0xbc43b481d3170a 0x14437a82b901f2 0x50c09f891b00b2) (w 0x14f418085e10532 0x63c12d40519146 0xc04036809300a2 0x125401d88730bc2)))) (q (q (q (w 0xc0c14c862f11b6 0x1fdc2bf8bb88077 0x13c0fd890b119e 0xbc407d81030dea) (w 0x12542f082b1032e 0xc0c14c862f11b6 0x14601d82ad060e 0x21cc0c480a30fed)) (q (w 0xee01d80b300a2 0xec3de811d1161 0x178406d819680a3 0x2b1a036c2ad05f6) (w 0x2b7433581a7125a 0x16f457040738262 0x6bc19b82430e0a 0x1a2a049c48d01da))) (q (q (w 0x123429d8cb5013e 0x29e41908238812b 0xbec2468095034e 0xec3de8093055a) (w 0xc0c14c805110e6 0x144439809300da 0xec3de83031146 0x1a4c195406d918e)) (q (w 0x26e17d8196812b 0x27e2f080db0182 0x1cc2a08b1d119d 0x1744158885d0bb6) (w 0xa6429e85e101a6 0x1234098866911de 0x1ef4451830300d6 0x21cc036809f1162))))) (q (q (q (q (w 0xab2036c03b00a2 0x16f4222409f85f6 0x280c10b40a3934e 0xf9c1ee8059074e) (w 0x6bc24180a30712 0x352a055c2990a72 0x2ce46986c50152 0xfc657858308b5)) (q (w 0x190c05989871922 0x28c1ca88d30556 0x11740558547119e 0x223c24880670f32) (w 0xa6456e805b00da 0x1ef424181af0a72 0x2ca055c3030076 0x4443218ab9130e))) (q (q (w 0xa6456e805b0156 0x120c0518395111e 0x14e40d7803b0f7a 0xefa055c8b10606) (w 0xf9c1ee8031043a 0x153424883f108b2 0x339c33740b3801a 0x1e6428087e30ad2)) (q (w 0x14cc2bf80830062 0xd6c27188cf1326 0xc0c14c800d0166 0x12442a6862f11b6) (w 0x2ac463848300da 0x20e01d87bd1162 0xebc49689050695 0x16a4128874f0e9a)))) (q (q (q (w 0x14cc14c888f11a6 0x1dc1df40b38afe 0x3141f383dd086a 0x19c3cc845d0322) (w 0x69c12a81cd049a 0x14cc05985690a02 0x80c26e84e3119e 0x236c26382bd0606)) (q (w 0x1b4248854d0c5e 0xec3de88b10906 0x57405588c70bb6 0x80c0418c410106) (w 0x231c2a682bd0606 0x1bd2033c06d0156 0x5ec04280778296 0x338c0cf80b1013a))) (q (q (w 0x117400884b909a6 0x1f8c3fb87990316 0x1c14366867313d6 0xe241cd839908ee) (w 0x21cc14c882900ce 0x18bc46d830300a2 0x22c4241806d0922 0x231c2ed803b0f7a)) (q (w 0x46c66e40118156 0x443b483790222 0x223c05582990906 0xf0401d87bd0606) (w 0x1a22008c8b100da 0x74c1a082110456 0x29e40d382f111c6 0x19e15882fb0bc2)))))))) (q (q (q (q (q (q (q (w 0xbbc36183410455 0xac4033832106f2 0x14a452388cf0532 0x236c2f082fb0be2) (w 0x124400882ad0c5e 0xc0c028887300da 0x4401d80c08023 0x14443985e10136)) (q (w 0x5e2008c01101b6 0x1ef452c8183060e 0xee0ed811d0756 0x22f42248485099d) (w 0x93452540518022 0x20a437a82910592 0x1b60e2822680cf 0x60c05e807702f9))) (q (q (w 0x1dc4c487de80ef 0xc74313885d054e 0x11fc08e87bd092e 0x1de2ee8011117a) (w 0x125c2098627138d 0xee4291805305a6 0x22f45f385dd130a 0x21cc27180a50022)) (q (w 0x4445e8be700ee 0x44418b405390e6 0x289423b811b16d2 0x11fc36286c7125a) (w 0x282417940778bb6 0x2da4088884307e6 0x176c2a8847f0236 0x2f842ba89fa8107)))) (q (q (q (w 0x19ac49684770712 0xc8413a823f0106 0x2ba425880771632 0x176c27184e708fe) (w 0x2eac42e80c10f7a 0x234c029801906ce 0x16544228829111e 0x228c00888bd17ce)) (q (w 0x15d41cc8be080a7 0x20a4302860319c6 0x18940294077814a 0x2f9c2ca88a300ee) (w 0x1ef2029c011117a 0x2eac5904077822e 0x228c02987f700ee 0x2b6c29488450a7a))) (q (q (w 0x14cc4674083908a 0x4431988450106 0x21624b80068107 0x26e30980110c65) (w 0x14c00683c10741 0x11ec1d38b23174e 0xb7c00888bd08fe 0x27627185410bbe)) (q (w 0x11dc5b28a090b4d 0x1c24386892d0ea6 0x105c671849b013a 0x13f42be83890ad2) (w 0x15045f384e3043a 0x69c0d788c7014a 0x176c041888f11a6 0x22f423f8845024e))))) (q (q (q (q (w 0x92c2d5409d8022 0x8441cb81d50892 0x17ec144847107d6 0x24bc2be830f093a) (w 0x234c463838717ce 0x24b446785db111e 0x38c53181d90dae 0xb1c1658b6501ea)) (q (w 0x1c3434986af0ea6 0x223c46987110e12 0xa9c09385db0106 0x4445e847f108a) (w 0x2ae46788db013a 0x2c644788d303b1 0x1b1414c8ccb155d 0x2c60588a0d130e))) (q (q (w 0x261c16381090cfd 0x3d432180b10d16 0xa9c2ed888f11a6 0x16404681928163) (w 0x151c24b83e315aa 0xb2c1c48b270d56 0x176c27380b1134e 0x2f4c61c408d854e)) (q (w 0x11241d481e7101a 0x2f9c029857d04fe 0x2c8c04688c70a82 0x2ac23d8121074e) (w 0x49c08e87bd013a 0x22f423f888f11a6 0xb7c04188450022 0x236c46782a70bb6)))) (q (q (q (w 0x297425b89c4811b 0x217404d808c813b 0x4840588022811b 0xa9c09388450bb6) (w 0x84c01283f28047 0x1ab456a89a50242 0x176c4d382cb0d56 0x96153812703b6)) (q (w 0x2c442278a7b0421 0x11fc59189bf0f32 0x20c4228011117a 0xa6c03740ab892e) (w 0x2aa058c2130422 0x1a2447788df101a 0x3d40718b650162 0x9406d80c101da))) (q (q (w 0x223c46988a30046 0x21140ed82df0106 0x11fc42e808d024e 0x1a22011c011117a) (w 0xa641084025979e 0x76c0418023004a 0x4445e808d108a 0x190c36e81288047)) (q (w 0x211444788d30242 0x1b0c0754025824e 0xb8c35988f30056 0xa9c46982990dba) (w 0x6b432181a9035e 0x49c0ed8121111e 0x9400888bd08fe 0x8c42281ad0352)))))) (q (q (q (q (q (w 0x4fa011c85d011a 0x197a012c8a3092e 0xfa43b78b2917c6 0xe7c2e485d115ca) (w 0x4fa046c5950bbe 0x941e0808d0bd6 0xc1c3fb8799039e 0x113c49b8314804b)) (q (w 0xcd41978361004a 0x4040c1887d0642 0x20a408e87bd060e 0x233c01182df08fe) (w 0x211409287f70c66 0x22f425987df0952 0x60c0bc40258022 0x34a43ef826b0202))) (q (q (w 0xc1c01a88a30892 0x1fdc012811d0f7a 0x22f423f88c7024a 0x233c01180830022) (w 0xeb40e38d08804b 0x1f7c2598bd4811b 0x4942ca87f7011a 0x11fc41482990c66)) (q (w 0x2f9c2be8083108a 0xd44518449004a 0x22f401188cf060e 0x2e2a012c2d30022) (w 0x23646986dd0356 0x23410881ab0db9 0x21140ed808311a6 0x9446384df0bae)))) (q (q (q (w 0x2b5a046c72b0d12 0x3252055c0db0202 0x221c0a082b5010e 0x4a44518497010f) (w 0x223c0908643011a 0x2114395838b060e 0x2ac01284df0106 0x1ef446385d70df6)) (q (w 0x22f423f8023023a 0x36c574408d8022 0x40448188c70bae 0x2f3c4518497010e) (w 0x4743de8307011a 0x11fc01281270046 0x28aa043c011117a 0x4043ef841d0b66))) (q (q (w 0x4445e847f01b6 0x16414b8b86811b 0x2c64df81410f32 0x2c408089030119) (w 0xc742ee88db069a 0x4445e84970a9a 0x211401281db0106 0x8c08e87bd060e)) (q (w 0x21e16f8b23010e 0x11fc01d8903093d 0x16d40558011117a 0x1bec386873b0a22) (w 0x228c1d58bcf11ba 0x22f423f8b23010e 0x76c16f80830022 0x4743de8845004a))))) (q (q (q (q (w 0x25437440238046 0x91201dc3cd00be 0x24b4397823509ba 0x17e1c781af0e02) (w 0x291433f82670395 0x295434987670eae 0x27418f86e90dc2 0x38c01d864300be)) (q (w 0xe3c2aa80a301ea 0x11fc44788d30782 0x8c43985e10106 0x6bc14c8011117a) (w 0x1ba043c845118e 0x85c037c0a1062a 0x1cb4366869305ca 0x3b407a80e30e66))) (q (q (w 0x176c23f80a319ee 0x38c037408d835e 0x15441bd406f81da 0x19fc4dc40958c8e) (w 0x269423a84ab0d46 0x25415582cb0d5a 0x85c46f81d700de 0x1a2c384874f148a)) (q (w 0x6bc2ed847f0d8a 0xa6404683950726 0x12ac02b845a80df 0x38423a82a9195e) (w 0x307c2b6892d130e 0x15e2ed81af0e5a 0x132a04ac0a10509 0x11b404a86911266)))) (q (q (q (w 0x307c2b6805701c6 0x11fc03789870e5a 0xe541c981af0bb6 0x4ca02bc299011a) (w 0x137c02b81dd0762 0x21c4518547119e 0x20c44788d3118e 0x211414c8011117a)) (q (w 0x1604666874480df 0xb040e58cbf08da 0x12c43578abd0ea6 0x127c388870d0956) (w 0x233c451844911ba 0x1bc27385410a9a 0x20c422847f111e 0x142037c011117a))) (q (q (w 0x22f446e88ef0e36 0x24ac3fb40518022 0xac417d88db010f 0x2ba2046c873055a) (w 0x1ef406d81011206 0x178423f8117032e 0x8c43982ad05f6 0x23404ac011117a)) (q (w 0x228c2a688c70bae 0x236011806f00a2 0x6446385d70129 0xab40118873119e) (w 0xac40468087012b 0x236c03782ad05f6 0x44678802310e6 0x233c1b488c680df))))))) (q (q (q (q (q (q (w 0xe9c1d581d3045e 0x4c412c86510cde 0xa64011887308fe 0x1ac00888bd00de) (w 0xbec2f8408d908a 0x1ef424c808d0182 0x8c43985e10022 0xbe2046c3c100de)) (q (w 0x234096809b057a 0x2a7c33f40a18046 0x1a4c3b38757148a 0xc7c37486e114aa) (w 0x17c01d809d0c86 0x112414c847f071e 0x2f9c2be804a8077 0x234c01d804b918e))) (q (q (w 0x1784041847f111e 0x22f422488450532 0x3d401188730022 0x36c050885d01c6) (w 0x11b455e82c08077 0x233c46e849f0e1a 0x22f4224847f0076 0x17c17a403b8022)) (q (w 0x20c23f804b08fe 0x112442282990bc2 0x8c4398011117a 0xee02888cf0076) (w 0x14401d80950635 0x26c011808d025a 0x17c424b80768077 0x21cc2f082ad05f6)))) (q (q (q (w 0xec451806f0046 0xac404d88db010e 0x8c43982ad05f6 0x8c04288728097) (w 0x14601d88a300de 0x6bc02b805b15b9 0x100a02bc29908fe 0x1c9c23b88df16b6)) (q (w 0x19a4339892d11de 0xcf409881ad0cd6 0x1de2ed855108fe 0x237c042cb5b0cf1) (w 0x1bec49688ef0e3a 0x4441f9408788fe 0x46c03b8061010e 0x1ef4060855100ae))) (q (q (w 0x223c46988cf00a2 0x4445e808308fe 0x12c2ed82bd0076 0x190c01f4051908a) (w 0x14c35788c70222 0x133c3fb85890e4e 0x234c2208117084e 0x1bc041847f111e)) (q (w 0x14401d809b11b6 0x12c0768011117a 0xfe422806100b6 0x14e1f781110c8d) (w 0x14c258840d1119 0x176c076855108fe 0x24b438e808480a7 0x18401f805308ee))))) (q (q (q (q (w 0x11fc44788d300b6 0x154442282990106 0x176c00888bd01da 0x138c039403f8096) (w 0xfc19e81af118e 0x4445e847f01da 0x176c03782990106 0xfe02888450096)) (q (w 0x14401f815f0f79 0x8c439803b1146 0x234c23f80048047 0xee00888bd0046) (w 0x13f401c81bf02d1 0xe6271817117c2 0x19c0d3898f10e5 0xf606d80f9007a))) (q (q (w 0x8c0c180ad1645 0xe42548a1c807f 0x1ef42ed82bd007a 0x138c10183df0622) (w 0x4940a687f68073 0xe241b1801510e6 0x189c312803f0072 0x233c4638be709c6)) (q (w 0x11fc45185310a6e 0x22f406c87df0a52 0xec01180110c66 0x18cc2ee89710f7a) (w 0x5601187bd0022 0x22f423f818d132d 0x1e6445181950022 0x22f400a844f0892)))) (q (q (q (w 0x5601187bd0022 0x233c59384490581 0x22f423f85490a9e 0xe645180230022) (w 0x228c370892d05e9 0x153c2a98039118e 0xc4437a40398046 0x24ac687801d0572)) (q (w 0x7608b87f706ce 0x47443982ff0c66 0x3b401c80230022 0x233a01cc8c7002a) (w 0x4742958873015a 0x11fc4698039000a 0x540118011117a 0x138c1888016800b))) (q (q (w 0x14c429b88cf118e 0x89200ac5291146 0x14a4156830515b2 0x234c0118005004e) (w 0x5401a82d28073 0xab418288d3004e 0x311201dc023000a 0xec43981f304e2)) (q (w 0xd43de85290072 0x18cc4698027002a 0x1401182ad060a 0x189c4cd40398022) (w 0xe41ec8ad103e6 0x1ef43198b250a52 0x234c0138015006a 0x8c00282ad060a)))))) (q (q (q (q (q (w 0x7410040398022 0x25c419787bd162a 0x1d8c2ee8ae5156a 0x5400888290c66) (w 0xc14113822304de 0x233c29588c70386 0x9c29482ad0072 0x764698023000a)) (q (w 0xb5425983210769 0x1ef43cc82b50fbe 0x23c1ab863f01fa 0x74044807d0122) (w 0x233c29588c70386 0x234c01380150072 0xab41828011117a 0x22c4002c023000a))) (q (q (w 0x7631888a6802b 0xe3c034853b1109 0x5d43d889910896 0xd12011c47d1152) (w 0x12410e40279696 0x32d40e981a7133a 0x1ac4f68a07042a 0x35c06a85d48073)) (q (w 0x30e401c87508077 0xa642248be70afa 0x22403640398a7a 0xd343bc8956807b) (w 0x89421483e4807f 0x143c3ff81d3074e 0x154c01f873b0ea6 0xd341b588390122)))) (q (q (q (w 0xfe26f852b0afe 0x281c66380cd03b1 0xa6436286c70086 0x68c43d83770a72) (w 0x22b41a68299054e 0x24144d8823c8087 0xddc4a186c30b0a 0x4240d183230086)) (q (w 0xd3414c887b054e 0x1261848c168087 0x52002c0010009 0x445e404b820a) (w 0x3840154051914e 0x2d2c54c8b730b76 0x44c59d8b5b021a 0x14e16c88728057))) (q (q (w 0x3c202bc29f06f1 0x1fb2033c1bd0cfe 0xe2036c7d3030a 0x118c3d0406f891e) (w 0x73203bc60300e7 0x8742ba89a11902 0x1dc00d839917c2 0x6e15c8019014a)) (q (w 0x1fb419481850fa5 0xa045dc8057017e 0x9cc21d846114e2 0xf9c1f18a0f1166) (w 0x131c00c82ad0c5a 0x5450f802d0afa 0x15045f0856909c6 0x1f8c59785ac80ef))))) (q (q (q (q (w 0x1fb203ec299089e 0x19cc0c28377004e 0xc9c3ac87d30d9a 0x21ec02b85ad0652) (w 0x122c03e878f0532 0x2d2c036402781da 0x1b3433986af019e 0x11da036c5db10f6)) (q (w 0x100c54c806d0e0a 0xa8c01384470882 0x146c1eb80130936 0x7c1e084c70cda) (w 0x1f43c785db10f6 0x4e2be80ed0916 0x18041af832104e9 0x115411f859900ae))) (q (q (w 0x148c1f081f70876 0x1dc03e878f0026 0x41414c80ed0916 0x72401885690342) (w 0xe6c1438be104aa 0xb42be84e70bbe 0x150450f8001064a 0x6415684e3002a)) (q (w 0x6140db87d28027 0x7e06180c500b2 0x93400f87fb0f1d 0x8fc56181a704aa) (w 0x1af421b843902aa 0x2ee43f6822d0b32 0x22cc14c80ed0916 0x15f427181a1020a)))) (q (q (q (w 0x641568001064a 0x4c1ab801b0572 0xfdc00a8325005a 0x5da009c4e30a82) (w 0x5400982ff0c5a 0x6e24789cc8027 0x684082806f112d 0x540008013015a)) (q (w 0x14c00a8001115a 0x16640e481b88027 0x1fb405380df1586 0x445982991772) (w 0x2eac31680ad0342 0x15f400c80130602 0x542a084e3005a 0x4319401380a6))) (q (q (w 0x18c40084019914e 0x663058019003f 0x22f2013c0010039 0x445340118022) (w 0x4e0098018805b 0x133a018c0ad10e5 0xc202bc4490272 0xd5a018c0ad05b2)) (q (w 0xac408180fb179a 0x1be049889680db 0x41203bc0010fa5 0x412981a100de) (w 0x1f6316801480df 0x1124035822f1635 0x231c45888a3090e 0xc0401882ad00de))))))))) (q (q (q (q (q (q (q (q (w 0x12c009805305f6 0x2112037c0530602 0x1bc041c8390002 0xc4041406f8062) (w 0xbec07682ac810b 0x22a400088c6810f 0x21ec000888e8113 0x198c01588b2811b)) (q (w 0x261c07082ab0c5a 0x22b436186c5120a 0x2b544748aae8057 0x198c15582cb0d56) (w 0xa64015837707da 0xc8c45885d9115a 0x16c03089b9064e 0x41a015c539067a))) (q (q (w 0x3841a483770556 0x19c44c38ad50d96 0x14e414c866b0cde 0x25602d80611372) (w 0xddc07083ed02b1 0xac39386cd0d5e 0xcf4030805b012a 0xc9c29c88ad0532)) (q (w 0x22a4245802b9372 0x234043800508ce 0xab401880130a06 0x1bc1e0805305f6) (w 0x14c180804b010a 0x2160ba82ac80df 0xaec04980130111 0x3cc2c587d2810f)))) (q (q (q (w 0x1a44e2878f01b6 0xa64010805f00b2 0xe3c00a8001020a 0x177c2448089035e) (w 0x1bc04382bb01de 0x122437640218026 0x11f4076802a80bf 0x140c01a85f10f62)) (q (w 0x6bc2a383c10bbe 0x8443d80130112 0xc4041800500de 0x1ec403681968043) (w 0x20c00285df02ea 0x4c0378021055a 0x7c02880530062 0x1ec44c880068027))) (q (q (w 0x13c35e83e4800f 0xb7c4ce835504f6 0x22ca010c4e30026 0x2f9c0e8402b800a) (w 0x146411183bb160e 0xc60fa8cd100ea 0x41445384950335 0x1e2008c0110002)) (q (w 0x1da01ac6f10a4a 0x1e444284c90966 0x1992027c00100b2 0x345447d4051955a) (w 0xce401489dd03de 0x13c02884b300ee 0x22a41c785370892 0x1da014c001006a))))) (q (q (q (q (w 0x13e25484b312a6 0xd4454844900bd 0xa43c7804f0002 0x3cc28940298002) (w 0x2eec52040358bb6 0x1c9c36686bb06ee 0x1e3c045834d09a2 0xa4156844900ca)) (q (w 0x15240cd847d1322 0x18b4009802b069a 0x5400880010612 0x3fc0188712809f) (w 0x1524024808b183a 0x1fb40c183090c5a 0xc42f3878e8063 0xab4153803500ee))) (q (q (w 0x66c23e89910052 0x4c015834d0a92 0x5400083090c5a 0xc9c1bf40318022) (w 0xc402380cb0646 0xab402784b10956 0x264401584490052 0x54000862d115a)) (q (w 0x2184184819b08fa 0x442a4801305be 0x24141d940118096 0x309c2d385b90e9a) (w 0x290451786b28053 0x283c01040318bb6 0x4c16f85df00aa 0x250a010c54109c6)))) (q (q (q (w 0x338a024c34d0532 0x124015404b855e 0x5400981a10afa 0x2245f3801100fa) (w 0x111c4c1404f8032 0x16cc2dc85b109e6 0x26c44a0823b047a 0x1614482872d0ea6)) (q (w 0x1b14364855b0b0e 0x21841bb89430d86 0xac1a6829905be 0x68407780130c5a) (w 0x5402784e70022 0x18b401540538032 0x4021883880ab 0xac0088013009e))) (q (q (w 0x412008c0150c5a 0x5400882ad06ea 0xad4039401180a6 0x165c15783570bfe) (w 0x262c0108a1f03f2 0x18b416884e317ce 0x86318802d0a8e 0xb4010800102e9)) (q (w 0xb4400886310342 0xcb2010c2ad002a 0x5d441c4043823a 0x92029c8a7009f) (w 0x4c28188390342 0x16608e8896804b 0x4008803900a5 0x5401680590036)))))) (q (q (q (q (q (w 0x940098011025a 0x7c15682d10042 0x6c4bd80108037 0x861e08019098e) (w 0x42012ca4f17e5 0xb600c82ad009e 0xa342d1833312d1 0x13441e782bf052a)) (q (w 0x21841a68b3b16b6 0x1dd438e86c505be 0x15242a0802c8073 0x16cc18b8470809f) (w 0xecc08c8b6916b6 0x24145128933021e 0xf3c36186c70d96 0x139c5f382990afa))) (q (q (w 0xe4496802d1072 0x8400a8001115a 0x4400d847d0032 0x7bc5fd40538026) (w 0x27fc0b182b280b3 0x1bc445485d700b2 0x1943c78053011e 0xac01c834d125a)) (q (w 0xc9423e85ef0c5a 0x13c0098897115a 0x8400a8001055a 0x122010c0190036) (w 0xb441c8be70afa 0xb600c80130002 0x341401983db002d 0xe3430840178de2)))) (q (q (q (w 0x148c29085c9160e 0x152c4da83b90376 0x1324472835703ea 0x12a42ef80770672) (w 0x5c01080190966 0xab400d8549060a 0x6c008812d0932 0xb43098019098e)) (q (w 0x229a00bc01500aa 0x6600082bb0922 0x30a200dc20b0261 0x69c50986a7120a) (w 0x177c1a183d3043a 0x15f402a86130026 0x138c00c8be7086e 0x5c00882bb0a8e))) (q (q (w 0x4540c087ec8043 0xec2cc83cb0502 0xb7c2ef8b830bfe 0x15430980010026) (w 0x138c50f801917ce 0x4415d80210a8e 0x2902016c017057a 0x602019c6a711e6)) (q (w 0x45451187ed0682 0xe444a86b28073 0x2b0c1c4823f074a 0xcc55c81a7043a) (w 0x10e42cb899d03a6 0x2f9c010802d076e 0x11f415385df09c6 0x4c02a85db01da))))) (q (q (q (q (w 0x151c00c80011026 0x6600b80110576 0x275c615828b1529 0xc8c098810f0232) (w 0x3841318249079e 0x19c436188ed1572 0x1acc35c88f3130e 0x4c15382df10c2)) (q (w 0x5c00088a901da 0x99c4a140218022 0x43c08c8bf904be 0x384131834d139e) (w 0xa9c16f88610a06 0x4454801301da 0x21c2016c011002e 0x4c41938b57040e))) (q (q (w 0x273c1b98323079e 0x464019c2a7069a 0x241400980ed0a06 0x1b1435686710d4e) (w 0x64010802d130e 0x5c00088ad00aa 0x2eca00cc47d0022 0x4409680190782)) (q (w 0x30b40fe4019804e 0x10cc2cb899d0432 0x5c15e801305be 0x12ec25f804a8073) (w 0x195435482628077 0x163c5de404980c6 0x12e54c8a95087a 0x14dc11088eb03fd)))) (q (q (q (w 0x12425889d70096 0x2cdc16f8861004a 0xd3452883270646 0x962ed82a701da) (w 0x2184025805d1745 0x1124087834d05be 0x23cc4388a408093 0x284c2cc86a704ba)) (q (w 0xac28181a70072 0xc2c1c282030c5a 0x5c15e801305be 0x440968019151a) (w 0x21c412e8a928073 0x6a025c50303a6 0x12c44c386710092 0xc435986b9053a))) (q (q (w 0xe240258a231576 0x43c08c8039043a 0x39c59b81490646 0xc2c10188ad069a) (w 0x2a345f3862d0056 0x21842ef84e30a82 0x400982a705be 0x3b400c812d057a)) (q (w 0x4424580170bb6 0x19c436280328033 0x1a9c3568987120a 0x940108119005a) (w 0x22b424580ed0a06 0x400980191152 0x18b40158011002e 0xab2008c015004e))))))) (q (q (q (q (q (q (w 0x1f3c5de4013860a 0x561a6857f040a 0xa542b681b30979 0xafc176804c802f) (w 0x26b448287530033 0x137c2bf86a70d56 0x171c520401b8a56 0x96184803e8043)) (q (w 0x414076810f0451 0xa9c01081e1004a 0x4295857f10c2 0x32e2010c96305b2) (w 0x3234112880b169e 0x1e3c190808f1296 0xddc18983730506 0x9618285f1069a))) (q (q (w 0x154c0088021055a 0x258c16c800109ce 0x4401240218d9a 0x258c16c84e70aa6) (w 0x9405482ac804b 0x445686cd0042 0x1d643be80188043 0xd3400d80210e7e)) (q (w 0x218400082d9115a 0x184c00f863312c6 0x6629584df0afe 0xd3a00dc18500fd) (w 0x19a433989ad0e4e 0x2a1c15640218afe 0x9e15a82ac804b 0xab2015c3070559)))) (q (q (q (w 0xb74156402d85ae 0xce0e082ac8063 0xab201cc2b10559 0x70c156403f8662) (w 0x12e0e382ac8093 0xab2027c3390559 0xc74156405394f2 0xbe01782ac80ab)) (q (w 0xab202cc9ff0559 0x2ad4156405d95ea 0x1be65982ac80db 0xab2039cd0d0559) (w 0x1bc4156407583be 0x2e00582ac80f3 0xab203ec2310559 0x3f4156407f832e))) (q (q (w 0x8e01182ac810f 0x4ea044c3650559 0x1ec044408d85fa 0x1c4a049c13f0286) (w 0x4fc0a180f900f6 0xc8c00a407b8e6a 0x176c076814901ce 0x123c5de4015966e)) (q (w 0x256224834d0afe 0x4da04dc0010fd9 0x2fc21780af0076 0x61404c83c30102) (w 0x206419d81668077 0x204c01d87130296 0xca43e9403b830a 0xe8c39d88ba8103))))) (q (q (q (q (w 0xd34520857f0d6e 0x2861a68380813b 0x284051c62d1165 0x22a2052c0111156) (w 0x2944c8405f80be 0x29e58488a708fa 0x4445584890141 0x22cc58488a70143)) (q (w 0x1d445440ab8c5a 0x22cc05588970032 0x4445580a70c5a 0x1fb200ccb09114e) (w 0x1aec107407588de 0x2cd45dc877d0506 0x15fc01a87d300ea 0x25c404882cd069a))) (q (q (w 0x4445588970aa6 0x6405082a70612 0x22c40518b09114e 0x17844b888968033) (w 0x1e3a01ac01910ce 0x12cc3e98c571056 0x1f4c0798aaa80eb 0x1d4028878f18ae)) (q (w 0x11242bf8489071e 0x1764458862d1166 0x22ac5c088a90a5a 0xc2458488a70022) (w 0x14601a801910ce 0x7c417881e5043d 0x204c04680f90e26 0x11e203ac18d0116)))) (q (q (q (w 0x1d407f80410712 0xe3c23c40418116 0x17a03ac1c51152 0xadc68382c90a9e) (w 0x3e438981f105e2 0x204c0208075011a 0x5443e9818d0bb6 0x1784028847d0116)) (q (w 0x1124184801910ce 0x10601a8b09114e 0x63402080db0119 0x11f404581510fa6) (w 0x229c00c886700a2 0x2da020c0351612 0x23fc1fd83f508be 0x3407f801b0132))) (q (q (w 0xb22006c18d001e 0xbc415b8d070bd6 0x23407c871303e2 0x63402084a9001a) (w 0x204c04581510fa6 0x17841848b09114e 0xd41e0801910ce 0x28a006c05108fa)) (q (w 0x15fc415400f8afe 0x22c4298862d1166 0x14423e80111156 0x229c01a800d0f1e) (w 0x25ac044400d9612 0x1784006807f0072 0x36184801910ce 0x76c1e280090d85)))))) (q (q (q (q (q (w 0x44455800d1072 0x341be88388013 0x28c00888ab0afe 0x26dc05140199162) (w 0x22ac0ed8329054e 0xac433801b8022 0x20e40c187d30602 0x22c400c87ed001a)) (q (w 0x8e2598022806b 0x106008855500a9 0x10426285e110cd 0x229c011862d1166) (w 0xa5c0c187d31612 0x22ac29a83c11162 0x61c3c780690022 0x3441c80190fda))) (q (q (w 0xcac4ed83148047 0x1f4c45480230652 0x1e3c03482970306 0x20e400c87ed030e) (w 0x24a44594023801a 0x74c0ed857f10ce 0x281c3a9816f1872 0xca418a86c70d92)) (q (w 0x22ac29a81830fa6 0x3441c80690022 0x1fb40c3878f0896 0xd458488a70032) (w 0x1d4c0078c388083 0x20e400888ab0d92 0x76c0298866801f 0x20e410b816f034e)))) (q (q (q (w 0x1044134823280a3 0x1d6405d80b90b62 0x14434886930cba 0xde410d830d0642) (w 0x44455800f1842 0x3e4588839052e 0x1461a084890701 0x8c2738041001d)) (q (w 0x22ac29a80690896 0x20e458488a70022 0x1e3c0c187d3001a 0xd400c87ed030e) (w 0x113c2bf8164801f 0x2eac17885291152 0x4b42f08039000e 0x3441c8b09114e))) (q (q (w 0x643f681870f1e 0x3c31688b3112e 0x4445588b1006a 0x219c1a680088047) (w 0x1fb40c3878f0046 0x22c431688b30032 0x113c2bf8c388013 0x1b2400387530a52)) (q (w 0xca400d837910ce 0x3c31688b30012 0x1f4c3c782971162 0x643f68183030e) (w 0x229c00888ab025a 0x1e00688391612 0x119c03d808102d5 0x20e444b89911756))))) (q (q (q (q (w 0x26180800d000e 0x15fc61c86670e99 0x4445580090892 0x3441c8b09114e) (w 0x3441c82990602 0x27405140098146 0x22ac004886703b6 0x22c400688390022)) (q (w 0x20e400888ab0a66 0x26440494009801a 0x240158007112e 0x22cc028863a800f) (w 0x44455862d0072 0x1c0048b09114e 0x29445840099162 0x229c244800910ce))) (q (q (w 0x219a003c0071612 0xd3a004c12f0086 0x15a006c9ad1266 0x22ca007c48901da) (w 0x190c03340198002 0x43c7401b83d2 0x2ee42b1809a8003 0x15fc01c80530096)) (q (w 0x1784409862d0032 0x6600882db013e 0xa6400c805d00b1 0x6640985e1013e) (w 0x208468380650001 0x76c17080830092 0x122c01f881303a6 0x41402780770966)))) (q (q (q (w 0x600882db000e 0xd34008811f1155 0x3a403081b48047 0x286457d83968057) (w 0x81c36a84b1134e 0x2ddc1a3828f041a 0xde40338b3b0556 0x16c015801b06e6)) (q (w 0x1a9c4d681b500d6 0x261c3628933134a 0x176c16286ad0ce2 0x18c4eb81468037) (w 0xae33889330262 0x116c0e98b031285 0x21405182990afe 0x20c00888ab1152))) (q (q (w 0x1f201ac0070f62 0x1a4c58c81310246 0x1ac59986cd0ce6 0xfe14c848f0892) (w 0x228401b81a90035 0x109c22086a31286 0xa6429984b10956 0x2ba400dc0ed0afe)) (q (w 0x11f400c85db01da 0x1fb401f889713a2 0x18b4459857f1772 0x14cc43d88ad006a) (w 0x20c14c80111156 0x6600387b10bc2 0x6c0038a670f61 0x1ec4041887b115a)))))))) (q (q (q (q (w 0x122c00888ab000e 0x27c05180070f62 0x28a00cc01d0032 0x4445581db0046) (w 0x6600c88670106 0xd041a6802510cd 0x2ffc0e982f08037 0x178403980391152)) (q (w 0x4c00888ab10ce 0x25a2011c8b30036 0x1cb414a874f05da 0x16cc11e8425097a) (w 0x185c4d88b7f057e 0x9629584df0afe 0xc4c3ff81610f1d 0xd3a01ac6cd0e72))) (q (q (w 0x21c3e9848b0056 0x1e3c0e983a701ba 0x24cc1898afb0ffe 0x1ddc3bd86cd0e72) (w 0x15fc43d88ad0efa 0xae29584df01b6 0xbc27483db0741 0x1bc0368a2109fe)) (q (w 0x4c2a7804900f2 0xa414a8240805f 0xa611e8449012e 0x6c2bf802b0c35) (w 0x4445580070f62 0x1ddc0f680348057 0x9c01283570efa 0xb412e81a70066)))) (q (q (q (w 0x22a4015800b0062 0x8c16f8009005e 0x204c43d88ad0036 0x1c3d880111156) (w 0x64009862d1166 0x172004c631114e 0xa4026400b8bc2 0x24143a982bf05da)) (q (w 0x17dc36186c9135a 0xb3c1b985b30bea 0x14ac26f857f069a 0x2e009800a8037) (w 0x16ec4548001136d 0x21ec45682cf0036 0x4c00888ab0afe 0xc84409805904ba))) (q (q (w 0x22cc31888a70012 0x219a000c0190c5a 0x2402c80010016 0x2eda000c0191026) (w 0x3944b1847d0bb6 0x52004c0070f62 0x21ec45682a7069a 0x1c3d8801f114e)) (w 0x229c24580111156 0x400387b1003e 0x5c62d1166 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16979247156),(2,87),(3,1253462),(4,60755274705127762836234269),(5,16979247159),(6,4784072009834007189184295021039746187086331970),(7,454916893577748505),(8,231),(11,4280140077691253989421),(12,16979918934),(14,16979329110),(15,225),(16,382498484063760859121019684538673533616194),(29,42040547483461409547374817430201221206),(30,70126147051758943091368069),(35,572010483016966175),(74,4685936918815058616345),(84,1819630179841818677),(204,626466878998967003452074614941),(260,4990047224107304998504239606145160),(291,12544308436059123949573),(295,76473007690303588952957085),(329,901327040362071938462728454188),(415,21475328017),(427,9798992004),(430,860288145685758111),(802,3318039),(812,3318025),(817,25994340335143130677428228),(833,262460819745340580137078677510),(1045,495453140125679633),(1154,3383679),(1174,3416405),(1201,118760746180777),(1284,15053020599039849799746),(1290,21475344401),(1293,1531277205525930013),(1298,3449113),(1396,522470889263661076),(1435,572010485097627710),(1439,995359295833571348),(1459,175930383761439),(1467,12544308438262710738963),(1472,125908578394281),(1500,69826370732063),(1502,4685968444013457047614),(1512,210015244574751),(1535,572013784303386662),(1621,21475344431),(1622,1842030525804879918),(1671,855785096552456327)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2566788 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (w 0x4e191868317fd 0x15fc361800d0d95 0x4a006c52b09be 0x20ac03840139956) (w 0x4c1a9812b0006 0x1964022852b0afe 0x1c2009c0a90c8a 0x2d9c19f812b0006)) (q (w 0x2a432c86450026 0x840988045001a 0x15fc26f852b002e 0xbba001c0ed0bb6) (w 0x343c1ab803b01a2 0x1fb43e9878f007a 0x2419f83410506 0x154c1b98379008e))) (q (q (w 0xc45482ff0bc2 0x225c433896308fa 0x400f88a70016 0x64101862d1166) (w 0x4445580070f62 0x662004c8ad10f6 0x154c10481eb167e 0x258c23e82ff0bc2)) (q (w 0xa84113400d811e 0xd740064013837e 0x154c17f808f0026 0xa346568a08801b) (w 0xd4c5dc8bbd166e 0x22cc43d88ad0fda 0x2ba414984ce8027 0x28541a88cad0e8e)))) (q (q (q (w 0x343c7844f053a 0xca419387d30026 0x176c2bf88130012 0x11f400188a901da) (w 0x2c44b886712c6 0x22cc000801f114e 0x1ec400c82030c5a 0x21ec00888ab000e)) (q (w 0x12a45bb4009915a 0x114123824f0cc6 0x286c09887ed0fa6 0x24144968a2517a2) (w 0x2436186c50d8e 0x176c07680031152 0x2c433896308fa 0x22b444b801f114e))) (q (q (w 0x80c00888ab10f6 0x431688b30032 0x22a2001c0070f62 0xf0400784991702) (w 0x1ec404a8867098e 0x6400888ab000e 0xc000862d1166 0x288b1003a)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h11 h16 h28 h32 h41 h42 h47 h56 h59 h62 h107 h122 h124 h128
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2566788 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3984,(R u1 Z3 1),(R u1 Z3 1)⟩,Z988,(R u101 Z1901 101),(R u121 Z3138 121)⟩,⟨⟨Z179,Z4086,Z179,Z179⟩,(R u85 Z1171 85),(R u42 Z2225 42),Z3500⟩,⟨Z497,(R u124 Z1430 124),(R Z2593 u122 122),Z3712⟩,⟨(R Z776 u75 75),(R u101 (R u65 Z1692 65) 101),(R u56 Z2812 56),Z3896⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4005,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1037,(R u37 Z1959 37),(R u128 Z3241 128)⟩,⟨⟨Z290,Z4109,Z290,Z290⟩,Z1220,(R u101 Z2313 101),Z3540⟩,⟨(R u11 Z528 11),Z1500,Z2643,Z3761⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1760 u106 106),(R u56 Z2866 56),Z3920⟩⟩,⟨⟨⟨Z87,Z4028,Z87,Z87⟩,Z1076,(R u56 Z2019 56),Z3323⟩,⟨⟨Z401,Z4141,Z401,Z401⟩,Z1294,Z2412,Z3613⟩,⟨(R Z615 u75 75),Z1553,(R u124 Z2675 124),Z3800⟩,⟨Z923,Z1818,(R u121 Z2935 121),Z3940⟩⟩,⟨⟨⟨Z155,Z4051,Z155,Z155⟩,(R u21 Z1131 21),(R Z2061 u120 120),Z3424⟩,⟨(R u42 Z466 42),(R u11 Z1358 11),Z2511,Z3653⟩,⟨(R Z697 u16 16),Z1595,(R u101 (R u85 Z2736 85) 101),Z3841⟩,⟨Z956,Z1867,(R u124 (R u121 Z3029 121) 124),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3990,(R u1 Z15 1),(R u1 Z15 1)⟩,Z996,(R u37 Z1908 37),(R u128 Z3186 128)⟩,⟨⟨Z183,Z4090,Z183,Z183⟩,(R u56 Z1189 56),(R u42 Z2234 42),Z3508⟩,⟨(R Z509 u106 106),(R u124 Z1440 124),Z2606,Z3718⟩,⟨Z810,Z1712,(R u56 Z2816 56),Z3901⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4014 u62 62),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1044 21),(R Z1983 u47 47),Z3252⟩,⟨⟨Z309,(R Z4125 u107 107),Z309,Z309⟩,(R u57 Z1242 57),Z2329,Z3564⟩,⟨(R u11 Z533 11),(R u32 Z1512 32),Z2647,Z3774⟩,⟨Z894,Z1770,(R (R u56 Z2881 56) u64 64),Z3924⟩⟩,⟨⟨⟨(R u11 (R u1 Z102 1) 11),Z4034,(R u11 (R u1 Z102 1) 11),(R u11 (R u1 Z102 1) 11)⟩,(R u21 Z1081 21),(R u56 Z2028 56),Z3328⟩,⟨⟨Z405,Z4147,Z405,Z405⟩,(R Z1311 u28 28),(R (R Z2456 u47 47) u64 64),Z3617⟩,⟨(R Z643 u5 5),(R u32 Z1558 32),(R u124 Z2682 124),Z3823⟩,⟨Z928,Z1831,(R u121 Z2939 121),Z3944⟩⟩,⟨⟨⟨Z160,Z4056,Z160,Z160⟩,(R u21 Z1143 21),(R u42 Z2132 42),Z3432⟩,⟨Z473,Z1378,Z2548,Z3660⟩,⟨Z719,Z1599,Z2753,Z3868⟩,⟨Z962,(R u37 Z1873 37),(R u128 (R u124 Z3085 124) 128),Z3965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3997 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1011 u28 28),(R u37 Z1915 37),(R Z3209 u122 122)⟩,⟨⟨Z187,(R Z4100 u62 62),Z187,Z187⟩,Z1194,(R u124 Z2266 124),Z3514⟩,⟨(R u11 Z516 11),(R u21 Z1462 21),(R Z2618 u59 59),Z3724⟩,⟨Z818,(R u42 Z1727 42),Z2832,Z3909⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4018,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1060 85),(R u101 Z1995 101),(R u128 (R u124 Z3302 124) 128)⟩,⟨⟨Z335,(R (R Z4131 u62 62) u107 107),Z335,Z335⟩,(R u121 Z1265 121),(R u42 Z2340 42),Z3572⟩,⟨(R (R Z591 u16 16) u28 28),Z1533,(R u56 Z2653 56),Z3782⟩,⟨Z899,Z1785,(R (R u56 Z2885 56) u64 64),(R Z3930 u107 107)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4040 u107 107),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1106 85),Z2033,Z3337⟩,⟨⟨(R u65 Z440 65),Z4153,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1328,(R (R Z2461 u16 16) u64 64),Z3632⟩,⟨Z650,(R u32 Z1562 32),Z2689,Z3828⟩,⟨Z934,Z1844,(R u121 Z2943 121),Z3949⟩⟩,⟨⟨⟨Z164,Z4060,Z164,Z164⟩,(R u85 Z1157 85),(R u42 (R Z2138 u41 41) 42),Z3437⟩,⟨(R u42 Z477 42),(R Z1391 u75 75),Z2562,Z3668⟩,⟨Z723,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2796,Z3880⟩,⟨Z970,(R u101 Z1889 101),(R u124 (R Z3102 u122 122) 124),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4001,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1017,(R u101 Z1938 101),(R (R (R Z3234 u47 47) u59 59) u64 64)⟩,⟨⟨Z284,Z4105,Z284,Z284⟩,(R u56 (R u32 Z1200 32) 56),(R (R Z2271 u106 106) u107 107),Z3521⟩,⟨(R u11 Z520 11),(R u85 Z1488 85),Z2636,Z3756⟩,⟨(R u21 (R u1 Z842 1) 21),Z1750,(R Z2856 u120 120),(R Z3916 u62 62)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4024 u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1068 85),(R u101 Z2000 101),Z3319⟩,⟨⟨(R Z378 u16 16),Z4135,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u121 Z1277 121),Z2359,Z3578⟩,⟨Z609,Z1545,(R u56 Z2660 56),Z3787⟩,⟨Z906,Z1801,(R u57 Z2923 57),Z3934⟩⟩,⟨⟨⟨Z141,Z4044,Z141,Z141⟩,(R u85 Z1111 85),Z2048,Z3357⟩,⟨⟨(R Z455 u75 75),Z4161,(R Z455 u75 75),(R Z455 u75 75)⟩,(R Z1338 u122 122),(R u128 Z2481 128),Z3644⟩,⟨(R Z669 u69 69),Z1572,(R u37 (R u21 Z2710 21) 37),Z3832⟩,⟨Z944,Z1853,(R u57 Z2955 57),Z3954⟩⟩,⟨⟨⟨Z175,Z4080,Z175,Z175⟩,(R u85 Z1167 85),(R u42 Z2143 42),Z3458⟩,⟨Z486,Z1423,Z2567,Z3696⟩,⟨(R Z771 u75 75),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R Z2802 u120 120),Z3884⟩,⟨Z981,(R u101 Z1894 101),(R u57 Z3124 57),Z3980⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3985,(R u1 Z5 1),(R u1 Z5 1)⟩,Z989,(R u101 (R Z1904 u69 69) 101),(R u121 Z3143 121)⟩,⟨⟨Z180,Z4087,Z180,Z180⟩,Z1182,(R u42 Z2227 42),Z3501⟩,⟨Z499,Z1434,Z2594,Z3713⟩,⟨Z804,(R u101 (R u65 Z1698 65) 101),(R u56 Z2813 56),Z3897⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4006,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1039,(R u37 Z1961 37),(R u128 Z3242 128)⟩,⟨⟨(R Z296 u69 69),(R Z4112 u62 62),(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R Z1230 u96 96) u120 120),(R u101 Z2317 101),Z3543⟩,⟨(R u11 Z530 11),(R u32 Z1501 32),Z2644,Z3762⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1762 u106 106),(R u56 Z2869 56),Z3921⟩⟩,⟨⟨⟨Z88,Z4029,Z88,Z88⟩,(R u21 Z1077 21),Z2022,Z3325⟩,⟨⟨Z402,Z4142,Z402,Z402⟩,Z1305,Z2417,Z3614⟩,⟨(R Z616 u75 75),(R u32 Z1554 32),Z2676,Z3810⟩,⟨Z924,Z1821,(R u121 Z2936 121),Z3941⟩⟩,⟨⟨⟨Z156,Z4052,Z156,Z156⟩,(R u21 Z1133 21),(R u121 Z2109 121),Z3427⟩,⟨(R u42 Z469 42),(R (R Z1363 u28 28) u59 59),(R u121 Z2516 121),Z3654⟩,⟨Z698,Z1596,(R u101 (R u85 Z2742 85) 101),Z3854⟩,⟨Z957,Z1868,(R u121 Z3038 121),Z3961⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3991,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1001,(R u37 Z1910 37),(R u128 Z3187 128)⟩,⟨⟨Z184,Z4092,Z184,Z184⟩,(R u32 Z1190 32),(R u42 Z2236 42),Z3509⟩,⟨(R Z510 u106 106),(R Z1441 u96 96),Z2613,Z3719⟩,⟨Z812,(R u42 Z1723 42),Z2823,Z3902⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4015,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1046 21),(R u101 Z1985 101),Z3263⟩,⟨⟨Z331,(R Z4126 u107 107),Z331,Z331⟩,(R u57 Z1245 57),(R u42 Z2330 42),Z3568⟩,⟨(R u11 Z538 11),(R u32 Z1514 32),(R u56 Z2648 56),Z3775⟩,⟨Z896,Z1773,(R u56 Z2882 56),Z3926⟩⟩,⟨⟨⟨(R u11 (R u1 Z103 1) 11),Z4036,(R u11 (R u1 Z103 1) 11),(R u11 (R u1 Z103 1) 11)⟩,(R u21 Z1085 21),Z2029,Z3331⟩,⟨⟨Z406,Z4148,Z406,Z406⟩,(R Z1312 u28 28),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3618⟩,⟨Z645,(R u32 Z1559 32),Z2683,Z3825⟩,⟨Z929,Z1839,(R u121 Z2940 121),Z3945⟩⟩,⟨⟨⟨Z161,Z4057,Z161,Z161⟩,(R u21 Z1144 21),(R u42 Z2133 42),Z3433⟩,⟨(R u42 Z474 42),(R Z1388 u75 75),Z2551,Z3663⟩,⟨Z720,(R Z1601 u96 96),(R u56 Z2765 56),Z3869⟩,⟨Z967,(R u37 Z1875 37),(R u128 (R u124 Z3095 124) 128),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3998 u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1013 u28 28),(R u101 Z1932 101),Z3211⟩,⟨⟨Z190,Z4101,Z190,Z190⟩,(R u56 Z1195 56),Z2267,Z3515⟩,⟨(R u11 Z517 11),(R u85 Z1475 85),(R Z2619 u59 59),Z3737⟩,⟨Z821,(R u42 Z1729 42),Z2849,Z3910⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4020,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1062 85),(R u101 Z1996 101),(R u128 (R (R Z3314 u96 96) u120 120) 128)⟩,⟨⟨Z343,(R Z4132 u107 107),Z343,Z343⟩,(R u121 Z1268 121),(R u42 Z2342 42),Z3574⟩,⟨Z604,Z1536,(R u56 Z2654 56),Z3783⟩,⟨Z901,Z1787,(R u57 Z2915 57),Z3931⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4041,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1107 85),Z2042,Z3339⟩,⟨⟨(R u65 Z441 65),(R Z4158 u62 62),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1331,(R u128 Z2464 128),Z3635⟩,⟨Z651,(R u32 Z1563 32),(R u124 Z2693 124),Z3829⟩,⟨Z936,Z1846,(R u121 Z2944 121),(R Z3951 u107 107)⟩⟩,⟨⟨⟨Z172,(R Z4063 u62 62),Z172,Z172⟩,(R u85 Z1158 85),(R u42 (R Z2139 u41 41) 42),Z3439⟩,⟨(R u42 Z478 42),(R Z1392 u75 75),Z2563,Z3670⟩,⟨Z724,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z2797,Z3881⟩,⟨Z971,(R u101 Z1890 101),Z3105,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4002,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1018,(R u101 Z1941 101),(R (R (R Z3236 u47 47) u59 59) u64 64)⟩,⟨⟨Z285,Z4106,Z285,Z285⟩,(R u56 Z1201 56),Z2276,Z3522⟩,⟨(R u11 Z521 11),(R u85 Z1490 85),Z2639,Z3758⟩,⟨(R u21 (R u1 Z847 1) 21),Z1754,(R u56 Z2862 56),Z3917⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4025,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1069 85),Z2011,Z3320⟩,⟨⟨(R Z379 u16 16),Z4136,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1282,Z2365,Z3579⟩,⟨(R Z612 u75 75),Z1546,Z2663,Z3789⟩,⟨Z920,Z1810,(R u57 Z2925 57),Z3935⟩⟩,⟨⟨⟨Z149,Z4045,Z149,Z149⟩,(R u85 Z1112 85),Z2050,Z3359⟩,⟨⟨Z459,(R Z4167 u62 62),Z459,Z459⟩,(R Z1339 u122 122),Z2483,Z3645⟩,⟨(R Z670 u69 69),Z1579,(R u37 (R u21 Z2716 21) 37),Z3833⟩,⟨Z945,Z1859,(R u57 (R u42 Z2956 42) 57),Z3955⟩⟩,⟨⟨⟨Z176,(R Z4083 u107 107),Z176,Z176⟩,(R u85 Z1168 85),(R (R (R Z2191 u41 41) u47 47) u59 59),Z3460⟩,⟨Z488,(R u124 Z1424 124),(R Z2588 u122 122),Z3707⟩,⟨(R Z772 u75 75),(R u37 (R u1 Z1666 1) 37),(R Z2803 u120 120),Z3885⟩,⟨Z982,(R u101 Z1895 101),(R Z3129 u62 62),Z3981⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3986,(R u1 Z6 1),(R u1 Z6 1)⟩,Z992,Z1905,(R u121 Z3144 121)⟩,⟨⟨Z181,Z4088,Z181,Z181⟩,(R u32 Z1187 32),Z2228,Z3505⟩,⟨Z502,(R u124 Z1435 124),Z2600,Z3715⟩,⟨Z805,(R u101 (R u65 Z1703 65) 101),(R u56 Z2814 56),Z3898⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4008,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1040,(R u37 Z1970 37),(R u128 Z3245 128)⟩,⟨⟨(R Z298 u69 69),Z4113,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1235,(R u101 Z2320 101),Z3559⟩,⟨(R u11 Z531 11),(R u32 Z1503 32),Z2645,Z3763⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1763 u106 106),(R u56 Z2878 56),Z3922⟩⟩,⟨⟨⟨(R u11 (R u1 Z90 1) 11),(R Z4032 u62 62),(R u11 (R u1 Z90 1) 11),(R u11 (R u1 Z90 1) 11)⟩,(R u21 Z1078 21),(R u56 Z2023 56),Z3326⟩,⟨⟨Z403,Z4143,Z403,Z403⟩,(R Z1309 u28 28),(R Z2429 u107 107),Z3615⟩,⟨Z617,(R u32 Z1556 32),Z2677,Z3816⟩,⟨Z925,Z1822,(R u121 Z2937 121),Z3942⟩⟩,⟨⟨⟨Z157,Z4053,Z157,Z157⟩,(R u21 Z1140 21),(R (R Z2112 u106 106) u107 107),Z3428⟩,⟨Z471,Z1369,Z2537,Z3656⟩,⟨Z708,Z1597,(R u101 (R u85 Z2745 85) 101),Z3861⟩,⟨Z959,Z1869,(R u121 Z3040 121),Z3963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3993,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1008,(R u37 Z1911 37),(R u128 Z3198 128)⟩,⟨⟨Z185,Z4094,Z185,Z185⟩,(R u56 (R u32 Z1191 32) 56),(R u42 Z2238 42),Z3510⟩,⟨(R u11 Z513 11),(R u21 Z1449 21),(R Z2615 u59 59),Z3721⟩,⟨Z814,Z1724,Z2824,Z3906⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4016,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1057 21),(R u101 Z1987 101),(R u128 (R u124 Z3291 124) 128)⟩,⟨⟨Z333,(R Z4127 u107 107),Z333,Z333⟩,(R u57 Z1248 57),Z2333,Z3569⟩,⟨Z565,(R Z1525 u62 62),Z2650,Z3776⟩,⟨Z897,Z1774,(R (R u56 Z2883 56) u64 64),Z3927⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4037,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1103 85),(R u56 Z2030 56),Z3333⟩,⟨⟨(R u11 (R u1 Z408 1) 11),Z4149,(R u11 (R u1 Z408 1) 11),(R u11 (R u1 Z408 1) 11)⟩,(R Z1314 u28 28),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3619⟩,⟨Z647,(R u32 Z1560 32),(R u124 Z2687 124),Z3826⟩,⟨Z930,Z1842,(R u121 Z2941 121),Z3947⟩⟩,⟨⟨⟨Z162,Z4058,Z162,Z162⟩,Z1154,(R u42 Z2135 42),Z3434⟩,⟨(R u42 Z475 42),Z1389,Z2557,Z3665⟩,⟨Z721,(R Z1603 u96 96),(R u56 Z2766 56),Z3872⟩,⟨Z968,(R u37 Z1879 37),(R u128 (R u124 Z3096 124) 128),(R Z3971 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3999,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1014 u28 28),(R u101 Z1934 101),(R (R (R Z3232 u47 47) u59 59) u64 64)⟩,⟨⟨Z258,Z4102,Z258,Z258⟩,(R u56 (R u32 Z1197 32) 56),(R u124 Z2268 124),Z3517⟩,⟨(R u11 Z518 11),(R u85 Z1481 85),(R Z2620 u59 59),Z3746⟩,⟨Z830,(R u42 Z1732 42),Z2850,Z3911⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4021,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1064 85),(R u101 Z1997 101),Z3317⟩,⟨⟨(R Z349 u69 69),Z4133,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u121 Z1271 121),(R u42 Z2347 42),Z3575⟩,⟨Z605,Z1543,Z2657,Z3784⟩,⟨Z902,Z1788,(R u57 Z2916 57),Z3932⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4042,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1108 85),Z2044,Z3341⟩,⟨⟨(R u65 Z449 65),(R Z4159 u62 62),(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1336 u122 122),(R u128 Z2469 128),Z3639⟩,⟨Z656,Z1566,(R Z2696 u120 120),Z3830⟩,⟨Z941,Z1848,(R (R u121 Z2945 121) u122 122),Z3952⟩⟩,⟨⟨⟨Z173,Z4064,Z173,Z173⟩,(R u85 Z1159 85),(R u42 (R Z2140 u41 41) 42),Z3445⟩,⟨(R u42 Z479 42),(R Z1393 u75 75),Z2565,Z3680⟩,⟨(R u11 Z741 11),(R (R u32 (R Z1630 u16 16) 32) u64 64),Z2798,Z3882⟩,⟨Z972,(R u101 Z1891 101),(R u57 Z3117 57),Z3976⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4003,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1020,Z1957,(R (R Z3237 u47 47) u59 59)⟩,⟨⟨Z287,Z4107,Z287,Z287⟩,(R u56 (R u32 Z1202 32) 56),(R u37 Z2284 37),Z3524⟩,⟨(R u11 Z522 11),(R u85 Z1493 85),Z2641,Z3759⟩,⟨(R u21 (R u1 Z849 1) 21),Z1757,(R u56 Z2863 56),Z3918⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4026,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1073 85),Z2016,Z3321⟩,⟨⟨Z386,(R Z4139 u62 62),Z386,Z386⟩,Z1288,Z2370,Z3602⟩,⟨(R Z613 u75 75),(R Z1548 u96 96),(R u56 Z2666 56),Z3791⟩,⟨Z921,(R Z1813 u107 107),(R u57 Z2927 57),(R Z3938 u62 62)⟩⟩,⟨⟨⟨Z150,(R Z4048 u62 62),Z150,Z150⟩,Z1129,Z2055,Z3397⟩,⟨(R u42 Z463 42),(R Z1340 u122 122),Z2488,Z3651⟩,⟨Z671,Z1591,(R u37 (R u21 Z2719 21) 37),Z3835⟩,⟨Z946,Z1865,(R u124 (R u121 Z3026 121) 124),Z3956⟩⟩,⟨⟨⟨Z177,(R Z4084 u107 107),Z177,Z177⟩,(R u85 Z1169 85),Z2223,Z3488⟩,⟨Z491,Z1428,(R Z2589 u122 122),Z3708⟩,⟨(R Z773 u75 75),(R u37 (R u1 Z1672 1) 37),Z2806,Z3886⟩,⟨Z983,(R u101 Z1896 101),(R u121 Z3132 121),Z3982⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3989,(R u1 Z10 1),(R u1 Z10 1)⟩,Z995,(R u37 Z1907 37),Z3155⟩,⟨⟨Z182,Z4089,Z182,Z182⟩,Z1188,Z2230,Z3506⟩,⟨(R Z507 u106 106),(R u124 Z1436 124),Z2604,Z3716⟩,⟨Z808,(R u101 (R u65 Z1704 65) 101),(R u56 Z2815 56),Z3900⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4013 u62 62),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1041,(R u37 Z1971 37),(R u128 Z3246 128)⟩,⟨⟨Z300,(R Z4124 u107 107),Z300,Z300⟩,(R u57 Z1239 57),Z2325,Z3563⟩,⟨(R u11 Z532 11),(R u32 Z1511 32),Z2646,Z3764⟩,⟨Z883,Z1765,(R (R u56 Z2880 56) u64 64),Z3923⟩⟩,⟨⟨⟨(R u11 (R u1 Z99 1) 11),Z4033,(R u11 (R u1 Z99 1) 11),(R u11 (R u1 Z99 1) 11)⟩,(R u21 Z1080 21),(R u56 Z2025 56),Z3327⟩,⟨⟨Z404,(R Z4146 u62 62),Z404,Z404⟩,(R Z1310 u28 28),Z2435,Z3616⟩,⟨(R Z639 u5 5),(R u32 Z1557 32),(R u124 Z2681 124),Z3817⟩,⟨Z927,Z1825,(R u121 Z2938 121),Z3943⟩⟩,⟨⟨⟨Z158,(R Z4055 u107 107),Z158,Z158⟩,(R u21 Z1142 21),(R u42 Z2130 42),Z3430⟩,⟨(R u42 Z472 42),Z1372,Z2541,Z3658⟩,⟨Z718,Z1598,(R u101 (R u85 Z2746 85) 101),Z3866⟩,⟨Z960,Z1870,(R u128 (R u124 Z3084 124) 128),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3994,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1010 u28 28),(R u37 Z1913 37),(R u128 Z3199 128)⟩,⟨⟨Z186,(R Z4099 u62 62),Z186,Z186⟩,(R u32 Z1193 32),Z2241,Z3512⟩,⟨(R u11 Z515 11),(R u21 Z1456 21),(R Z2616 u59 59),Z3722⟩,⟨Z816,(R u42 Z1726 42),Z2826,(R Z3908 u107 107)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4017,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1988 101),(R u128 (R u124 Z3296 124) 128)⟩,⟨⟨Z334,(R Z4128 u107 107),Z334,Z334⟩,Z1256,(R u42 Z2336 42),Z3570⟩,⟨(R u11 Z567 11),Z1532,Z2651,Z3780⟩,⟨Z898,Z1782,(R (R u56 Z2884 56) u64 64),Z3928⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4038,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1104 85),(R u56 Z2031 56),Z3335⟩,⟨⟨(R u65 Z437 65),(R Z4152 u62 62),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1325,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3620⟩,⟨Z648,(R u32 Z1561 32),(R u124 Z2688 124),Z3827⟩,⟨Z932,Z1843,(R u121 Z2942 121),Z3948⟩⟩,⟨⟨⟨Z163,Z4059,Z163,Z163⟩,(R u85 Z1156 85),(R u42 Z2136 42),Z3436⟩,⟨Z476,(R Z1390 u75 75),Z2560,Z3666⟩,⟨Z722,(R u32 Z1608 32),(R Z2778 u62 62),Z3875⟩,⟨Z969,(R u37 (R Z1888 u5 5) 37),(R u128 (R u124 Z3097 124) 128),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4000,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1015 u28 28),(R u101 Z1937 101),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z262,(R Z4104 u107 107),Z262,Z262⟩,(R u32 Z1199 32),(R u124 Z2269 124),Z3519⟩,⟨(R u11 Z519 11),(R u85 Z1487 85),Z2630,Z3749⟩,⟨(R u21 (R u1 Z836 1) 21),Z1735,Z2851,Z3912⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4022,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1066 85),(R u101 Z1998 101),Z3318⟩,⟨⟨(R Z352 u69 69),Z4134,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u121 Z1274 121),(R Z2353 u62 62),Z3577⟩,⟨Z606,Z1544,(R u56 Z2659 56),Z3786⟩,⟨Z903,Z1797,(R u57 Z2918 57),Z3933⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4043,(R Z139 u75 75),(R Z139 u75 75)⟩,(R u85 Z1109 85),Z2046,Z3351⟩,⟨⟨(R u65 Z450 65),Z4160,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1337 u122 122),(R u128 Z2475 128),Z3641⟩,⟨Z657,Z1571,Z2700,Z3831⟩,⟨Z943,Z1849,(R u57 (R u42 Z2954 42) 57),Z3953⟩⟩,⟨⟨⟨Z174,Z4079,Z174,Z174⟩,(R u85 Z1166 85),(R u42 (R Z2141 u41 41) 42),Z3449⟩,⟨Z480,Z1422,Z2566,Z3684⟩,⟨(R (R Z748 u16 16) u47 47),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2799,Z3883⟩,⟨Z980,(R u101 Z1892 101),(R u57 Z3118 57),(R Z3979 u62 62)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4004,Z35,Z35⟩,Z1036,Z1958,(R u128 Z3239 128)⟩,⟨⟨Z288,Z4108,Z288,Z288⟩,Z1214,(R (R Z2299 u41 41) u47 47),Z3525⟩,⟨(R u11 Z525 11),Z1496,Z2642,Z3760⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1759 u106 106),(R u56 Z2865 56),Z3919⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4027,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u56 Z2017 56),Z3322⟩,⟨⟨Z400,Z4140,Z400,Z400⟩,Z1293,Z2375,Z3608⟩,⟨(R Z614 u75 75),(R Z1550 u96 96),(R Z2671 u60 60),Z3792⟩,⟨Z922,(R Z1817 u107 107),(R (R u57 (R Z2929 u41 41) 57) u59 59),Z3939⟩⟩,⟨⟨⟨Z151,Z4049,Z151,Z151⟩,(R u21 Z1130 21),(R Z2058 u120 120),Z3412⟩,⟨Z465,Z1341,(R u57 Z2490 57),Z3652⟩,⟨Z678,Z1592,(R u37 (R u21 Z2720 21) 37),Z3837⟩,⟨Z954,Z1866,(R u124 (R u121 Z3027 121) 124),(R Z3959 u62 62)⟩⟩,⟨⟨⟨Z178,Z4085,Z178,Z178⟩,(R u85 Z1170 85),(R u42 Z2224 42),Z3495⟩,⟨Z496,(R u124 Z1429 124),(R Z2591 u122 122),Z3710⟩,⟨(R Z775 u75 75),(R u37 (R u1 Z1678 1) 37),(R u56 Z2811 56),Z3895⟩,⟨Z985,(R u101 Z1898 101),(R u121 Z3137 121),Z3983⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
