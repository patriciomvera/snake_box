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
private def s2566788 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15771877406) (lf 57349) (lf 57349)) (lf 1368103) (lf 44535120453641) (lf 7852564533)) (node (node (lf 110510650499205) (lf 13423370312) (lf 110510650499205) (lf 110510650499205)) (lf 15906250925) (lf 5436448841) (lf 3408153)) (node (lf 29138736029701) (lf 103916265447589) (lf 123710025097375) (lf 3260747)) (node (lf 981886983952621714) (lf 8523341883) (lf 15638241449) (lf 3441023))) (node (node (node (lf 1089541) (lf 15033172003) (lf 1089541) (lf 1089541)) (lf 127005338427527) (lf 8560262142083443753096) (lf 13946306040904549089338)) (node (node (lf 918828891648401540) (lf 123158724870216) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879702671) (lf 6241853461) (lf 3408169)) (node (lf 810733704834072708) (lf 105015777091735) (lf 106993846205060452603936802) (lf 3539287)) (node (lf 105014032031895) (lf 140200551833775) (lf 139104127590605) (lf 125353990062096))) (node (node (node (lf 1105927) (lf 109962437656616) (lf 1105927) (lf 1105927)) (lf 128104447402149) (lf 7315497029) (lf 210015244632126)) (node (node (lf 10035389090457605734408) (lf 15033262176) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 401453) (lf 53332287348809) (lf 3359031)) (node (lf 1261056275853246472) (lf 12416639129) (lf 13208364209916567371846) (lf 3539301)) (node (lf 123705863905425) (lf 1728707) (lf 140203773452463) (lf 123155503644696))) (node (node (node (lf 22541666164741) (lf 12080472116) (lf 22541666164741) (lf 22541666164741)) (lf 1532077) (lf 7449731143) (lf 3293443)) (node (node (lf 10403094675) (lf 17047576702) (lf 10403094675) (lf 10403094675)) (lf 12550840499) (lf 14967070931) (lf 3178821)) (node (lf 7969822190145161576584) (lf 4094124085) (lf 57731273498697) (lf 3457393)) (node (lf 55528894308389) (lf 1026932878448541828) (lf 958515) (lf 10469687324)))) (node (node (node (node (lf 286739) (lf 11275624488) (lf 286739) (lf 286739)) (lf 56628540153895) (lf 99135754527527676485877768) (lf 2023607)) (node (node (lf 92919001391241) (lf 15033983072) (lf 92919001391241) (lf 92919001391241)) (lf 15906349229) (lf 5436416017) (lf 3522841)) (node (lf 3557007381) (lf 846777897163571348) (lf 193520556802136) (lf 3457359)) (node (lf 88521223348365) (lf 4228243487) (lf 893035) (lf 83572547584016))) (node (node (node (lf 4630814725) (lf 15435874339) (lf 4630814725) (lf 4630814725)) (lf 8486322024707295297670) (lf 1679555) (lf 17114816731)) (node (node (lf 43432789811215) (lf 15772221512) (lf 43432789811215) (lf 43432789811215)) (lf 16040452263) (lf 1531287651155116052) (lf 3522857)) (node (lf 100615985504407) (lf 105015642742935) (lf 59930162274341) (lf 3375457)) (node (lf 8191210140627843104910) (lf 1144019321196232862) (lf 1067481769849749676) (lf 139647641436176))) (node (node (node (lf 4765048839) (lf 126455112319016) (lf 4765048839) (lf 4765048839)) (lf 128104447385737) (lf 14832771277) (lf 17114718431)) (node (node (lf 97317584773257) (lf 126459138850916) (lf 97317584773257) (lf 97317584773257)) (lf 401425) (lf 6510288921) (lf 3506487)) (node (lf 119307280507029) (lf 12416524441) (lf 13208364209366475784230) (lf 3457383)) (node (lf 303139) (lf 55530505183301) (lf 7449976881) (lf 15771828248))) (node (node (node (lf 40134926016521) (lf 12214362166) (lf 40134926016521) (lf 40134926016521)) (lf 1925295) (lf 14027448519) (lf 3449251)) (node (lf 12013723795) (lf 6863008549520194945170) (lf 1810525) (lf 3211591)) (node (lf 50029859676187) (lf 103916399665309) (lf 57731273269289) (lf 3359091)) (node (lf 99517413531813) (lf 47833655336967) (lf 1666398940121808946) (lf 10469859356)))) (node (node (node (node (lf 1335429) (lf 12215148598) (lf 1335429) (lf 1335429)) (lf 88858040197222780681601030) (lf 119311039013063) (lf 2023609)) (node (node (lf 7379382255801213173892) (lf 15436636262) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 4228243495) (lf 123709085573265) (lf 3326235)) (node (lf 99516071190675) (lf 1499191) (lf 15101321437) (lf 3473749)) (node (lf 8117414157133615939724) (lf 69823216705567) (lf 1941739) (lf 10939924496))) (node (node (node (lf 13221568645) (lf 2064419) (lf 13221568645) (lf 13221568645)) (lf 26940786647049) (lf 1794255) (lf 16980598973)) (node (node (lf 96217938927759) (lf 15301640278) (lf 96217938927759) (lf 96217938927759)) (lf 1450033) (lf 188022394642502) (lf 3309867)) (node (lf 711652314142883974) (lf 9076626847213796245654) (lf 107598678076773038304034852) (lf 3490145)) (node (lf 88521357631633) (lf 21475344432) (lf 7449927759) (lf 10939990040))) (node (node (node (lf 11208351879) (lf 100067638165556) (lf 11208351879) (lf 11208351879)) (lf 8560118009301034123400) (lf 13758931085) (lf 2089213)) (node (node (lf 7674638247921714299016) (lf 139653278580836) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 97318457409680) (lf 123709622395033) (lf 3350935)) (node (lf 119309428007063) (lf 12685107355) (lf 9076870068535266394310) (lf 3309933)) (node (lf 1351843) (lf 6778560517) (lf 1657385143260479568) (lf 10469269532))) (node (node (node (lf 84122371432583) (lf 123157516910646) (lf 84122371432583) (lf 84122371432583)) (lf 1417261) (lf 16040714439) (lf 3383707)) (node (lf 7748434236364146507923) (lf 33538661720085) (lf 6510321693) (lf 3375433)) (node (lf 87421711769747) (lf 139100905971885) (lf 7047028777) (lf 3187075)) (node (lf 125906229469349) (lf 98531217785703672605851654) (lf 2023603) (lf 92369580261406)))) (node (node (node (node (lf 1597575) (lf 13422362659) (lf 1597575) (lf 1597575)) (lf 100616656707719) (lf 7969930299079227113608) (lf 135255501242552)) (node (node (lf 95117487743109) (lf 2064579) (lf 95117487743109) (lf 95117487743109)) (lf 7449600047) (lf 1008921229322191048) (lf 3211559)) (node (lf 99516071190661) (lf 170428463505446) (lf 15101206689) (lf 3408215)) (node (lf 157234323775514) (lf 105015911309471) (lf 1941613) (lf 13087408144))) (node (node (node (lf 11074183301) (lf 98967321215016) (lf 11074183301) (lf 11074183301)) (lf 10920940888539839889416) (lf 1053962173398220994) (lf 2089087)) (node (node (lf 927837191354310790) (lf 2064470) (lf 927837191354310790) (lf 927837191354310790)) (lf 401455) (lf 1777753) (lf 3391797)) (node (lf 1261056275853246472) (lf 101717107974297) (lf 1044961022799544484) (lf 3375461)) (node (lf 123705863954577) (lf 581699) (lf 69826438291535) (lf 10201096216))) (node (node (node (lf 7305658333200028598407) (lf 12080300084) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 483363) (lf 1695823) (lf 3162371)) (node (node (lf 1204243) (lf 139653412798566) (lf 1204243) (lf 1204243)) (lf 3557187603) (lf 1794139) (lf 3473729)) (node (lf 6789122479188201341064) (lf 12550824091) (lf 9076870068535266164902) (lf 3342703)) (node (lf 1351717) (lf 125907840311429) (lf 1657385142991847472) (lf 100066027552796))) (node (node (node (lf 110511187370119) (lf 15772074038) (lf 110511187370119) (lf 110511187370119)) (lf 7315365933) (lf 1712209) (lf 3490065)) (node (lf 1946329107) (lf 11363716796102272647188) (lf 139103053766813) (lf 3490121)) (node (lf 120407060603027) (lf 1135011022429847708) (lf 15638257865) (lf 3416479)) (node (lf 125906229436549) (lf 927851487757353094) (lf 1859763) (lf 10603905054))))) (node (node (node (node (node (lf 155653) (lf 16912728094) (lf 155653) (lf 155653)) (lf 30239724216359) (lf 44535120437257) (lf 958517)) (node (node (lf 92919001325701) (lf 704579) (lf 92919001325701) (lf 92919001325701)) (lf 12684992677) (lf 6510223437) (lf 3424537)) (node (lf 1677893637) (lf 101716973625493) (lf 1144037465621479630) (lf 3293515)) (node (lf 1286173) (lf 4228309039) (lf 128108474212521) (lf 3473791))) (node (node (node (lf 1409359877) (lf 15033720928) (lf 1409359877) (lf 1409359877)) (lf 127005875298439) (lf 745549) (lf 17114833147)) (node (node (lf 918828892453707908) (lf 125357748158536) (lf 918828892453707908) (lf 918828892453707908)) (lf 16040468655) (lf 5973254165) (lf 3424553)) (node (lf 87421443301523) (lf 101717107859607) (lf 15504023779) (lf 3440987)) (node (lf 7010483411371519295630) (lf 140200551833759) (lf 139104127590573) (lf 126453501706256))) (node (node (node (lf 1006706695) (lf 11274993704) (lf 1006706695) (lf 1006706695)) (lf 128104984289447) (lf 7315628109) (lf 17114816751)) (node (node (lf 114908697059465) (lf 15772418144) (lf 114908697059465) (lf 114908697059465)) (lf 3288670225) (lf 53332287348761) (lf 3408183)) (node (lf 88520954929301) (lf 101716973658265) (lf 13208364209916567371814) (lf 3359079)) (node (lf 1008894837821505688) (lf 1859779) (lf 131407143362735) (lf 125354526933016))) (node (node (node (lf 40134925950981) (lf 15772057652) (lf 40134925950981) (lf 40134925950981)) (lf 1925293) (lf 5302181903) (lf 3326211)) (node (node (lf 12013707411) (lf 17047715966) (lf 12013707411) (lf 12013707411)) (lf 12148170899) (lf 14967070875) (lf 3227973)) (node (lf 7969822190145161560200) (lf 4094074925) (lf 57731273498665) (lf 3482023)) (node (lf 55528088969221) (lf 1630279) (lf 1007715) (lf 123155772080156)))) (node (node (node (node (lf 9518817198302440767492) (lf 12080021539) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56627600613383) (lf 99135754527527676485861384) (lf 17114783975)) (node (node (lf 110511187435657) (lf 15301640259) (lf 110511187435657) (lf 110511187435657)) (lf 15906218125) (lf 6510223377) (lf 3162395)) (node (lf 3556941829) (lf 828761849185206420) (lf 193520556802128) (lf 3375445)) (node (lf 6936696433977169445004) (lf 8523341871) (lf 909419) (lf 85771570872336))) (node (node (node (lf 9463472261) (lf 15436374118) (lf 9463472261) (lf 9463472261)) (lf 1384489) (lf 1794253) (lf 17114816699)) (node (node (lf 9961593105863934074886) (lf 16913072200) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12819226767) (lf 1531287650886516756) (lf 3162411)) (node (lf 100615582834823) (lf 7010591510958326464662) (lf 107598678076773038304280644) (lf 3408225)) (node (lf 8191210140627843072142) (lf 175926021685296) (lf 1135037413930401964) (lf 85772107743256))) (node (node (node (lf 10134560903) (lf 15771959336) (lf 10134560903) (lf 10134560903)) (lf 6789194545579406164104) (lf 15906513101) (lf 17114718399)) (node (node (lf 114910844690577) (lf 15301697636) (lf 114910844690577) (lf 114910844690577)) (lf 97318524493969) (lf 5973286937) (lf 3522871)) (node (lf 119307817394327) (lf 4228358203) (lf 128108608413863) (lf 3506535)) (node (lf 319523) (lf 6778593349) (lf 7449944145) (lf 16912678936))) (node (node (node (lf 40134926082057) (lf 13087719478) (lf 40134926082057) (lf 40134926082057)) (lf 1532067) (lf 16040730831) (lf 3482023)) (node (lf 14161207443) (lf 1482805) (lf 6510321755) (lf 3227975)) (node (lf 10404224882845128286226) (lf 139100906021045) (lf 7047258185) (lf 3391859)) (node (lf 95119098552453) (lf 56630687948871) (lf 2056439) (lf 16912711708)))) (node (node (node (node (lf 1597573) (lf 548899) (lf 1597573) (lf 1597573)) (lf 88859811120685952352403462) (lf 119310502125705) (lf 1908953)) (node (node (lf 7379454313395251101828) (lf 1925187) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3154436111) (lf 123709085556937) (lf 3359007)) (node (lf 99516339626131) (lf 1396149973036711974) (lf 15101321425) (lf 3490133)) (node (lf 8117414155484147122316) (lf 69823216672815) (lf 1958123) (lf 92368640737296))) (node (node (node (lf 10000375941) (lf 2064547) (lf 10000375941) (lf 10000375941)) (lf 57727649128457) (lf 1925327) (lf 16980484317)) (node (node (lf 113810124972175) (lf 15435874390) (lf 113810124972175) (lf 113810124972175)) (lf 3288719401) (lf 22951952471) (lf 3326251)) (node (lf 819738705199775878) (lf 9076653869361651826838) (lf 128108474179749) (lf 3514795)) (node (lf 123705863954589) (lf 21475328048) (lf 7449927727) (lf 92369177608216))) (node (node (node (lf 11208417415) (lf 12080144436) (lf 11208417415) (lf 11208417415)) (lf 8560118009301034107016) (lf 15906611405) (lf 2089185)) (node (node (lf 7674638256168252850316) (lf 15435915366) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1466419) (lf 15101272217) (lf 3375425)) (node (lf 119307817394325) (lf 16845873339) (lf 9076870068535266394278) (lf 3342701)) (node (lf 1368227) (lf 97926681079912863791333380) (lf 1657385143260479536) (lf 10940022812))) (node (node (node (lf 92918464454791) (lf 125356540198966) (lf 92918464454791) (lf 92918464454791)) (lf 3288703013) (lf 13893165199) (lf 3178761)) (node (lf 1220629) (lf 11363464594523139899412) (lf 6241755165) (lf 3408201)) (node (lf 102815008792731) (lf 139100905971869) (lf 15638257893) (lf 3219847)) (node (lf 125905424130181) (lf 127007486189767) (lf 2056419) (lf 98966650126366)))) (node (node (node (node (lf 1335443) (lf 13423108168) (lf 1335443) (lf 1335443)) (lf 127005875314855) (lf 8560226109437932765320) (lf 2056315)) (node (node (lf 95118293082253) (lf 17046683715) (lf 95118293082253) (lf 95118293082253)) (lf 7449468943) (lf 1008921229322190992) (lf 3227943)) (node (lf 99516339626117) (lf 1396149973036711974) (lf 8302034753247350751392) (lf 3424599)) (node (lf 157234323775502) (lf 140200551866551) (lf 7315693645) (lf 109960827043856))) (node (node (node (lf 13221666949) (lf 100066832859176) (lf 13221666949) (lf 13221666949)) (lf 10920940892388331929608) (lf 6241787981) (lf 210015244730478)) (node (node (lf 44531361898505) (lf 17046683734) (lf 44531361898505) (lf 44531361898505)) (lf 3288703017) (lf 6510288983) (lf 3473717)) (node (lf 153937533673492) (lf 12416639157) (lf 1062975421309026468) (lf 3391845)) (node (lf 88521223381137) (lf 811075) (lf 69826438291503) (lf 13087473688))) (node (node (node (lf 1122313) (lf 123157382692916) (lf 1122313) (lf 1122313)) (lf 10994736881380318609442) (lf 5436465223) (lf 3187075)) (node (node (lf 1812111379) (lf 2064491) (lf 1812111379) (lf 1812111379)) (lf 3959873587) (lf 8255152219) (lf 3506497)) (node (lf 7969714099905612644488) (lf 16845856923) (lf 9076870067985174806694) (lf 3375473)) (node (lf 29140078370853) (lf 1026932878649893058) (lf 1657384043480219696) (lf 10469531676))) (node (node (node (lf 110512261111943) (lf 16912924726) (lf 110512261111943) (lf 110512261111943)) (lf 90673421238059478307602444) (lf 53331750412361) (lf 3391763)) (node (lf 3556941843) (lf 11363716799950764670996) (lf 139103053652125) (lf 3539273)) (node (lf 102815008776339) (lf 1564735) (lf 15638257833) (lf 3359103)) (node (lf 6641602578041397330052) (lf 1035941177349128326) (lf 1728691) (lf 123155906297886))))) (node (node (node (node (node (lf 286725) (lf 139648580960286) (lf 286725) (lf 286725)) (lf 56628003282983) (lf 99135754527527676485877828) (lf 2089207)) (node (node (lf 110511187370117) (lf 1597526) (lf 110511187370117) (lf 110511187370117)) (lf 11611185293) (lf 6510223433) (lf 3473689)) (node (lf 3556974613) (lf 103915996881045) (lf 1843297) (lf 3342667)) (node (lf 51129237069845) (lf 4228309023) (lf 15638012073) (lf 3506559))) (node (node (node (lf 4630585349) (lf 15301640227) (lf 4630585349) (lf 4630585349)) (lf 6715398561535624495238) (lf 12175328519692063703106) (lf 16980599003)) (node (node (lf 17043571204103) (lf 126457259802696) (lf 17043571204103) (lf 17043571204103)) (lf 12819226791) (lf 6241689621) (lf 3457321)) (node (lf 100615582834835) (lf 105015642841255) (lf 8634112179769926238370) (lf 3277149)) (node (lf 8191075032088930599054) (lf 140200551768223) (lf 130307497500845) (lf 9664552976))) (node (node (node (lf 2617319431) (lf 123156577386536) (lf 2617319431) (lf 2617319431)) (lf 128104984289445) (lf 7315496973) (lf 17114816703)) (node (node (lf 97316510998665) (lf 16913268832) (lf 97316510998665) (lf 97316510998665)) (lf 401449) (lf 48934106505241) (lf 3424567)) (node (lf 84122774184073) (lf 12416622761) (lf 13208337187768711561254) (lf 3408231)) (node (lf 1008894837821505680) (lf 1613893) (lf 1144045712696787118) (lf 126454038577176))) (node (node (node (lf 22541666230281) (lf 16912908340) (lf 22541666230281) (lf 22541666230281)) (lf 1433763) (lf 7449731087) (lf 3350935)) (node (lf 14161191059) (lf 12550856883) (lf 14698569883) (lf 3293509)) (node (lf 17044376608787) (lf 4094074909) (lf 7047274569) (lf 3506545)) (node (lf 55528894341157) (lf 47834058006599) (lf 1007667) (lf 125354795368476)))) (node (node (node (node (lf 1106053) (lf 12080930868) (lf 1106053) (lf 1106053)) (lf 56628540203047) (lf 114912455614661) (lf 17114783927)) (node (node (lf 110512261177481) (lf 15302418532) (lf 110512261177481) (lf 110512261177481)) (lf 1433647) (lf 123709085573321) (lf 3244315)) (node (lf 83417800140907063963435012) (lf 846776247694688404) (lf 193520556769360) (lf 3391829)) (node (lf 8117288054694580748428) (lf 8523341855) (lf 876643) (lf 86871082516496))) (node (node (node (lf 10000343173) (lf 876579) (lf 10000343173) (lf 10000343173)) (lf 22542605918217) (lf 1925325) (lf 16980599021)) (node (node (lf 87420906365063) (lf 139651399532616) (lf 87420906365063) (lf 87420906365063)) (lf 16040583343) (lf 12544308438262711091220) (lf 3195179)) (node (lf 100615985488019) (lf 9076653869361651925158) (lf 107598678076773038304280612) (lf 3440993)) (node (lf 8191210140077751713934) (lf 21475344444) (lf 1957999) (lf 86871619387416))) (node (node (node (lf 11208302727) (lf 16912810024) (lf 11208302727) (lf 11208302727)) (lf 8560118009301034123428) (lf 14027432077) (lf 140204578824383)) (node (node (lf 6493974569610265067656) (lf 15772450916) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 97318390276241) (lf 53332287234073) (lf 3211583)) (node (lf 101715094462601) (lf 8254890043) (lf 127008828350631) (lf 3539303)) (node (lf 417827) (lf 4899512325) (lf 7449747505) (lf 139648178307096))) (node (node (node (lf 79791760533807327459983364) (lf 109963377180726) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1925307) (lf 14027448463) (lf 3514795)) (node (lf 12013756563) (lf 33538661834773) (lf 6241869853) (lf 3293511)) (node (lf 10404369013426501156891) (lf 139100906021021) (lf 7047258153) (lf 3252619)) (node (lf 125905692598437) (lf 56630687883271) (lf 2023651) (lf 139648446742556)))) (node (node (node (node (lf 1204359) (lf 1597475) (lf 1204359) (lf 1204359)) (lf 100617059377319) (lf 119310502109321) (lf 1908921)) (node (node (lf 24740957921293) (lf 1925315) (lf 24740957921293) (lf 24740957921293)) (lf 7449468967) (lf 114912724066449) (lf 3440927)) (node (lf 86321931657349) (lf 170428463505458) (lf 15101305041) (lf 3539285)) (node (lf 8117414157133615890572) (lf 69823216672799) (lf 1925347) (lf 98965710602256))) (node (node (node (lf 11074117765) (lf 17046683683) (lf 11074117765) (lf 11074117765)) (lf 10920688686960707141640) (lf 1794243) (lf 16980484285)) (node (node (lf 96217938911367) (lf 876630) (lf 96217938911367) (lf 96217938911367)) (lf 26941189333009) (lf 188022394642502) (lf 3457325)) (node (lf 819742003734659206) (lf 9076653868811560468630) (lf 1062977070778040516) (lf 3539297)) (node (lf 88521357598865) (lf 1597507) (lf 8523735119) (lf 98966247473176))) (node (node (node (lf 13355901063) (lf 13087703092) (lf 13355901063) (lf 13355901063)) (lf 385069) (lf 15906480269) (lf 2072801)) (node (node (lf 7674638256168252850312) (lf 15772467302) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3691421747) (lf 14564270233) (lf 3408193)) (node (lf 119307280490633) (lf 12819325083) (lf 8781695141208057757862) (lf 3285391)) (node (lf 1466531) (lf 125907840344261) (lf 13577299093589848621104) (lf 92369446043676))) (node (node (node (lf 110510650499207) (lf 126456051843126) (lf 110510650499207) (lf 110510650499207)) (lf 7315267629) (lf 16040845519) (lf 3326217)) (node (lf 29138736029715) (lf 11363716799950764785700) (lf 12839366271999406604316) (lf 3424585)) (node (lf 120407194837147) (lf 139100905906333) (lf 128108608659657) (lf 3244411)) (node (lf 125906229502117) (lf 127007083520135) (lf 2056403) (lf 100066161770526)))) (node (node (node (node (lf 1597587) (lf 704547) (lf 1597587) (lf 1597587)) (lf 127004935774343) (lf 8560262138234951729288) (lf 8523833435)) (node (node (lf 112710479126669) (lf 17047249022) (lf 112710479126669) (lf 112710479126669)) (lf 11879702695) (lf 14698569875) (lf 3309863)) (node (lf 702645114753925252) (lf 101717107957927) (lf 1859683) (lf 3473751)) (node (lf 105014166282391) (lf 140200551866527) (lf 7315693613) (lf 9664380944))) (node (node (node (lf 13221798021) (lf 11274838056) (lf 13221798021) (lf 13221798021)) (lf 10920940892388331913224) (lf 7315529805) (lf 1720444884832075838)) (node (node (lf 44533509398543) (lf 125359358771296) (lf 44533509398543) (lf 44533509398543)) (lf 26941055115281) (lf 5973401673) (lf 3506485)) (node (lf 1261056275853246472) (lf 101717107875993) (lf 1062977070777794724) (lf 3457381)) (node (lf 123705863938201) (lf 1614019) (lf 110621361574202983892762670) (lf 109961363914776))) (node (node (node (lf 22541666164743) (lf 125356405981236) (lf 22541666164743) (lf 22541666164743)) (lf 1433773) (lf 7449747535) (lf 3227907)) (node (node (lf 1234013787435204627) (lf 2064619) (lf 1234013787435204627) (lf 1234013787435204627)) (lf 3691405331) (lf 6241869851) (lf 3522881)) (node (lf 7969822190145161576596) (lf 9224227824150620029082) (lf 1908841) (lf 3408241)) (node (lf 55528357437477) (lf 918844288368394372) (lf 1007733) (lf 13087506460))) (node (node (node (lf 84122371432581) (lf 139650191573046) (lf 84122371432581) (lf 84122371432581)) (lf 11879686309) (lf 5436465225) (lf 3178773)) (node (lf 29139004497941) (lf 103915996995749) (lf 1135030266232520908) (lf 3195211)) (node (lf 120407194820755) (lf 4228341815) (lf 128108608430249) (lf 3383707)) (node (lf 8412490009117514285188) (lf 1646665) (lf 1126035161941164210) (lf 125354929586206))))) (node (node (node (node (node (lf 286727) (lf 11274616867) (lf 286727) (lf 286727)) (lf 30239321546759) (lf 99135754527523827993837576) (lf 2023655)) (node (node (lf 110512261111941) (lf 15033172035) (lf 110512261111941) (lf 110512261111941)) (lf 15906218149) (lf 53331750363153) (lf 3490073)) (node (lf 1946329093) (lf 846777897163571364) (lf 1585320401323098192) (lf 3359055)) (node (lf 51131384569883) (lf 8523341879) (lf 1049465172316979368) (lf 3539327))) (node (node (node (lf 2483200005) (lf 15302156388) (lf 2483200005) (lf 2483200005)) (lf 8486285992611741450374) (lf 1695949) (lf 16980598971)) (node (node (lf 25840603766799) (lf 13422649416) (lf 25840603766799) (lf 25840603766799)) (lf 11745419407) (lf 1531287651155116100) (lf 3506473)) (node (lf 87421443301511) (lf 100617327796375) (lf 1876069) (lf 3318163)) (node (lf 8191210140627843104918) (lf 1144019321196298414) (lf 139104127393965) (lf 16912613392))) (node (node (node (lf 4764803079) (lf 125355600674856) (lf 4764803079) (lf 4764803079)) (lf 101716168319113) (lf 14027432133) (lf 17114783983)) (node (node (lf 114910844559501) (lf 139653010145376) (lf 114910844559501) (lf 114910844559501)) (lf 3288670225) (lf 6510288969) (lf 3473719)) (node (lf 101715094462613) (lf 12416622745) (lf 13208364209916567142438) (lf 3424615)) (node (lf 1335331) (lf 5167980613) (lf 7449976913) (lf 10201423896))) (node (node (node (lf 40133852274697) (lf 139650057355316) (lf 40133852274697) (lf 40133852274697)) (lf 1532079) (lf 12322920481182758518798) (lf 3416479)) (node (lf 10403111059) (lf 12282388627) (lf 9224371956933029675162) (lf 3342661)) (node (lf 32437673631771) (lf 4094009373) (lf 7047274537) (lf 3539313)) (node (lf 55528894275589) (lf 56630687899719) (lf 811059) (lf 126454307012636)))) (node (node (node (node (lf 1204357) (lf 12214255651) (lf 1204357) (lf 1204357)) (lf 56628540137479) (lf 119310502125765) (lf 16577781943)) (node (node (lf 110512261243017) (lf 15435874371) (lf 110512261243017) (lf 110512261243017)) (lf 3288719399) (lf 114912858284177) (lf 3277083)) (node (lf 86321931657363) (lf 846777897163456660) (lf 1585320401323098192) (lf 3424597)) (node (lf 8117414157133615939732) (lf 69823216705591) (lf 1007723) (lf 9663963152))) (node (node (node (lf 11074084997) (lf 1925155) (lf 11074084997) (lf 11074084997)) (lf 26940786663433) (lf 1695939) (lf 16980599005)) (node (node (lf 113809185431687) (lf 15033172054) (lf 113809185431687) (lf 113809185431687)) (lf 16040452239) (lf 188022394642502) (lf 3244331)) (node (lf 100615985488007) (lf 9076653869361651925142) (lf 107598678058756990325784612) (lf 3473761)) (node (lf 88521357631641) (lf 175926021685296) (lf 8523735143) (lf 10200834072))) (node (node (node (lf 13355786375) (lf 139649252048936) (lf 13355786375) (lf 13355786375)) (lf 8560118005452542083208) (lf 15906480325) (lf 9408965512754617893054)) (node (node (lf 7674566190327676371080) (lf 16913301604) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 97318457409704) (lf 15101272265) (lf 3309887)) (node (lf 119307280507017) (lf 12819341499) (lf 131407143297191) (lf 3178861)) (node (lf 811043) (lf 6778626117) (lf 7047094321) (lf 86871887822876))) (node (node (node (lf 79791760605864921497911300) (lf 12214517814) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1053944579064430754) (lf 14966972615) (lf 3547567)) (node (lf 14161240211) (lf 29140480991253) (lf 6510321741) (lf 3342663)) (node (lf 10404369013426366930962) (lf 103915996946589) (lf 57731139051561) (lf 3449251)) (node (lf 99517145063557) (lf 98530627489893313900199942) (lf 2023635) (lf 10603487262)))) (node (node (node (node (lf 1335431) (lf 1335363) (lf 1335431) (lf 1335431)) (lf 127005338443943) (lf 8560262142083443769540) (lf 1777849)) (node (node (lf 86321394720901) (lf 2064451) (lf 86321394720901) (lf 86321394720901)) (lf 4228243471) (lf 123709085524113) (lf 3522847)) (node (lf 99516339658901) (lf 170427993702438) (lf 15101272225) (lf 3359063)) (node (lf 1302559) (lf 96114251522628260181950494) (lf 2056427) (lf 100065222246416))) (node (node (node (lf 13221601413) (lf 17046986878) (lf 13221601413) (lf 13221601413)) (lf 10920940892388331929636) (lf 1925339) (lf 1139548160517701820)) (node (node (lf 927837190414786694) (lf 1925206) (lf 927837190414786694) (lf 927837190414786694)) (lf 3288719401) (lf 22951944262) (lf 3375413)) (node (lf 1253401) (lf 101717107974313) (lf 1062977070778040484) (lf 3342691)) (node (lf 123705863954585) (lf 565315) (lf 8523735087) (lf 100065759117336))) (node (node (node (lf 13356032135) (lf 109963242962996) (lf 13356032135) (lf 13356032135)) (lf 385059) (lf 8707854109071898083468) (lf 17047716064)) (node (node (lf 7674638256168252833928) (lf 16913317990) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3959857203) (lf 123159866572952) (lf 3440961)) (node (lf 119307817394313) (lf 16845889723) (lf 9076843046387410583718) (lf 3309935)) (node (lf 1859747) (lf 125907571875973) (lf 1657385143260282928) (lf 98966515908636))) (node (node (node (lf 92919001325703) (lf 12214689846) (lf 92919001325703) (lf 92919001325703)) (lf 4094009381) (lf 16040714383) (lf 3326223)) (node (lf 1677893651) (lf 11363716799950764785684) (lf 123709890977949) (lf 3457353)) (node (lf 102814874558611) (lf 1135011022429913260) (lf 128108608659625) (lf 3342715)) (node (lf 125905692565637) (lf 127007486173319) (lf 2056371) (lf 109961766567966)))) (node (node (node (node (lf 873787397950718084) (lf 1335382) (lf 873787397950718084) (lf 873787397950718084)) (lf 127005875364007) (lf 8560262142083443769480) (lf 8523833403)) (node (node (lf 95118293049477) (lf 13422477384) (lf 95118293049477) (lf 95118293049477)) (lf 12819243183) (lf 119860928987282) (lf 3375401)) (node (lf 810731505810817156) (lf 105015777091751) (lf 6913040483) (lf 3490135)) (node (lf 87421577519247) (lf 105015642808479) (lf 13429720636300764741676) (lf 123154966773776))) (node (node (node (lf 7231862348606289805445) (lf 13087604776) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 97318121824421) (lf 6241755205) (lf 210015244730430)) (node (node (lf 10035389090457605750792) (lf 126458870415456) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 3288703017) (lf 5973401625) (lf 3522869)) (node (lf 153937533673480) (lf 12416639145) (lf 1892455) (lf 3506533)) (node (lf 123705863938193) (lf 1630403) (lf 140203773452495) (lf 10201251864))) (node (node (node (lf 40134925950983) (lf 126455917625396) (lf 40134925950983) (lf 40134925950983)) (lf 1417379) (lf 5436465167) (lf 3252619)) (node (node (lf 10134659219) (lf 17046683755) (lf 10134659219) (lf 10134659219)) (lf 12282405043) (lf 1558312547454246938) (lf 3547567)) (node (lf 7969822186296669536392) (lf 1548349) (lf 7047274597) (lf 3441009)) (node (lf 29139809902597) (lf 1026930679425286276) (lf 958563) (lf 109961632350236))) (node (node (node (lf 92918464454789) (lf 13422362691) (lf 92918464454789) (lf 92918464454789)) (lf 12685025453) (lf 6510223439) (lf 3375385)) (node (lf 1946361877) (lf 103915996995733) (lf 123710025195679) (lf 3244363)) (node (lf 981886983818403986) (lf 4228341791) (lf 15638241481) (lf 3408255)) (node (lf 8412526040113556504708) (lf 57729259987013) (lf 958565) (lf 126454441230366))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xeb2310c58f0c41 0x130425748e5870a 0xfac25748e787ce 0xcac2f8833291d3) (w 0xcce3b7872c8657 0xb7c19748eb8d06 0x46c0f7830e91db 0x23c62be841a91df)) (q (w 0x1d7439dc7790e75 0x19c438b84b091e7 0x23de26184b091eb 0x1bc447cc77d0e2d) (w 0x15142f3831691f7 0x19ac33687490d92 0x824258871d0e3e 0x1b0247ec3e70ad2))) (q (q (w 0xc5433f88ff8efa 0x240608282d50276 0x240e02e80610015 0x24162f885f90aa5) (w 0x18f2483c4bf0275 0xd440c049098b5e 0x19fa485c18d032a 0xc52486c4b311f2)) (q (w 0x1b24487c63f0bca 0x1c7c334866d0f02 0xb5418a49118e36 0x245625e84a89227) (w 0x245e0888119003d 0xc2248cc77d0ef5 0x7a123c30d048e 0x12d248dc123024e)))) (q (q (q (w 0x2444259491d897a 0x219a490c4bd123f 0x249643289238ca2 0x1502493c1b702c1) (w 0x134c45049298a3e 0x133c3e0492b89aa 0x2192495c92b0f7a 0x24be42d892d8caa)) (q (w 0x24c638b877d0e15 0x1de436a4933895e 0x24de3be8728926b 0x24ee28689398ef6) (w 0x1da633887690bd1 0x24f646386511189 0x24fe3a487630e39 0xcaa4a0c8ff0d6d))) (q (q (w 0xe8c19749438746 0x1de438649458c1a 0x1c5a4a4c72b128f 0x2536257894b926e) (w 0x1b6c398c7330e61 0xebc4a8c50d129f 0x255649a86b892a7 0x20e2387c76f0e1d)) (q (w 0x9ba4abc3470692 0x7440f481f1119a 0x256e1c3863e92b3 0x1b4a4aec77d0da5) (w 0xec4189895f91fe 0x258e0f4826e92c3 0x1f7a4b2c5f10611 0x135442b496789aa))))) (q (q (q (q (w 0x25ae0d781a492d3 0x19024b6c4550c6d 0x166431b496f8b5e 0x18ec1cb497189d2) (w 0xbca1cbc5e505ae 0x22ea179c2fb0bc2 0x1df43ad42fb8c0a 0x17644bac74312e7)) (q (w 0x25e6304861892ef 0x178c297497b8b0a 0x25fe4af83b092fb 0x1c0a4c0c7290a19) (w 0x96c21286b10e4e 0x261610c83309307 0x12ba4c3c2e30611 0x161430c498988c6))) (q (q (w 0x96c33286b29317 0x2636306832e8d67 0xec24c7c5e70a5d 0x264e36b899186f6) (w 0xec23f8c1af0fe1 0x265e2868995929e 0x266620e8447083d 0x1ae24cdc27d04dd)) (q (w 0x1ccc35e499d8ef2 0x268617c899f8e26 0x180c16a89a38956 0x269e26a889e934b) (w 0x26a639e87630e21 0x143a4d5c52f0956 0xb9c00f49ad9292 0x86c3078558935f)))) (q (q (q (w 0x26ce1b983089363 0x9ba4dac2150655 0x25743bd49b78736 0x26ee4aa83b29373) (w 0x1c4a256c9ad0959 0x180c4d149bd8e66 0x6f40d787fa937f 0x7440e9824e9383)) (q (w 0x27163be87429387 0x187431f49c78e72 0x17bc2fd83309393 0x17ee27c84388bdf) (w 0x1dea358c6b104b5 0x874128497392e6 0x139a4e6c57d1397 0x1b0a0bcc49d02f2))) (q (q (w 0x139e35c83150cce 0x207c442891b0ff1 0x26ce16f89b29237 0x273e0958125003d) (w 0x227a4e8c89d10fa 0x257c1d649d387e6 0xb144dd82f293ab 0x194445c49d783c2)) (q (w 0x276e4aa82f693b3 0x25824eec08b02b5 0x22ec4b0c387058a 0x278645c89df8ca2) (w 0x21bc16a88430402 0xd1c42c83490682 0x1efc25c86070c32 0x27824f1c54b0992)))))) (q (q (q (q (q (w 0x6d40d549e185aa 0x279e26388aa93cb 0x27a63da833b0f6d 0x27a41a0834710a1) (w 0x27ae26387bc93d3 0x7a4f6c3870625 0xc4a4f7c115021e 0x1a824eac38713aa)) (q (w 0x58a4f8c6b90ef2 0x1dbc36b49f3822a 0x113c2d549f58d46 0x278e25d89e293ef) (w 0x68c23784e30a05 0x276c1d941a38356 0x19b438f84ae89c7 0x27e618989db8d92))) (q (q (w 0x1dbc38d49fb870e 0x12bc4ffc78113fb 0x27ec2f2895b1403 0x280e1b283b293f7) (w 0x1bd2502c38d0761 0x28263968a078ede 0x28362868a0b8812 0x1b163c0876f0d89)) (q (w 0x2c357876d0cb9 0x14e414385aa941f 0xa1c1294a118a6a 0x9ba509c5ab0502) (w 0x23d434f4a1586e2 0x28660f08237142f 0x1d7c50dc76f0d45 0x16640ec85db046e)))) (q (q (q (w 0x285250ec5350a72 0x287e1848a1586d6 0xc6c28689370d81 0x258c185431b870a) (w 0x258e3b686fe926f 0x1bca510c2df0615 0x2602511c70d0ef2 0x260625787170ce2)) (q (w 0x278c1f18a25890a 0x143c4a484a6944f 0x28ae2d085349453 0xc4a516c5a10a6d) (w 0xdd41374a2f85aa 0x13ec2fd436d86da 0x169c01d84568bf7 0x38421c826f003e))) (q (q (w 0x6540c8817502e6 0x5e2518c5fb06da 0x25c21c801f0c4a 0x6c42fd8a31013a) (w 0x143449c863e9467 0xd541d34a35871a 0x198a51bc1ab034a 0xb8c07846638cca)) (q (w 0x14e414089f68ccb 0xd140f8853704a6 0x199c38684a693ef 0xe64141826e9473) (w 0xb7c476830b0612 0x28f6089801e9477 0x1efa51fc2e50bf9 0x1ccc38f4a27944e))))) (q (q (q (q (w 0x261a521c6c91483 0x23bc00f8a458226 0x29261f189fa948f 0x1eb2525c1131365) (w 0xdec1c6832f025a 0x2da526c2e70762 0x5c40c781ad0362 0x293e1d8838d0f5a)) (q (w 0x28663e1856d1431 0x17f41e2862d0a6a 0x293c07980e50956 0x27a4191831f0c06) (w 0x1b4c10082e7149a 0x12bc38b86710e16 0xdb43db86510f9a 0x293616281d30f92))) (q (q (w 0xec01c85391431 0x293e0f082369433 0x13942fe4a518ada 0xd431684390326) (w 0x294e29c85350b42 0x286452887c307ae 0xf8c1df89e9063a 0x29563db87c90402)) (q (w 0x294c52bc2e504dd 0x29443e185350b46 0xdb41f183bf1432 0x46c4d94a538f92) (w 0x296452987b494b3 0x7c52a8619081e 0x1ecc1b682c5149a 0x29243db821b043e)))) (q (q (q (w 0x142427484f10f56 0x1c5c338869f0e52 0x1f2c32887cd095e 0x15c10081d3077e) (w 0xfcc3e4854d0a96 0x278c51387bd0f7e 0x28ba513c3e30c0e 0x1ca42844a4d870e)) (q (w 0x294e25787170ce2 0x29561f189e30f7e 0x1edc3da89e911d9 0x104c207803e94b7) (w 0x18dc50c809f050e 0x7c1378619058a 0xc743d9836d14b6 0xc9419382e705ca))) (q (q (w 0x1edc2fe821b043e 0x140c52484e10c4a 0x19443e687bf07f2 0x13a427887ab0f96) (w 0xefc513846f14aa 0x74c282860707c6 0x15342a580570402 0x17f250cc7c913c6)) (q (w 0x138628184e10c4a 0x180c27881090951 0x14244a783ac944f 0x29564a485089493) (w 0x296e17b89550759 0xec252ec4850a1d 0x18ac1374a5f858a 0x298e521831694c3))))))) (q (q (q (q (q (q (w 0x1ccc37c4a658962 0x1024534c6a714cf 0xb142b884850476 0x1a26337868894d7) (w 0x129a536c48b0a19 0x3fc3eb4a6f8796 0x197c32e800a94e3 0x29d649984a894e7)) (q (w 0x69a53bc70d0951 0x297c4214a7982e6 0x4fa53dc9fb070e 0xf40fd4a7d80ca) (w 0x215c1e5885c94ff 0x21cc1e5886c9503 0x87c52b832e9507 0xf41ef4a8583a6))) (q (q (w 0x2a2616f8306950f 0x17f2199c3330d45 0x2a1417286a386ae 0x2a2e10f81d304de) (w 0x1aa2546c2df10c5 0x19bc36546a98cde 0x7a547c3130d97 0x85c1374a9185c6)) (q (w 0x12142b884089527 0x41416a82f8952b 0x1afe33786be952f 0x2a22507ca0f04b5) (w 0x113c1ee4a9983ea 0x27dc29b85390062 0xcec5104a9b83e2 0x2a7e504850e953b)))) (q (q (q (w 0x96a550c4850809 0x179c1894aa38d5e 0x2a9e37f8424954b 0xda61b7836904dd) (w 0xc3c18481ef1521 0x17dc1a989369523 0x1d8c3b049378b2e 0x1012554c72f0ec3)) (q (w 0xf2c2b5850f1412 0x15ac2024aab890a 0x19444684aad8796 0x12145564aaf919e) (w 0x2ace0358a6a9563 0x1a0255ac4f10959 0x1bca35cc6b90ef2 0xb145284ab78e76))) (q (q (w 0x176c33787669573 0xe41844abb8dba 0x2afe1418308957b 0x2b06301810505f1) (w 0x1bda555c4f11555 0x2b163428ac38ec6 0xba2538c10514e1 0x2b140a040ed81da)) (q (w 0x2b1651184aa85d3 0x652563c35f13a9 0xcec5444ac9812e 0x1ac1748a949597) (w 0x2a5619d88ec85d3 0x12aa566c5a30a6d 0x2b4629c8acf878a 0x1a02569c5e50c7d))))) (q (q (q (q (w 0x19640054ad5928e 0xd1452346598cb6 0x291e3338a768cb7 0x1c5c338867f027d) (w 0xf8c56cc4b515af 0x2b6e45c8a1913c6 0x1abc12d82770765 0xb74481865d0cbe)) (q (w 0x1b4c364831705b6 0x1c5c38f86710cda 0x21ec112828d096a 0x15c10081d307c6) (w 0x8c444b883111b6 0x1b541d94231909a 0x2b7e2ff8a7495bb 0x14e42788ae1919e))) (q (q (w 0x3cc1b4840f0fd6 0xcec54e8acb0c32 0x1ac4558231043e 0x74c30383e3109a) (w 0x23744f1854d0a96 0x13c4254423183b2 0xda4571c0f30fd6 0xc5c16983070616)) (q (w 0x19c4336870b0d92 0x17fc25a87170e3e 0xd144fb887b119e 0x16c118821b042e) (w 0x74c1f181d915b6 0x278c2a6854b0402 0x8c645c88dd1432 0x85c1d982c51099)))) (q (q (q (w 0xc243f5835f06d2 0x74c09d80f301fe 0x15b44674adb91ba 0x125411b8a1115cb) (w 0x96c06a82bb081a 0x197c3f586af0362 0x22ac3d3865d01fe 0xa9c14e813b1006)) (q (w 0xe1403580651206 0xd1442682250706 0xb4c16d82dd15b6 0x1b4c3648319062e) (w 0x19c4336867f0d3e 0x21ec25a87170e3e 0x15c10081d307c6 0x236c4f1854d0a96))) (q (q (w 0x16c44b883111ba 0xc241b487ea881b 0x1abe46e80f301fe 0x2b2c18480391479) (w 0x28f616f833b06d2 0x37c54581f515c1 0xc2401c801f01ca 0x278c2a683e31596)) (q (w 0x13c4303833b05be 0x237410f8a3d0fd6 0x2b6e1df81d300ae 0xd4c54a80eb0bf9) (w 0x7d400f826f069e 0x2b7c467853903f2 0x28f43f584f115b6 0x186426b840f0d5e)))))) (q (q (q (q (q (w 0xefc10f833b05be 0x74c282860707c6 0x278c2a6854b00ae 0x103e46e88b91432) (w 0x8c4207840d15b1 0x22e450c89e307c6 0x12d447c86b68463 0x103e3b186a4881b)) (q (w 0xf8c25746af8d0a 0x4ea56dc9e315b3 0x2b6c38b86710cfe 0x219456dc10513c6) (w 0x8c650c88b90462 0x298256fc6bf1581 0x2b5409d4a618b2e 0x3fc573c4a915c3))) (q (q (w 0x7240e68ac095d3 0x74c10f8a3c95d7 0x4143018a76947b 0x199c395850894ef) (w 0x29de4f1866794ee 0x2402576ca550951 0x5d421c4901870e 0x6c45188191092a)) (q (w 0x1dbc3414a3186da 0x4ec578c6d715df 0xe3457ac3b115e7 0x7c04b8a310ff2) (w 0x4ea57bc8b701b2 0x143439686690d06 0x1bfc212847f15f3 0x2bdc481865d0cbe)))) (q (q (q (w 0x4141df80650f3a 0xb14441881d116a 0x19761f18ab3113e 0x9bc0ba82e506b9) (w 0x28b4566862d0872 0x76445887f90a6e 0x8d455c837b071a 0x19ac36b86a50762)) (q (w 0x50434186850cd2 0x2acc16289d30cba 0x86c10f884306da 0x22ec3f0890110de) (w 0x13bc2758adb116e 0x41453b84e909e2 0x8040e983e3077e 0x278c2a6854b00ae))) (q (q (w 0x26bc270465d8ca2 0x1e545188a33012e 0x122c1f987f30fae 0xe3427484f108f2) (w 0xec4284850d10ae 0x1b4c3948ab3058a 0x86c10f86711072 0x27ec25788510e2e)) (q (w 0xefc42c886710c6 0x8040e9850507c6 0x7a32fc54d00ae 0x4ea335ca4b14b2) (w 0xecc1af830901e6 0x1c5c338867f0da6 0x19ac3ea82c5095e 0xefc10d82df0676))))) (q (q (q (q (w 0x278c02b81d307c6 0x1f644fd87ec8cd7 0x240e02d813e8dff 0x122c3cb81b101aa) (w 0x19fc394850d08f2 0x12bc3fa87170ce2 0x4ca4d7c3e313f6 0x6c40d481a302e2)) (q (w 0x19416987a909c2 0x19fc364813f062e 0x1c5c38f86710cda 0x201442783f3096a) (w 0xf8c4d7887d115a 0xe1418c41a98a0a 0x20ec1c68a5e89c3 0x1b4c36484e110fa))) (q (q (w 0x1c5c38f86710cda 0x2acc427466d91ee 0xa7433689af0352 0x196c11282a7054a) (w 0xefc33586ff06e6 0x15c10081d307c6 0x194432e865f0a9a 0x181c4f18a190462)) (q (w 0x12a433787148353 0x19b62788a528cd7 0x6a64f183e30352 0x1a0c334872d0a11) (w 0x3fc27889e30276 0x1b0418c46699432 0x29ec337c6d30ce2 0xdcc437865b070e)))) (q (q (q (w 0x22ec33487e1147a 0x197432f81a9116e 0x181c1f183bf0ca2 0x278c02b820103a6) (w 0x1b720d4ca190462 0x24d438642318cd6 0x19761b28a270766 0x1f6232fca270fd9)) (q (w 0x179431d466989e2 0x19c64ae87168cd7 0x1a0e137862d147d 0x2a42386c4790841) (w 0x74c10b8345142a 0x89416f8a1e8e5b 0x193c32b48f783a6 0x4fa49ac3090bee))) (q (q (w 0x26be1d9895d95e2 0x74c10b83690cb5 0x286608081408cb7 0x274a345c7710d15) (w 0x1cac28649d3890a 0x28c64a7850e943f 0x194443389fb10b1 0x8044f4834710ca)) (q (w 0x6a409b89e307c6 0x10141e28a1c9467 0x2ab4162857110ba 0x1df410d86f11072) (w 0x12144fd871710a2 0x21643288867095e 0xf8c100896910ca 0x28cc30c89e30a9a)))))))) (q (q (q (q (q (q (q (w 0x28f60d4854b0c0e 0x29de4fd8a2510d9 0x201418582d30635 0x6ec0da80a3006a) (w 0x1a43d480d501a2 0x213c2428a6b00b6 0xc6e53b887d115a 0xd44ef82d30615)) (q (w 0x35406881bb0146 0x29ac02d80690f3a 0xc6c4d3884310de 0xa7410f865109aa) (w 0x80439688f704ba 0x109c21989e307c6 0x13541fc847308d2 0x245c2a586070c32))) (q (q (w 0xefc0d4805703a6 0x1e9c0dd80d48637 0x24d402d806906f2 0x99c14e82a514d6) (w 0x804112884d04ba 0x1cb60e989170a0a 0x2a6c3f58aab119d 0xf8c303872d0cb6)) (q (w 0x15342a58057077e 0x22ac0d489e30a9e 0x17f4092849e8a9f 0x9bc1a7835311da) (w 0x87c54e83090506 0x245c18d854f05be 0x11bc2348473147a 0x13541fc84330862)))) (q (q (q (w 0x181c0e98a330c32 0x15342a58057077e 0x13c453a431b8352 0x180c3f581090a9f) (w 0xd6c45c84fd031e 0x13f6282862706a6 0x196e4218a251081 0x153a396c3c51421)) (q (w 0x1bc4556454f8c06 0x1ccc39f8530922f 0x1d8c38e84ae926b 0x277e20286f78dee) (w 0x277a512c3cb0ade 0x2894467872d0ae2 0x152c4f1854d07c6 0x1cb610d884d1172))) (q (q (w 0x1cb24efc07d019d 0xfe421388ab090a 0x1a0a396c057077e 0x3c29b8acd093e) (w 0xf6e1ed83dd007a 0xb94007849f0bf9 0x18b42d1826f03f6 0x153a316c5350a72)) (q (w 0x22c43f2854f8212 0x259c2428a248d07 0x29aa2a7c54f0faa 0x269c3ce896780d2) (w 0x28ce2748a52944b 0x153c0d781810326 0x259c3d0419382a6 0x34451281931146))))) (q (q (q (q (w 0x3c01f828304fa 0x54e130815302ae 0x264341854f1449 0x196c5458153013e) (w 0x186423984690296 0x1cb421383db0c5a 0x87c10083e30682 0x3c24f81d305d6)) (q (w 0xc6c10d83f90862 0x152c2a689e30352 0x54e02b83bf0c0e 0x153c0abca251085) (w 0x9bc04f80990d06 0x56419385fd09fa 0x74c100802b0066 0x68c0c040338682))) (q (q (w 0x17f41728325064e 0x27bc0c581950c5e 0x15c1df81d306da 0x6062a786828133) (w 0xcc4ef81570132 0x1414007849f02a6 0x194430c847308d2 0x1cb421383db0c5a)) (q (w 0x10c410083e30682 0x278c0d4805707f2 0xc6c175821b043e 0x181c1df854b0a9a) (w 0x5dc1d4403383a6 0x29a455c409982e2 0x210c4e988b1155a 0x18da0a9c3e3134e)))) (q (q (q (w 0x17d413085a91466 0x2644b580f10752 0x54c0c0836d13de 0x273c00f82e7065e) (w 0x19441ed862d0066 0x87c17581d30e5a 0x11cc2378431084e 0x15c1df83f90c32)) (q (w 0x278c18d821b0a9a 0x152c303820107c6 0x1862019c1a90682 0x6a41a0809989aa) (w 0xfe2078c6070a96 0xefc07880330866 0x29fc29a403380ae 0x21b2078c5a1145a))) (q (q (w 0x1b1c37c8a4d1562 0x1a9435387630e66 0x1df434f41539572 0x210a0bbc6c102af) (w 0x29da0c0c83b13f6 0x3520c9c3e30402 0xac4164879d0112 0x6ec3ce43258762)) (q (w 0xec41b282c90fc2 0x1df4369832513aa 0xb541c38a4d0d82 0x11cc234819310de) (w 0x80402b83bf07f2 0xcc18d81a913c6 0xc961c689528327 0x6d437f87f506ca)))))) (q (q (q (q (q (w 0x1a43cb80d50376 0x21b4535848500b6 0xc9e162863913f6 0x34450e803707b9) (w 0x1a40a9879d1162 0x274c535857100b6 0xf8c1628327113e 0x11cc2348427077e)) (q (w 0x64c1128181053a 0x152c1f181d30402 0xc6c0d489e30a9a 0x15c1df83f90066) (w 0x64e1ca892082a7 0xf8c4ed82d5062d 0x804193c8bb10fa 0x1944019831b13c6))) (q (q (w 0x29b43cb415382a6 0x1bfc3be81bb0e52 0x27ec257865d0e2e 0x13f64f0886e87b7) (w 0x13f21edc2c507b6 0x13f6019831b0402 0xd7c3fa8175031d 0x10e41d883b3071a)) (q (w 0x1bfc07885fb13de 0x1c2c55c8a2710e6 0x1c5c3be86d30d3e 0xf6c27e89fb095e) (w 0xefc1f18181058a 0xc9c1f982eb0a9a 0x74c112826904ba 0x18641a4865100ae)))) (q (q (q (w 0x54c2a5860709aa 0x278c0d4831b0066 0x80453240f18402 0x21ec4f182d507c6) (w 0x3c445c831b0066 0x13c44d68a268067 0x6920a9c48501e3 0x3cc254418181c2)) (q (w 0xd6c1ac85fc8353 0xc9e04b89de8637 0x58a1a8c35106ed 0x13541a4835b811e) (w 0x13f616183b287b7 0xde22a5c3470c31 0x3ac24f454d8506 0x1ed425f88588a9f))) (q (q (w 0x18b633783b08bf7 0x231c317c65511c5 0x134c2a5465b8066 0x19be35482368cbb) (w 0x1ce2341caf30765 0x6bc1ed46a58efa 0x1be632988c48d83 0xcc32d86ff8ca2)) (q (w 0x4b40bd81ac8cb7 0xe3431f417b8732 0xd04094832e8e5b 0xbe42f3852c9243) (w 0x8ec357814092a7 0x135a4b3c06b0ae2 0x1ac11d49cf87e6 0x153c2fe49d38ae2))))) (q (q (q (q (w 0x165c21b8595112a 0x6c00b81308a9f 0x225607f87d8802f 0x260a4edc5af0c75) (w 0x1dea0b4c16702d2 0x25cc2ec477b8d4a 0x278e3b7878093c3 0xa7c1d48261059d)) (q (w 0x97413083a893df 0x15cc291855693f7 0x340984a1d8c0e 0x288c2054a25801e) (w 0xb7c55e8aca9447 0x17fc1e584aa9467 0x29ae0ab8716947b 0x29d625989310951))) (q (q (w 0x133c53bc57f0c31 0x29fe49f84b494f7 0x7f41834a8b8a8e 0xcc2548c26105c2) (w 0x171254dc05500ae 0x16ec4c14aab88e2 0x25d42a045b98b72 0x23ec2034ab18ba6)) (q (w 0x2af629185529567 0x2b6e26785790c31 0x1762579c76f0ebd 0x1340b04af78eb6) (w 0x12f4499891495f7 0xbc1854afd87ce 0x174a57fc11902c6 0x1d2c2a24b0191e6)))) (q (q (q (w 0x27e438f85e70e66 0x26a4295471f896a 0x278e4f187469353 0x12aa3a4c7630e91) (w 0x27e61fe8a81097a 0x27ca0abc1570e85 0x29c5074743810a 0x66c0b38165014a)) (q (w 0xf8c2ad40a58332 0x1c4a053c2010b5a 0x1d8c39e4167926a 0x584016815c8e27) (w 0x181c2b986188e7b 0xc241a7854c926b 0x45c187454d8616 0x1bd657986f49607))) (q (q (w 0x1a4244840b0bb6 0x2c1610f832c95e7 0x12ca583c17306b9 0xbc18749ff93fe) (w 0x1a9438b4b09805a 0xf2c352c4b50a5e 0x266a585c51f07ce 0x13c2ab499b853e)) (q (w 0x2c3e2fc8306961b 0x2a588c5f90615 0x88c19846638cc6 0x2c5605881aa9627) (w 0x26da58bc34f0751 0x99c1bc49b78742 0x2c6e0fc830a9633 0x129c0c2c1850331))))))) (q (q (q (q (q (q (w 0x1dbc38586950956 0x12cc38b871b0efa 0x1a562ff84bd0796 0xcc238bc2a90659) (w 0x1c6e16f88ed054a 0xebc58ec9b90c81 0x1c6c1374b1f8b5e 0x1022590c5eb0c4e)) (q (w 0x12242d785d90dea 0x2c8e28f85428813 0x2c5a592c60f11d9 0xc2a58bc8ed0e36) (w 0x3409a4abf957e 0x290425b4135801e 0xb1458f4b278f0a 0x2b1656284069653))) (q (q (w 0xcaa595c38d163d 0x22e2596c20106f6 0x1b7c36e4b2f8caa 0x2cc61bd832c8dbb) (w 0xe7c19582a70355 0x2cd64db88ec9667 0x2cde1f3851f0a89 0x2c5a59cc9ff0e59)) (q (w 0xb7c184871b1476 0x2cd63068b349477 0x2cee2d783e71515 0x33259ec2c70f4d) (w 0x17f259fc04d00a2 0x14c1964b4181ca 0x2d164f186409687 0x2d1e1f385af0a8e)))) (q (q (q (w 0x1d1a5a4c4bd0965 0x19543e547478ede 0x2d2e1f384ae8edf 0x129a34bc6df0d2d) (w 0xf8c20c416782ce 0x10944b186e28dbf 0x4a44a246e387a6 0xf2c467496385be)) (q (w 0xa140fe4b4d9156 0xfea5a7c1d1006a 0xf0c29243fb877e 0xfe61df83f88a4b) (w 0xf8224fc3c1093d 0xef41ee43e1877a 0xf7e1de83de87bb 0x8a2112c1d30449))) (q (q (w 0x74c113422983a6 0x17162c985c4844f 0x16aa2d4c5910b51 0x7440fe45ab8b22) (w 0x7ee0e881fa83fb 0x2a520ffc1d103fd 0xef45434a958c12 0x3b61ac80ec950f)) (q (w 0x266a1acc33912c5 0x164c555496383a2 0x167e2c4859e9337 0x84a108c1cb0421) (w 0xedc1e942138396 0xfbe1dc83ee87a7 0x16f21f8c3b907e1 0x163429045bd8b16))))) (q (q (q (q (w 0x273603d89cc8a43 0x2a5a4e8c83713a1 0xcec5194a978c06 0x2aae25d84ae9467) (w 0xc9a490c6091241 0x181c56d43278376 0x2cde2b08b3695b7 0x2a124bdc33f12f5)) (q (w 0x16445094a858c1e 0x2a461358a909427 0x2bca078c4bb01e1 0x15945a34af3858e) (w 0x2cee2b28b3a968f 0x10222dcc58b0b71 0xb541cb44098aca 0x2e330800a872f))) (q (q (w 0x96a06ec67b01b9 0x1ab412d46618d56 0x9ee35a827a84b7 0x109233dc6fd0849) (w 0x1c0c21246ab8e02 0x109638284248d5b 0x119a35ac70708cd 0x1c8c26f44678e12)) (q (w 0x148639b852089bf 0x18822f4c76b0bd1 0x1dd431046fd8eee 0x1a4e3be86928c43) (w 0x37235ac77d0d69 0x1de42f440dd8ef2 0x9ee3b1827a8bd3 0x19e2233c76308cd)))) (q (q (q (w 0x1ccc34346798e66 0x19863b886608d0f 0x19ea12dc77304b5 0x1db434d467b8ee6) (w 0x1bae3b686ea8d37 0x1b92355c7550d55 0x1c9c37646e58e4e 0x2e393800a8ddb)) (q (w 0x19da356c7270d59 0x1b4434846778da2 0x19d636886748d23 0x7a217c42f003d) (w 0xef400f43c18782 0x1b4640a801e877b 0x7a1dac3b5003d 0xf0c00f43bf877e))) (q (q (w 0x10a6214801e8787 0x7a21ac435003d 0x223400f4701907e 0x1c16440801e8e07) (w 0x7a383c899003d 0x221400f4709913a 0x1c9e435801e8e47 0x7a399c891003d)) (q (w 0x222400f47378f76 0x1d8e42a801e8eab 0x7a3b5c799003d 0x7421c401f8fba) (w 0x4e0098438803b 0x149200cc0190871 0x754076443983ae 0x14960e386d081db)))))) (q (q (q (q (q (w 0xf0a1dac8170769 0x73c29041d783ae 0x148640487008787 0x1c12368c8270e05) (w 0x20cc38347019036 0x1c1641b87088e07 0x1c9a383c81f0e45 0x20ac39947099022)) (q (w 0x1c9e3d887368e47 0x1d8a399c8230ea9 0x1e443b54737901a 0x7e3e9801e8eab) (w 0x2bca3b1ca850655 0x16044fb476b8ae2 0x1dc62b08b0a8edb 0x14c23b9c1e112a5))) (q (q (w 0x263c17a477583c2 0xd943f5477783c2 0xb6416b8a0e8ef3 0xbcc17b81df0efb) (w 0x2afc01781fc8f23 0x1cec3bb47998616 0xef23bbc601133a 0xc523ddc12b024a)) (q (w 0x183c2ab47d3870a 0xc52404c21b0fbb 0x20fe3c388158d96 0xb4242ac54d0659) (w 0x9f40ff486b853e 0x8742be89cd049e 0x2afc1bc83089103 0xc2a315c5f70c56)))) (q (q (q (w 0x2632442c1f105c6 0x11044c14889936e 0x14b4297858904ea 0x215c1f3885e84eb) (w 0x22462d7885e911b 0x226646883cb1159 0x22761c6838510f9 0x254e16f81ef0615)) (q (w 0x17be2f782190781 0x263609581250a41 0x263e09581250e6d 0xc1a4fbc4cd14b9) (w 0x2a441708a5d8072 0xc3c5a78194950b 0x2bce242840a9523 0x8f254fca9f0815))) (q (q (w 0x17fc2534b0b8d52 0x8c41d94b51928e 0x1f8416284f101fe 0x22e42ff835f06e6) (w 0x2d4e4a384aa8463 0x283e102820b141d 0xc225aac201046d 0x150a5abc2e1150a)) (q (w 0x2d6628f85af0412 0x2d6e23f84830849 0xc342d485f70c6d 0x6545a7809b013a) (w 0x2d7e2cd85d096bb 0x176a5b0c2091645 0x2c1a4b8c50f12e2 0xb141d94b6385c2))))) (q (q (q (q (w 0x16242c585d296cb 0x72c0e4823696cf 0x2dae344876696d3 0x14325b6c689027d) (w 0x1d442cf4b6f8e6a 0x17433147518d5a 0x24e42844b7180c2 0x10925b9c4eb1392)) (q (w 0x176c2ec859b0b6a 0x1acc16d831496eb 0x8f411d81dd0406 0x2de616e831496ef) (w 0x2dc65bc8b7116ed 0x14225bbc4eb094d 0x3dc09d4b7b89d6 0x2dfe523872a96fb))) (q (q (w 0x17625c0c4e915d9 0x7641864b838b5a 0x2bbc0a0823d01e6 0x2d6c5ba4b859436) (w 0x2c8a5b8cb711392 0xe543204b758b5e 0x2e2604b80d6970f 0x260a5c5c5e50625)) (q (w 0x141c2da861f09de 0x2e364e486410c7e 0x15025c7c5990ba1 0x35a5c8c51f0b5e) (w 0x25c0408013091e 0x2b404d80cc9727 0x2e5e241850e972b 0x4fa1c8c3910c7d)))) (q (q (q (w 0x14b44124b9980ba 0x2a225cdc1c9039e 0x16342964b9d83b2 0x164c1548a14973f) (w 0x40c0a04ba183a6 0x110c2984ba380c2 0x3dc5394ba5887e 0x162c31d4ba7954e)) (q (w 0x110c2954ba98b1e 0x2eb60b781989757 0xef25cfc589173d 0x3dc2544baf807a) (w 0x504357823c9763 0x2ed61bd863e9767 0x14aa5d7c1d1175d 0x18f25dbc5890b1a))) (q (q (w 0xaec3584bb98c3e 0x643834bbb8566 0x2ef645b801d0026 0x28262868a090815) (w 0xec45dfc9f50475 0x282e505850e9783 0x2f0e57786d70759 0xec2578caf10281)) (q (w 0x189c31b4b1d963a 0x23fc48c890e978b 0x1a14561840a921f 0x2f262d6863a978f) (w 0x29641b981fd1511 0x2a2451981fc9797 0x2e8c5394bcd8676 0x101a5becb9916fa))))))))) (q (q (q (q (q (q (q (q (w 0x27ec5e64bcf878a 0x64258bca95162e 0x1b2c3a64bd189d2 0x2f563c3864097a7) (w 0x4fa5ebc5ad0c81 0x80411d86af8d5e 0x26ca5ecc2df065a 0x67c0674bdb81e6)) (q (w 0x2f7e238864e97bb 0x2f860ea81d1060d 0x5045f1c8eb0a19 0x1b4c47f831497cb) (w 0x1c361e2870c97cf 0x2fa64cc83e10839 0x892487c387121d 0x2fae2ab85510552))) (q (q (w 0x266620f89990935 0x105a21cc5950871 0xec25f6c41f0062 0xe1c5f7c90f0da6) (w 0x2f061048bc097e3 0xc6252eca5d0611 0x24e431d4bf397a6 0xe7c58249398a12)) (q (w 0xcb40298706960b 0x182458b89fb01be 0x33258bc33b05be 0x292c0d88707015a) (w 0x2fde2788aec97eb 0x3cc58b8bf50fc2 0x2b2c184827d169e 0x8c42ff8bcd1466)))) (q (q (q (w 0xb7c458822b0ca2 0x16c45c886f0676 0x2c7258bc0650f3a 0x264c5ec4bf5871a) (w 0x8c42b682c5170a 0xb7c30488b1162e 0x8c6264886f0676 0x246450d876116e1)) (q (w 0x1b4c36b86d911fe 0x276445d83870762 0x220c40e856d058a 0x8c611888b1116a) (w 0x135a4c9c46b0b89 0x1241f749d9826e 0x1cfc4de84a687df 0xe0c10683128e7f))) (q (q (w 0x117422d8540962f 0xf8c202445b8a1a 0x804158825096e3 0xedc202887e970b) (w 0x8541964bd98772 0x154432d855297f3 0xfe232dc6050c72 0x127a5fdc05508de)) (q (w 0xac0514bfd81d6 0xc225ffc0d301aa 0xaac05b4c01822e 0x13fc601c1a7034a) (w 0x17a43bf4c058862 0x30260458162980f 0x58408780790a41 0x14863a1898d02ba))))) (q (q (q (q (w 0x2636042811902c5 0x1902605c4d302b9 0x183c5894c0d8f0a 0x303e3b085d89627) (w 0x2c32204c3e70811 0x1340af4b0d809a 0x252c2594c118662 0x58a60ac5091827)) (q (w 0x23e42594c1780fa 0x306e47c88e69833 0x148629081bb0f25 0x1c40da812702c1) (w 0x307e2428a34983b 0x143a610c38d12dd 0x7f2611c5d91552 0x58a299c03d0a66))) (q (q (w 0x14e2612c15d0096 0x1b841e94c279622 0x2afc0fe4c298cb2 0x187c4c141fd8616) (w 0x190431f84610b6e 0x30ae47c8919095e 0x28e62ff83cb1471 0x154a0b3c3cb02cd)) (q (w 0x3032019c5510066 0x239c2d78c2d9482 0x30c61cf8920985f 0x213a537c5ff14dd) (w 0x1f40ac4c338ca2 0x148c29a4c35822a 0xa740664c378ae6 0x1c5a61cc2250162)))) (q (q (q (w 0x88c50e4717855a 0x18245a18a949877 0x1e146104b4385be 0x143261ec4b31482) (w 0x271459b4c139826 0x31060298226987f 0x181c2b985230065 0xf944c486b49887)) (q (w 0x150235ac8f90b6a 0x12c62588989927e 0x1742622c93f0a89 0xf2c4d54c4792e6) (w 0x17fc28f85611893 0x19e03384089897 0x662626c4790bb1 0x278c31e4c4f830e))) (q (q (w 0x26a64d484aa98a3 0x2c6a54cc36f1531 0xb242ec4c538236 0x147c2af852c98ab) (w 0x316629185fc98af 0x225a4f9c08313e5 0x180c2554c5b8caa 0xe1c4884c5d820a)) (q (w 0x226c32888969223 0x31862d68c4298bf 0x223c55686411116 0x318e6178ac30f0a) (w 0x319625d84f10a11 0xd0c633c1f1061d 0x31ae23681aa98d3 0x7ea636c10905ed)))))) (q (q (q (q (q (w 0x20543904c6f850e 0x262e1a4898a902b 0x1d02638c4bb1105 0x1734320466f8cde) (w 0x27760da89dc98e7 0x56263ac3470611 0xec263bc1b50112 0x131c5504c798586)) (q (w 0x14e2550c3b70772 0x174263dca2d07ba 0x2aaa63ec52b11e6 0xedc62e4c7f9222) (w 0x262e26a898a98bb 0x16aa640c2d50bd1 0x148c29c4c838516 0x321e280851a990b))) (q (q (w 0x2fc2644c7491721 0xe1c18a4c8b858a 0x323e14485aa991b 0x1762648c57b0c31) (w 0x1d842eb4c93858a 0x221c1dc8c7e992b 0x318a434c86918b6 0x21fc38e8a41090a)) (q (w 0xee425c84d5095e 0x159447d8bd898c7 0x21fc24284c111ce 0x21a64348c5e97b3) (w 0x2f5262fc9c50a89 0x24ec3204bd58d96 0x21a6434888298ff 0x4f264bc08f0f31)))) (q (q (q (w 0x1e40ad4ad595aa 0x326e10e824e9933 0x8ea64ec3410c31 0xb7c1984c9f8402) (w 0x14e463785349943 0x32961a088689947 0x582653c21b049d 0x25e2654c12b00f2)) (q (w 0x221a4bcc869194a 0x3042652c65517b2 0x1b741d94c118256 0x329665288969957) (w 0x220a656c5af1639 0x24d42bf888f194a 0x264419a497992f2 0x21a41a08978994b))) (q (q (w 0x148c0f9853892f3 0x15742b8888f107a 0x221c43f8aa117b2 0x1c7456184d309aa) (w 0x25e425c83b9096a 0x4ac09283b51106 0x26dc3b143b590d2 0x32be4348893102e)) (q (w 0x30dc65782870a71 0xed443483410ae6 0xdec6314caf8a46 0x221c44182870ec6) (w 0x134c2b98c370a72 0xed44bc88930682 0x32bc44d852310d2 0x221c5ec8882850f))))) (q (q (q (q (w 0xa1c44784d309aa 0x1bdc550428792f2 0x12ec44583b90ad6 0x223c644871c876b) (w 0x186444d8579095e 0x222c1dc88970ca2 0x21fc25d88690c12 0x157430c4979876a)) (q (w 0x21fc26a897917b3 0xa1c4348609076a 0xbbe17785e8850f 0x220c4348341050d) (w 0xa1c62d8886850f 0xed610d8330850f 0x318e62d8c71110d 0x12ba550caa1110d))) (q (q (w 0x2a82631cc630772 0x318c38e8ac318b6 0x25e2550c88310fe 0x221c4418aa109aa) (w 0x15fc64e497998b6 0x25e462dc4d50c12 0x2f644bcc8691542 0x20f2550c8690c12)) (q (w 0x15bc0188bd9994e 0x21a444583df150e 0x1594447855d050e 0x25e455084d510fe) (w 0xf42b88bd887bf 0x222e2ae88690062 0xcac17282ad04dd 0x205c10d81ed0662)))) (q (q (q (w 0x20f2449c8691126 0x113c29b88930ae2 0x148c44587bb07ba 0x159444783df1886) (w 0x134c26a888710fe 0x18244bc855d1542 0xa1e1438869102e 0xf7e0f881110615)) (q (w 0x57a3ddc08f02c1 0xa140fd4817992e 0x21a41a08286907b 0x21fe19b8308850f) (w 0x222e19b81f11441 0x15f4447c087049d 0x22ac25e88b89127 0x2a1e1ce8b6292f3))) (q (q (w 0xc1a550c2a30b89 0x2aaa5b1c1f105c2 0x183c1964bd987d6 0x266303809898c7) (w 0x29562788a55144d 0x260a51fc60f147d 0x7ea1c9c38f0726 0x148c4044c71807a)) (q (w 0x9bc1b68bc49913 0x3ec0858662978b 0x6400e8726992f 0x602657c7c90026) (w 0x124c00c418181be 0xb41254cb1891a 0x1df417b4cb38072 0x32d608c8abe8efb))))))) (q (q (q (q (q (q (w 0x1492644c5771911 0x26343cc807905c6 0x32de26a834702c6 0x32e641a86511061) (w 0x244c3648a411691 0x32f652084b29977 0x207465fc4851825 0x330625c84d51032)) (q (w 0x330e24284bb1825 0x203a662c38712fd 0xd241a0880712c2 0x29b24b0c1cd0396) (w 0xe344cac2c9132a 0x6bc0dd87ef0f1e 0x8d41998c64998f 0x201c66382c50fa2))) (q (q (w 0x12ec6618819011e 0x16c0ae81c90396 0x2586079896102be 0xb143c78089100d) (w 0x258440e4cc38592 0x20c24b0ccb91982 0x258465cc8210caa 0x201c207823492c3)) (q (w 0x149418b80830d8e 0x72c0948123101e 0x12c02d81c9039a 0x13841c2897e998f) (w 0xcce199850c89c3 0x206424582350982 0x20c042878f100e 0x203c092852500fa)))) (q (q (q (w 0x16c0e481cb09c2 0x207466387ef0096 0x330c41886551042 0x25fe25d84b289c3) (w 0x72c18b86c91482 0x203c40e8cb9039a 0x322c41a4cb98252 0x201c40788310ca2)) (q (w 0x1e3a645c3490682 0xd943e881bb0592 0x23fc36983b1075a 0x330e0e583850632) (w 0x15ec40c8b471051 0x2da2663c1cb1316 0x201c16283b113ea 0x20d42ae838d198e))) (q (q (w 0x20c4663c6510c32 0x330c4078609103a 0x1fbc64584e102c6 0x32fc41044e19972) (w 0x13542698819103a 0x203a270c4e10972 0x17c43048c75158e 0x2072563c1cd0396)) (q (w 0x20846608ac7198e 0x1fbc3288655106a 0x138440583471972 0x138607989611062) (w 0x25861f38a7f166d 0x319409d8bdb0fa1 0x23e439487210d12 0xcec41884c90966))))) (q (q (q (q (w 0x37c2924ac7903a 0x85450a8a330612 0x71c54a8b43065a 0xcec30482df105e) (w 0x16642e58b9a966f 0x2854183863703e2 0xeba5cdc82f038e 0x2ac0b78187017a)) (q (w 0x1fbc0cd8199017b 0x19dc34b8b9b073e 0x1aac21287210d1e 0x186c2ee845d0966) (w 0x1c31f86411392 0x204c12c82570012 0xdec19d82df105a 0x10ec39c86d3166e))) (q (q (w 0x1ca428484e90a1a 0x19dc05e416f9832 0x137435584250d1e 0x1434284843b08be) (w 0x96412b8009000e 0x20a2004c82d1026 0x16042bd882516ea 0x2425c86190aba)) (q (w 0x1d1c398819b0332 0x1e043c286dd0d2e 0x254a004c1cb0f0e 0x13144b040bd9966) (w 0x15ec41288191052 0x94440e85810b0a 0x72c095804b0f5e 0x2084004816e830f)))) (q (q (q (w 0x2619d86090caa 0x130c0b7c6551041 0x49440e87af0012 0xcec05e81870a4a) (w 0x15e42638818817b 0x95e1af8b291052 0x206409584cd0f5d 0x2f3406f857f0a4a)) (q (w 0x208412b8a330612 0xb7c25c86190caa 0x95e403833b0c12 0x49429281191635) (w 0x20a212cc2df0256 0x2da42ae8567157a 0xb141d886d71436 0x32dc40c443b8c12))) (q (q (w 0x3443c781c5090e 0x11e454e8799006a 0x20742928c130232 0x2b1c3d7812b024a) (w 0x10ec5e586551042 0x20d405e880704ae 0xaac14f83a10fde 0x1c6c38b839f054a)) (q (w 0xcec30482df04ba 0x12e430c40bd86f6 0x2d5c0c38009048a 0xc1c1bd86090752) (w 0x207409787ef0652 0xb7c18480df0a4a 0x2f450a8a330676 0x2631c81c7105e)))))) (q (q (q (q (q (w 0x10e40c3c3571681 0x86410d826f0a4a 0xb7c41781c703d2 0x2b1c0b742458c12) (w 0x1494088843b8f5e 0x2f450a8a330612 0xcec16f81c7105e 0xc24519811c88bf)) (q (w 0x2bb2347c33b05be 0x25dc5914b418972 0x1e3c16285af0916 0x13c42ff8b41183a) (w 0x1f4434786551042 0x20a42b180f30396 0xea441288070446 0x914542845f002a))) (q (q (w 0x182441a80090662 0x28541848a33060e 0xb7c0e3882f017a 0x10ea004c6510676) (w 0x28541848009022e 0xb7c0e3882f017a 0x16bc41440098676 0x149454d8c3b17ea)) (q (w 0xe643f78a331496 0x9bc16289b7106a 0xc1c0f8880703ea 0x71c41780bd142a) (w 0x182419d800905be 0x3164072811c848b 0x286c5b485671052 0x10ee16283b10dae)))) (q (q (q (w 0x1ca422fc9191841 0x131c11185091052 0x149440c833109e2 0x44462d82591042) (w 0x9143e8843b0caa 0xe641ab88350fde 0x7c413789b7100e 0xc24183800903ea)) (q (w 0xdec05e8a151466 0x182416f882f038e 0x13240b740098676 0x28cc1af82c50d06) (w 0x2d0c07980df0a4a 0x9643d78b37100e 0x2f619d8009152a 0x20a40968b2b0fdd))) (q (q (w 0xd7c10f8525058a 0x2f418488f71636 0xb7c1968b43105e 0x2a543048b37100e) (w 0x20d205ec33b0012 0x34205ec0bd0ca2 0xa9c14e803508f2 0x2a743cc8c13038a)) (q (w 0x296412b8aff142a 0x33045198cb50232 0x1fbc40e8525071a 0x2b1c3d78129024a) (w 0xcb45a186551042 0x2a5430482df0676 0x71c05e8651106a 0x260048b37105e))))) (q (q (q (q (w 0x32ca05ecbc30275 0x29fc2a241c584fe 0x3540c480d0838f 0x72c1f385448313) (w 0x244184245839e 0x95e1e5852e8013 0x254a12cc1cf0392 0x93a153c3370232)) (q (w 0x2af221dc1ef005a 0x1940a04525843e 0x1e3e53184b28d1f 0x150a3e8c1f51599) (w 0x20be2d787ef968a 0x1b2452084b31039 0x203c0e581cd13da 0x2632888350012))) (q (q (w 0x195441084bb1039 0x113c1ee40098012 0x143a4f6c03112ef 0x113c5094a4b890e) (w 0x20c2531c5370a72 0x11c41fc40098012 0x2af64048a858aa6 0x2b1e0e681cb062d)) (q (w 0x186212cc9c704b1 0x2b1a4e3c609067e 0x202c0e48a971282 0x13441ad49418012) (w 0x20a4644882486b7 0x2b1e2778b96952f 0x209440c82590489 0x15ec2c085851052)))) (q (q (q (w 0x2440586030aba 0xbe427087ae848b 0x180c0e481cd15d6 0x106a12cc0091016) (w 0x1ebc4c98105159e 0x310c50e8c5b043e 0x209402d88291032 0xf8c2ae85670ae2)) (q (w 0x2da45288235101e 0x103c4de8a4d1556 0x1aec35e88ff11f2 0x72c16282590d6e) (w 0x2440586030392 0x19d45ad4235906a 0x29b428683fd00de 0x1cc426b861d0282))) (q (q (w 0x1af44e387690d0e 0x250417c880f0d6e 0x140e687af020a 0x204c0e781c9000e) (w 0x244058603105a 0x8d44038245106a 0x20c432886551042 0xf2c4738a96800b)) (q (w 0xf8c304898b1032 0x293455584ab101e 0x1af447f88f9137a 0x72c12c84e10d6e) (w 0x14004880b0c06 0x208441a8235100e 0x1641886550ca2 0x1441884bb02dd)))))))) (q (q (q (q (q (q (q (w 0x1e3048c9c800b 0x2c1a004c60f0a49 0xf1461b406f85ca 0x7264cf84a882df) (w 0x58a0e5c3e30839 0xf41ee41cd8106 0x16002881c839f 0xf0a11ac2870f71)) (q (w 0x115464142458776 0xa1e19d8b4284b3 0x254a1ddcc5d0469 0x181c01943c3866e) (w 0x13863078b048067 0x262292c60718b1 0xd0c1ef40998af2 0x19d62b38b5887bf))) (q (q (w 0x1dd23b4c55f1721 0x188c31547758c02 0x1dc625e87708c57 0x2d4a3d7c00d1101) (w 0x16243a847b98c06 0x201e25e8b3a8ea3 0x15623b9c6010ee5 0xf7a2aac5550bda)) (q (w 0x158c5b043df85c6 0x1dc62ff87708ab3 0x1ad23d7c07b0f5d 0xec5f446b588fa) (w 0x13bc212480b883a 0x1804297480f89d6 0x12aa409c51f03c2 0x1b2c18b42ef85de)))) (q (q (q (w 0xc5a40cc20905aa 0x82416a869f11fe 0x1d042e4852c903b 0x207411b85c99032) (w 0x147c10485630c02 0x172240cc55903c2 0x158c11b85590c02 0xbe22e4c51f0412)) (q (w 0x288c253481d83ce 0x30a2410c4bd0796 0x325c4074825800a 0x143018a6f0956) (w 0x20b6486813a9053 0x18ec00585b70d61 0xbe42f282d905ae 0x20c6002859d0a52))) (q (q (w 0x150a41ac5810499 0xf9c2a04881954a 0x17f24a0c51f121b 0x200a4a9c6230c1a) (w 0x1f2c43d88e306b2 0xd0c600435990ca 0x1dc10c824e9447 0x540068120952f)) (q (w 0x6b40d7817e8243 0xb7418b417f8356 0x196433e810c954b 0x46460b410d800a) (w 0x2b3e2e085548cfb 0x191e32386430bf9 0x2bae14782950bb1 0x21fa49dc93b13b5))))) (q (q (q (q (w 0x2f9c1d5487f85be 0x1902582c38705aa 0x16744c149e193c2 0x14297852d0882) (w 0x2cee30e863a966f 0x2921f8c6ef07e1 0x140b440a5800a 0x16e600285b882d3)) (q (w 0x1e42377c0051719 0x145074791800a 0x9d60028274941f 0x198a32cc0050cb1) (w 0x145394663800a 0x2e002800a94e7 0x1aca358c0050d61 0x1455146b3800a))) (q (q (w 0x198600286609547 0x260a12dc00504b5 0x145dd4983800a 0x2d0e0028b7c9683) (w 0x30aa5abc005174d 0x141c94b59800a 0x1df6002877c8727 0x271a002c005192d)) (q (w 0x8641284b618b02 0x16044644b6980ee 0x181c43a4b758af6 0x2e364e3861916fb) (w 0x2e462da880f15d9 0x18fc2ee8ad314b5 0x3ec5d64b9b871a 0x11742128691030a)))) (q (q (q (w 0x162c284850d158e 0x1b6c39886d30d26 0x2e9e34e8210830b 0x2eb206dc0db0331) (w 0x117424184250d22 0x162c25081090a16 0x19044e4863f0c3e 0x8d41c6869301b6)) (q (w 0x1b4c36d8731020a 0x11765cd838d075a 0x1b540c289470775 0x187c5cd845d075a) (w 0xe3432089c90c7e 0x11764828330830b 0x262250c10514b5 0x15dc2a9450b8682))) (q (q (w 0x1eda5cdc5230436 0x7844214bbb820a 0x23c1294bc39162 0x121c3d34bcb8b0a) (w 0x1b741d64bdb9156 0xe340c28c018f0e 0x305e0028424830b 0x147c2d7855f0fdd)) (q (w 0x196632c86729853 0x19ce0dd808902c1 0x1762615c48513c1 0x13ac5764c59890a) (w 0x312628f8c4898bb 0x1cca641c0ff1059 0x230c00e80130032 0x325e33184249917)))))) (q (q (q (q (q (w 0x327627d84f9195d 0x32de23d83e50809 0xc1c58482e30e4d 0x13a431b87ca9613) (w 0x33060f082f89973 0x273412880870e4d 0xbc1264cc38afa 0x15f42a94cc784a2)) (q (w 0x652664c5f90be2 0x2a4a665c28b0512 0x33362aa8a9383a6 0x2a22667c4bf0965) (w 0x85452b4cd1866e 0x1824195832f14af 0x295c4444cd3867e 0xce458d4a578656))) (q (q (w 0x26dc3274cd58232 0xc544af88e48c9f 0xd9463648e5870a 0xf1c64b495f8c06) (w 0xed630783b498db 0x10b429a81cf0a6d 0x2e6a0e7c5950b22 0x13c1fc442d8c1e)) (q (w 0x33660f0823c99af 0x58a66dc5f114b9 0x28ba66ec16101be 0x41409e4cdf8412) (w 0x338e344813c99c3 0x2062672c2270659 0xcba40cc69f138a 0x14b2620c32d1882)))) (q (q (q (w 0xb7c672466f8cde 0x8da672c609050e 0x19ac17b4ce79032 0x33a61f384048cd7) (w 0x8040f08a8d18c5 0xfc2546c23b047a 0x195446e43f18cc6 0x14dc638853499d7)) (q (w 0x16542c8826318e3 0x33b608a815884c7 0x33be088812302b9 0x54029805102fd) (w 0x2bee0298afa82ff 0xefa675cceb1185 0x33c60ad8115021e 0x9a446689590a6d))) (q (q (w 0x25662ca859104da 0xc4e48c8ad30625 0x23c2688129124d 0xcf4094832a99e7) (w 0x33de02a83fa99eb 0xcb267cc3831305 0x9e42964cfb85be 0x194446e427784ee)) (q (w 0xb7c2a7833099fb 0xd8c3594cff8c12 0x25541d54d0186c2 0x340e09483a892ab) (w 0x158c10481e119cd 0x3416045841e99cf 0x341e16b82d9141d 0x12d2036c65900d9))))) (q (q (q (q (w 0x13344cb465987da 0x43c0918c769a13 0x34362f883069a17 0x8da687c06b0479) (w 0x15c1fd4d11941e 0x1d6635987589a27 0x8fe121823f0a79 0x260a121c3810755)) (q (w 0x55c5914d158b66 0x23ec5564d17949e 0x12141f388e7119a 0x73e25d88a9039e) (w 0xe1c68cc9ff0c81 0x135430c860910f2 0x23542d784bb039e 0x22dc2ca85930066))) (q (q (w 0x1954461865111c2 0xb1467388cc839f 0x21e4425826310c6 0x73c1a08349068e) (w 0x1954461803311aa 0x24320e7c5950b26 0x24ec39485e3138a 0x16bc24285650a1a)) (q (w 0x20fe41f864084c7 0x130c488c9110965 0x89c614895899cf 0x127c54a801506f6) (w 0x33fc2fe854f0402 0x10dc134859705be 0xcc46a865111c2 0x16542c986551186)))) (q (q (q (w 0x414416454f8c12 0x256643184c30b27 0x238467388790a9e 0x230c0e787c90ca2) (w 0x218a2a7c8b70caa 0x339c43c833b0b26 0x13242a7865111c2 0x195446181cf0f92)) (q (w 0x80452641cf916e 0x33fe005869c8a9f 0x141a0e7c1cf11b9 0x101268dc4850982) (w 0x347e2958d1d956e 0x22dc690c4c104c5 0x235432a88c31a47 0x212c2c288a90af6))) (q (q (w 0x237467e88e1039e 0xdec67289589097 0x9a46738b1d10f2 0x16bc42582c50456) (w 0x230e0e7857911aa 0x4a4195817f044d 0xdec1c3880110f2 0x18dc1af8b291656)) (q (w 0x230c3e48c1509d2 0x33f447086570a06 0x9b41348597116e 0x8ac2c884370866) (w 0x2354282884b058a 0x22dc25d81cf0af2 0x2dbc3548a8c82ff 0x2fc443c8d0906f6))))))) (q (q (q (q (q (q (w 0x13340358485058a 0x157411585270b0e 0x1bd462c42279152 0x23541e285af0816) (w 0x89c46685730a76 0x2384199823d03b2 0x164403584cd19fa 0xb140e7855d0b2a)) (q (w 0x5fc45484851096 0x80455c8862844f 0x2004094832b152a 0xdec1c3838d10f2) (w 0x238411387c91096 0xccc466899719fa 0xb140bf88a9090a 0x348c46a42279096))) (q (q (w 0x33f4470817f1152 0x9a42b9822684d3 0x166c4c14227839e 0x131c11342698b3a) (w 0x5fe675817f1152 0x276a113caf10765 0xcce1f3826d9402 0x10ce0f0860105e9)) (q (w 0x5fa21bc3871781 0x14ba0bfc1cf0c2a 0x2d6a0e7c1e307a2 0x81c53945038d66) (w 0x184539453b9546 0xe2c1c086b08b23 0x165e2d785468b2b 0x276c37ac5e30a85)))) (q (q (q (w 0x20c67647c98b5e 0xa4414c85429003 0x212e103800a8533 0x218e1e284790831) (w 0x21e635681dd0d61 0x22a608d81130da1 0x129a32cc6590cc5 0x13d245bc3cf1756)) (q (w 0x8e227ac6ab0e4a 0xb1411d46ab8092 0x230e5078ab88e4b 0x23361b181e505e5) (w 0x235611181110e65 0x237608b83391365 0x25ba470c7ed10fa 0x2c824acc7c9165a))) (q (q (w 0x88c2ab499782fe 0x186c5da832e951b 0x13cc64b4af18bd6 0x8f2590c10709da) (w 0x21ea011c023004e 0x1f32013c7cb0672 0xf1c212433991c2 0xad615a8aa29653)) (q (w 0x2cb60ed836305e5 0x10921c8c61f0721 0x190431f84610c3a 0x166056805888c3) (w 0x2eae30f834b0c7d 0xade15f82b71545 0xad215fc4430b3d 0xd8468842b5857a))))) (q (q (q (q (w 0x1b411c42bd86c6 0x29cc55182b5051e 0xe24551428f846a 0xa3c11b42b586fe) (w 0x2092147c235141e 0xdfe25484ab087e 0x110e26d834d0df9 0x1f3a37ecb29094d)) (q (w 0x11c3554aa3836e 0x11042ed46ab896a 0x20f601a883c8883 0x11065ad84410849) (w 0x2ca60ea81d30659 0x101a5dac2d7051d 0x1c0a203c3e900be 0x2cd40928bc18256))) (q (q (w 0x288458d8abf03a2 0x21ec471802705be 0x5fc43287cb119e 0x288607c8b20804f) (w 0x9ba5f8c5a303f5 0x5fc3b1426f82fe 0x1db60bf876c8ec7 0xda21b6c17f06d9)) (q (w 0x5fc508436982fe 0x23de0bf88f69423 0x26da4b1c17f12c5 0x5fc50a49b782fe) (w 0x28ee0bf8a3a942b 0x222259ac17f1669 0x5fc009488982fe 0x660bf80188027)))) (q (q (q (w 0x2e4a00ec17f0039 0x5fc6584b9382fe 0x2f160bf8bc49963 0x193a669c17f19a5) (w 0x5fc666464f82fe 0x2a4e0bf8a92999b 0x1c0a0bfc17f14ad 0x33960ae8a578246)) (q (w 0x176a675c12f0655 0x6bc3fa4ced858a 0x743814cfd91ba 0x123465880131a13) (w 0xfb45394cb18926 0x348e3b085d29a23 0x14b2692c1f3049d 0xe941374d278a3e))) (q (q (w 0x2eee5dd8850874b 0x34a63d681050fe5 0x309a695c097007d 0x176a613c1f10b06) (w 0x106a696c2c10b3a 0x15dc6424d2f811a 0x4c00c8d089a63 0xd841b186b09a13)) (q (w 0xd6e0de835a9a67 0x34d63e0810510b5 0x854381836911dd 0x2ca4196812f025a) (w 0xb7c30683a3128a 0x34e61f484b49a6f 0x34ee0ea81d10615 0x1ed269ec51f0a5d)))))) (q (q (q (q (q (w 0x29c653887ab0212 0x34fe42e81050f85 0x18dc04d809d0b51 0x72c25a4d41832a) (w 0x23c20a8c1510397 0x1f8a6a1c48f07e6 0x1e2a551c9c11546 0x1e326a2c1af036a)) (q (w 0x351e6a287cf0376 0x155423c82b11705 0x86c2be88f1198e 0x1fc63f887d49707) (w 0x34de4018d370fd5 0x3326a4c1f11a61 0x6540cf836d0596 0x22320cfc097031a))) (q (q (w 0x1cca6a5c3e31912 0x9ba6a6c10f022a 0x6540c7809b02e6 0x7c46684d4f86da) (w 0xe7c1cc826e9aa3 0x354e64488d88733 0xc3c2fb81f11a81 0x5fa6aac3730612)) (q (w 0x43c0ae417f936e 0x1f5446e88389aaf 0x122c3cb4d599076 0x35760f48cd09ab7) (w 0x35c0ca82cb06d9 0x1eda6afc495013a 0x112c20d4895912a 0x44c08d87269ac3)))) (q (q (q (w 0x13444934d638f56 0x1fdc53787fc9acb 0x2f065e0887a9acf 0x92a62ac48918a9) (w 0xb9c1da4d698096 0x3fc4d987ec9ad7 0x354c44c4d6d81e6 0x354e1f183fd07ce)) (q (w 0x20226b7c2df0769 0x35c62be83b50bf2 0x7a405085f712d9 0xc3c0ca83091aaa) (w 0x86c631496d91de 0x33ae10c8cea9aab 0x1bf26b9c35d04dd 0x56237eca210cc6))) (q (q (w 0x1bf26bac077024e 0x9ba37ec10701f2 0x25bc42f4d778c4e 0x35ee2688ca89af3) (w 0x31b264cc4d11931 0x4bc39943cd879a 0x40c3314c6d825a 0x4b43934d7d81ee)) (q (w 0x28541cc8ceb136a 0x1f2c1e1887f157e 0x1f924dac2df0f62 0x1eb26bfc8cf1366) (w 0x28546a849b5936a 0x3606464882b11ae 0x15de10e8577049d 0x22da6b2c08f1ac9))))) (q (q (q (q (w 0x22de39d89470a3e 0x2e6a642c1f11909 0x2e6e3078c891336 0x562540cd4b1501) (w 0x352e07981091546 0x29e61cc8a7904dd 0x360e0ea83b51055 0x2a9a6c2c0770e01)) (q (w 0xd6a34dc2110d36 0xb7c42a435b822e 0x74454e880c90ab 0xda41cc8bf89b0f) (w 0xb7c3048309157e 0x15ec542855697f3 0x16142678618950b 0x362e4cd85529b13))) (q (q (w 0x36363f989b31005 0x6f426989f3131d 0x24a449f8b4a931f 0x363e1fe885f111a) (w 0x238a605c1bd1815 0xf1420d4d918ca6 0x2aa655485d89b27 0xcb4125827f136d)) (q (w 0x3fc3e64d958c1a 0x28ec4e88d978fda 0x23126ccc0f30622 0x12945a68d890a12) (w 0x18fc46785e30a5e 0xda410a832d06f6 0x18244458d871366 0x2a740ec82df0612)))) (q (q (q (w 0x19543814d9b81e6 0x14ba6cec12b024a 0x19546cfc8cf169a 0x4b43e74da18bc6) (w 0xdec07f8287003e 0x3684396863f136a 0x7644458d891b3a 0x1e146cd8a9d03de)) (q (w 0x1cec47c87291482 0x18e451d84b30e32 0x26d607986091b0e 0x36863f58c651189) (w 0x4943998c65003d 0x3fc3e04da38256 0x17341d74da58fc6 0x19046d18da50a1a))) (q (q (w 0x285410a832d06f6 0x1e146cd89b51b42 0x290436e873b0e52 0x12cc390871911f2) (w 0xc2451d81ef06be 0x361c16f8609153a 0x24b44dac63901e6 0x215c242850c9b37)) (q (w 0x1cda6d0c6091316 0x368e09681b1033e 0x1fcc1c683911759 0x1a4404680411b46) (w 0x2d6c3ca8b5710ae 0x2dec274848508fe 0x3054563850d14da 0x36843da80f70206)))))))))) (q (q (q (w 0x290434b87290f0a 0x3cc259872111f2 0x1a46432818310a6 0x18244c58cbf10ad) (w 0x18642bd885e975b 0x216c42b84d704c6 0x3686156899a84c7 0x35c41da8cc90656)) (q (w 0x1d2c4ac4d718436 0x35c442f8cbd0f0a 0x216c3488bad04c6 0x18e40798d871b36) (w 0x129a131c9b50c12 0x294c4a3898b1502 0x216c63284f10e56 0x98c3eb8a71125a))) (q (q (w 0x238a131c9b50c12 0xda410a832d0742 0xb7c4d986090612 0x17f407583c08743) (w 0xcb410d86918872 0x18ac59a89b7050e 0x2a7455f81ef1b32 0xb7c44583a10c12)) (w 0x361c131892501e6 0x26381e6 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1842008535035191302),(3,127557845835929),(4,8781695141208258961583),(5,1823994134176776196),(9,119860593524869),(11,89620802109591),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(17,10920940892388331790341),(19,76167787439475988288143384),(25,1071984270166999137),(44,59847953106111429574983815),(51,314467903065360476801484398609),(54,178283313818643190094904737796),(55,75564874335441879613825181),(76,127007083397273),(82,5801031609882269859949141830017028),(83,9076838540031285583911),(94,396350856095801364),(109,1288063580368969747),(110,1878028534149185555),(118,100067639189659),(120,436896997979889693),(134,163423802254450952530827460612),(144,98966516703367),(154,100066162565253),(168,56829202836544340738044535966068834391),(169,436897547265941533),(171,2941225),(179,287234733948715500241706098724),(180,2150128559605231334346751075393563),(183,129757876101189),(187,2548009),(188,9224371956933029240979),(189,8191196642473344655502),(191,77075810226505036154028182),(192,8191075032088595030158),(194,572010483016966175),(195,74357276694911356073320595),(196,62870636581021727692275848),(201,572004986331258911),(207,2821343744180241810753128682455294829202047109),(209,628941247145531512119742349454),(212,1531305794707619928),(226,57128534157826009028796549),(227,31435871780660690542968870),(228,1391676062706630676),(229,846821112538636527652028743767),(230,65288783422205408773832837),(231,107598678058756990325563397),(235,124804368744580),(253,810742502202318980),(254,68915560935102388437680260),(255,1026919682631049348),(264,10846928735012546469894),(265,10847144912193109417990),(274,819750800968704134),(275,3246897199340480266248),(276,1035927981531652230),(280,8412530502476195242009),(282,548888),(287,8707894634869595381927),(289,1441221703773937712),(290,224307217989731),(291,6936791021115222950025),(299,107598678058756990325825572),(300,16913375373),(301,1769972931565568044),(305,30575956002469329370880668267425726485),(308,269902968825080357342314709038),(310,4686022490507520434246),(311,102266259734690),(314,3969690553638714945877731433676775144420655140),(315,107598678058756990325727277),(317,128452353101016640017170444),(323,104465887043719),(327,27038962371691806019827908198121344988148683292676),(332,13208337187768711503919),(339,824258248953766021),(346,1783483730783207455),(347,1783483730447704105),(350,3300654586388159899675400504979053442463055876),(351,1639370194458222636),(372,29319698081412988824395796),(375,8458606640825978209645372193021989),(377,1387141674136010772),(381,16576921686),(393,15238406790591724052518),(397,1108009767241474203),(402,38386973837475527650574367),(403,7674552683927042113669),(405,855785096552431766),(409,4686022490507520434249),(412,76776124413251055037677592),(424,1135011022027194523),(428,9297726496392966553624),(429,68009493773202370898141337),(436,851279847053607069),(438,1139514621251829917),(447,56494542827987555073916949950638374916),(456,210015244214303),(457,2576128490155799620174094440783916),(459,945882303675257345175426809886),(460,860288145685758111),(464,455617249491749862538482974846),(466,9408699767386824523935),(474,8523224525002509721750),(477,186922882850869),(478,887298196832829572),(479,896305396087570564),(480,950348591616016516),(481,824258248953725061),(486,262470492037462823644113813510),(489,11953940561512800755716),(493,905316444572688532),(494,112163609419908),(495,1031423831812808851),(496,125358017388676),(503,12027664488512367419431),(504,252563344724350999821138575364),(508,113263121064070),(509,126457663250566),(515,812120101089538250969568321543),(516,314467903065360476801484333064),(518,169880452784198),(519,3481897),(530,15053020595190753755202),(532,923326993851793540),(534,1071983720276615337),(535,932334193106534532),(537,11363649245956354228265),(538,986377388634980484),(539,38387232159432809294143496),(540,15436906723),(541,70124486754712069675851909),(544,67798091974239577311694488451628417072),(545,1837537925454864445),(557,886471457437845056170933026895),(558,609138438975003848568770707606),(559,227057674805279),(560,1010274529158593919472804315198),(563,15680227902597896912910),(591,14631461010),(592,4279923881266418958361),(598,35062427851554095318466580),(600,33249297426094277486370886),(623,1891578919879663642),(624,8523224525002509770911),(625,4279914870218672177172),(627,169878707691570),(634,262472305979671133941301526556),(638,175925887311889),(641,262472608100405034161413668908),(645,127007083389081),(656,4381498181901893501738094787100688),(658,1126026915805282482),(665,1049447026616762533),(669,17613609726801645310645872814238875652),(677,1108013066178961561),(678,76169374120719644240347284),(679,1396207702229049397),(682,1071984270166769830),(684,13208364209366676987945),(699,69823915520285844989608071),(712,119988322751631005075972102),(713,48384350527513),(714,1819524075560099884),(715,13208440771110232440870),(719,1639370194458083372),(724,130307430383788),(725,138554371571884),(732,314470321470415540720478142508),(734,13503584176538181550126),(738,139654017433774),(740,886454532439467932373360123940),(756,1878068122608222258),(759,522466313918402277334697787524),(765,98966247776308),(784,1783494729926393914),(789,9408969982265559056532),(790,34088551841830),(791,17047494782),(803,1148549311787319474),(807,631424986976139917556459077794),(812,1012738319093443759446482370564),(813,1148548762434330850),(814,1108013066782941337),(815,102768066315863741914873909),(816,1751958533056086060),(817,1842008532686258180),(818,7748447747163028619411),(819,436899747295830041),(820,819740900598718518),(821,945879281988136329225550864404),(822,436897548205604893),(823,2353026940507877404979661744947236),(824,2810177),(825,65288783422203759506407569),(826,13208440770560342286377),(827,3350799),(828,3514641),(829,14499618272979467206722),(830,65288783476248604302254213),(833,396349755778867220),(835,3514649),(836,3547417),(837,3186971),(839,10330573020586223763473),(840,5071211536933893157950656540098692),(841,3383583),(842,3726634156193246076957),(843,3547423),(845,17614096554156082120619037040904036358),(849,9076816013242425368754),(850,2353017036080758031747494563053604),(852,3547433),(853,846840451219170722520232132615),(854,14942340130748496445506),(855,163283382509576),(856,1819512527466643500),(857,1842030525603495980),(858,15237582610421116428361),(860,2531609),(863,3547445),(864,7416352313389977116820),(866,3137847),(869,3547447),(872,1026900988382969956),(878,3547457),(879,7969930299079092404295),(881,2150183033198643116711202311913476),(882,3318085),(885,3252551),(886,3318087),(887,520009945263137000742232925061962292117548),(890,13208422760010325221414),(891,180875569061958),(892,17114824800),(894,462803294968573465383741057093868472934406),(895,2089056),(896,900800198816596040),(897,138548264091780),(898,1143994578694602878),(899,80273342496854),(900,819735405523927094),(902,8560262138230790037573),(903,3449173),(905,3481957),(907,9076874545743393079471),(909,9076626847213997645974),(911,257522661258232982507797012518),(913,1035908187637710950),(914,1333122667058085896),(915,684627416702812184),(918,210015244730399),(920,3514721),(921,1008886589873487968),(923,810728206269186100),(925,3416421),(926,7969822190145161576581),(927,1607848844820414532),(929,65289410679057909577621637),(931,3449191),(932,3481959),(936,32946918338680239438708780),(938,657604719426961424),(940,1652879341253935148),(944,3481969),(945,8523251547150365327510),(948,1612358492500041798),(949,3984893076825209905169),(950,9298190461721243885704),(951,15100739608),(952,463926292795432996),(953,881506399244266231986032812052),(954,107598382910851808959569961),(955,126034354072493372836585513),(956,138548934582325),(957,3137893),(958,419247152002633912475140212974032112369668),(967,396364599655809062),(968,419247152002633912475140212974033521770502),(972,68915560935102388437680265),(983,69823878703367138647023751),(988,1878049427688955924),(989,65289410679062857581273238),(996,14094924830806664601638),(1000,9335097462319832539309),(1001,170427993702431),(1006,8560329705973257527462),(1015,38387453524891685070815270),(1016,6198831172421740118044),(1024,55616823422432118175875205),(1027,572013783363952678),(1028,8560329705973257527465),(1029,70126110225834137407889544),(1031,15053020599040051101762),(1033,107598235332395619655786537),(1034,188570405363762),(1035,4624924240484863793642370216673428),(1036,10957829906074121445417),(1038,93091568209844249846513669),(1040,287233524912174886024311808008),(1042,247610980104290664207699984388),(1044,462801633332184017381191570540257448730630),(1046,48384350298132),(1047,4685941425714898649126),(1048,34896786078918599300897513215550120766471017644036),(1050,8449437544858776813732),(1054,98967322140813),(1055,572017629976780850),(1061,122406174453919455710953476),(1066,623996135526964035617270497428),(1073,7969898772228406386757),(1076,1491011),(1077,105015240130704),(1084,17614319690372888063741565640026431525),(1087,846777347407683732),(1088,886458763938104537795170590758),(1090,8449437547607555735699),(1092,77075810226508334890238102),(1093,1031424932129874068),(1094,8486403092793753395252),(1095,70125113957521374682841221),(1096,1035926878865449012),(1097,69822882502617717389164677),(1098,819740904289386517),(1100,1144039663100477509),(1102,139650191056927),(1108,8412530535465772695652),(1115,126034796807881184953172045),(1121,402911936794673563889425295793762731180036),(1126,1387164214124453908),(1130,4685791270896170439204197865914464),(1134,1139511323186667673),(1136,76776124413265903276703772),(1138,32989040230431),(1139,1540287703919812681),(1140,1540287703315832911),(1141,2892057),(1142,9076653869361651949718),(1143,6936804533563372576901),(1144,69823140833611887920095368),(1145,3023205),(1146,227055057428550),(1147,626453277144609765429198618758),(1148,3383639),(1149,2810185),(1150,3800425643785031442473),(1151,3383607),(1152,572005534879096857),(1153,153940822523929),(1154,1071984270166614182),(1155,153937466564628),(1156,1720444884832018494),(1157,544759509646406076895413289100),(1158,108202919607636519910301769),(1159,27717001271),(1160,69824894656567),(1161,170428463505461),(1162,12544308438262644023316),(1163,15200572028682915881030),(1164,3383679),(1165,689133764974657566),(1166,188022327418950),(1167,572005537026654263),(1168,855784546461016217),(1169,139100301541428),(1170,12080627764),(1171,68010047175512486482985096),(1172,13208364209916567396422),(1173,119303454654488),(1175,12080382004),(1176,2810197),(1177,187472638828614),(1178,127008962707640),(1179,621503028255454755554388623508),(1180,4686022494356415152216),(1181,4686022490508124422224),(1182,15033417824),(1183,2941271),(1184,108202919607636520111628361),(1185,9408668240539762811030),(1186,9408668240540568117398),(1187,3416405),(1188,2892117),(1189,2892119),(1190,194069708595270),(1191,2892097),(1192,176478126538832),(1193,9408979012556504359090),(1194,169878707732528),(1195,101715093651496),(1196,945894395664112099662886666343),(1197,210015244730423),(1198,176477522042888),(1199,169328347856925),(1200,3800484191130882744358),(1201,105015844151461),(1202,1112492474403037332),(1203,26599061472351928090566676),(1204,977380085454143540),(1205,67101249760377172994998414),(1206,5131994380167460923530758541516948),(1207,210015244574782),(1208,61151627840759840220136887035982643248),(1209,3137905),(1210,3023207),(1211,130305551278212),(1212,16913072217),(1213,118760746180777),(1214,107598936367218867256721444),(1215,22952026199),(1216,436897548205686854),(1217,262470492037476332793191841836),(1218,74355727132375419045724295),(1219,846777897163325587),(1220,12654961887705280823366),(1221,135253420482713),(1222,65289410679069454651039877),(1223,4563997778071080701759773555744820),(1224,21476401200),(1225,139654017458350),(1226,53332220035089),(1227,626473526762809314453939830934),(1228,574471886044236158666949132424),(1229,139654017376430),(1230,3416373),(1231,2793781),(1232,12581201904967103053844),(1233,35062095702055134022631444),(1234,3246933231987669106708),(1235,119307279974472),(1236,287234733948715503540240941076),(1237,287233524912201908171026235412),(1238,1535780805422022736),(1239,396349755778867208),(1240,8781695141206178586793),(1241,9334881264245931221140),(1243,1148522920622260386),(1244,3137857),(1245,20737130544),(1246,3514709),(1247,3246933230887956152340),(1248,725165861937872926),(1249,1044936279962443912),(1250,3383655),(1251,127557845835945),(1252,210015244476478),(1253,70126220762169645747732615),(1254,8523301086745796616327),(1255,8523404687681248616600),(1256,9371635123209427206198),(1257,10920801280799883444249),(1258,571990141716283430),(1259,454896551270359060),(1260,123159866572825),(1261,210015244730471),(1262,65289410566464070132859025),(1263,62870046267194771252543621),(1264,4685968447861210726448),(1265,3137895),(1266,67102393467516392284758158),(1267,138551887667289),(1268,101708449873944),(1269,900803494868099096),(1270,130305551278217),(1271,1144019320592203934),(1272,2531625),(1273,65288783422205409042309253),(1274,2629929),(1275,1585320401322975257),(1276,841868142127126952720231464980),(1277,139650795937950),(1278,3449175),(1279,25703415895),(1280,210562383011910),(1281,175925417607197),(1282,175930383663135),(1283,3449161),(1284,31435650374691410768592904),(1285,257520848017082022251635195912),(1286,31435650374691410768609288),(1287,2150190453584585897409895756611588),(1288,9298203974172413624516),(1289,76171071437359852419358856),(1290,1139514621721690274),(1291,163283383017542),(1292,10330573027183293431813),(1293,3449129),(1294,127008962560166),(1295,228704928858192),(1296,32039965665502439871258630),(1297,6936791021115223023769),(1298,86871620378757),(1299,1531277205525930013),(1300,4280081524847912026180),(1301,9335097462319832735940),(1302,9335097462319832735908),(1303,1396149973036736550),(1304,1445708812874612816),(1305,103366375415941),(1306,4686022487208985493535),(1307,628940642055360348704992313486),(1308,1878056576125435977),(1309,628947895684105556716598509716),(1310,1531279404549349396),(1311,9224412492627606724791),(1312,3514711),(1313,2810167),(1314,846777897163399315),(1315,1878064822462644244),(1316,436899747295903804),(1317,12986944727638820331537),(1318,1396185707164639270),(1319,89464348029142593159110694),(1320,10920927384338698674214),(1321,436899747296108614),(1322,53332219961373),(1323,9297875169613139984516),(1324,9334881264245931221125),(1325,4279923881266418958356),(1326,846777897163571333),(1327,21475344425),(1328,1148555905367113890),(1329,623991905946996007482464436360),(1330,3247018808627060686886),(1331,3514697),(1332,2695465),(1333,2810153),(1334,193520556769297),(1335,1531279404817907785),(1336,98966516727829),(1337,1787965337157812228),(1338,522468140216147988),(1339,1108011416911683768),(1340,4503148070659668846165739286274198),(1341,1108011417515663544),(1342,1261056276927029265),(1343,197368243478598),(1345,1026930678417629238),(1346,74357461319985226348544134),(1347,77078245219249011094184093),(1348,846777897297813668),(1349,33249297426088779860983846),(1350,74357498236005667501957255),(1351,1950092727203282982),(1352,4624934140076169162931527503552660),(1353,1040433780048076967),(1354,104465887043734),(1355,70124486763719268796407943),(1356,8449437548707872874653),(1357,9076694401758298259591),(1358,100617461989524),(1359,257520848017082022251635179528),(1360,139654017433777),(1361,725163659088871452),(1362,170427993604115),(1363,14610298737421724516418),(1364,1589831148581290032),(1365,188022998622278),(1366,12101519024299711209542),(1367,15301853284),(1368,33249445004553216240173104),(1369,103669226351078687398985736),(1370,35062427833535297956847636),(1371,2924873),(1372,1333121018595975206),(1373,1445714860993806384),(1374,4990047236500344252625270697410694),(1375,828761849185280148),(1376,1387137825643986969),(1377,3481929),(1378,287233524432473962368288849928),(1379,193520556769357),(1380,66497856775238581375606917),(1381,103366375415972),(1382,9335097462319832473764),(1383,9408884439712303276198),(1384,841869352861222924866036629524),(1385,210015244238899),(1386,1535775853122846728),(1387,188572149948424),(1388,188029843734615),(1389,127008694149304),(1390,27917778992),(1391,1950087779065298969),(1392,187472638320660),(1393,102767992528900092735529048),(1394,138553766780969),(1395,522468140215640084),(1396,522468140215672857),(1397,1657381842846081063),(1398,522470889263661076),(1399,3449113),(1400,115461676867485037076070527),(1401,99135754568064471178706952),(1402,396350855290494996),(1403,1855543526596149296),(1404,436897547735474196),(1405,7969822193993922060423),(1406,4280108546445609082900),(1407,65288783476258500376731781),(1408,1607845547359404080),(1409,6936804533563037032601),(1410,571990141716308016),(1411,75564874335441879278280861),(1412,465521072037465284897932361752),(1413,15975348768584749056008),(1414,9076843046387410083975),(1415,1022420481855627428),(1416,1022418282630906004),(1417,8523224525002509566087),(1418,67102393539577835217404049),(1419,1396172513025081391),(1420,1135011021691650204),(1421,8449437547608159715461),(1422,69826370846768),(1423,572013781686124592),(1424,262471398731795987425350795270),(1425,13208364209916567396390),(1426,8523251547150365401238),(1427,25703407686),(1428,1107989974287311011),(1429,572013781551808543),(1430,1387137825308483604),(1431,1843286),(1432,9076626847213796245567),(1433,67102172214685994126139542),(1434,77075810226509984157679766),(1435,3969690553971082799482829887041415022196932644),(1436,572024228791640095),(1437,210015244632155),(1438,138548129177641),(1439,6494006103054195196039),(1440,1819512527466668073),(1441,14647975850803988865049),(1442,197370860912702),(1443,4685936913317500534822),(1444,22951944265),(1445,1540287703315832905),(1446,138553767559237),(1447,125355601207437),(1448,1878056576125435972),(1449,1878064822194044948),(1450,10921224649951651635236),(1451,2150158270771006118223683948429316),(1452,68623971410886438107263640149265203244),(1453,15053020599039849799746),(1454,42041460300838040539006814173208412305),(1455,13577299091390624038989),(1456,125908578394281),(1457,8449455565305607004329),(1458,21475328041),(1459,202317321011248),(1460,70124486763723117422649479),(1461,3023129),(1462,238050173198344),(1463,237501021880400),(1464,99139259480963673854910532),(1465,572010485097627710),(1466,128104446869604),(1467,12544308441011691651140),(1468,170428463505427),(1469,193520556793944),(1470,135801900679222),(1471,1589834446310932500),(1472,995359295833571348),(1473,500934029643254321497614672558290308735080),(1474,8560118005450527875111),(1475,1720444884026318879),(1476,62870636594536924620849285),(1477,1396183508611162150),(1478,8560262128887155966006),(1479,1657454962383061072),(1480,8275537590122804443003805210525716),(1481,539803519761609985081052635269),(1482,435807185773826451725500874887),(1483,1585320401323098189),(1484,1261056276927029255),(1485,9371986446864738533545),(1486,846777897297813541),(1487,13134604256868827963428),(1488,1139542110049312935),(1489,1261056276927029253),(1490,107598678058756989990314020),(1491,14905212431228647825414),(1492,25636626539),(1493,210015244230715),(1495,108312969494662),(1496,12544308438262710738963),(1497,257518126310462717474587705352),(1498,221503179748899274914328829243059228672316329710108676),(1499,13134604256868827963460),(1500,1720444884026376251),(1501,819754098428919829),(1502,119860593524822),(1503,11843278096073809510408),(1504,9297848146915528572982),(1505,1026913079789002789),(1506,76473265944715673285705885),(1507,84930876147055783683063816),(1508,210022760964218),(1509,7416419876731041906841),(1510,8412562074958963245224),(1511,99139185693987378546917384),(1512,6936696433977169379421),(1513,2941239),(1514,170982581846078),(1515,210022760964158),(1516,1540287703919812687),(1517,1135017066924613713),(1518,515031419242265535929763594376),(1519,77078245480477032680317118),(1520,103366442524835),(1521,154487893983312),(1522,3579064711049004613640),(1523,176475777458226),(1524,70126110225834137407783044),(1525,609136625549358428175966994566),(1526,8560262142083443769477),(1527,69823149563952),(1528,76473302878739515617616004),(1529,197366498385958),(1530,69826370732063),(1531,522470888994742292),(1532,455617249491749862538617266324),(1533,122608969900183),(1534,14631461015),(1535,515044718053547161499015979150),(1536,25703202876),(1537,549707643026093256057979797638),(1538,557139212270719285252192338054),(1539,1724945735277625394),(1540,65289410679057909309145233),(1541,8301863581822666064020),(1542,235304012070974),(1543,1914090321751965744),(1544,609131788111892360949530787975),(1545,53332220239952),(1546,53332488683607),(1547,262470492037476332792856092678),(1548,27716681815),(1549,1860043277463117897),(1550,7969822189595405721735),(1551,4686022487208985436191),(1552,210015244574751),(1553,33249297399069381187207216),(1554,7969822190145161560199),(1555,69218419646861845674139796),(1556,572013784303386662),(1557,38387453524888384858210352),(1558,188574767890494),(1559,4685936918815998287934),(1560,824256600089026713),(1561,139099496235048),(1562,55616491367525793297211525),(1563,129757876101316),(1564,3691814546196360548097185681571974),(1565,1040457421293019271),(1566,572013783431176223),(1567,15237474531176885067814),(1568,609136019573626447386241253544),(1569,130857387728993),(1570,12654934865557425012774),(1571,1724939137671037008),(1572,287233524986002395265082097684),(1573,3800484191129942917140),(1574,1657439569220272176),(1575,10551956479016163336221),(1576,1616862093402554430),(1577,8449437547608159789189),(1578,1657385142991790097),(1579,13134604257418516668452),(1580,13577299091390355546160),(1581,125907571761305),(1582,522470889196552212),(1583,15237479035876762239014),(1584,127008961847393),(1585,8523251547150365376678),(1586,193520556761117),(1587,8449455563656138137748),(1588,8449455562006065258644),(1589,67103094659984316997820566),(1590,8264965591174996852832),(1591,1067452079008948356),(1592,71335183677961894102401192),(1593,1720444882080219185),(1594,846776247694598292),(1595,55616823417926319323906193),(1596,175926021529617),(1597,76473118411324069437014148),(1598,287235338559212775893325447236),(1599,4685968444013457047614),(1600,15385134060406556778549),(1601,48384350330905),(1602,8560329707622390735017),(1603,68010194893607205894095007),(1604,1040457421293019305),(1605,1008926177124515936),(1606,170432825581618),(1607,138554371571901),(1608,1108012516423172265),(1609,1657385142991847465),(1610,1914090322020401200),(1611,262470492037476332790507159556),(1612,68009493665100585403318407),(1613,70126220762165797121491079),(1614,9335047910074916995096),(1615,10921224649951651635208),(1616,9076626847213997572246),(1617,70126147164355531113824388),(1618,96723142191511198560862256),(1619,70126220762173494038659208),(1620,65289410679070554162667655),(1621,29058629680),(1622,69825901084720),(1623,981897982155882520),(1624,1135030815786934473),(1625,6789194545579406041221),(1626,6789217068525815013509),(1627,812120101421584155593287475268),(1628,9224434989731129565208),(1629,391853303916847157),(1630,28790423639),(1631,53332220239945),(1632,93091568209844249846685716),(1633,4685734325956410308188818986123288),(1634,170982581395504),(1635,8560118009301034123397),(1636,8781690621112601616550),(1637,8744747577974843482260),(1638,71939646596761015184359593),(1639,22951944217),(1640,846777347407683748),(1641,7010587001310781128854),(1642,8449433044008532385925),(1643,113263121064073),(1644,89464348029142593159110664),(1645,1112492474403037317),(1646,7969822190145161552008),(1647,11437445230550093045801),(1648,1261056277732335624),(1649,1950107018840932360),(1650,5111702065833683607646456163385476),(1651,572010484828921881),(1652,812120101642945084477869203524),(1653,7010591510957722427527),(1654,1657384043480219689),(1655,65288783476248604704972947),(1656,4381493223491795752567348965474438),(1657,68009493773203470409785497),(1658,7010586999661312336025),(1659,126457663250583),(1660,2150158270771006118244577152786476),(1661,9076653869361651949734),(1662,76471236537145840095379486),(1663,1328598175166021636),(1664,1842030525804879918),(1665,76773837039535257325609111),(1666,70125667467947571359719569),(1667,2150190453584401461496005454520324),(1668,138553096519884),(1669,55616823417928518548480145),(1670,1112492474403037348),(1671,89464347903039054343864345),(1672,119989688017883334430572548),(1673,126457663250599),(1674,2251609940426824538008949281472556),(1675,272378244514577812723161440294),(1676,572017631721873470),(1677,1585320401323089993),(1678,107900466719733738002497604),(1679,19275996696640531701773554442528407620),(1680,572013784035156041),(1681,1914090322020597808),(1682,70126146975189502417502341),(1683,107598678076773038438522916),(1684,810734804546076693),(1685,59243416400319521383055493),(1686,1657381844255637549),(1687,70125372288515545213771921),(1688,1040457421158686884),(1689,1819512527668027438),(1690,1008905282778824725),(1691,631425589151405739210627596316),(1692,1540279456911400967),(1693,101167217795220),(1694,107598678058758090038738980),(1695,1026919681288339477),(1696,5132068668660404439587100711616657),(1697,69823103940122639177228424),(1698,725166961448943632),(1699,725163654659670032),(1700,1040457421158785193),(1701,455608181404255965171113246741),(1702,8264848494286016135264),(1703,5131994375935408803559223275454609),(1704,1031427681043259561),(1705,628928854548787547234030379077),(1706,8523251547150365376681),(1707,65288783381671362860073107),(1708,76470756885714495001133084),(1709,819734303528853558),(1710,846777347407716521),(1711,344402313252265481938918461655029602459784),(1712,71637415024765417651994760),(1713,6678405983748827086872),(1714,68009493773195773157253270),(1715,102767107283347884472991774),(1716,55617081717386495296462983),(1717,8523224525001905586323),(1718,628950011304289882315237302293),(1719,8523224525002711048342),(1720,76775312846615698860220566),(1721,619027450555899340452879679642),(1722,55616823422433217687486599),(1723,1139548706112372898),(1724,14094348399192962482228),(1725,68009493773203469805756551),(1726,1842008533156143110),(1727,68915560944111235617292316),(1728,69519986951419356649406564),(1729,6789226070776596316262),(1730,60452526669359389095264328),(1731,100616253898804),(1732,1108009216881655977),(1733,628947897455209185316324098214),(1734,55617339922258982452232222),(1735,4665399900503324351488412086771764),(1736,16913277054),(1737,8560226109437932273733),(1738,42372976196676532995588376372647837832),(1739,1144000077460652053),(1742,1013410531741196420),(1743,881489478710442558681867108388),(1744,139654017376447),(1746,1008892088639291413)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2566788,get4 s2566788 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2566788 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x195432e824110a9 0x18fa120ca9d0c12 0x12cc1bd8a410f0a 0x26d621f84f4925b) (w 0xe7c1cc83691ab9 0x31942788b7e9503 0x11942f1827496ff 0x2a42d8846684eb)) (q (w 0x4945e040a987d6 0x2a741b481ef0e36 0x45c46e8a231b0e 0x119e30482df0622) (w 0xe4432084dd04e9 0xebc0cc819b0e5a 0x1b7434b873b0f0a 0x333c39087191482))) (q (q (w 0x233c44b8d8d14ea 0x854196837b0f96 0x7641af8369051a 0x26cc54e830917f2) (w 0x182416f8d871116 0x35a4098427588ce 0x8541968a81053e 0x2eb630482df06d2)) (q (w 0x44c1b983051066 0x17f410a8d7697f3 0x75c38183c1065a 0x2cda6aec12f0732) (w 0x178c30e85b70b6a 0x1e1439683910c82 0x12cc38c8a410e76 0x35a611a87c30f5a)))) (q (q (q (w 0x94423c82b113c1 0x16bc1e285850836 0x147c62489ab0fee 0x2aa6bbc7fd0ffe) (w 0x13d433b8c130176 0x11941db843f084a 0x12ac32084dd0536 0x1e1409c81990336)) (q (w 0x29043448697128e 0x29d466787210e32 0x109c1f08d428157 0x195426b886b1542) (w 0x15ec30c82510aaa 0x2ac4018d770177 0x2a6c025837b1ad2 0x4c402082870432))) (q (q (w 0x2f840ec81e91aba 0x46c5fc8acb1aa2 0xb7c13182750226 0x18e423381830c12) (w 0x17bc0eb86a284eb 0x2a04089811b0752 0xcc40e982191476 0x18e413a8a950e36)) (q (w 0xe8213ac60905be 0xc145d643a19b0e 0x85453043a98226 0x75c1e0832d0bfa) (w 0x17be09783990e0a 0x31244568d890cad 0x26ac6c488988cef 0x15ec2ab851d0cae))))) (q (q (q (q (w 0x19de468867711b2 0x32c0638bd114e9 0x9444b1886b06aa 0x22b41e285850836) (w 0x76428f8c491356 0x31c05d88d8818f 0x12c4db88d10cee 0x4c414382191536)) (q (w 0x35440ec81e90bde 0x182416f83a91596 0x2ca205dc11b0226 0x2ec41b80170746) (w 0x7a459a40178c12 0x8641b487051596 0x5c38d833103a6 0x9d41d081130236))) (q (q (w 0x182416f826308ce 0x7c5fb8732802f 0x7bc092812b0482 0x18c42fe40bb953a) (w 0x222c30480c78872 0xfe2065c2df0612 0x155432a89cf0826 0x9062bd861904a2)) (q (w 0x182409880eb0196 0x11941db8c968197 0x12ac320802502ca 0x1e1409c81990336) (w 0x29043448697128e 0x13cc27687210e32 0x35dc0558a75199e 0x2a6c02582510af6)))) (q (q (q (w 0x35a438b80cb0082 0x15341a78a1512c6 0x18241bd83290732 0xb7c55f83091116) (w 0x5c05d8a9d03b2 0x24dc348402584c6 0xcb405dc2150436 0xc240f78025050e)) (q (w 0x182416f888b153a 0x322c32a8d08804b 0x10d4214842f16fe 0x4ac08c801f803e) (w 0x7141cc40cb81be 0x201c45541658652 0x235c5bf88c51b12 0x85410d8a150fd6))) (q (q (w 0x28940b2832d0402 0x37c065811d1466 0x182416f8263004a 0x340c08e4025802e) (w 0x9941358d3b1652 0x1824012801b0022 0x7a012c639002e 0x22aa00fc1190222)) (q (w 0x2dfc4628d89168e 0x32e30487eb11ae 0x10e407289970bf9 0x2b2c6a8811d03d2) (w 0x7c0658a151466 0x8040e982191476 0x2a5438d833106f6 0x98c31c80251ade)))))) (q (q (q (q (q (w 0x7e00b860905be 0x18ac0eb83c10bf9 0xc444e881250256 0xb7c063402585be) (w 0x1c5c07582410c12 0x26dc50a89630e0a 0x222c1968855069e 0x9416f8abf0612)) (q (w 0x2ec3048a9d03de 0xb7c184888b0c12 0x22b2012ca9d03de 0x15ec2c288d91892) (w 0x26dc4b188d104a2 0xa1c10c804b069e 0xc2455f81d9004a 0xb7c6c3888b153a))) (q (q (w 0x5146ca8704804b 0xc1406f82df0232 0x4740b281308177 0x26da05dc0df0176) (w 0x28cc565870503d2 0x182416f832d0176 0x13c437c40bb81be 0x13c460a40c795fa)) (q (w 0x22ac6c488c50197 0x238c69b88d7018e 0x1c0c08c8a25032e 0x85406f8609142a) (w 0x98c01280bb0436 0x1c0a05dc017003e 0x1c140eb83c112a6 0x37c16f80bb1466)))) (q (q (q (w 0x98c00b801f004a 0x34095811c8177 0x19441bc40c781be 0x97c135883717c2) (w 0x98c01280c70176 0x1532012c01f002e 0x135a05dc309142a 0x14f430c8253082a)) (q (w 0x22aa0b2c5810ca6 0x71646b88cf12c2 0x59421c86450bf9 0xb7c08880e511c6) (w 0x86438142418c12 0x16140e2425f8662 0x97c01682530b02 0x9bc13f82890482))) (q (q (w 0x35bc182834f142a 0xcc40e980bb0402 0xb7c54a86090e36 0x9bc0c38704838b) (w 0x35440f4843902fe 0x2ec0e28a331596 0x1c6c19881d30432 0x7c0128d6f152a)) (q (w 0x5e16f8609002e 0x1a5c09c80430335 0x2ac25987210d12 0xdec40683990fe6) (w 0x961ba8864803f 0x263c42b8cbf10b5 0x9400f87b51316 0x26da00fc1830c12))))) (q (q (q (q (w 0x203400f8867004a 0x30ba00fc263002e 0x1fcc42d885f071a 0x4ac4c78857150a) (w 0x10e304898b0252 0x1c2c2c081f315a1 0x22346c788f510ba 0x252c536413990ae)) (q (w 0xb2c3ca81878966 0x16146c48cc710b6 0xe3405541c58272 0x2ae020812f0fe6) (w 0x331a0e2c8910389 0x7142bd89050546 0x1ed40558737038b 0x2034131826f0086))) (q (q (w 0x17e40c180170c12 0x215a120c2e505ce 0x161442e88911b1e 0x9fc12688350af6) (w 0x182419682410506 0x2192120c01f002e 0x90412fc21506da 0xdda120c017101a)) (q (w 0xcb417280250ca2 0x904433825f0c12 0x7e00b880d003e 0x217413b82c1075d) (w 0x178c26d842d1306 0x16b444885b50b6e 0x190431f8391087e 0x251c39d87850956)))) (q (q (q (w 0x1c8438c8a410dba 0x964298a750966 0x67439b809f0315 0x4bc09683990342) (w 0x98c1bd80250fe6 0x7e00f8017101a 0x223a04fc5f90389 0x224409c41c58b0a)) (q (w 0x9bc0f581c5150a 0x1ed40558737013e 0x17e417382e50086 0x2034131801f065a) (w 0x24940c180170c12 0x1e143e4401f802e 0x27e38e8a410e92 0x86c42f89250966))) (q (q (w 0x7e00b801f0402 0xb3442b80670f29 0x7ac65981c50562 0x4a41cc87b5023e) (w 0x98c1bd80250fe6 0x9600b80df101a 0x47c01c81c50271 0x9419685f90086)) (q (w 0x37c304885f1122 0x9600b8263003e 0x47c26b80391125 0x15ec30c81490caa) (w 0x5c3048865004a 0x5c492801f01be 0x217c04f8cce804b 0x1cdc08a89250f6a))))))) (q (q (q (q (q (q (w 0x9410082190436 0x7e00b801f01be 0x2022012ccd704a1 0xcac2bd89051b42) (w 0x10e30483310bf2 0x29b423c8d2f0f29 0x12bc1e283e30a1a 0x251c4fe87310956)) (q (w 0x1dfc3c087850b0a 0x19e617896f10ae 0x19c055c65510b5 0x10c42f886506f6) (w 0xcac00b82630c72 0x192c4824139803e 0x5c09c89248483 0x97e26a87ba8273))) (q (q (w 0x13bc66982711305 0x31741bd838b0702 0x195442d8067182a 0x20344298a8b07d6) (w 0x804432889110be 0x4e410d8263003e 0x7e00b8925002e 0x7c3eb8b7f125d)) (q (w 0x25e200bc263002e 0x18642c288a10caa 0x12f425d84b90c12 0x222c6bf4017802e) (w 0x2eb41b98832803f 0x22f2033c1f11aa2 0x4bc32a87fd183e 0x44c03388cf0da2)))) (q (q (q (w 0x4e60c1801f0236 0x8641b48d511151 0x98e38d833103a6 0x60c233801f0272) (w 0x233a09cc60905be 0x201c6c042658caa 0x10ec10082150436 0x222c32e80df023a)) (q (w 0x99630482650b02 0x17fc3f280cb1179 0x18640a484d684d7 0x99413585811116) (w 0x2422132c5ff0c12 0xf9c2a287490f06 0xcc41bd8d810402 0x9946b78a950e36))) (q (q (w 0x182416f85df0272 0x75a09cc5dd0bfe 0x14dc15383df152e 0x186432a863509ae) (w 0x22ac2c081f11aa2 0x17fc30481391146 0x22a449682868273 0x60c00f811300ce)) (q (w 0xb7c0c1801f04c6 0x285432b401f8c12 0x474008843b042a 0x9ac4458d5101be) (w 0x80441742638c72 0x1c6c198837b1b02 0x7c1318d6f152a 0x4e42c28d891316))))) (q (q (q (q (w 0x17fc30482df0bbe 0x194c317401f8bba 0x12541fd841a8273 0x9fc16885ab084e) (w 0x86c129823f142a 0x10ec043803b042a 0x135c063811d0022 0x186406f814900ce)) (q (w 0x160444581f11aa2 0x19e09c8609155e 0xa24129815502c9 0xda41bc88e304fe) (w 0x354430c834f142a 0x2abc2c0888b03e2 0x2a5438d833103a6 0x19e30482df00ce))) (q (q (w 0x228a00fc5ff003e 0x182430c897b0b02 0x17fc00f84b9097a 0x18ec630885e803f) (w 0x7b4566411d93b6 0x219c4ff811c8273 0x12e432a865110b6 0x217430485810c32)) (q (w 0x17742ff801f10ca 0x26aa00bc33f002e 0xc1c18481d901e6 0x9bc5308a86803f) (w 0x5961f18862823b 0x251c69c86fd0955 0x1b4c36a88f90d6a 0x301211fc387075e)))) (q (q (q (w 0x12144d6417d82fa 0x22dc230426394de 0x31944ff8a530e56 0x5a2132c4f1070e) (w 0x66432082c108ca 0x1a5c3c283af0336 0x12cc3908a410dba 0x45c0dd896c82d3)) (q (w 0x2904667426b86e6 0x1cc5ca42758d92 0xca61b98b0284ef 0x326a1aacacd04dd) (w 0x2c3c1aa43778afa 0x94c14e8a1516c6 0x23c2c18355849e 0xe1c05e437983e2))) (q (q (w 0xe860918708817b 0xea603b8127124d 0x12ac1d7cc190e15 0x1da221dc0f30783) (w 0xe1c1f385af168a 0x152c2bd88d7087f 0x238c21d830b0be2 0x194c29388ab169a)) (q (w 0x1dc446b446189a6 0x186430388ab08cb 0x6f408b81630492 0x3392124c1d909a6) (w 0x1a52233c1b71aea 0x10ec2338803072a 0x22ac5a688e30fd6 0x21ec23081ef0492)))))) (q (q (q (q (q (w 0x149c00b84d30ca6 0x10ee00b887a8493 0x11862bd85c10cb5 0x109226dc2cb04a1) (w 0x1c0a2a6c8e90cb2 0x195a2f7c08300ee 0x23e45a5462b8c72 0x18be1f384050de2)) (q (w 0xc3c588846106d1 0x9bc1708a228c8b 0xf8c68e467786d2 0x85c28e8acf1b3e) (w 0x7640f4867708c2 0x18bc46b857b0c8a 0x45c31588e3090a 0x149c5a688ab1066))) (q (q (w 0x13c468d4645918a 0x29bc4a3872b0d23 0x19143f586a389e2 0x92612488ab118a) (w 0xa24322c44f0b55 0x2c4437ec5390a6e 0x1eee0f8858118d2 0xc3a403c9770a6d)) (q (w 0x1db2417c11706d2 0x20d62c0865d0bda 0x27142a2851d0ed9 0x231427884a90e16) (w 0x15dc46b83e7106a 0x1eec07981190e06 0x80414e882f0fd6 0xf7c2f78253049e)))) (q (q (q (w 0x22ac467858103e2 0x71a124c2491066 0x1c0c2bb88d707ce 0x93c10087bb0232) (w 0x16040f883df0bde 0x177c2ff88ab119e 0xf8421042498492 0xd6e1ad86568aef)) (q (w 0xa7440580570451 0x16145e5824f0616 0x181c2f884d5011e 0x11a42bb42299316) (w 0x10822bbcbe9084e 0x23144d58519078a 0x235c2ff8b7f0a3e 0x58407987eb119e))) (q (q (w 0x15dc1fd8055102e 0x8a40ec81ef17d2 0x1814303876d06b6 0x23c26a85ed0be2) (w 0x5c12485851316 0x21d469088708493 0x10fc45f435b90da 0x13c4131443f9142)) (q (w 0x1da241ac7e70f77 0xf9c473871d0e92 0x27fc4b74855906a 0x2154452888b870e) (w 0x21c21adc35b087e 0x10fe43687d90f76 0x1fb242ac651118d 0x223e278888d8ca2))))) (q (q (q (q (w 0xf9c447893314dd 0x1944456488f906a 0xd6c42a888f11eb 0x24b632a83290af6) (w 0x85c12780771509 0x215444788ac926f 0x194449b835b10ab 0x28542f88655125a)) (q (w 0x34ec1878b110616 0x2a842a8488f8652 0x8741df842f03ae 0x5544e18253049e) (w 0xca41ad857b0a96 0x24b631c81190222 0xca4496860706b5 0x20d641a88be925b))) (q (q (w 0x250429585c70809 0x20d428f83e70a57 0x1c444e28ac30e26 0x17fc1e584ab0e16) (w 0x1c122e3c0f311ea 0x554328824f043a 0xca42e3857b0a96 0x21522e3c1190222)) (q (w 0x24b42e386050c0e 0x171e194888f0caa 0x239c5ba89371191 0x1214287872911f2) (w 0x17c432a88bd09e2 0xc3c588830b142a 0xca43f288271146 0x215636e8766906b)))) (q (q (q (w 0x223e5ba8c9b1191 0x143c496cc1b0e51 0x22f42788937890a 0x223c19487e50caa) (w 0x44408c86d100ee 0x171e2e388a3106a 0xf9c2978ab71559 0x942368c5ff0a3e)) (q (w 0x2a1441ac2a300ee 0x288c10b85f90aa6 0x10fc447c3730cee 0x121436888750af6) (w 0x19544368a8310e2 0x250665f88be8da3 0x17fc28f83e70d49 0x7644a086a58796))) (q (q (w 0x18744748b369283 0x17a439d89fd0c3e 0xa34169877f0f02 0xdcc33b8a230c82) (w 0x21a41ad85af070e 0x17fc0f481d903a2 0x1cfc297435b8a3e 0xd6c47a46778bfe)) (q (w 0x7440ec81e90da2 0x250445286550b8e 0x5c12485c70caa 0x7a40e8888e86b7) (w 0x34e4590473f8af6 0x14bc39c88f90d6a 0x1ccc28e80d91356 0x3661e585ff150a)))))))) (q (q (q (q (q (q (q (w 0x1dc12882b1047d 0x15ec2ff84ed01b2 0x16b42a940d98796 0x147448c823f8c7a) (w 0x29bc33b870b0bc6 0xd7c1b58a9301b2 0xf2c0f781e903b2 0x231c1c3873f0fc6)) (q (w 0x36632a857b0ca2 0x2412276c2a304a1 0x9bc5498733106a 0x36418482e105c6) (w 0x19540f781e903a2 0x252453740d98af6 0x2d643ae8d2c906b 0x2dc2447c7390e76))) (q (q (w 0x14745ac85570de2 0x223c298852f0b3a 0x17fc27784eb070e 0x346a298c4850796) (w 0x252653789419292 0x1eec3f645318a62 0xdac549853092c3 0x155a298c1e903b2)) (q (w 0x2a4c15185c3004a 0x17e4170803304de 0x3644b085310612 0x15ec32881e903a2) (w 0x32c45040258e7e 0xd6c39f80250fbe 0x74443486550da2 0x9242e381e903b2)))) (q (q (q (w 0x1a8c45f4025802e 0x76435287e70caa 0x9244b283730c0e 0xd6e32a88a081b3) (w 0x41c07c83ed0cc5 0x13c45bf826514a6 0x229445687df06b6 0x25941b980d910da)) (q (w 0x21a401286050c0e 0x17fc00b82490b8e 0x1f9c34888be804b 0xe1c10e823e81b3) (w 0xca07cc8c70e66 0x3e44b081079792 0x246439580d90af6 0x178c28e870b128e))) (q (q (w 0xf2c62489ab0956 0x2dfc45040f98bfe 0x194407c823f8fbe 0x3e632a85ff0da2) (w 0x31243f38b7f117d 0x3e411f86070bfe 0x3cc08b81110caa 0x7640e885ff004a)) (q (w 0x9242e381ef03d2 0x34844684025802e 0x228c39f86511192 0x346a07cc655117a) (w 0x3e43f241d1929a 0x3e632a88bd0196 0x1f9432a866d1179 0x23241f3896506e6))))) (q (q (q (q (w 0x13c40e8423f8c0e 0x45c3f28655117a 0x181c46483e7047e 0x171c01288a301f2) (w 0x14da012c249002e 0x3e61878b110c6a 0x7460f889c306a9 0x20c03b81d718f5)) (q (w 0x16040f883df03a2 0x1082012c249004a 0x27141e2875b189a 0x147c3b485af1356) (w 0x8fe2ff88bf118e 0x13c43a487690fcd 0x9962578a530e3a 0x1d84395847912e1))) (q (q (w 0xf1438889470842 0x147c27889ab0952 0x8fc13288d90fda 0x1f9211fc6550bfe) (w 0x8fc1aac8bd0cda 0xac40798117060a 0x15c02a8251102e 0x2fa42bb83e307f6)) (q (w 0x8a432a81d903de 0x17ac2f8860503a2 0x262c04784d50132 0x5c12480250b0a) (w 0x8fe0418d84804b 0x14bc39c89c50ed1 0x238c2ff88d70a3e 0x161428c8421078a)))) (q (q (q (w 0x233c462808f02c2 0x15dc1f183fb00aa 0x8a40ec81ef17d2 0x17b430286070eda) (w 0x25e42c2898b011e 0x1762124c4bb0972 0x1d6c158852f0e1a 0x1d144e282510e76)) (q (w 0xf8c1fd876900ae 0x147c2d78be90aee 0x22fc0ec81ef0bfe 0x195411488bd118e) (w 0x1614047809903a2 0x12f4124865106b6 0x5c01284b90976 0x92653f8768804b))) (q (q (w 0x235c12483e71155 0xb2c1264249919e 0x9d418a4305842e 0xc2c16987cb070e) (w 0x16c100824e8a63 0x1f2c1c3813d0632 0x12ac38a86cb0d12 0x17fc2bd80250796)) (q (w 0x21ec29880f31156 0x233c1248025002e 0x14c62ff89a88493 0x18ba124c2491b21) (w 0xf2c46288d7090a 0x15ec46788ab0b8f 0x9412484d70c32 0x17ae5a588d68493)))))) (q (q (q (q (q (w 0xf2c255870b11f2 0x3cc45585ff0c0e 0x233c12485f10616 0xc542f38d9e8493) (w 0x1c8438c86cb0e76 0x194c4718387199e 0x9400b887b0f96 0x18be2ff824903b2)) (q (w 0x233a336cce30e41 0x764232462f8c5e 0x15ec2e344658c0e 0x135c12484650c32) (w 0x233c45580250c5e 0x21d42bd8b8c8493 0x171e3038c9088cb 0x13bc08183e916ad))) (q (q (w 0x2ddc2558405196e 0x1c744a38ac314de 0x1f1424284b30e32 0x18be1e585ff117e) (w 0x1cec56187490a55 0xf9c25a87190e3a 0x135c2e3862f0a3e 0x5c43483cb0caa)) (q (w 0x14ae2ff8249004a 0x2cdc2ce82730ba5 0x2cec106838f0726 0x1d843c2854312de) (w 0xfac39d88b70e92 0x12c438c871d1482 0x22942d7851f0966 0x135c32885c7115a)))) (q (q (q (w 0x17fc295886d0caa 0x924012801710d2 0xccc2f184b084e7 0x23241c9c5af07ce) (w 0x135c32885c711a2 0x92413988a30caa 0x27b429b4249804a 0x16042918c850eda)) (q (w 0x1bf4187427383e2 0x14ae0f885811622 0x14e429b803b12ed 0x93c02d813c8c5f) (w 0x1a243a485450402 0xf9c25a87210e3a 0x3cc0f887cb11ae 0x14ac317851d1156))) (q (q (w 0x9ce13981f10b02 0x17b42f8862f0615 0x135c32a82728a57 0x16040f8852b0c32) (w 0x21ea124c0250492 0x2c8a139c0170caa 0x2444471469197a6 0x9cc32a86530d47)) (q (w 0xdde03d837684e7 0x932352c0250f95 0xcc50a8ba10546 0x330a368cb11061e) (w 0x9bc54986fd8546 0x17e417082e30066 0x32c3d583730612 0x161407986d103d2))))) (q (q (q (q (w 0xf84478470d8f62 0xa8c5508993084e 0x8744e683f50aaa 0x358c4c3481780f6) (w 0xdcc47788170e4e 0x1c345bf88f18f56 0x18e43e185ff0b0a 0x1c3444587c48e1b)) (q (w 0x1c3432887cc8e1b 0x5c3db87c10d4a 0x1a961398249004a 0xc3c17081e904dd) (w 0x1c361b482e18612 0x5c4a6c91110f5 0x9de166827692c3 0x31122a6c8f90a99))) (q (q (w 0x2d5c32c83ed041e 0x13bc08180f7101e 0xfac4c0465989d6 0x196460a496d88fe) (w 0x32aa32cc51f12da 0x9441af87210562 0xf8c2098309096a 0x85c2308acf0bf2)) (q (w 0x1c3430c865911ae 0x233c47187eb0c0a 0x21a407980ff1a76 0x2584462843b0b0a) (w 0x1a9400b824904e6 0x21c221dc6a5105a 0x2e9c3e444619222 0x10440b800b10ea)))) (q (q (q (w 0x29143868709051a 0x8ac44a837311de 0x34ec31c858510d2 0x1e143a5891101e6) (w 0x196607b8103197a 0x23bc52288170e65 0x161440b474b86e6 0x196632c882c92c3)) (q (w 0x23644b6880f1829 0x1c1402089611afa 0x1fb41b988ef148a 0x231c416865101fe) (w 0x10ec32888690cb2 0x9400b82730d4a 0xf5464740418492 0x17b468685390a6e))) (q (q (w 0x9ce0f885851b12 0x2c4421dc4150ed9 0x161430c81f1184e 0x148c21d8c848cb3) (w 0x17c432c443b8b0a 0x1f2a185c1f10616 0x9418580f3105a 0x2922185c0410492)) (q (w 0x358c1c387c109e2 0x1c9c584888506be 0x17c60f887b70f9a 0xc1c079835f0179) (w 0x231c39982e3110a 0xef205ec1f110e2 0x196669d8c27110a 0x1a9638481130fb1))))))) (q (q (q (q (q (q (w 0x244438281130fd9 0x196406586a58d4a 0x21c32a85f1017a 0xc2c0e8865100f6) (w 0x5c12485850082 0x1dbc3e040bd804a 0x9405e84bf0976 0x85c2e28550804b)) (q (w 0x2f63038a8507f2 0x2192124c8550761 0x1bc465b430b804a 0x16b45c7476f8d6a) (w 0x21424b8cc43186e 0x194443389779222 0xc2e00b80250616 0x24ba4c3cd7d16b5))) (q (q (w 0x96012830b0976 0x24c469c430b868a 0xfa4559493194de 0x2f1c09f498f9a72) (w 0x17ec4888924932f 0x2144115802512ae 0x2ba2012c30b002e 0x251c177430b89e2)) (q (w 0x180c5a587710e32 0xbbe28f83cb097a 0x302a2fdc1e71349 0x1fac0de89f31b3a) (w 0x249626980f30212 0xbbe17785c711ad 0x22ac6798b391005 0x21ec26988e305de)))) (q (q (q (w 0x6dc0e6846685df 0x3cc27382f6839b 0x244417741cd839a 0x23c0e542ef91c6) (w 0x12ac1e28b4d0b0a 0x1adc35e88f9137a 0x134c301892505ee 0x9417785e5129a)) (q (w 0x43c2f741cb91c6 0x6f426981611816 0x119e0938a5685df 0x36744a644e79006) (w 0x1de40de89f305de 0x238c01284d30396 0x108423483fa8397 0x86c0214925883a))) (q (q (w 0x2d3457084aa92af 0x36224d4c1050c06 0x72c3e589a90c12 0x12c20e5c0250ca6) (w 0x72c4a649a987d6 0x25320e5c65311c6 0x194c47181cb067e 0xe1c13a89128397)) (q (w 0x72e0e588ce84eb 0x200a0e6c2d50399 0x21ec16a81cd11ca 0x239602a8702839b) (w 0x6f44f98cdd17d2 0xe1c0e6877905de 0x1614047897b10f6 0x180c47189790f96))))) (q (q (q (q (w 0x73625f84b90ca6 0x734177c3490f95 0x72e01281cb097e 0x160c0f983d70a79) (w 0x26b610d8a84839b 0x334a4f6c6090a46 0x164c3e549ff8732 0x16044e384d31493)) (q (w 0x194c4718025129a 0x17b429c494d8396 0xe8252bc1f307ae 0x16bc41f43a1824e) (w 0x21ec46b82d5070e 0x16044e38349126a 0x238c25f87cb0972 0x940e5894d0ca6))) (q (q (w 0x21b436087d88397 0x906120832a929b 0xf6a53fc21b076a 0x1ae409d4a878376) (w 0xa6e14d89829517 0x22aa559ca9b077d 0x4245bf4ab79316 0x72c32b4ae18c06)) (q (w 0x22ac54387a695d3 0x1ca428684850916 0x12cc3f588f9022a 0xc440928bc114aa) (w 0x2bf62bd8a7e950f 0x2ab4561872f0a19 0x235c55b848507ce 0x18245748a8715fa)))) (q (q (q (w 0x233c0e588c5004a 0xf945064ab78692 0x5644078bdb00b6 0x94079800518ee) (w 0x2992506c3fd112e 0x2ba61f4898f008a 0x203c65b88fb0965 0xdf467c4b03800a)) (q (w 0x1b2c5618315196e 0x269438a871103ca 0x13bc2758b030956 0xb541e58ae90c06) (w 0x9444b826315d3 0xf8c24589809613 0x2fa4594c7a71643 0x1b041ed81350376))) (q (q (w 0x4d604784d50b0a 0x37c405811511c9 0x23c26a8585026a 0x289c4cf895e826b) (w 0x4d4455499f85aa 0x267c3f588cf1612 0x2ba209ac02510f6 0x98c012887b112e)) (q (w 0x19cc594880a95d3 0x161426a808f02be 0x1fac09a8ae91156 0x9455b887b133e) (w 0xd2446781cb118a 0x1f2c2c98024826b 0x23ec2024135826a 0x4ac4f687fe91f7)))))) (q (q (q (q (q (w 0x2ade304898b0252 0x2842400c1af1001 0x49c0918baf0852 0x5c424f852495d3) (w 0x6bc0d380ed02ea 0x1214496850c81db 0x24b662d88ab118a 0x24b446b8a7f12ad)) (q (w 0x4d42c08025150e 0x24b619f81cb118a 0x29fe096812f0e05 0x24b6012892d1491) (w 0x93c3e981f309cd 0x299439082010d96 0x32ea273c3e71696 0x2ba44018a87870a))) (q (q (w 0x235c2918a6303e6 0x1864455814f09ce 0x244447186051316 0xd2416a88330b02) (w 0x283402d898e89cf 0x6bc07984a502b2 0x263e012899f0fd6 0xdf41b1896d1305)) (q (w 0x1b2c35f831505ee 0x2d2c5328721041a 0x13ac4c783e705aa 0x225c012860309de) (w 0x56402d8a0a841b 0x282e60d870a931f 0x6bc10681a9131d 0x944cf87eb0c06)))) (q (q (q (w 0x8362428a0b07ce 0x3b24c7c3c516a5 0x195c32486430c96 0x267c3f582eb1886) (w 0x2a1c401813509ce 0x72c462892d10f6 0x83446b40ed804a 0xd24543880301da)) (q (w 0x2314496887b09ce 0x3b601281350396 0x22ac4c586050d45 0x2924496887b01da) (w 0x12ec46240ed804a 0x1762076c1cb01da 0x260a09ac4790562 0x178c4c441cb8b6a))) (q (q (w 0x16bc19983e711ce 0xcce52a87ea841b 0x2562273c48b0a1d 0x1c7452087490f0a) (w 0x1a8e1cf83348c87 0x26b2496c1d9194d 0x13a452349898c12 0x4940958700935b)) (q (w 0x247452187d2941b 0x291e1cd8962923b 0x942524c6071509 0x295610d88090826) (w 0x252e536894b199d 0x298e1f683eb192d 0x1cb2542c5f90ab5 0x1cec3c2852f0bc6))))) (q (q (q (q (w 0x329c38c8a4103b2 0x2ba61e5814f1692 0x804484837b19e9 0x246448685470bc6) (w 0x151e2d783e7138a 0x10b45cd82ad0655 0x23fc2a749098436 0xa4434d490d84a2)) (q (w 0x1f244d48b3b07da 0x16bc45b876912de 0x94301822b0a3e 0x1e1438e87490e32) (w 0x12aa34dc4b31482 0x251c17c837f0052 0x12ca014c603133a 0xec21bfc7d31486))) (q (q (w 0x2aec1d547d38592 0xf9c500896e9353 0x17ee1e885fa9403 0x290e16682cb04dd) (w 0x143240ac8150965 0x1acc62e8abb96b6 0x12a2584c60306c6 0x16524dac4ab136a)) (q (w 0x16dc58e4b298016 0xcf40948d4a966b 0xb546464b39832e 0x102c0238404968b) (w 0xf2c53784871606 0x2d1e002880e808f 0x2c7a5b1c4fb1abd 0x160c52b4b1f8592)))) (q (q (q (w 0x94c0f688bc8b07 0x58425586130796 0x2240da82cd1672 0x1c2c3ad8c550f3e) (w 0x228445f85470b5e 0x4a44c5895713fe 0xcfc46388230c06 0x27b445e45478c12)) (q (w 0x255c2e38ae90256 0xe3450088bf0af6 0x151c4c587fb1142 0x182419f88c70c06) (w 0x151c2c987c08a8f 0x3b432a8651004a 0x28061b28a5a8a8f 0x1954463854708c1))) (q (q (w 0x1c122a3c0ed0ca2 0x1d0c12f8cdd024e 0x6bc1a484d5011e 0x229402387a294af) (w 0x94094895718ee 0x3cc2a380ed0ca2 0x1c745618719128e 0x135c2e340478966)) (q (w 0x3b432a80470f8a 0x2a846644047846a 0xe645c1832d07e6 0x21c44981eb007a) (w 0x1ebc0968cc30e4e 0x1ec43e289570436 0x149c34d80471316 0x3b4328802505d6))))))))) (q (q (q (q (q (q (q (q (w 0x12cc38e8761046a 0x255c3d140478c12 0x1d24094895918ee 0x1a6e52087850e3a) (w 0x10b45cd812d0df9 0x1c9a37ec9570436 0x4bc09682011a4a 0x1bf43e286430f92)) (q (w 0x16044e384d7011a 0x11c34d8d3f0f12 0x194432a802505d6 0x1c743a480f301da) (w 0x11e2598a410f0a 0xe8468d84e9033d 0x2ab41f48b028dfb 0x1fdc6b384850796))) (q (q (w 0x31cc50247af8a4e 0x562574c38d1826 0x6ec10687fd156e 0x1e343fb87af0112) (w 0x1824023898b0f9e 0x9408480f3046a 0x1c745618719128e 0x2ba447c872914da)) (q (w 0x1c8436e8a410f0a 0x1ebe1a485470966 0x351404486fd18ed 0x1f643fa8797129a) (w 0x3b41a487af1022 0x29b4012810901e6 0x1e1457488f90e52 0x12cc39086dd1482)))) (q (q (q (w 0xcfc02346fd8a8e 0x2ba437e8bbb0f5a 0x151c01282eb14da 0x23e439487210dba) (w 0x11e2598a410f0a 0x1fdc10689570ffd 0x1ebe19f89568dfb 0x8341e58ab70ff9)) (q (w 0xa6a3e7c1290fee 0xd8c0cd864108fe 0x6141c68c130722 0x1c8c5ba8b688537) (w 0x200408783cb059a 0x1ebc3f388a50f46 0x1bf46c1869b13fe 0xcfc4c587cf0c86))) (q (q (w 0x171c3e243918c12 0x1a6e3de84d7041a 0x329c10087c90f89 0x1fc0cf8039038a) (w 0xcfc097812d0e4e 0x1bf62c281b10f62 0x1bf46b886430f89 0x1eac3d687890d36)) (q (w 0x1c743a4833f0722 0x67a1c8ca410f0a 0x22440883a1022a 0x12144b888748c87) (w 0x97c4368a83041a 0x1e5c1a48d450c86 0xe443db87d90fea 0x194432a8a6d0536))))) (q (q (q (q (w 0x13c4274823501da 0x151c53a84eb09de 0x1c743b087210d2e 0x29043c288f90e52) (w 0x1c644a384ab078a 0x11c01286030966 0xb245548a6c8537 0x2d1c25343918916)) (q (w 0x354c1f483e5128e 0x180c28689810e56 0x18244c588ad090a 0x3b432880250a8e) (w 0x1cac6a98b528c87 0x180c321850d1302 0x262c4568485046a 0x151c3e6887d0c12))) (q (q (w 0x3b4328829b004a 0x1c843658b448537 0xa6c37ec4b30c87 0x153c12747c9804a) (w 0x269438a81d90d96 0xc123e7c6030956 0xdb404b8c3703fe 0x63c0c6863506ea)) (q (w 0x1ec45b18caf02ea 0x350c64e85850362 0x32fc4564305811a 0xdfc3f6880514ae) (w 0xb543e487cd133e 0x3b432880250536 0xe2c58440ed8a8e 0x942c980ec8537)))) (q (q (q (w 0xee449983ba81db 0x151e32a88be8777 0x1014253848109e9 0x298a3e4c70b0de2) (w 0x1cac2578ac716f6 0x195446348118e32 0x253608487ec9267 0x17224abc1d915a1)) (q (w 0x206417c86b7138a 0x206616a860303c2 0x268a4b8c6551089 0x268e30181e10796) (w 0x1f9a4d0c9a10951 0x28da55bc7df0132 0x2ba62e1847508ee 0xab415781a31439))) (q (q (w 0x298a581c5c50552 0x1c6445b85e90c3a 0x12c628f84b30962 0x179416c8a6304d9) (w 0x17a641a85068bcb 0x21ca45bc9410951 0x216a4a0c86d0afe 0x247a59cc85f041a)) (q (w 0x2ba4581491f872a 0x2b345d7853495d3 0x25ac53c81710b46 0x15cc2e1847708ea) (w 0x2872581c1290a46 0x2c0c2e283f90552 0xcac1cf899a9607 0x4a458182231876)))))) (q (q (q (q (q (w 0x29b4475868e9607 0x2d4e2f389aa91d7 0x19b425949a39346 0xf8c1008a1c96c7) (w 0x23e420784af0472 0x268a5b8c6b70d76 0x268e30181e10796 0x2052336c66d1695)) (q (w 0x20c43b94b75872a 0x251c39d87850956 0x2904030805d0d7e 0x12cc5b187210e32) (w 0x5b23b9c1050c06 0x11fc5ab416d8d16 0x14345638b7b00ba 0x1c843448103027e))) (q (q (w 0x1a2e25988f90e52 0x13a4319816f094d 0x5b60b686e082df 0x232c298c3cb0a61) (w 0x20c63018c808dc3 0x2b4a583cb0704dd 0x21025abc2d31662 0x20725b1c7b309aa)) (q (w 0x726301810b0392 0x14d401a86330329 0xabc0d146338a72 0x81e103878e96ef) (w 0x7225c1c2d516e9 0x180c08583d116a6 0xf5c08a86328393 0x14d45f885388c67)))) (q (q (q (w 0xf5c0fc853896a7 0x14e0298556971f 0x2e5640d808f1385 0x34c25d3c5c10aa5) (w 0x1c125d6c3d703e6 0x1d242e44bc7821e 0x17260f086c7081e 0x33a151c2a30011)) (q (w 0x87c5834bc98166 0x155a583c60f066a 0xc74482826f16ee 0x1ae4179431d85ca) (w 0x268e2b789a28d73 0x182c1378a93174d 0x28ae1ea8a2a8c17 0x1172583c399160d))) (q (q (w 0x1bc137445d8c1e 0xe1c2e48cde80df 0x2e9e2b18d2696ef 0xf3c35b84eb0a99) (w 0x17ec4d282f91342 0x14da2a6c2d50c06 0x18da5e5cc7104fa 0x59a5e8c62509f2)) (q (w 0x59e2b7860303c2 0x20a21cec39d0749 0x299c4de8cb7080e 0x12ca1d2c3cb0ade) (w 0xfc40248a5114d6 0xfc611a82c514a6 0x236444d88df1185 0x78417983610ca2))))) (q (q (q (q (w 0x1c5435f8b2d0d52 0x722414c6030952 0x268416c88290ada 0x2bb20e4c60303c2) (w 0x4a44ee48298c06 0x29440ab85449187 0x17cc30d810682af 0x1aa447c86aa820f)) (q (w 0x16d46114545800a 0x15b416283f108fe 0xbcc1b2888c87e3 0x268638a86bf03c2) (w 0x26843f282c51405 0x315a4d0c7150dba 0xa8416749dd9602 0x2f22167c0d7019e))) (q (q (w 0x264c13785c50136 0xfd46784a038362 0x8f402d841d02a2 0x1aec0d788f9081e) (w 0xbe440283c50d6e 0x21f416a837f134a 0x180c04c85790682 0x5720a8c4d5106e)) (q (w 0x4a43a18ca9178e 0x29ae0d784d50682 0x17241048aa50a99 0x27446ab454d83c2) (w 0x21f43a18ca90e0a 0x260c054872e8b93 0x265424583890a1a 0xd842e481bb0f52)))) (q (q (q (w 0x29ac40289d706c6 0x13ac2a6887d0682 0x54446c81c909de 0x78441687cd09aa) (w 0x226c46f82c50ada 0x195455788c7115a 0xe643b140a98ca2 0xe642fc831c82a3)) (q (w 0x1dec5cf41c982a2 0x2e4c08f431d9752 0xa2c0c880e102ea 0x3860d885a70502) (w 0x18dc07081c9160d 0x72a08fc1b11a82 0x7264ca83910716 0x112c0168bdd0321))) (q (q (w 0x4b42d4842908aa 0x350408f80e1025e 0x3863d884e91972 0x16b4398829b1639) (w 0x17cc08380330f0a 0x6c4070410786c2 0xd840e48789020e 0x8d44eb835f06c6)) (q (w 0x180c2b6831d058a 0x78441484eb09de 0x1b4a070c5790c0e 0x28141c6836316b2) (w 0x3843d64107830a 0x13bc27581070a16 0x7842b6831d1052 0x38611a82c50c06))))))) (q (q (q (q (q (q (w 0x43c40583f50e11 0x25c1d0411f822a 0x22c08f815b032a 0xd8c1b081c90f2e) (w 0x1fd426a81af06be 0x13a42bc80e10f6e 0x275c16281071222 0x15b418e84ef09d6)) (q (w 0x8d40f088290c06 0x280c309890481c3 0x88c0388c1d0662 0x65408a810f0e02) (w 0x54412e82610136 0x1e6c1a081af0252 0x206c3de886d0fee 0xd8c1b081c901c2))) (q (q (w 0x195430389d706be 0x41c48884e90ca2 0xc7441484ef09d6 0xb1430181e10ada) (w 0x2cda070c82d046a 0x2d643898bd90702 0xbe435b86bb11f2 0xf44102859d0bca)) (q (w 0x16bc4d58d1713ba 0x15b418e82c50a3e 0x20a427584ef0c06 0x43c391411f83c2) (w 0x13540ae873d1952 0x6bc09488a50682 0x47c3e287ff10ea 0x13ac488810701c2)))) (q (q (q (w 0x15b4414831d09de 0xb1411a860303c2 0x244443940e1905a 0xa06451850b0393) (w 0xa2e1a0812902c1 0x1e846a3808b0392 0x16bc5fa83910ffa 0x135414088c90ace)) (q (w 0xb1407088a30f86 0x2ae2070c183105a 0xcc43c382010d52 0x2eca140c5f715e2) (w 0x221c3b9429b80ca 0x34ca225c56d1182 0xeac101854d8016 0x1b545268b790d56))) (q (q (w 0x267447f88f9081e 0xe1c17c86b70d76 0x78430182d50bf6 0xbe416c8bb48b4f) (w 0x30642f2c69f0d6e 0x27741e8820b0b3a 0x147c2d789ab1a2e 0x169c438850b117e)) (q (w 0x7842b6844b0f82 0x22f444388c1058a 0x180c05480e11142 0x197c46340a98caa) (w 0x142c3ec40e19342 0x47c48887ab0fce 0x1f6c3ef87e50b26 0xd944eb411f95c2))))) (q (q (q (q (w 0x38408f88bd0fc6 0x2a632886550152 0x80c55c8177145d 0x306435b40e18706) (w 0x2c69982f5023f 0xb540f08603040e 0x3ec085844b81c2 0xad22d3c105046a)) (q (w 0x16744ca8a531a22 0x14bc29687a9094a 0x204428f81bb0e76 0xd0440288d90b92) (w 0x169c43e8a6b0a16 0x1f340f0856d09aa 0x231c3f688ad11be 0x194432a8603155e))) (q (q (w 0x8d407d810b0212 0x303c38e45c9820a 0x203c5ad84b30b6a 0x13ac0828235000a) (w 0x1a8438c86aa8bf7 0x1aa44fe86aa8cbf 0x72a355c7870f02 0x1aac31d81cb8b6e)) (q (w 0x14bc1b183610bc6 0x17ec32f873b0eee 0xb1425284ef09d6 0x180c2b681e1063a) (w 0x1ac22fdc105046a 0x8142ce84b105ae 0xfb468b89dd0016 0x17ec1f88a530b5e)))) (q (q (q (w 0x3ec0858603063a 0xb140f08105046a 0x34cc121431d8ada 0x8142ce828f0016) (w 0x2774369869f0416 0x22fc2d78c191a2e 0x180c22588710a16 0x15b416281e1046a)) (q (w 0x34d432a88c11142 0x42c0828655063a 0x230c3d0424381f6 0x16bc5fa83910ffa) (w 0xb1428588c90ace 0x22f469f81c909aa 0x3cc2e482431146 0x1482054c6550152))) (q (q (w 0x21242af85af0722 0x1ecc5b1850b0682 0x1f5442388410b26 0x726427884515c2) (w 0x724121c9111075 0x6ec60441c9909e 0x194405481c8851f 0xe6403740a98caa)) (q (w 0x2c22037c6370b46 0x1b5439583b10706 0x5b41e941c986c2 0xa4255800301ba) (w 0x267c1b081c9128e 0x13bc62e82d506fe 0x180c271860315da 0x226c001c20705aa)))))) (q (q (q (q (q (w 0x21f416a82c511be 0x22b441687cd18b6 0x149c32a8651118e 0x26ec17a40298152) (w 0xdf469986b103b6 0x81c00588150706 0xb5416288df0c06 0x28413083a681bb)) (q (w 0x316c06e887c8143 0x8d432888ad0f9a 0xa4082810b01f6 0x1f12014cc330152) (w 0x3762d685af1886 0x82c1f6809f095d 0x1654616409f8ace 0x3ec085800b0966))) (q (q (w 0xbd20b6c105046a 0x1afc3c283ab072e 0x76c3908a410dba 0x5b425986cf04aa) (w 0x3ec08586030016 0x7260c28105046a 0xb142598cab0e41 0x1ecc62d8242863b)) (q (w 0x337c362896e8487 0xfc606e8b1c874f 0xafe39782bf1929 0x3174576874f16b6) (w 0xe2c33086b31612 0xd841b183bb0c06 0x1afc3c2866a8963 0x12c425987211482)))) (q (q (q (w 0x316c3e380dd07e2 0x149c41682c50c06 0x14865748c4289c7 0x14822e4c2c51959) (w 0x2fd43fa46618742 0x310c31985ad0cc2 0x6ec2e488750a46 0x195431c89950f2e)) (q (w 0x2e42335c2c50afe 0xe2c258c4b10d66 0xd7c1b183610cd6 0xb141dd85270c06) (w 0x1b3e57087d910ee 0x18d41ba852318e1 0x15fc2e4866b10ea 0x1e5c045841c8cd7))) (q (q (w 0x12ac53683e3078a 0x23e44de8731095e 0x1dfa3a7c6b70d7a 0x16d41e983970f72) (w 0x260c00086e50d9a 0xbdc3c8859504b6 0x13bc275874f165a 0x19ac1c0838b1052)) (q (w 0x1f6426a86cf030a 0x180c27187b710ee 0x20b42bf83bb15c2 0x2aea000c9110a4e) (w 0x20b412143978d66 0x2fd43fb40018002 0x6ec62185ad1606 0x26542e4879b114a))))) (q (q (q (q (w 0xd04162881b0c72 0x180c1b184b089c7 0x12c61c583810776 0xb4c258811f05ed) (w 0xdec1c687f71242 0x1f7c453860309c6 0x20b43de82c515c2 0xb54001411f8a4e)) (q (w 0x2104162811f10da 0x149c1dd8001114e 0x316c41687c08003 0x1d42001c4611142) (w 0x47e64985d3087a 0x632a80010005 0x190459d838b072d 0x23e452087290f0a))) (q (q (w 0x3741b183610966 0x8d462d831d0f8e 0x16dc0b64003820a 0x3ec085800b1a66) (w 0x5b61b18105046a 0x310c52085ad1819 0x5b404f88a50966 0x3064369431d914e)) (q (w 0xb1418e83978756 0xc40178538863b 0xb9c02686130e02 0x5640ae832b0bf2) (w 0x1fdc09481af1242 0xd0418e837b071a 0x3cc00187df0f7a 0xfc2001c109020a)))) (q (q (q (w 0x198218ec2c5020a 0x19546a387f50c66 0xfc629187d90afe 0x310c1f885ad17e9) (w 0x18e404f820710ea 0x301c5d443f1858a 0xfc40b6858f0b1a 0x180c1af82ed063a)) (q (w 0xb141cb89950212 0x61c1f8431d8006 0x4241af82ed02da 0x5b643b81050f6e) (w 0x16b42d78c4310e9 0xf5c31a8534830f 0x21d429186610c66 0x5b40c381c9013e))) (q (q (w 0x21dc3ec87f5035e 0xc7444e83870f6e 0x41432a86390afe 0x27e00182c50212) (w 0xc04f891110d9 0xc12188408007 0x1182001c001020a 0xc69a88a118b6)) (q (w 0x2a401486550002 0x2bb42ee89388003 0xa61c385c88007 0x27a204fcc190eb5) (w 0x1ed443380991222 0xa2c01488508153 0xe443ca808b036a 0x217c5fa85670fe6)))))))) (q (q (q (q (q (w 0x1ed44b480a91122 0x216c1628857105a 0x2a632888670caa 0xe443f988c30f29) (w 0x1864448855d17ea 0x21444f486090a16 0x1a2c3da89691222 0x218442b80a901e6)) (q (w 0x195442d82c510a6 0x441c865110ce 0x2a60358be48003 0x1c843a886bf1659) (w 0x239c2d884ef09d6 0x2a411a89a3126e 0x33fc109416d890a 0x2ae411e8aeb00be))) (q (q (w 0x169c1d286a70eca 0x42c46888df03c2 0x15c4082823501f6 0x23ea0e4c2c5090a) (w 0x24dc1f388e7094a 0x2cb44c14243890a 0x47a176c6bf0d6a 0x1c4435f8761165a)) (q (w 0x1a8a08fc2c50e2a 0x1ac113431d843e 0x287410089d2844f 0x2b1438a83e30d52) (w 0xe5e03585710956 0x2d221d2c5fb1291 0x346c39483f191f2 0xfa437b8406887b)))) (q (q (q (w 0x13ac3b78425000a 0x232c21e84a509de 0x15c40828235074a 0x1a340b584de87d3) (w 0x145398361084a 0x246432f82f50e5a 0x179c2f184590d7e 0x1c2c4a3870f0b36)) (q (w 0x59c33b8c8b0e2a 0x13a427d84f914de 0x3ec08581090c06 0x23042b88105046a) (w 0xfa445e83cb03c2 0x5ae1f8870a82cf 0xf9423e86b5122d 0x1166094815087d3))) (q (q (w 0xf9c1008a1d11b1 0xb14174896707c6 0x137e398850c8963 0x16b4271cc930eca) (w 0x194432a88c71886 0x31640b685da8b4f 0x15c45a5871d0ec2 0x169c46c8485058a)) (q (w 0x12142b889a311a2 0x5b63288655118e 0x13ac2038cb7182d 0x141c2d3c4a509de) (w 0x1d7c3b28a070e62 0x722283c4850ae2 0x23620e4c53f1886 0x31642d681c90486))))) (q (q (q (q (w 0x15c4162816d0a0e 0x1954463889b11be 0xe2c176416d8ca2 0x27843b3875b0702) (w 0x1f0c06e81c998b2 0x2a416285710f8e 0x15c40e44243890a 0x26a20e4c485058a)) (q (w 0x9c4176c7510b2a 0x21cc1a0812902a2 0x16d43568d331222 0x41c3fe81c90b6e) (w 0xb142b888cb104e 0x13bc2758243090a 0x268c1dd8603116e 0x1d6c48c8ba88b93))) (q (q (w 0xb142b88c590392 0x16b462185c88393 0x22dc27784eb0392 0xbb22e4c3bb0c06) (w 0x103c5aa42ed8d5a 0x2cb41cc86bb0656 0x4a4176827103b6 0x20ac3ff88750682)) (q (w 0x1ab469989110b92 0x162c2db85b5020e 0x13bc27582430392 0xeec242820d116e) (w 0x268c16285710c06 0x14e40ec8bb2820f 0x180c0358397078a 0x148c2b982c50ae2)))) (w 0x7264d18655117a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,9334863241594842832968),(1,4685968444013725548564),(2,1842008535035191302),(3,127557845835929),(4,8781695141208258961583),(5,1823994134176776196),(9,119860593524869),(11,6752269497595817812020),(12,119860593524871),(14,119860593524883),(15,31240590312500690620991037716359217220),(17,10920940892388331790341),(18,761166618121920564),(19,76167787439475988288143384),(20,69825901027369),(25,1071984270166999137),(32,4624845006277166691098761167036468),(33,76775312770053954499559574),(35,3428041691827482327156514149826581),(41,74357498236005667501695111),(44,59847953106111429574983815),(51,6789226077374068539492),(54,178283313818643190094904737796),(55,42041906536141913247771881717579899037),(76,127007083397273),(79,24763891799),(80,628935202221249512693071716484),(82,5801031609882269859949141830017028),(83,9076838540031285583911),(84,29319698112939835483430932),(85,139100301295668),(93,472948712273240629038416101524),(94,628943666177924516973607460998),(99,824244503850426503),(101,53332220239901),(108,106393958637253359051661385),(109,1288063580368969747),(110,8449293402728773197848),(112,454893802491338793),(118,761166618121928791),(120,436896997979889693),(124,76473118411300978417762452),(131,314466089676631054858058014740),(134,163423802254450952530827460612),(142,631406246227570903356657623197),(143,56660574642910195403886123376571654164),(144,98966516703367),(154,1657439573716615272),(156,9335097462319832473769),(168,69822255308817260636004502),(169,436897547265941533),(171,2109625644956859334816091282415654),(178,7969898738139854856261),(179,2821354642355622406534557397003266604314992661),(180,172881056451848359234918751645926840066077),(181,22884835401),(182,76469207066496470970966057),(183,102768029760202199719116888),(187,2548009),(188,9224371956933029240979),(189,8191196642473344655502),(190,557139212270719283052967755910),(191,77075810226505036154028182),(192,8191075032088595030158),(194,572010483016966175),(195,8449428510717594312758),(196,62870636581021727692275848),(201,572004986331258911),(207,2821343744180241810753128682455294829202047109),(209,628941247145531512119742349454),(212,1531305794707619928),(226,7416419872882549883013),(227,31435871780660690542968870),(228,5132021587039489089445643652636692),(229,314470321581096005162735452204),(230,1062975419631083653),(231,107598678058756990325563397),(232,76473118411300978417803400),(235,124804368744580),(253,810742502202318980),(254,68915560935102388437680260),(255,1026919682631049348),(259,3247018800380387860487),(262,38387232159455901723058249),(264,10846928735012546469894),(265,10847144912193109417990),(274,819750800968704134),(275,26599061526398972111036436),(276,564561413225790614244471111833),(280,8412530502476195242009),(282,548888),(287,7379458821943284801608),(288,631419546256306113693263118486),(290,224307217989731),(291,6936791021115222950025),(292,24763678768),(299,107598678058756990325825572),(300,16913375373),(301,1769972931565568044),(303,7416419872882147139734),(305,454916894853103689),(306,569499570864167808608221454406),(308,269902968825080357342314709038),(309,626464157587698287280504643729),(310,4686022490507520434246),(311,102266259734690),(313,76170776257927826407596201),(314,572004985123282969),(315,52292277418492987725455495),(317,128452353101016640017170444),(320,5091493932633237569719700046651433),(323,104465887043719),(325,7969817686545936883848),(327,65289410679056260041703569),(332,13208337187768711503919),(333,257518126310462717474587705361),(337,8560329707621518287023),(339,824258248953766021),(346,1783483730783207455),(347,1783483730447704105),(350,3300654586388159899675400504979053442463055876),(351,901327040362071938462728454188),(359,62870489056614781230874760),(368,56826302738953897734586516),(372,29319698081412988824395796),(375,138550881624088),(377,1387141674136010772),(381,16576921686),(386,23112570649984925503808945425258789169676388802584),(389,522470888994742297),(393,15238406790591724052518),(397,1108009767241474203),(398,74357461126318348146303126),(402,38386973837475527650574367),(403,7674552683927042113669),(404,9334881263145278742681),(405,855785096552431766),(409,1134992874514612277),(412,76776124413251055037677592),(424,1135011022027194523),(426,68917036561995408194854982),(428,9297726496392966553624),(429,139101643472968),(436,851279847053607069),(438,1139514621251829917),(443,8523301086745326813319),(444,626466878297995236099029745817),(447,396364599655809055),(456,495453140125679633),(457,4685941425714227765321),(460,860288145685758111),(462,1148522919883980959),(464,6715330999293802741814),(466,2576116112871395935121864216879125),(467,4685936899572397154345),(468,68010047175517984443801735),(471,22884843607),(474,8523224525002509721750),(478,887298196832829572),(479,896305396087570564),(480,522465941125627924),(481,824258248953725061),(486,262470492037462823644113813510),(489,11953940561512800755716),(493,905316444572688532),(494,112163609419908),(495,1031423831812808851),(496,125358017388676),(500,4685927906668941271113),(503,12027664488512367419431),(504,27716673609),(508,113263121064070),(509,126457663250566),(515,812120101089538250969568321543),(516,314467903065360476801484333064),(518,169880452784198),(519,3481897),(530,15053020595190753755202),(532,923326993851793540),(534,1071983720276615337),(535,932334193106534532),(537,11363649245956354228265),(538,986377388634980484),(539,38387232159432809294143496),(540,15436906723),(541,76170850062927316989157545),(542,53332488675401),(543,67707225415789618471305270),(544,67798091974239577311694488451628417072),(545,1837537925454864445),(549,17614319685423847620709753636866113540),(556,69822255308817260636004505),(557,886471457437845056170933026895),(558,71939646596753318401589398),(559,227057674805279),(560,8264961069979492089943),(562,7969822202240862830646),(563,1134994527540666500),(591,14631461010),(592,4279923881266418958361),(598,35062427851554095318466580),(600,42207633849960524795283252391899766804),(621,70124486727690471911596168),(623,235851754438736),(624,8523224525002509770911),(625,4058752123909568069673),(627,1585320401323098129),(630,72241877839982844467003528),(634,262472305979671133941301526556),(638,175925887311889),(641,262472608100405034161413668908),(643,61312791481184198914210602122041696277),(645,127007083389081),(656,5152304036844942267395251136282721),(658,1126026915805282482),(661,74659729681887830950191268),(664,32644834507279763644162068),(665,1049447026616762533),(669,17613609726801645310645872814238875652),(674,589437689198110861021786103860296830713877),(675,139103656788064),(677,1108013066178961561),(678,262463237855265752722788368388),(679,1396207702229049397),(682,1071984270166769830),(684,13208364209366676987945),(699,70126110225837436143992964),(705,1112515015532159109),(712,119988322751631005075972102),(713,48384350527513),(714,1819524075560099884),(715,13208440771110232440870),(719,1639370194458083372),(723,3657466509564528242339273712503017882503159829),(724,130307430383788),(725,138554371571884),(732,314470321470415540720478142508),(734,13503584176538181550126),(738,139654017433774),(739,127008090030249),(754,308305598454081704325748117426933275605515304930689028),(756,3726679202636625477705),(757,12618707979973174157385),(759,1135000025098764425),(760,23203892232876892279743852128923277796909769228312),(773,631419546256495266526410383522),(784,1783494729926393914),(789,16913268863),(790,34088551841830),(791,8560320698774136848533),(801,188574767439925),(802,138554371514540),(803,1148549311787319474),(807,631424986976139917556459077794),(812,567037293304356864596162691204),(813,1148548762434330850),(814,1108013066782941337),(815,125732122559053364472348679),(816,345765270895278219710479542752294206185526),(817,1842008532686258180),(818,7748447747163028619411),(819,436899747295830041),(820,819740900598718518),(822,31133086873886975563300872),(823,2353026940507877404979661744947236),(824,2810177),(825,65288783422203759506407569),(826,13208440770560342286377),(828,3514641),(829,14499618272979467206722),(830,65288783476248604302254213),(833,396349755778867220),(835,3514649),(836,3547417),(837,262472608026645079463198662677),(839,10330573020586223763473),(840,11474370266987869544486),(841,3383583),(842,3726634156193246076957),(843,3547423),(845,304926235193437322909059146752905798410264),(850,5152182704211215236953524451074076),(852,3547433),(853,115758484547232673781022727),(854,14942340130748496445506),(855,163283382509576),(856,1819512527466643500),(857,1842030525603495980),(858,15237582610421116428361),(860,1265544484197007380),(863,3547445),(864,7416352313389977116820),(866,3137847),(869,3547447),(872,42041541457709927084151767179805753441),(878,3547457),(879,7969930299079092404295),(880,564533302859334660358784229396),(881,2150183033198643116711202311913476),(882,3318085),(885,3252551),(886,3318087),(887,520009945263137000742232925061962292117548),(890,13208422760010325221414),(892,17114824800),(894,572005537026596917),(895,2089056),(896,900800198816596040),(897,138548264091780),(898,1143994578694602878),(899,80273342496854),(900,819735405523927094),(902,55617266207346879662104724),(905,3481957),(907,9076874545743393079471),(909,9076626847213997645974),(911,257522661258232982507797012518),(913,1035908187637710950),(914,1333122667058085896),(915,684627416702812184),(918,210015244730399),(920,3514721),(921,1008886589873487968),(923,810728206269186100),(925,3416421),(926,7969822190145161576581),(927,42041825411449214021550671344788807833),(929,65289410679057909577621637),(931,3449191),(932,3481959),(933,2832539044521010807649430182259103491471679584),(936,32946918338680239438708780),(938,657604719426961424),(940,1652879341253935148),(944,3481969),(945,8523251547150365327510),(948,1612358492500041798),(949,3984893076825209905169),(950,9298190461721243885704),(952,463926292795432996),(954,107598382910851808959569961),(955,126034354072493372836585513),(956,138548934582325),(958,419247152002633912475140212974032112369668),(967,396364599655809062),(972,68915560935102388437680265),(983,1144041311227420822),(988,1878049427688955924),(989,454916894584545309),(996,37634960748789270405644383685800465950979744350236),(999,38551344259594473663763190226732097556),(1000,9335097462319832539309),(1001,21475344401),(1006,8560329705973257527462),(1015,38387453524891685070815270),(1016,6198831172421740118044),(1024,55616823417928518548504709),(1027,70126147164357731277897860),(1028,8560329705973257527465),(1029,70126110225834137407889544),(1031,15053020599040051101762),(1033,107598235332395619655786537),(1034,396364600125612082),(1035,5152306513329631407497292928835716),(1036,3800484172986658922516),(1038,93091568209844249846513669),(1040,287233524912174886024311808008),(1042,247610980104290664207699984388),(1044,436899747295830036),(1046,48384350298132),(1047,55617266207344130883035289),(1048,1878068121399910453),(1050,1589826199973724233),(1054,98967322140813),(1055,572017629976780850),(1061,122406174453919455710953476),(1066,3023169),(1073,7969898772228406386757),(1076,1491011),(1077,105015240130704),(1084,17614319690372888063741565640026431525),(1087,846777347407683732),(1088,886458763938104537795170590758),(1090,8449437547607555735699),(1092,77075810226508334890238102),(1093,572013783431176247),(1094,139098690928668),(1095,3980855898994492632343572209274800741999460414),(1096,1035926878865449012),(1097,69822882502617717389164677),(1098,819740904289386517),(1100,1144039663100477509),(1108,8412530535465772695652),(1126,1387164214124453908),(1130,4685791270896170439204197865914464),(1134,1139511323186667673),(1136,76776124413265903276703772),(1138,1135016517638963332),(1139,1540287703919812681),(1140,1540287703315832911),(1141,3579064689608527872017),(1142,9076653869361651949718),(1143,6936804533563372576901),(1144,2832539044521010807642478231593503470498578456),(1145,3023205),(1146,139101643718728),(1147,626453277144609765429198618758),(1148,3383639),(1150,3800425643785031442473),(1151,3383607),(1152,572005534879096857),(1153,153940822523929),(1154,1071984270166614182),(1155,153937466564628),(1156,76775312972716488426594454),(1157,544759509646406076895413289100),(1158,8377209626103450018907768112996405),(1159,27717001271),(1160,69824894656567),(1161,170428463505461),(1162,12544308438262644023316),(1164,3383679),(1165,689133764974657566),(1166,3210062270084858396703),(1167,572005537026596895),(1168,855784546461016217),(1169,139100301541428),(1170,70126184012810432111771782),(1171,68010047175512486482985096),(1172,13208364209916567396422),(1173,119303454654488),(1174,70126220762173494038429733),(1175,12080382004),(1176,3726656682439398203399),(1177,139654956302432),(1178,127008962707640),(1179,3800466178931463741513),(1181,4686022490508124422224),(1182,15033417824),(1183,2941271),(1184,1049438775446929462),(1185,9408668240539762811030),(1186,9408668240540568117398),(1187,3416405),(1188,3726679202636625535049),(1189,436897548205236241),(1190,1144000075715223573),(1191,2892097),(1192,176478126538832),(1193,9408979012556504359090),(1194,169878707732528),(1195,841869352861222898475878096916),(1196,945894395664112099662886666343),(1197,210015244730423),(1198,176477522042888),(1199,169328347856925),(1200,628943363835676546786663653508),(1201,105015844151461),(1202,1112492474403037332),(1203,26599061472351928090566676),(1204,977380085454143540),(1205,67101249760377172994998414),(1206,463924093839401039),(1207,210015244574782),(1208,139099495989288),(1209,3137905),(1210,3023207),(1211,6715425560588098134068),(1212,16913072217),(1213,118760746180777),(1214,107598936367218867256721444),(1215,22952026199),(1216,436897548205686854),(1217,262470492037476332793191841836),(1218,74355727132375419045724295),(1219,262472608100405034159198871558),(1220,8523413685533043662982),(1221,135253420482713),(1222,65289410679069454651039877),(1223,1878109354294181908),(1224,21476401200),(1225,139654017458350),(1226,53332220035089),(1227,31435318297265438351106056),(1228,574471886044236158666949132424),(1229,139654017376430),(1230,3416373),(1231,436897546057981981),(1233,3726638659792269549588),(1234,3246933231987669106708),(1235,119307279974472),(1237,287233524912201908171026235412),(1238,1878122548433715220),(1239,396349755778867208),(1240,8781695141206178586793),(1241,9334881264245931221140),(1242,56494542842845254061162640242181898260),(1243,1148522920622260386),(1244,3137857),(1246,3514709),(1247,3246933230887956152340),(1248,725165861937872926),(1249,1044936279962443912),(1250,3383655),(1251,127557845835945),(1252,210015244476478),(1253,70126220762169645747732615),(1254,8523301086745796616327),(1255,8523404687681248616600),(1257,10920801280799883444249),(1258,571990141716283430),(1259,454896551270359060),(1260,123159866572825),(1261,210015244730471),(1262,287235338559212776993038139428),(1263,62870046267194771252543621),(1264,4685968447861210726448),(1265,3137895),(1266,67102393467516392284758158),(1267,138551887667289),(1268,101708449873944),(1269,900803494868099096),(1270,8523427196331925774470),(1271,1144019320592203934),(1272,2531625),(1273,65288783422205409042309253),(1274,2629929),(1275,1585320401322975257),(1276,841868142127126952720231464980),(1277,139650795937950),(1278,3449175),(1279,6752283043033209102486),(1280,4279923877417926762516),(1282,175930383663135),(1283,3449161),(1284,31435650374691410768592904),(1285,1535784104292442185),(1286,7379521872338403491912),(1287,2150190453584585897409895756611588),(1288,9298203974172413624516),(1289,76171071437359852419358856),(1290,1139514621721690274),(1291,163283383017542),(1292,10330573027183293431813),(1293,3449129),(1294,127008962560166),(1295,228704928858192),(1296,32039965665502439871258630),(1297,6936791021115223023769),(1298,86871620378757),(1299,1531277205525930013),(1300,4280081524847912026180),(1301,9335097462319832735945),(1302,9335097462319832735908),(1304,1445708812874612816),(1305,103366375415941),(1306,4686022487208985493535),(1307,628940642055360348704992313486),(1308,1878056576125435977),(1309,628947895684105556716598509716),(1310,1531279404549349396),(1311,9224412492627606724791),(1312,3514711),(1313,837766848812695697),(1314,846777897163399315),(1315,1148522920622301349),(1316,8523413685532104114310),(1317,12986944727638820331537),(1318,1396185707164639270),(1319,89464348029142593159110694),(1320,10920927384338698674214),(1322,4706091024657652984521996463636649),(1323,76774205897842342570958974),(1324,9334881264245931221125),(1325,4279923881266418958356),(1326,846777897163571333),(1327,21475344425),(1328,1148555905367113890),(1329,2150190460839210870385628521054212),(1330,3247018808627060686886),(1331,3514697),(1332,2695465),(1334,193520556769297),(1335,1531279404817907785),(1336,98966516727829),(1337,1787965337157812228),(1338,522468140216147988),(1339,1108011416911683768),(1340,4503148070659668846165739286274198),(1341,1108011417515663544),(1342,1261056276927029265),(1343,1135007722082852996),(1344,57732960210173972947656861),(1345,1026930678417629238),(1346,9076870067983295602854),(1347,391853303447068703),(1348,846777897297813668),(1349,169880452276244),(1350,74357498236005667501957255),(1351,1950092727203282982),(1352,4624934140076169162931527503552660),(1353,1040433780048076967),(1354,104465887043734),(1355,70124486763719268796407943),(1356,8449437548707872874653),(1357,9076694401758298259591),(1358,100617461989524),(1359,257520848017082022251635179528),(1360,139654017433777),(1361,725163659088871452),(1363,14610298737421724516418),(1364,1589831148581290032),(1365,188022998622278),(1366,12101519024299711209542),(1367,15301853284),(1368,33249445004553216240173104),(1369,609126650177158998776142250116),(1370,35062427833535297956847636),(1371,6789104464786470010908),(1372,1333121018595975206),(1373,123323420585954960200106050),(1374,4990047236500344252625270697410694),(1375,828761849185280148),(1376,1387137825643986969),(1377,3481929),(1378,287233524432473962368288849928),(1379,193520556769357),(1380,66497856775238581375606917),(1381,103366375415972),(1382,9335097462319832473764),(1383,9408884439712303276198),(1384,841869352861222924866036629524),(1385,210015244238899),(1386,1535775853122846728),(1387,188572149948424),(1388,188029843734615),(1389,127008694149304),(1390,27917778992),(1391,1950087779065298969),(1392,436897548205465629),(1393,102767992528900092735529048),(1394,138553766780969),(1395,522468140215640084),(1397,1657381842846081063),(1398,522470889263661076),(1399,3449113),(1401,99135754568064471178706952),(1402,396350855290494996),(1403,1855543526596149296),(1404,436897547735474196),(1405,7969822193993922060423),(1406,9408879910273145970838),(1407,65288783476258500376731781),(1408,1607845547359404080),(1409,23204159862244026830273392373835324557315603144857),(1410,571990141716308016),(1413,15975348768584749056008),(1414,9076843046387410083975),(1415,1022420481855627428),(1416,1022418282630906004),(1417,8523224525002509566087),(1418,67102393539577835217404049),(1419,1396172513025081391),(1420,1135011021691650204),(1421,8449437547608159715461),(1422,69826370846768),(1423,572013781686124561),(1424,896269658066968593),(1425,13208364209916567396390),(1426,8523251547150365401238),(1427,25703407686),(1428,314468808947960346194156240900),(1429,572013781551808543),(1430,1387137825308483604),(1431,1843286),(1432,9076626847213796245567),(1433,67102172214685994126139542),(1434,69823149506607),(1435,3969690553971082799482829887041415022196932644),(1436,4665508860383831871946803288547380),(1437,210015244632155),(1438,138548129177641),(1439,6494006103054195196039),(1440,1819512527466668073),(1441,14647975850803988865049),(1442,170432825581621),(1443,262472608211071987804453117958),(1444,22951944265),(1445,1540287703315832905),(1446,138553767559237),(1447,125355601207437),(1448,1878056576125435972),(1449,626467786025566774630070681732),(1450,10921224649951651635236),(1451,115461492400044299175059507),(1452,68623971410886438107263640149265203244),(1453,15053020599039849799746),(1454,42041460300838040539006814173208412305),(1455,13577299091390624038989),(1456,125908578394281),(1458,21475328041),(1459,202317321011248),(1460,70124486763723117422649479),(1461,3023129),(1462,238050173198344),(1463,237501021880400),(1464,6267836565041356498756154597605384),(1465,572010485097627710),(1466,4685869359321881919519),(1467,4685936921012873895977),(1468,170428463505427),(1469,193520556793944),(1470,135801900679222),(1471,4280081522648821243924),(1472,995359295833571348),(1473,4685869359321881944095),(1474,8560118005450527875111),(1475,1720444884026318879),(1476,62870636594536924620849285),(1477,1396183508611162150),(1478,8560262128887155966006),(1479,8560320698774204096645),(1482,8560118005452340666440),(1483,1585320401323098189),(1484,1261056276927029255),(1485,9371986446864738533545),(1486,846777897297813541),(1487,13134604256868827963428),(1488,1139542110049312935),(1489,1261056276927029253),(1490,107598678058756989990314020),(1491,107598678076772488547999780),(1492,25636626539),(1493,210015244230715),(1494,1040457421494231173),(1495,108312969494662),(1496,12544308438262710738963),(1497,257518126310462717474587705352),(1499,13134604256868827963460),(1500,1720444884026376251),(1501,819754098428919829),(1502,119860593524822),(1503,11843278096073809510408),(1504,9297848146915528572982),(1505,1026913079789002789),(1506,76473265944715673285705885),(1509,71335183677961894102442152),(1510,8412562074958963245224),(1511,99139185693987378546917384),(1512,1139540462795194525),(1514,170982581846078),(1515,210022760964158),(1519,77078245480477032680317118),(1520,103366442524835),(1521,154487893983312),(1523,176475777458226),(1524,70126110225834137407783044),(1525,609136625549358428175966994566),(1526,8560262142083443769477),(1527,69823149563952),(1529,197366498385958),(1530,69826370732063),(1531,522470888994742292),(1533,122608969900183),(1534,14631461015),(1535,515044718053547161499015979150),(1536,25703202876),(1537,549707643026093256057979797638),(1539,1724945735277625394),(1541,8301863581822666064020),(1544,609131788111892360949530787975),(1545,53332220239952),(1546,53332488683607),(1548,27716681815),(1550,7969822189595405721735),(1552,210015244574751),(1553,33249297399069381187207216),(1554,7969822190145161560199),(1555,69218419646861845674139796),(1556,572013784303386662),(1557,38387453524888384858210352),(1560,824256600089026713),(1561,139099496235048),(1562,55616491367525793297211525),(1563,129757876101316),(1564,3691814546196360548097185681571974),(1565,1040457421293019271),(1566,572013783431176223),(1567,15237474531176885067814),(1568,609136019573626447386241253544),(1569,130857387728993),(1571,1724939137671037008),(1573,3800484191129942917140),(1575,10551956479016163336221),(1576,1616862093402554430),(1577,8449437547608159789189),(1578,1657385142991790097),(1580,13577299091390355546160),(1581,125907571761305),(1582,522470889196552212),(1583,15237479035876762239014),(1584,127008961847393),(1585,8523251547150365376678),(1586,193520556761117),(1587,8449455563656138137748),(1589,67103094659984316997820566),(1590,8264965591174996852832),(1591,1067452079008948356),(1592,71335183677961894102401192),(1594,846776247694598292),(1596,175926021529617),(1598,287235338559212775893325447236),(1599,4685968444013457047614),(1601,48384350330905),(1603,68010194893607205894095007),(1604,1040457421293019305),(1609,1657385142991847465),(1612,68009493665100585403318407),(1615,10921224649951651635208),(1616,9076626847213997572246),(1617,70126147164355531113824388),(1618,96723142191511198560862256),(1619,70126220762173494038659208),(1620,65289410679070554162667655),(1623,981897982155882520),(1624,1135030815786934473),(1626,6789217068525815013509),(1627,812120101421584155593287475268),(1630,28790423639),(1631,53332220239945),(1632,93091568209844249846685716),(1634,170982581395504),(1635,8560118009301034123397),(1637,8744747577974843482260),(1638,71939646596761015184359593),(1639,22951944217),(1640,846777347407683748),(1641,7010587001310781128854),(1642,8449433044008532385925),(1643,113263121064073),(1644,89464348029142593159110664),(1645,1112492474403037317),(1646,7969822190145161552008),(1647,11437445230550093045801),(1648,1261056277732335624),(1651,572010484828921881),(1652,812120101642945084477869203524),(1653,7010591510957722427527),(1654,1657384043480219689),(1655,65288783476248604704972947),(1659,126457663250583),(1661,9076653869361651949734),(1662,76471236537145840095379486),(1664,1842030525804879918),(1666,70125667467947571359719569),(1667,2150190453584401461496005454520324),(1668,138553096519884),(1669,55616823417928518548480145),(1671,89464347903039054343864345),(1673,126457663250599),(1674,2251609940426824538008949281472556),(1675,272378244514577812723161440294),(1676,572017631721873470),(1679,19275996696640531701773554442528407620),(1681,1914090322020597808),(1684,810734804546076693),(1685,59243416400319521383055493),(1688,1040457421158686884),(1689,1819512527668027438),(1690,1008905282778824725),(1692,1540279456911400967),(1693,101167217795220),(1694,107598678058758090038738980),(1695,1026919681288339477),(1697,69823103940122639177228424),(1700,1040457421158785193),(1702,8264848494286016135264),(1703,5131994375935408803559223275454609),(1704,1031427681043259561),(1706,8523251547150365376681),(1708,76470756885714495001133084),(1709,819734303528853558),(1712,71637415024765417651994760),(1713,6678405983748827086872),(1714,68009493773195773157253270),(1717,8523224525001905586323),(1718,628950011304289882315237302293),(1720,76775312846615698860220566),(1721,619027450555899340452879679642),(1722,55616823422433217687486599),(1724,14094348399192962482228),(1725,68009493773203469805756551),(1733,628947897455209185316324098214),(1736,16913277054),(1737,8560226109437932273733),(1739,1144000077460652053),(1742,1013410531741196420),(1746,1008892088639291413)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2566788 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ad4121cb3b1369 0x1d743ad89471232 0x16c585871485db 0xf140ec80d70956) (w 0x31c45e581bb0136 0x16643cf8c370a6e 0x324c2e98c5508f2 0xb142b8818305da)) (q (w 0x148c2b988c1110e 0xf1c59d898285db 0x1ee448c86b5165a 0x1d6c1c0838b0d7e) (w 0x17644f087670eba 0xbca1cbc2c50ae2 0x100c29c81d916e2 0xeee2918573078a))) (q (q (w 0x1ee408f877f1675 0xe5c23e83bb0956 0xd944d185710c06 0x221c30182ed0fc6) (w 0x268c08388bd1182 0x251c4ab8236823f 0xbb639087190d52 0x28dc53c81f71599)) (q (w 0x68c0b882a5085e 0x208c0c18aa312d6 0x1fec239846f00ae 0x80417684ae8347) (w 0x16b42a8855307c6 0x148c0e487c1023e 0x15c430186070ae6 0x5b408388bd058a)))) (q (q (q (w 0x22fa08fc9a30caa 0x1954083811f0726 0x1512083c57102da 0x109437d86f103b6) (w 0x13ac2d385b50ea2 0x10f464985db09de 0x8d416285710a0e 0x47e1d28485020a)) (q (w 0x47c5d4897316cd 0x2e9208fc2c50ae2 0x324a0e4c59b1602 0x1d8411e84af0802) (w 0x1e043c186a913fa 0x72427a8b3b0f0e 0x33b20e4c2c50ae2 0x166c2408ba511e6))) (q (q (w 0x1cb43fd42a58ae2 0x2c14086ab0252 0x23041af8d330c6e 0x2ca41d5428183c2) (w 0xa043bb86d50cbe 0x230416285990b3a 0xfc439c428183c2 0x13d430e82810eea)) (q (w 0xd040e485b7054a 0x22fc4388a6f0c0e 0x180c1c9844b02d6 0x8d407d810b0ae2) (w 0xf2c0f088c1020a 0x1f8c293816707d2 0x59e32a8109023e 0x11f435a85b515ed))))) (q (q (q (q (w 0x1d441388c7082d7 0x324c2e984810b32 0x1d6a0e4c2c50ae2 0x8d40e4828187e2) (w 0x15c4162816b020a 0x8ec02f83cc8393 0x1c8447c86a90f92 0x154c1f18201095e)) (q (w 0x180c0e485ad0aa2 0x41411a80fb0212 0x15c4162816b023e 0x327c50e41c98a46) (w 0x12bc64983e30802 0x1e0c35489fd0ec2 0x15c459d87870f02 0x4a40d142a5858a))) (q (q (w 0x293439688710ff6 0x1c8452086cb0f0a 0x15c10084af07f2 0x16b42a8855307c6) (w 0x148c0e4861d054a 0xe4c45f86070ae6 0x34d4460857107fa 0x47c45e81090fc6)) (q (w 0x41c08f8d3502ce 0x41e328865502da 0x211208fc2b91a65 0x41e0838655197e) (w 0x59e29385ff13f1 0x5b600081071245 0x16dc2ce85950ddd 0x1d843958c5919da)))) (q (q (q (w 0x1c444a386ad1232 0x59c27784eb0e16 0x5ac42988611292 0x59e24282c50ae2) (w 0x27a46328b030fad 0xe1c0da873110a2 0x30ac3ca87f30eca 0x16b41c88bf518b2)) (q (w 0x1ed40b3885d1886 0xb1440683fd0152 0x141459c84850c72 0x27a422c40a98ae2) (w 0x59e3da880d10a2 0x1bc20d1c9511409 0x16c2ca8af316b2 0x59c094815904e2))) (q (q (w 0x214c430885113d2 0x29a457941678f6a 0x6bc48881668393 0x13bc27587d70d5a) (w 0x21841e5894909e2 0x3cc2b8816b10a6 0x12140d187f30f6a 0xa0462c4167858a)) (q (w 0x59c42e8c430b5a 0x214c43080a90d16 0x15c42828b39058a 0x41c41c816d0156) (w 0x170400440a98002 0x59e2d88d14820f 0x13ec24a809d08ad 0xaf204ec5a107aa)))))) (q (q (q (q (q (w 0x454564416d85e2 0xa064aa82f284e3 0x127a152c60f0639 0xbda077c0ef09ca) (w 0x1b5448c899d15a6 0xd7215ec3ab0da6 0xbb61728a3f01de 0xb541c3895505ed)) (q (w 0xbde16f8cd485e3 0x2a5a18ec1290741 0x158c409435d867a 0xe8619e8b68872f) (w 0x97a1d2c08d1a85 0x8d4086425f8692 0xeee300881c821b 0x193a1e3c3b71049))) (q (q (w 0x130465b43cd8c1a 0x1b611a806c87d3 0x4720e7c5ff039d 0x540be411d86d2) (w 0x100619f8afc82fb 0x9ca1a1c34306f1 0x34ec38642738caa 0xb865f082e086f3)) (q (w 0x320a201c5ff1041 0x12fc4164425897e 0x112e1db86e2887b 0x295222bc4bb16fd) (w 0x162413444598afa 0xee61dc8a6284d3 0x28ea0b3c58b02cd 0x17fc4d5447d9a76)))) (q (q (q (w 0x12562b18d168903 0x2442250c6030941 0x34ec05d44e58976 0x13d625d837e8177) (w 0xe4a283c4c1126d 0x131433643938aca 0x15f62618c148a8b 0x1b422cdc55f13b9)) (q (w 0xedc22045a7868a 0x46008819e876f 0x5b20cfcb9f166d 0xdcc522416d8046) (w 0x9ce1a282728883 0x24c213bc1b104ed 0x12ec62e45c9897a 0x1836260820c8bf7))) (q (q (w 0x1ba2d3c57b0b4d 0x2d9c1db406f86da 0x460d88010876f 0x1f32319c3470131) (w 0x22b4319864f905a 0x19b636e89908cd7 0x4f2335c6510cd5 0x17fc1e0413d80d6)) (q (w 0x19ac1fe88d11132 0x80416289d28783 0x103c25a83e3143a 0x4f433f868511f2) (w 0x16b404f8c92827b 0x231c2428c430ae2 0x15cc09e87cd0cba 0x27e33586070782))))) (q (q (q (q (w 0x27a09ec43f10e5 0x27e0548c330ca2 0xce21e0c6db1321 0x23442ff882d17ee) (w 0xce632a88c70622 0x193a25ac35f0d05 0xce6456833918b6 0x2b14385822d187d)) (q (w 0x8b62ff8a3d1896 0xf9c1fe88d11132 0x12c4499465d8ad2 0x13c428344b18f9a) (w 0x12c432a88e1118e 0x236442783390cba 0x27c05483110ca2 0x1a844d686368673))) (q (q (w 0x17dc33782370b32 0x45c1948c7503b2 0x12c61a385ff06e6 0x12c43f68bf71265) (w 0x158c41687cd058a 0x82446885ff0a3e 0xdcc08b89648963 0x197606587ec8bef)) (q (w 0x152c32a88c70bee 0x20b43e684d5068e 0x12c645684b10afe 0x29922a2c06b0a89) (w 0xdcc08b8c7505a6 0x177c62f87288cd7 0x1fb427889150a1e 0x231c2428a0b0cd6)))) (q (q (q (w 0x1f342b483e70412 0x21f432a84b10a8a 0xce432888d9109e 0x27ea04fc0a9013e) (w 0x88c1438331025e 0xdcc4d98bcd1ac6 0x1f0c2ff84570f56 0xb7c304833b0c72)) (q (w 0x12c62ff84568673 0x142c46e88a3156e 0x151629f833b0672 0x189c51f80e5085d) (w 0x23dc5d0826f1466 0x171461d8a1d03a6 0x310c3e887171336 0x10f42a285730a46))) (q (q (w 0xcec16f86090c72 0x19542bc88a08a8b 0x1514416892b0c32 0x1824054833b013e) (w 0x237422b8ab68a8b 0xcec46487c50bfe 0x106c30984188bbf 0x358c1e280751536)) (q (w 0x26cc255878908f2 0x1c2c3ad83911926 0x115c60c85af0f56 0x1ef43e185ff0ac6) (w 0x19ae16f86090676 0x19be45184b10fbd 0xf1423c86df04c9 0x1e2c2558c930116))))))) (q (q (q (q (q (q (w 0x30641c8870b0eb6 0x9962ff84570b5e 0x157413280cb0fc9 0x237433784d50c32) (w 0x182419d85df0cd6 0x229462d87c484cb 0xe644f781888bbf 0x32bc1438075015e)) (q (w 0x2a6404e8bd11ac6 0x166423c83731366 0x31942e98c930f56 0xe44394875b0f12) (w 0x159c16280dd1832 0xcec31c87bd0f62 0x2be06587de813b 0x177c04e8c5b11ba))) (q (q (w 0x2c8a04ec43d04ca 0x6261008c9312ea 0x1e420c833108f2 0xf143998a9b018e) (w 0x28cc184801f0222 0x147c2ff855d05be 0x182430c857f117a 0x2cac3fd401f8676)) (q (w 0x31e1af8a151862 0xb142d788dd003e 0x195445088230f82 0x2742a3882d1256) (w 0x27c05482df0a8a 0x27621e87b6803f 0xa132c86d0c66 0x1e5a2a2c4f1030e)))) (q (q (q (w 0x45c2d78391051e 0x17fc2b184570fb2 0x13c4001428f89aa 0x152c2fb87d90b5e) (w 0x27a426a828f1282 0x21b4175882d0f6e 0x21c2132c26510ea 0x99648882650caa)) (q (w 0x1f9a147c4e50f81 0x158e45f88c90962 0x177e10483871851 0x1fbc3c385e7151d) (w 0x992335c5af12de 0x7e054809f003e 0x25c2132c4e51141 0x12c4423467789ca))) (q (q (w 0x356432a8c5b108a 0x139442244b19076 0x1ecc33b84b08d1b 0xbac00f8841087a) (w 0x28f200fc09f0152 0xf2c11644b1928e 0x23742b183e706aa 0xcc465a88d4845b)) (q (w 0xb7c094815108fa 0xce43e043559046 0xebe1d78a3c8673 0x1ff436e89911241) (w 0xb1463281a30e6a 0xebc45e87e5090a 0xb7c416833911ba 0x186411684d68673))))) (q (q (q (q (w 0xff42b883390b0e 0x524197422d8c12 0x30ec2ab837b11ee 0x16b438b899b1856) (w 0xb7c30486391886 0xce649a85230ae6 0x16b447c8ad90aa1 0xe341d88b1d0da6)) (q (w 0xb1419c83550ff6 0x148c49a84d70ae2 0x182431c83fd0ae6 0x15a4306422d845a) (w 0x1cd219cc7c10f8a 0x1ffc06c89210cda 0x366242860d0346 0xb1406c83930a8d))) (q (q (w 0x8b419c88dd0ae2 0x20b417589e905be 0x2a44274894881b3 0x7e4330422d90e6) (w 0x33f408b8329045a 0x21c41c9887506e6 0x4f2116c7f50c72 0x68c11687d90a8a)) (q (w 0x1edc4388485058a 0xbac4f483fd01b2 0x2d5206cc655105a 0x244406c413d8d52) (w 0x68e258872a81b3 0x135c49a850d108e 0xa19cc84507fa 0x1eec278884718c2)))) (q (q (q (w 0x211424283391ab2 0x20ec19d82eb0caa 0xe4c424433981b2 0x1a3219cc0d90672) (w 0x7c32a833901b2 0x21f200fc0a9013e 0x193a04fc33f0ca2 0x19442e388ad09aa)) (q (w 0x10f43e6409f813e 0x229c07640d98ca2 0x23642af80ec8673 0xd563288aaf11be) (w 0x19444568c5b10f9 0x27c06c835586aa 0x164c433409f803e 0x262c3e640d98ca2))) (q (q (w 0xebe3038651115a 0x22b43e68a571009 0x15742c283388a8b 0x13d42a2888c8673) (w 0x195406c88c7133e 0x27c328886705aa 0xcfc04e409f803e 0x2346c9409d8692)) (q (w 0xf8c4a387a50956 0x9b43bf84790916 0x163c4698ba91276 0x9bc2e18aa081b3) (w 0xe6463182e5120a 0x31b44498cc703d6 0x9b6411821b1ae2 0x17cc313813904dd)))))) (q (q (q (q (q (w 0xb94598406f80de 0xb2c2e5826f0c82 0x1e14128850d059a 0x23e4520808d0e52) (w 0x86c4a584b30f2a 0x18364308025101a 0x1cdc0e2c1f30389 0x8544ff8ceb025a)) (q (w 0x2034037825d073e 0x13c43f987d70c9f 0xc42e84e9187a 0x183442f88910abe) (w 0x215c42880250c12 0x19542c9885b10c2 0x24b2330c339013a 0x2d5c3c482f9011a))) (q (q (w 0x1afc394878514da 0x12cc39088f91482 0x20a2336c6030436 0x714393467789d2) (w 0x8544ff8ceb025a 0x19dc037825d073e 0x1f0c57087ab0f62 0x3b433687c50abe)) (q (w 0x716304898b0f8e 0x2fd43c285cf09bd 0x16bc0e287ad1842 0x1f1c076866d0f8a) (w 0x1e220e2c6091316 0x1ca401c8a6d060a 0x1c9c47c8893007a 0x35c4096812f0966)))) (q (q (q (w 0x18244c586390436 0x1e044fe8aaa8073 0xf7429e430587c6 0x1bc0f685a309f6) (w 0x229412e855f1146 0x4a440087af13fe 0x172c68c439f9036 0x13bc5ac87290a1a)) (q (w 0xe341b185fb15da 0x3b41cf87f7030a 0x71445387bd0fbe 0x8d404e86390672) (w 0x71657086030cc2 0xc760d7831d02c1 0x12ac25781650a19 0x1e144a389fd0e62))) (q (q (w 0x1fd4610877f0f02 0x157c4398583063a 0x262c26a808f10ea 0x1edc3ec80ed0132) (w 0x2b840e2887710da 0x2763018661013a 0x596438892b138d 0x215c428896912f5)) (q (w 0x19840b2809d0f6a 0x27c00f83390caa 0x13942c980aa813b 0x71632a87c08157) (w 0x126a18ec4e50692 0x11a42d083fb183a 0xf1420e84210a6a 0x3b42af87cf117a))))) (q (q (q (q (w 0x1fec3e088bf011e 0x19542f688a11182 0x24ac18e85c70c32 0xce416a8b7509ca) (w 0x7c04f809d0156 0x2644488d18863b 0xc743da88570692 0x27c04e83870156)) (q (w 0x205c098409d803e 0x35c452c84411502 0x27c5fb888c813f 0x157c46c821b065a) (w 0x182416f85270bfe 0x21f4463802500ce 0xbac41b88df115a 0xce41a286550ca2))) (q (q (w 0x10ac5fe4067826e 0x189c5e285fd0b52 0x2bb44b1829f09d2 0xa1c2ff82510662) (w 0x92055c07b0432 0x14345d486410b96 0x23e452087290f0a 0x86c196837b0966)) (q (w 0x205a18ec2eb05be 0x23bc384807b03a2 0x21ca26fc3730882 0x13c42ff8003030e) (w 0xc7426f87d908ae 0x14d61a286510c0e 0x182446480ab0e45 0x2f842208a5905be)))) (q (q (q (w 0x10e466881e9068a 0x27fa055c3731aa2 0x164e3fe88a9025e 0x17fc2af80d9002d) (w 0x7a40558c3d0b26 0x26cc6688be11aa2 0x2ae1a282eb06e6 0x157c00184f10fc9)) (q (w 0x14f206cc5630b5e 0x7440f88635082a 0x13c43f445939aa2 0x3642d780170006) (w 0x271c05585930ac6 0x196200bc34505d6 0x74403d80870d4a 0x157c001887309e2))) (q (q (w 0x21dc43a80250b5e 0x19441758535002e 0x135c4e34003868a 0xa340b4401790da) (w 0x37c34b80bb189e 0x29d4098872109e6 0xcb41c688170966 0x86c3fd8a250fc6)) (q (w 0x151c136874b0f5e 0x164c45e85ff0abe 0x182416f89c7004a 0xc43888871182) (w 0xbac09b8067002e 0xce41a286550ca2 0x86c04f832c8007 0x157c22b87c50f56)))))))) (q (q (q (q (q (q (q (w 0x942c987c30bfe 0x1f1c30482df138e 0x194417587b70f62 0x157c0124067868a) (w 0x11944398877013f 0x262c26a83430c12 0xd141758067172a 0x28ec0aa81d080cf)) (q (w 0x271c46e8a0d0cde 0x21b43de82a70c12 0xc0b280671036 0xd1419c86510caa) (w 0x2aba001c01f013a 0x1f3446c83430abe 0x22b4012843d075e 0x1944175883711be))) (q (q (w 0x17c2033c01f013a 0x1f12055c07b010e 0x17fc2af845711e2 0xbac3e387c3004a) (w 0x2fa4182896e8177 0x8a42fb81ef0ac6 0x2644c584d5011e 0x14141a286510176)) (q (w 0x74404780aa8177 0xd1419c86510176 0x157c45240ab8a0a 0x228c19485f70e7e) (w 0x229c01283450cde 0xf7c11f40bb85d6 0x2ac3de80bb03a2 0x22f2055c3450672)))) (q (q (q (w 0x941a180bb8abe 0x230441187c1117e 0x24ac2e386551142 0x19c1c3843d0156) (w 0xbac1a280030622 0x1b82001c01f013a 0x19e07685890b1a 0x3b204ec65509ad)) (q (w 0xcfc3db40ab976e 0x15ac07640d98692 0x27b211fc8df02d3 0x2364136c7af0256) (w 0x23443e680ed0aca 0xa9e1fe88df10fa 0xc3288cbf1265 0xebe2b28b8c860b))) (q (q (w 0x19e2ae858100cd 0x287a22bccbf1179 0xffc4c04465928e 0x121423284f38956) (w 0x9b442f85470c06 0xebc26b84570aca 0x20b406c856b00ce 0x119229ac63907fa)) (q (w 0x12142798871090a 0x14d442888710c06 0x83446944658caa 0x232c460826d041b) (w 0x1f1c43b85310caa 0x119407685890b1a 0x1196416863907fa 0x1c44389856b0155))))) (q (q (q (q (w 0x2ae1e585ff147a 0x11944168349051d 0xa3e00f8003060a 0xe1c42e82d51029) (w 0x1e044fe8b4889e7 0x14c662185ad0c82 0xe1c27986fd10be 0xf7401887ce89e7)) (q (w 0x148c6988a2d078a 0xbe41ff840c8a6b 0x180c29a81d9134a 0x22f442d88bf05aa) (w 0xff4147856509e6 0xc14055846500ce 0x2ea2147c01f0006 0x163443088310efe))) (q (q (w 0x119414780ed0b1e 0x195400f8003060a 0x18640aa809c851f 0x7440f8852b01f2) (w 0x8fc468409d868a 0x274055845682ab 0xa3c32a806707fa 0x24f2001c01f0006)) (q (w 0x7e00184bb0caa 0x16d42f1861d033d 0xaf4320895b06c2 0x2934101856d058a) (w 0x1aec47f89190e26 0xe1c16a82f90d6e 0x8d425c800710e2 0x180c25f84bb0f82)))) (q (q (q (w 0x35340ae406783c2 0x1fec4e081291952 0x1cec0e785e48157 0x784301877f1232) (w 0xdec140428f8a3e 0x4a43f1832b06ca 0xa3c61087fb0156 0xd04100820b0b3a)) (q (w 0xb1443884950b36 0x15e445f88190b5e 0x12e40f080670aba 0x12fc3e084bd1142) (w 0x19e30184bb1182 0x16b42a883e3096d 0x1e1c3648a410c82 0x148c2bf86070d96))) (q (q (w 0x316c4388387168a 0xe9c45f428190b6 0x316c43883870502 0x216c3e08067117a) (w 0x12fc25e88451142 0x1b1461040678976 0x195403342819226 0x71200fc003003e)) (q (w 0xc033c4bb097e 0xb7c41180c6851f 0x14bc43185d8818f 0x1d144e2873b0eb6) (w 0x4ac19882011646 0x4443998a9b00f2 0x2a24519830903b2 0x16bc30482df018e)))))) (q (q (q (q (q (w 0x147c1a38651118e 0x21c2182c633117e 0x231c2ff83050bbe 0x22fc2b384b90ca2) (w 0x12f445082c50c66 0xe1c33543058976 0x22f462d88710412 0x18cc45f8567060a)) (q (w 0x194446384bd1142 0xc1625d88450976 0xc00f828f0caa 0x97c0938d4c803f) (w 0xa021d3c1af0d82 0x153c1284281870e 0x1adc158890c881b 0x1f8c1b2895f05e2))) (q (q (w 0xb5414087fb074e 0x22fc2c2808f02ca 0x171c25f88a1127a 0x24bc30184b90692) (w 0x12ec25e801f051e 0x92147c6550006 0x230445f81d10176 0xbac32a8585011e)) (q (w 0x171c0e2835b068a 0x7c14783450177 0x12e425e84bf0976 0xb541bf40038006) (w 0xe6458a8a78803f 0xa3e1008ca4838b 0xe0c1f287590b79 0x3164676827906fa)))) (q (q (q (w 0xecc1d888e7095e 0x1cbc36e88f90ec2 0x15c428687350e52 0x69a1adc485058a) (w 0x1a2c3ea437d82ea 0x26cc07f87db0fd2 0x32c3d5437f81e6 0x3cc4d9837f0707)) (q (w 0x3cc19d89b31b4a 0xff4000800306ff 0x1f6427287ec8003 0x1a2c41d43a781fe) (w 0x2872232c86910ee 0x8da110c3f50442 0x1f020bbc31702ee 0x1a2a18bc4bf0976))) (q (q (w 0x1194272884f11be 0x13943db44af90d2 0xc5c25784f38f9a 0x8245f98674895f) (w 0x118623088c68a57 0xc5c0018001095e 0xdfe18b837e8003 0x1a24252873513ed)) (q (w 0x1ac242813f132e 0x139442788ad0ae2 0xdfc18b84f308ca 0x4054837f08c2) (w 0x31a000c003062e 0x21144638547058a 0xfec20c84791826 0x18c42fe849f0862))))) (q (q (q (q (w 0x1e6460881250a66 0x2a7423e8abf0612 0xc07980a905be 0x10e43048341000e) (w 0x426a8c5b0a16 0x1ce422f80aa818f 0x216c08483970fc6 0x211446388bd0a8e)) (q (w 0x31c25d84a3060a 0xc1a08c5b0a16 0x5da055c00109aa 0xca463a81d905a6) (w 0x159c32e834706e6 0x21f446c82c50412 0x31e31980f3109e 0x58c0dd86691829))) (q (q (w 0x16bc1c887970116 0x139441d88750ace 0xd1c26a80f3018e 0x16c21b40c78c66) (w 0x15fc20e413f82be 0xf8c45e808507ae 0x48c38f852b0e66 0x247c3fd813f024e)) (q (w 0xe1c10482c50ace 0x21144638871117e 0x2a41a38633018e 0x426a800301e6) (w 0x331443840c78156 0x4fe42282c5118e 0x38455c884b1a65 0x21c409f8b4481c3)))) (q (q (q (w 0x12ec18288c710b6 0x2ae00080ab018e 0x319428684850fbd 0x237425988f90e52) (w 0xe3434a88bc818f 0x1f8c39987fb05ee 0x4a406388a1118e 0x237423e81250256)) (q (w 0x2ac00180f30152 0x31e00083410c12 0x4fe25d84bd1141 0x22b443e88df06b5) (w 0x25f20bbc13f109e 0x7641c68a35111e 0xca411684eb09de 0x17fc21f8949090a))) (q (q (w 0x21dc4398a830ae2 0xd1c09b823510da 0xc1609f8911027e 0x1f543c9837316b9) (w 0x1eec3f8899509d2 0x211c0c983871292 0x3cc18288411076 0x31943ec4305827e)) (q (w 0x2fd43b2822d0e62 0x61c2b882c518b2 0x61e09f834710da 0x61a116c5670cd5) (w 0x20ea0c3c13f1222 0x5dc182818709ca 0x2de4011810c82ef 0x17245a886c30d42))))))) (q (q (q (q (q (q (w 0xdcc4e08a9109d2 0xbac09b80f30306 0x288453740238796 0x1b5447c89471a72) (w 0x8c3f183b10da6 0x230409b8235117a 0x2b6450e4023908a 0x3e40ec82370402)) (q (w 0x3e62b883470ae6 0x22fc1f382090b2d 0x23e44e28a1b01f2 0x8c1d886d30dae) (w 0x15c4162891f02d6 0x21144638871070e 0x31c1a381771142 0x4055813f0152))) (q (q (w 0xc4a000c00301e6 0x1944000402391fe 0x2a60e4823c8003 0x2ae2458a310fa5) (w 0xe1425986710761 0x16fc32d40c78976 0x1f6207cc5230ae6 0x215a086c8510212)) (q (w 0x219a0b5c7df0212 0x19540004177929a 0x1f3408288668003 0x2c5a0c3c0030ca2) (w 0x7261c385bb17aa 0x2184012855f10bd 0x1f1211ac1050c1a 0x1f1c02380390abe)))) (q (q (q (w 0x2eec304833f046a 0x11e0018a710002 0x11a11ac10512ed 0x34fc69a818709ca) (w 0x11e00083390006 0x11c3de810510ad 0x15ac01240478006 0x5a20c3c00110c2)) (q (w 0x11c0c381050f8e 0x11e00080031a7e 0xcfc32784e91829 0x4143288867046a) (w 0x42c0800314e2 0x61e1728a4282d3 0x2e5a182c32d04a2 0x152403783b909d2))) (q (q (w 0x2341828201042a 0x2cec3c485e306f6 0x1e14536863b12de 0x23e452087490e52) (w 0x1f1406e84b30e3a 0x2eec06c86090072 0x3ec08587cd09ca 0x1ec43e387b50ca2)) (q (w 0x16040018a7102d2 0x8d443340398002 0x13943e640d9820a 0x271c5dd865101b2) (w 0x11c2c0803909ae 0xe60018d350002 0xe342e785cb1639 0x19443e680479826))))) (q (q (q (q (w 0x34a400087c701da 0x3760018d350072 0xe3430687851af1 0x219c304833f197a) (w 0xe4694865101b2 0x4012855d1a6a 0xc06e810510c2 0x271c32880d88073)) (q (w 0x942ae803909ae 0xc06e810510c2 0xe603386550002 0x5dc2a282d509e9) (w 0x4dc00188c706aa 0x19441a4809907fa 0x2a8a033c0010072 0x304a06ccb8309ca))) (q (q (w 0x21c408681bb1ab6 0x1824084806701b2 0x3cc00083db1316 0x2142033c0390006) (w 0x19c42f88671116 0x262c04c86510c12 0x19e00080390692 0x1944456823f054d)) (q (w 0xb4412940d9826e 0x170c23581f3064e 0x2f409c84770e0a 0x310c2e3814f0246) (w 0x23642908d750a46 0x16044028565035e 0x237c0aa8a8701da 0x23d432888c702ee)))) (q (q (q (w 0xc07980d90622 0x19c00080390692 0xe7c02387f6817b 0x229c19c886d01da) (w 0x41a488a102d6 0x18e400180670072 0x9b44384047817a 0x15ac22b8cbf117e)) (q (w 0x18e403380390002 0x11c2b28047017a 0x12146238ba881b3 0x3b42c4858b1182) (w 0x402380d901bb 0x5bc0c74047817a 0x2a4c4a3836d02e6 0x4e452486c3042e))) (q (q (w 0x1fec2918b451aea 0x2a8c45f87e3117a 0x15942b584e51046 0xd245c186030212) (w 0x36600180f30002 0x162c2c68c070c79 0x157406c410d8b1e 0xe1c132810d01da)) (q (w 0x180c05e804705aa 0x11e03380390002 0x15ac42f826d10b9 0x2f632888570aca) (w 0x15ac42f853110b9 0x2f442883870aca 0x9442b865110ce 0x19c023885b10c2)))))) (q (q (q (q (q (w 0x11e32a80010072 0xf6c0b282811545 0x4fc49e88bf0b0a 0x171c49781090caa) (w 0x11c25c84bb097a 0x3cc01c81370692 0x21f201cc0010006 0x1e8a023c7cd1ada)) (q (w 0x29b44b7831d011a 0xa7c394878504a2 0xcb447c8a4106f6 0x28546d282150966) (w 0x182443f82df1366 0xc07983451a76 0x21ca033c0010072 0xc3c43a81f1013e))) (q (q (w 0x225443b837309be 0x3cc00b804700ce 0x19441a282eb0006 0x5e00080390672) (w 0x205c468855f11b1 0x23bc187870503e2 0x237c1b98441004a 0xbac00180f31b2e)) (q (w 0x401c8651068a 0x339c220838280cf 0x7c44b08726813f 0x1f142d381ef013e) (w 0x3cc1a28d3b19ce 0x401c86510006 0xdcc633874a813f 0x3cc04f8da5117e)))) (q (q (q (w 0x194403383450006 0x5c00083390072 0x22f467387c2813f 0xf5c03d83bc817b) (w 0x366613888503a2 0x1044608ce70f8d 0x27c06c80bd0abe 0xd1469d82eb00ce)) (q (w 0xe419c800301e6 0x23d2033c0170002 0x19c3de88a119ce 0x15741d74017802e) (w 0x1944001804701ba 0xd1400b83fd09ae 0x1a6a023c0010072 0xdcc2b58da5074e))) (q (q (w 0x18640aa80bd12ca 0x194400180f3013a 0xd1400b83fd09ae 0x11c18880010072) (w 0x55410688c0808f 0x11c2ae85810082 0xff426b86510b8e 0xe41a282eb002e)) (q (w 0x33dc5f440178002 0x57c11481ef0aee 0x18cc047834312f6 0x1061a28d3b09aa) (w 0x181c2d3873f015d 0x94451855f114a 0x10445088a7013a 0xd1469d82eb0672))))) (q (q (q (q (w 0xe400180f30002 0x15ac06e4003802e 0xff404e815508ae 0x401c86510006) (w 0x17fc1e58d1e802f 0x234c465848507ce 0x3b42c4858d1182 0x5c2ae857b0b02)) (q (w 0xe32a80010006 0x12fc25d84bd0175 0xe41a280030972 0x285417040018002) (w 0x5e2468c868007 0x182a01cc11706f1 0x26dc63185f905ca 0xab45cd40418436))) (q (q (w 0xb6454582f8808f 0x165459a86b080cf 0x1df204ec36106c6 0x180446682f303ce) (w 0x27608f809c813f 0x96c34c80450425 0x1161b083630522 0x1432057c3e3179d)) (q (w 0x74c19840bb9552 0x47c1d840bd83aa 0x54206cc595075a 0x10a05ec60f017a) (w 0x10e10d833f0802 0x15ec4c480551011 0x43614f826e81bb 0x47e4c984690ab5)))) (q (q (q (w 0x4e610d860f1579 0x420a8c2c10b29 0xefc404401180fe 0x7ac653415583ae) (w 0x4b40aa83210732 0x11c216415f825e 0x27e699809e808f 0x5461d681510765)) (q (w 0x3640a882551a65 0x5463008cc081b3 0x5961b182c105e1 0x5a62b8856d1145) (w 0xecc1d683811681 0x5be0bc801c82d7 0x353a0bbc2910a99 0xb6400541798362))) (q (q (w 0xcf40928d6a83ab 0x8364fd886a83cf 0xbca056c0ad019d 0x16c079823d13e2) (w 0x171a109c16102ba 0x255421942298692 0x8fe0948942846b 0x50212ac60916f9)) (q (w 0xd9407e825b8d72 0x2d4c21383dc84cb 0xe2c15983b084db 0xa9e03881588523) (w 0x24a2159c0611431 0xeca187c5b107d6 0x1082189c3670576 0x1f438043178aea))))))))) (q (q (q (q (q (q (q (q (w 0xc861dd800a863b 0x33ea193c91912dd 0xca610d83370c1e 0x2bcc67685290479) (w 0x2b0c2078485058a 0x29c62c43378ec2 0x1bcc3ae8a4f080a 0x2b72053c4850d42)) (q (w 0xa3c4e943398eee 0x1a14343840f0db6 0xe3c31f428f858a 0xf244c143558c3e) (w 0x15bc1e5848086b7 0x1604037436783c2 0xb142b38ab080df 0x1324082813a86db))) (q (q (w 0xe0e1a3886486ff 0x154a101c2030a75 0x238c526820117ae 0x231446b85230ca6) (w 0x8d430a8611119e 0x23fc66f891905aa 0x1de416283ab0da6 0xe0e1a4884d0706)) (q (w 0xe0c1c386f911c5 0x1404635851a8707 0xd041c1887a872f 0xe7e0848a5a8707) (w 0xe9e11b8d0705e9 0x154c2a880570449 0x89642a85d680af 0x9421d7c00110b1)))) (q (q (q (w 0x2ef2048ccc70122 0x16d432043b98002 0xef62b28ce88777 0x181c29185730aa1) (w 0x1e3409187548793 0xc72045c08b010a 0x22c3fb879b0246 0x22e0b1815d184a)) (q (w 0x9a218ec00110dd 0x187c32085b70b6a 0x1006396838d0c3a 0x101635987530b3d) (w 0x14e2216c48316bd 0xab422e44338ae6 0x10fe12e821f0ec6 0x329a22bc0df0261))) (q (q (w 0x284a22fc33f0af6 0x20c0aa44618062 0xcf410d824f06ba 0x4419446583ce) (w 0x438344a3903e 0x9261248c58895f 0x28f21c7c38f1771 0xfbc2a044df820a)) (q (w 0xb145d943ef8a86 0x137e26584de89e7 0x164227ac2c90765 0xb6416b82b700ba) (w 0x7840a88a4f0472 0x2a9c37583ee8a03 0x14a60358ce08a43 0x62a295c57917d5))))) (q (q (q (q (w 0x4381452f8136 0x10d4214842f177a 0x15fc50844298946 0x14ae303852a886b) (w 0x1c1a298c5811421 0x1c1a299c1110232 0x1c1a29ac1250256 0x10a203bc0770106)) (q (w 0x1d405640838026 0x3d40f08066815b 0xe001865680cf 0x8f2039c0731395) (w 0x11ec4c0453b8d5e 0x14e0298bea88f7 0x62a2a0c5230fb9 0x106a073c0df01ce))) (q (q (w 0x6522a2c3f500ea 0x10ca0c6c18d06a2 0x124c50943518a46 0x7361eb81cd0842) (w 0x34042831707f5 0x1de408482bc862f 0x219215ec6030fd6 0x97402b43af875e)) (q (w 0xfe429b84710b56 0x15450883d7175e 0x10ce007852300a6 0x15620adc11502b5) (w 0x1b7463c454798a2 0x15360878c0a8a93 0x1ba433d861d13b5 0x2b1c22d85208a9f)))) (q (q (q (w 0x8245c5854688b7 0x14862ac874d0d96 0x31fa2a3c2c517e9 0x16a22acc4850b5e) (w 0x12146494563884e 0x1b2c3a388808b1b 0x14e422784608b1f 0x2f8a230c1f30a6e)) (q (w 0x1e022c8ca7d0916 0x163e31e87870b1e 0x18f22a7c54f07dd 0x9f40204593870e) (w 0x139c4a784f48b2f 0x2dec22d44c38986 0x139e03f8b8888b7 0x17122cfc38718f1))) (q (q (w 0xe1c1d845a1855a 0xdc22883dc8b47 0x30844f18768806f 0xbbe177884c87bb) (w 0x4361a7827f0219 0x3f43f0427f8496 0x34222d3c8590f7e 0x2f7a00bc01709fe)) (q (w 0x2a32237c3f908de 0x2b2a27fc60f07ea 0x16a60fa85370512 0xc7c4db85a10aa5) (w 0xb7c30782ed0612 0xc2419186648b77 0xab419a432385be 0x16fe307821f0012)))))) (q (q (q (q (q (w 0xcd4238834f0b75 0xb7c291860f0fba 0x3942fa82610036 0xc7c18445bb81d6) (w 0x14da18fc2df069e 0xc041a7c5390c8a 0x148c1768b2506d6 0xc0607585f504c2)) (q (w 0xc0418f85bb0aa5 0xc06291860f01ca 0x17f45308d8b0fb9 0x183c29182df0602) (w 0xc7e13082670036 0x37c5928303069d 0xd4c1ab831f0646 0xc042fe831b0c4e))) (q (q (w 0xb7c291860f04c2 0x87c2d4826e84c3 0xc06130801b0a46 0xcd42fe864d0b41) (w 0x11c416f80df01ca 0x148c18085530fba 0xa2418640e58c1e 0x1c5a144c1f50a6e)) (q (w 0x394144826f0676 0x6c13083010aa6 0x6e16f85230c1e 0x7e45c7862f1635) (w 0xfdc2df85c481cb 0x88c3ee855300aa 0x12bc29182df0c1e 0xfe43ee42618036)))) (q (q (q (w 0x285410f80090b86 0x7e45c7862f061a 0xb7c2918261001a 0x16ac1b5826e84c3) (w 0x18bc1ec8289061a 0x7e45c785390a6e 0x240e98223077e 0x148c30785530aa2)) (q (w 0x35ca004c01b05be 0x17044db80ef142a 0x1f4413089530c46 0x2600482df0a46) (w 0x88c3ee833b1535 0x1c0c16f85230c1e 0x392004c0090036 0xb7c29180090676))) (q (q (w 0xa3c0a040098946 0x39639288428037 0xb7c55f888908f9 0x44c08d842881df) (w 0x46e4ae8a048227 0x1efa00dc06b0035 0x442141d38002 0x262b9800883f3)) (q (w 0x2134455858d1189 0xd446378c3684c3 0x15cc1208a9a8513 0x154111860f0682) (w 0x2414442418852 0x26fc08287ca8513 0x76445c813f10ca 0x1944323853705a6))))) (q (q (q (q (w 0x148c2b9865b0ca6 0x113c1e28009093e 0x10a41fa80190512 0x10a402a80430482) (w 0x11542288c368033 0xf546b08c36827f 0x15cc3038b0d07ea 0x49c15342418a46)) (q (w 0xa3e25183428513 0x1012138c1bb04e1 0x17fc12b42a78b12 0xc06265852884af) (w 0x11ea0e2c1b10389 0x34ec077430387ca 0xba626682e881df 0xa6a182c9c30609))) (q (q (w 0x128c037429b8586 0x73604381cc80df 0x29a186c56f066d 0xa8405c40a78ada) (w 0x107a05cc0d7019e 0x219206bc08f09a2 0x318a150c7cb020a 0x11c27f83bf01d2)) (q (w 0x148c64489090436 0x332c0c640478946 0x5c28d40e984b2 0x540068018802f) (w 0x109c2918c890272 0x5c404140158856 0x7c4403401982ea 0x2c62041c5231a92)))) (q (q (q (w 0xe5463f413984ba 0x170c4c9841684b3 0xc6e2bc803307e6 0x6340ca8283007d) (w 0x14e201fc449088e 0x22aa0cac57507ae 0x164a141c89f0002 0x171a18fc3871802)) (q (w 0x44594323868a 0xcde0d7837c866b 0x5c42f7834902b1 0x9f41284343834e) (w 0x22e4076855d049e 0x236c177825f13ce 0x1442f7822b026e 0x45438180b504de))) (q (q (w 0x20cc0d581710686 0x249a0b9c1a702e6 0x5cc46282ef09a6 0x5c409b822b0bde) (w 0x156c46b4173834e 0xa601488d68687 0x233c4268b7711ad 0xd3e2bf85850af2)) (q (w 0xe7a1a9c0ff0fd5 0xb540de87eb0ef2 0x1c0c01d892486af 0x51406f880b00aa) (w 0x57c19f8d54828b 0x4ce0078a250266 0x3b21b5c4bd1479 0x200a1bec8db0aca))))))) (q (q (q (q (q (q (w 0xdf44558d65187a 0x194c11488e311ae 0xe5645c884d09a6 0x9cc13ac27510c9) (w 0x3b443d855f119e 0x194c4e388d711c6 0x236c267858515b6 0x22aa1cfc7cb109a)) (q (w 0x20c13a43d986fa 0x15ac467852308c2 0x194c43d80ed11c6 0xf6446b857b0086) (w 0x22ac3e5884d11b6 0xe5645c8395073e 0x35c61083e3164d 0x97c6b285191006))) (q (q (w 0x12fc3e589790b0a 0x235c28286ff11c6 0x21341ca84b90b8e 0x9d443d40d79172) (w 0x148c23080dd0106 0x235c2ae856b119e 0x236c26283d901da 0x194c47180d7109a)) (q (w 0x235a1cac8ab1172 0x134c114897906fa 0x213445583950f96 0xea4381437d9172) (w 0xa041ab880319ba 0x9cc0e688650c06 0x23c1c38585099e 0xf6c1ab8024839b)))) (q (q (q (w 0x233c0a2855f0bfe 0x161426788db039a 0xe7a0a2c38711ae 0x21ec0a287cb097e) (w 0x133c2c28adb138e 0x35c32988e306fa 0x168a06bc84d1172 0xd1413a41458592)) (q (w 0xcfc43d88b905de 0x35e6c8884d01ae 0x2d220e6c56f19b1 0x131448842738c86) (w 0x3074677842884eb 0x70433e891f1006 0x2eac0f182028503 0xeac5bc823d0476))) (q (q (w 0x1b7436586a91232 0x1dac37d86f10b3a 0x24d44678b4d0816 0x15c4244840911ae) (w 0xe1c1fe889711b6 0x134c06b82c300d2 0x1e9a0f1c3fd12f2 0x238c4bc81e30502)) (q (w 0xff426983470ca6 0xa0413988648503 0x1de2139c2750f96 0x9cc43d4275837a) (w 0x30c05b42818682 0x200c0c9887a816f 0x1345428b128327 0x235c66b87030b5a))))) (q (q (q (q (w 0x153439e89e10c12 0x15c40c9839302c2 0x134c45589790502 0x35c162865311c6) (w 0xd5e45c851908f2 0x5bc1bec73d0e05 0x21ec30d83411af6 0x1b4c48c890f0e5a)) (q (w 0x124c24b87a718f2 0x145426980d706ae 0x238c0cb85190a26 0x28f4467416f8ca6) (w 0x235c4a380f30792 0xa041c986d502ba 0x1e9c455897918f2 0x1244234846b091a))) (q (q (w 0xaf428c84d302de 0xb1432988e31172 0x19c45a4416f81ae 0x12343d388ab18f2) (w 0x100446743578922 0x1e141fc83c919da 0x4ac46b85ad0ec2 0xe4c4f0871d1482)) (q (w 0x25e42b88b490326 0x65c16288971156 0x1d0c6ce41939172 0x1b4c487887b0682) (w 0x64c24b87a718f2 0x134c15e816f06ae 0x146423c80d7058a 0x5be32988e31172)))) (q (q (q (w 0x124c08a8019031d 0x22ac1af8779091a 0x21ec3818273160a 0x238c09481270246) (w 0x145406b82c50ca6 0x35ec1be40198a32 0x282091c4d30682 0xd7c4b58191016a)) (q (w 0x4841788175066e 0x238c3818c9901e6 0x28643d817d05d6 0x1cf460181750705) (w 0x5f409180a1001a 0x134c6588493092e 0x35c28282c50ca6 0x28628c85130a2a))) (q (q (w 0x1c0c04980c30301 0x10242fc83428127 0x1c402687a70662 0x182459989930126) (w 0x1cf443d805b19ae 0xa04139816102ba 0x8ac05088ab12f2 0xb1432988e309a6)) (q (w 0x6428c851301ae 0x17e408f40939172 0x10bc599804d1626 0x57439e887b0302) (w 0x9cc46b825502c2 0x25e403484090502 0x124424687a71156 0x200c00c809308da)))))) (q (q (q (q (q (w 0x134c41988b902de 0x35c162865311c6 0x6630185190a26 0x6ac1cb8afb016d) (w 0xd041458b330656 0xe3443d88030252 0x238c269837b070e 0x146428985150ca6)) (q (w 0x21ec12a8ca08127 0x25e43d381e30812 0x1c402688b91156 0x16c088870300f2) (w 0x134c0b0815d0e7a 0x35c162865311c6 0xa2050c3af068e 0x194c47180d715b6))) (q (q (w 0x9cc45c4029868e 0x194c47180291156 0x367416f8afe8053 0x284014887b016b) (w 0x24c00c83af068e 0x2d200cc4d30a32 0x24e1d7834709a6 0xebc049802910f5)) (q (w 0x31e448786d28053 0x35c32988e3071a 0x167404a827a8127 0x76405288cf06be) (w 0x2a7401082f714ba 0x24c43d8d9d05be 0x31e436986d90d26 0x1fac40187a7071a)))) (q (q (q (w 0x6f40db81c10286 0x236c1d783470052 0xb1432988e3112e 0xe3415e402981ae) (w 0x238c0de81b71006 0xa406b82c50ca6 0x1e9c2a487208127 0x58c455807d1692)) (q (w 0xe3415e81150e86 0xd046ce88031172 0x194c47184d30252 0x24c01480d7058a) (w 0x1e9c1f18d0480fb 0xd3c45c8c79096e 0x134c45c82731156 0x290406b83870032))) (q (q (w 0x2d1447f86d30d92 0xa403e887b0033 0x56a014c65311c6 0x64471407d810a) (w 0x9d409140198ca6 0xdec16982e7046a 0x35c162832b0662 0x316c46783410c12)) (q (w 0x103c36c8a5e810b 0x35c04282011572 0x48a042cc5b119e 0xcbc40182e7036e) (w 0x238c042837b071a 0x2161a086090ca6 0x6dc39e8afb0e05 0xcbc195880305ce))))) (q (q (q (q (w 0x26fa049c37b071a 0x30ec4678b4d03c2 0x25e4169840911ae 0x13c3d383311172) (w 0x22ac3048071009a 0x574079816100b6 0x2efc1d5404f8682 0x43c19887790402)) (q (w 0x16c027870305ce 0xb140b0815d0e7a 0x22ac2b883410c12 0x13c0de82bc809f) (w 0x18241a080850126 0x238c269801910f6 0xa406b82c50ca6 0x200c2d78bf48033))) (q (q (w 0x134111892711ae 0xcc408881190e06 0x134c30482df01de 0x35c162865311c6) (w 0x641d783470052 0x35c1628bee8033 0x6443d8029870e 0x364200cc65311c6)) (q (w 0x138446b40298052 0xda407781310ee2 0x1fac0ec800f001a 0x3fc54e81fd0612) (w 0x18243e5883301e6 0xebc16f833b1172 0x2b541b5404f919e 0x1ac11588cf009e)))) (q (q (q (w 0x643e580d71156 0xa443d88b90972 0x235c56b8b4a80e3 0x21ec1d780710012) (w 0x35c455806b0052 0x22e425c80190f96 0x7644a38ad080e3 0x2160a08bb30d02)) (q (w 0xd9c38a85e715bd 0x132c08281e109be 0x343c25886a08127 0x89a04ac4cb0ade) (w 0x2540ec8a8906be 0x24c1d7833b0996 0xa443d80190f96 0x24c02780d7058a))) (q (q (w 0x22ac014887b0456 0x233c00c87cb01ae 0x25635481cc809f 0x1fac3bc80fd044d) (w 0xd7c19d8b9c8143 0x3fc11383af1766 0x132c03587eb0142 0xa8419d80ee8143)) (q (w 0x17aa052c60901e6 0x219430180850ae6 0x182400d85f905be 0x19fc47c82c50ae2) (w 0x35c03584cb0282 0x29445c87cb1156 0x64014887b009e 0x21619d83ae8037)))))))) (q (q (q (q (q (w 0xb14035811b1b21 0x1f2c45584cb01ae 0x314c05040b58032 0x19fa050c33b05be) (w 0x284432830107e2 0x6c05a880314fe 0x35c2b882c51172 0x13c45580190f96)) (q (w 0x120200dc02910f6 0x8f2027c9bf0bce 0x105c02d83e3142e 0x12fc02783c50842) (w 0x286162856d03c2 0x236c36a80d91b21 0x341c2d98494816b 0x2d44ce88cd013e))) (q (q (w 0xf4446d82d90016 0x2842bc88d7009e 0x133c14d87a7092e 0x2ecc02e801b112e) (w 0x12fc0f0856d058a 0x27e06b80190f96 0x2c560899d0169 0x2ecc02e809f00ce)) (q (w 0xf443008897058a 0x643e584bf009e 0x22e406b856d03c2 0xbc1a883fa80cf) (w 0x109c2498421082e 0x27e006857f099e 0x1a3c2cc8d230d09 0x20401787a70a7a)))) (q (q (q (w 0x235c49285670b5e 0x3404f84350a46 0x194c47180d7058a 0x12fc00d84cf0afe) (w 0x1f2c45c8067119e 0x246412140818032 0x1d743ad83eb128e 0x225c46d85d306da)) (q (w 0x27e2d78567058a 0x105c239807507f5 0x125c0df80d30842 0x7ec13e829b0f4e) (w 0x166429e81d9107a 0x148c46b8567013e 0xbac06b822b0a3a 0x15fc32988e30a0a))) (q (q (w 0x22e425f801b099e 0x233c30180190f96 0x328c040818300ce 0xbac06b822b0102) (w 0x6c03388cf0afe 0x2060b8870280eb 0x2cc04d81a5015a 0x13dc2888d09038a)) (q (w 0x6e453f8497002e 0x281434788030f4e 0x12ac38a86dd0d12 0x1d41e283d707aa) (w 0xa443d82c51066 0x133c32988e301ae 0x1f2c45c84bf0036 0x19c46786030032))))) (q (q (q (q (w 0x5c3bc8682802f 0x1f2c06b82c5097e 0x1a7a00bc8b90032 0x8041bd8237064e) (w 0x29fc0ec833111da 0xcec3048a331512 0xdec193406785be 0x4e41d98c410da6)) (q (w 0xb7c115806706be 0x16bc2a38803058a 0x18642ae8adb11ae 0x194c47186090676) (w 0x6c2678017075e 0x19e06b802910f6 0x1d600c84bf0f95 0x643e582c50969))) (q (q (w 0x26e45c807501ae 0xcc459f829b0f4d 0x1c0c0ec828504fa 0x2a245e68a4514fe) (w 0x6cc03a809b1466 0x16bc2a3880300ce 0x2b6c53d855d11ae 0xcec16f88e30c32)) (q (w 0x22e400b83af0ca6 0x643e580d70456 0x133c014887b0c12 0xf420c40178036) (w 0xcec16f8a9d0f32 0xa8201ecbed0afe 0xf4033c0170032 0xa443d80d70456)))) (q (q (q (w 0x5c079801b099e 0x76425f853a807b 0x2a7400c87cb01ae 0x1e9c59e806500ce) (w 0x643e5803d092e 0x3cc00d802910f6 0x22e406b8567002e 0xb7c53d81fc807b)) (q (w 0xa84032c6090676 0x21ec00c822b007a 0x5c079801b0052 0xcec56d403d81ae) (w 0xa443d80190542 0xcb203ac0170036 0x24a41cc874d027a 0xb142d788cf0262))) (q (w 0x29ec54d81d9001e 0x2afc03288e308fa 0x194c19d82df153a 0x159c01e83e300ce) (w 0x5c079807511ae 0xa443d86090036 0x20cc06b822b0032 0x2f)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2072663),(1,628941246592088665209062047892),(2,1842008535035191302),(3,127557845835929),(4,127008962437301),(5,1823994134176776196),(8,5131994374424140835061297017135237),(9,119860593524869),(10,631419546256508787772532121769),(11,2064609),(14,119860593524883),(15,396364599655833631),(17,1860056469253578790),(18,761166618121920564),(19,76167787439475988288143384),(25,1071984270166999137),(27,13423386765),(28,6789217066326523355289),(31,41874921398441836868142348497662836869),(32,631419546256306113692793381026),(33,127005875314838),(34,262474118261465293877613486089),(35,5152306513329668300985441287741572),(39,31435797948637402032799764),(41,609136625549358428175966994583),(43,609138438975003871658447847592),(44,59847953106111429574983815),(54,21761550277852453192908804),(55,626466878998967003452074614941),(56,1135030815719751732),(57,70126220762169645747806343),(59,761192459464155222),(62,65289410570969868984828037),(64,9297875171812431675524),(65,70126220964844823924514948),(66,12416639028),(69,534845713462633787397194891280),(72,4706014259679983407852216439144582),(73,454903698095939609),(74,130869946544378410569113608),(76,127007083397273),(78,1819524075560083509),(82,1135007721613082645),(83,4638889877529462269840556102666040417290944553),(84,2109610785746456650291613693935624),(85,436899747295903761),(87,99139259899807235830259720),(92,515045321926098099812703469702),(93,4058752123909568069680),(94,8523224525002106986646),(99,436896996302127135),(101,53332220239901),(108,1819630179841818677),(109,1288063580368969747),(110,8523413685533043662999),(112,49183586029543711836926760661895233540),(114,10921229153553829117960),(115,6936696433976968110220),(116,76171071383303461140668564),(118,761166618121928791),(119,9076626847213997441172),(120,436896997979889693),(124,140203236565199),(131,9408884439714383716527),(134,105016045478050),(137,99516339626118),(142,77075699505508196780597405),(153,38552297555138740928982142557407461509),(154,1657439573716615272),(159,127008962617485),(162,175930383720465),(168,11363649242107862130708),(169,436897547265941533),(170,574474000446768720772995268740),(171,2109625644956859334816091282415654),(175,4706091014078297540169694620868744),(178,4685995442519127990292),(179,33551491928950896100589612),(180,125357748199465),(181,14906410433264178659369),(182,402911936814960925253344788205450859552786),(185,5111716922927875807531924253253782),(187,2150098845115095135554319323021316),(188,626464157218677831915835392145),(189,8191196642473344655502),(191,77075810226505036154028182),(194,572010483016966175),(195,6752314572629116993681),(196,50476711721037977019351081),(198,623988277361513036796581281932),(202,8523427210626784854149),(207,484581366410975945541715262899996965847076),(209,1589826199705165844),(212,1531305794707619928),(227,31435871780660690542968870),(228,572013781216280623),(229,314470321581096005162735452204),(230,89464237222577361335427080),(231,13134550210374361489413),(232,76473118411300978417803400),(233,16979787800),(234,14942159966420623998980),(235,124804368744580),(243,1040432130579177619),(252,16979918888),(253,810742502202318980),(254,68915560935102388437680260),(255,1026919682631049348),(257,2150098843603716459575852614696964),(259,3247018800380387860487),(262,1144019320592122000),(264,10846928735012546469894),(265,294034540509158277072276471140157080543268),(272,1040457421494280327),(274,1445715960773869616),(276,127008089907353),(278,4685936899572397056038),(280,8412530502476195242009),(282,30527664611779644701933609),(287,9408668240539762811033),(288,1040457421762928775),(290,224307217989731),(291,6936791021115222950025),(292,4058752123908561289264),(299,13134550210374361751588),(300,38387453493358240133996575),(301,26598581879521260127551496),(303,905316444572688534),(304,111230473572475312655941736),(305,454916894853103689),(306,3246865667546287382536),(308,32946955232168386186657838),(309,626464157587698287280504643729),(310,5132024103121443067320130847703172),(311,102266259734690),(312,8117414155484079988869),(315,6383334645262242160775),(319,472950223541155074972583215240),(321,1638472),(323,104465887043719),(324,55616491376532992417734791),(327,9335083936124767641753),(328,175930383654953),(332,13208337187768711503919),(336,138550545940501),(337,8560329707621518287023),(338,8523220018653901873302),(339,4021840609816753848364),(345,10330573027184367312901),(346,1783483730783207455),(347,1783483730447704105),(351,901327040362071938462728454188),(359,62870489056614781230874760),(368,6936804533563708219540),(372,3578997151558109700116),(374,75566387139594359240351927),(375,138550880567320),(377,1387141674136010772),(381,16576921686),(385,436897548205678665),(386,4990047224107304998504239606145160),(389,522470888994742297),(390,128452095013254786407800840),(391,13208337187768913027151),(393,175924880678941),(395,4645206652204947395214702049173637),(397,628943363761957137132767707233),(398,16980033590),(399,572024230267813943),(400,8215138491070938470153360337158150),(401,127008090005673),(402,38386973837475527650574367),(404,1040435979809628329),(405,855785096552431766),(409,1134992874514612277),(410,16980426854),(412,31435797858561011438977065),(424,127008962543780),(425,138548934287381),(426,210015244214327),(428,9297726496392966553624),(429,17614319690372887953074616395503091756),(430,8560113501852780404871),(436,851279847053607069),(437,1531279404482240532),(443,8523301086745326813319),(444,6789217066326523355284),(447,153938137882649),(455,1720444884026351671),(456,495453140125679633),(460,860288145685758111),(462,1148522919883980959),(464,8560113505701406646407),(466,8523328117690751852689),(467,230500001274412206813438868486315847289324472283463684),(471,1474612),(474,8523224525002509721750),(475,1010270297069634516180458315824),(476,139102852333772),(477,210015244378174),(478,99135717634043377827258436),(479,896305396087570564),(480,28724158512),(481,824258248953725061),(483,30225949719762040749342724),(486,77078245444448234050519202),(489,11953940561512800755716),(493,905316444572688532),(494,572013784303452191),(495,1031423831812808851),(496,125358017388676),(500,99135754568063921825587268),(503,7261909808262209505806627541467208),(508,113263121064070),(513,31435797966662247714988040),(515,812120101089538250969568321543),(518,6288121436927327965241201230536757),(519,3481897),(530,5838708761),(532,9798992004),(534,13577299091390624178253),(537,41875671914461350451421025960472010885),(539,38387232159432809294143496),(540,15436906723),(541,76170850062927316989157545),(542,5838675988),(543,8560329682882506645654),(544,1139511872942481555),(545,1837537925454864445),(549,262473514794756239832910438404),(555,711652314142908550),(556,571996610465446166234165280937),(557,3992312526388641358674691958956516002180431938),(558,71939646596753318401589398),(559,1040432130579267720),(560,76170886956420411069636741),(562,70126220757662197494333593),(563,1134994527540666500),(567,77078245480464937515466886),(586,33249260523574189116170278),(592,279256165802983449),(593,163),(598,35062427851554095318466580),(609,3579082729298153644049),(621,70124486727690471911596168),(624,8523224525002509770911),(625,4058752123909568069673),(626,69825498636343),(627,62870636635070971340005509),(630,72241877839982844467003528),(633,31435318121604709032820744),(634,21475328017),(638,175925887311889),(639,8560329705973458854023),(640,419277059632633168917235535453195574910996),(641,262472608100405034161413668908),(643,463924094107836489),(645,127007083389081),(656,38387453520386983515840553),(658,1126026915805282482),(661,69823804916398540524421254),(663,56825896815999337094086801),(664,9298190461722787610793),(665,815235655193903190),(666,824242854582845526),(672,8560329707622524969126),(674,70126220870269782511984775),(675,69826370674719),(677,1108013066178961561),(679,34897343597547565584627032956023017376602049282114),(682,1071984270166769830),(684,4685936918816065396798),(689,130307430408364),(699,70126110225837436143992964),(702,53332488675353),(705,1112515015532159109),(711,314473646274736963220564008998),(712,436897545118228497),(713,1720444884832075831),(714,1819524075560099884),(715,5172588922931659683374112156459170),(717,35062907538965853551067172),(719,1441221703438245905),(720,139654017433791),(721,175930383720496),(723,810733705034907669),(732,314470321470415540720478142508),(734,13503584176538181550126),(738,139654017433774),(739,127008090030249),(756,3726679202636625477705),(765,522470889196544020),(784,1783494729926393914),(789,16913268863),(790,34088551841830),(791,8560320698774136848533),(793,127007083372697),(812,567037293304356864596162691204),(813,1148548762434330850),(815,125732122559053364472348679),(817,1842008532686258180),(819,436899747295830041),(825,65288783422203759506407569),(828,3514641),(829,14499618272979467206722),(830,65288783476248604302254213),(833,396349755778867220),(835,3514649),(836,3547417),(839,10330573020586223763473),(840,11474370266987869544486),(843,3547423),(852,3547433),(854,14942340130748496445506),(856,1819512527466643500),(863,3547445),(869,3547447),(878,3547457),(882,3318085),(886,3318087),(890,13208422760010325221414),(895,2089056),(897,138548264091780),(899,80273342496854),(905,3481957),(907,9076874545743393079471),(909,9076626847213997645974),(920,3514721),(925,3416421),(929,65289410679057909577621637),(931,3449191),(932,3481959),(936,32946918338680239438708780),(944,3481969),(948,1612358492500041798),(950,9298190461721243885704),(955,126034354072493372836585513),(967,396364599655809062),(972,68915560935102388437680265),(989,454916894584545309),(1001,21475344401),(1028,8560329705973257527465),(1029,70126110225834137407889544),(1031,15053020599040051101762),(1047,55617266207344130883035289),(1048,1878068121399910453),(1050,1589826199973724233),(1054,98967322140813),(1055,572017629976780850),(1076,1491011),(1084,17614319690372888063741565640026431525),(1087,846777347407683732),(1097,69822882502617717389164677),(1138,1135016517638963332),(1139,1540287703919812681),(1140,1540287703315832911),(1141,3579064689608527872017),(1143,6936804533563372576901),(1148,3383639),(1150,3800425643785031442473),(1151,3383607),(1152,572005534879096857),(1153,153940822523929),(1154,1071984270166614182),(1155,153937466564628),(1157,544759509646406076895413289100),(1159,27717001271),(1164,3383679),(1165,689133764974657566),(1166,3210062270084858396703),(1168,855784546461016217),(1178,127008962707640),(1183,2941271),(1186,9408668240540568117398),(1187,3416405),(1192,176478126538832),(1196,945894395664112099662886666343),(1197,210015244730423),(1202,1112492474403037332),(1203,26599061472351928090566676),(1206,463924093839401039),(1207,210015244574782),(1213,118760746180777),(1215,22952026199),(1216,436897548205686854),(1217,262470492037476332793191841836),(1218,74355727132375419045724295),(1219,262472608100405034159198871558),(1221,135253420482713),(1222,65289410679069454651039877),(1223,1878109354294181908),(1224,21476401200),(1225,139654017458350),(1226,53332220035089),(1227,31435318297265438351106056),(1228,574471886044236158666949132424),(1229,139654017376430),(1230,3416373),(1234,3246933231987669106708),(1235,119307279974472),(1239,396349755778867208),(1240,8781695141206178586793),(1243,1148522920622260386),(1244,3137857),(1246,3514709),(1247,3246933230887956152340),(1250,3383655),(1251,127557845835945),(1252,210015244476478),(1254,8523301086745796616327),(1255,8523404687681248616600),(1258,571990141716283430),(1259,454896551270359060),(1260,123159866572825),(1263,62870046267194771252543621),(1266,67102393467516392284758158),(1269,900803494868099096),(1273,65288783422205409042309253),(1274,2629929),(1275,1585320401322975257),(1277,139650795937950),(1279,6752283043033209102486),(1280,4279923877417926762516),(1283,3449161),(1284,31435650374691410768592904),(1287,2150190453584585897409895756611588),(1288,9298203974172413624516),(1290,1139514621721690274),(1293,3449129),(1294,127008962560166),(1297,6936791021115223023769),(1298,86871620378757),(1299,1531277205525930013),(1300,4280081524847912026180),(1301,9335097462319832735945),(1305,103366375415941),(1308,1878056576125435977),(1310,1531279404549349396),(1311,9224412492627606724791),(1313,837766848812695697),(1314,846777897163399315),(1315,1148522920622301349),(1317,12986944727638820331537),(1318,1396185707164639270),(1320,10920927384338698674214),(1328,1148555905367113890),(1331,3514697),(1335,1531279404817907785),(1337,1787965337157812228),(1339,1108011416911683768),(1343,1135007722082852996),(1348,846777897297813668),(1352,4624934140076169162931527503552660),(1354,104465887043734),(1358,100617461989524),(1359,257520848017082022251635179528),(1360,139654017433777),(1363,14610298737421724516418),(1365,188022998622278),(1366,12101519024299711209542),(1369,609126650177158998776142250116),(1370,35062427833535297956847636),(1372,1333121018595975206),(1373,123323420585954960200106050),(1375,828761849185280148),(1377,3481929),(1379,193520556769357),(1381,103366375415972),(1382,9335097462319832473764),(1383,9408884439712303276198),(1389,127008694149304),(1393,102767992528900092735529048),(1394,138553766780969),(1395,522468140215640084),(1397,1657381842846081063),(1398,522470889263661076),(1399,3449113),(1402,396350855290494996),(1404,436897547735474196),(1414,9076843046387410083975),(1415,1022420481855627428),(1416,1022418282630906004),(1417,8523224525002509566087),(1422,69826370846768),(1423,572013781686124561),(1424,896269658066968593),(1425,13208364209916567396390),(1430,1387137825308483604),(1431,1843286),(1441,14647975850803988865049),(1443,262472608211071987804453117958),(1446,138553767559237),(1447,125355601207437),(1448,1878056576125435972),(1453,15053020599039849799746),(1456,125908578394281),(1458,21475328041),(1461,3023129),(1462,238050173198344),(1463,237501021880400),(1465,572010485097627710),(1468,170428463505427),(1469,193520556793944),(1472,995359295833571348),(1474,8560118005450527875111),(1475,1720444884026318879),(1479,8560320698774204096645),(1484,1261056276927029255),(1489,1261056276927029253),(1491,107598678076772488547999780),(1494,1040457421494231173),(1496,12544308438262710738963),(1497,257518126310462717474587705352),(1500,1720444884026376251),(1504,9297848146915528572982),(1505,1026913079789002789),(1523,176475777458226),(1530,69826370732063),(1531,522470888994742292),(1533,122608969900183),(1535,515044718053547161499015979150),(1546,53332488683607),(1548,27716681815),(1552,210015244574751),(1553,33249297399069381187207216),(1556,572013784303386662),(1562,55616491367525793297211525),(1563,129757876101316),(1564,3691814546196360548097185681571974),(1569,130857387728993),(1581,125907571761305),(1596,175926021529617),(1598,287235338559212775893325447236),(1599,4685968444013457047614),(1609,1657385142991847465),(1619,70126220762173494038659208),(1635,8560118009301034123397),(1638,71939646596761015184359593),(1639,22951944217),(1641,7010587001310781128854),(1645,1112492474403037317),(1646,7969822190145161552008),(1651,572010484828921881),(1653,7010591510957722427527),(1654,1657384043480219689),(1664,1842030525804879918),(1667,2150190453584401461496005454520324),(1668,138553096519884),(1669,55616823417928518548480145),(1671,89464347903039054343864345),(1673,126457663250599),(1685,59243416400319521383055493),(1689,1819512527668027438),(1694,107598678058758090038738980),(1700,1040457421158785193),(1704,1031427681043259561),(1706,8523251547150365376681)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2566788 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x231424284c10a19 0x9f40bf4019802e 0x1c0c5e0835d0742 0x94a00dc3111066) (w 0x2040d3402983e6 0x231201ec1af00fa 0xfa032c0171556 0x10cc1eb8317027e)) (q (w 0xf40a3814d08ce 0x13540d7854b0c32 0x279201ec5230a56 0xfe26a89990c96) (w 0x1f2c0ba84250fd5 0x155c028803f035a 0x9041fa8d0900a6 0x23146218605161a))) (q (q (w 0xfe29180f9002e 0x2e644c084eb130d 0x14625d8c15087a 0x152c3f58a2710c9) (w 0x1443e584d5007a 0x1c8438c8689128e 0xfc29583e300ca 0x181425d889711b6)) (q (w 0x5c462852301f2 0x2314621864b109a 0x2bbc1bf403d802e 0x1694508403f8dae) (w 0x251c25583c5186e 0xbb4137837f0d02 0x12ec01f8b6506be 0x1f2c028c6030a46)))) (q (q (q (w 0xe8c62d88650542 0x2134419803d0012 0x5c4628c430b82 0xf5461b403d9156) (w 0x29843148d090b4a 0xf2029c0f91066 0x170445580530c92 0xf600b88c51886)) (q (w 0xdfc02886870781 0x21ec00488650542 0x20cc3e582c5018e 0x310c2e088ab00a6) (w 0x2192028c017118a 0x316c2a5887b003e 0xf4401805109aa 0x231425d85711156))) (q (q (w 0x18142ae884d002e 0x235a029c84d15ca 0x195c42680530ace 0x13540034053802e) (w 0x19e00b865680cb 0x25fc46240758c72 0x2d6c2e8407d802e 0x251c3b084ab000a)) (q (w 0x136403e87190e3a 0xf142cc844f1a12 0x148c1a885370b5a 0x233c07c85731886) (w 0x225c46d81d903c2 0xb54103860300a6 0x5c46284bb109a 0x121413c85d480fb))))) (q (q (q (q (w 0x108c11b83d30406 0x110c31082b7094e 0x310c41885ad069a 0x225c46d88cf048a) (w 0x1b9c4a388d70c06 0x42c07d8a7301c2 0x1d8417a82f9000a 0x1c6438e86a90d7e)) (q (w 0x14c44b88db0e42 0x213416a82070c06 0x1f400b88c50976 0x12ec25988d711c6) (w 0x28f2002c017118a 0x1203eca6f168e 0x1b2002c86500ea 0x20611c8237058e))) (q (q (w 0x12ec16a82090f1d 0x144268017118a 0x198c55d400590ca 0x40c07b872900ba) (w 0x1c8447c84eb16da 0x12ec6678c15087a 0x2d442748a908137 0x170413083690eba)) (q (w 0x2d3446788330b5a 0x22ac26a808a813f 0x2d3c61c8ace8117 0x17e4588846f0f32) (w 0x1704303865b0be6 0x57433e84668143 0x22c1fe80a10c26 0xd1c40187a70512)))) (q (q (q (w 0x122c4a884fc8117 0xdbc1b4839d0116 0x45c0d78a9106be 0x236c04d87cb068e) (w 0xc4425d8833112e 0x200c32b88d7000a 0x13a442682c5018e 0x5c46284f10fd6)) (q (w 0x155404b8c388117 0xf8c3098467024e 0x2ab40b181590f4e 0x6bc04f805b00d2) (w 0x1fac2018ac3022e 0x121453787bb0e22 0x1f2c1a380991156 0x31c401808b0136))) (q (q (w 0x236c46782c50cae 0x5c46284bb112e 0x141888053109a 0x7d4417408b91ae) (w 0x13c4611409f823a 0x1704401809f0fd6 0x20cc1628657018e 0x16b4029884d0976)) (q (w 0x22ac242808b1886 0x1446b83470132 0x200a04fc017118a 0xff40338051007a) (w 0x235c0458573109a 0x2db43b3403d813e 0xf4455806b04c2 0x310c2d6809f0f96)))))) (q (q (q (q (q (w 0x231425d88d70116 0xf6029884d002e 0x231444b88db0135 0x202028c84d002e) (w 0xc6414c86b103ba 0xb6c36587490016 0x1e3c390871d05ba 0x225c46d88fd0966)) (q (w 0x12ec34f80510412 0x1ce40e78017118a 0xf428f8053109a 0xfb40e34067919e) (w 0x20460c80668103 0x213410488cf0a3e 0x231425d8053007a 0x135453b4067802e))) (q (q (w 0x23f447188ab0c0a 0x231425d806709ca 0xd1c01e884d002e 0x1600280510f96) (w 0x1bea033c4e904e1 0x206203805f012a 0x1c4c053851d04ad 0xf2c0f08711128e)) (q (w 0x34cc14a82608117 0x1aa43bb876514a2 0xfa437d86f314ce 0x204005808b00fa) (w 0x161c027810b01f6 0x225c46d83fd0796 0x21ec30480530976 0xb1400b88c5000a)))) (q (q (q (w 0x25642688cf03c2 0x1b60b684fd00d9 0x1b74354865f047a 0x42c07d87410e76) (w 0x12ec0278d3d020a 0x1b2027c1e10c06 0xeda036c10501f6 0x275a04dc6630bf6)) (q (w 0x12a427586ad1a66 0xb6417c86bd137a 0x23a4102806d0136 0x1c643ae8a51047a) (w 0x180c25d86d50d42 0x13c1e883cf03c2 0x59c24a406d858a 0x12a416b8d0709d6))) (q (q (w 0x16744a3899d02a2 0x180c0f0873b174e 0xc3c49f88e88137 0x2860b683a6813f) (w 0x28435387310a11 0x167404d80fb094a 0x1b44ce873b174e 0xf3c0f086030976)) (q (w 0x13e162804f07a2 0x13c10583ed02ad 0x22ac2bc88d70a3e 0x225c46d88cf012a) (w 0xb1400b88c500a6 0x2cb43a8406d909a 0x98467684a50b62 0x1afc5618761077a))))) (q (q (q (q (w 0x1c8438e84eb09de 0x22ac24288e70a0e 0x149c2b9857f11ae 0x213425d889700da) (w 0x1b600b88c500a6 0x239c47c87290031 0x2a5200cc017118a 0x2f0204ac3af1322)) (q (w 0x13540dd81250e86 0x1e9c04a8b430f96 0x1a24394850d0916 0x23e43f58aa70dba) (w 0x13ac27884ef0e42 0x233c04f8c150966 0x236c00c88ab0afe 0x231402984bb112e))) (q (q (w 0xcec42682c5002e 0x1443d806d075e 0x36c1c485bc812b 0x1ab43318a3d0eae) (w 0x17c0318697128e 0x1cac27584ef101e 0x282405d83030e6a 0x225c46d850d04c6)) (q (w 0x213416280530976 0x21ec46b8009119e 0x231424283af000a 0x1ac4cb405f802e) (w 0x2d34242805f06b2 0x235c00485791156 0x12ec03683af012a 0x14c4268017118a)))) (q (q (q (w 0x5c315800510f6 0x235c2a088ce80c7 0xf8c1f38201061a 0x50417489670d0a) (w 0xb14002887b0976 0x1ac00b88c500c6 0xcec30c406d909a 0x1f2c26b806d0542)) (q (w 0x1443d8609002e 0x17a036c3fd00c6 0xd6401380190796 0x1b409b807505d6) (w 0x2bac6994027800a 0x1aa43bb876514a2 0xfa437d86f314ce 0x22c040807d0016))) (q (q (w 0x121416284bb0796 0x310c2d680ba80fb 0x236c03e8081919e 0x182402984bb112e) (w 0x2314242884d058a 0x42c002887b002e 0x3cc013886501f6 0x129456183bc804f)) (q (w 0x235c47385070e3a 0x231424284bb004e 0x22c1b54027802e 0x14c25d80810976) (w 0x121442682c50c12 0x1443d8017118a 0x9e00c88d7004e 0xd640048b4d00bd))))))) (q (q (q (q (q (q (w 0x6446b8027075e 0x21ec1fe806d026e 0x1c0a00cc075000a 0x15143f58a33148a) (w 0x1a0c23c84f106be 0x17fc1628af915da 0x16443d38009119e 0x186426a87cb109a)) (q (w 0x21ec30483af0676 0x644558063000a 0x9e00b88c50976 0x3cc0528a2503f9) (w 0x1a0202fc2df0676 0x17c4838027131e 0x5c46284bb032e 0xcec30c84d50f96))) (q (q (w 0x6445580630c12 0x21ec00488cf0bfe 0x1a0a013c3af000a 0x28cc1af836906a6) (w 0x200c270894514fe 0xb1425d8833004e 0x213416f807511c6 0xcec30c84d50f96)) (q (w 0x1443d8609075e 0x231400c88ab00c6 0x1a245a14027802e 0x13bc3908aa700bf) (w 0x15f4259896d09d6 0x13543e5802711ae 0x236c1d7833b0c32 0x21ec30484bb112e)))) (q (q (q (w 0x213400b88c5000a 0x9e00c88ab00c6 0x18c002806510f5 0x2eca031c0191156) (w 0x12ec0f0804f00ba 0x2b1c225404f858a 0x23e439a84ab11d2 0x1a0433f8689128e)) (q (w 0x12ec279814103be 0xdfa032c6030bf6 0x112a036c7150d12 0x12ac25484ef12da) (w 0x13c032806100da 0x18c3e582a10bf6 0x12ec44b88db11ae 0x6400b88c500a6))) (q (q (w 0x2134013860305d6 0x14428587ca804f 0x21ec00c88ab004e 0x12ec0764005800a) (w 0x5c462800511b6 0xdc0f6818c8033 0x148c0748c370a6e 0x7644d2887a804f)) (q (w 0x3cc087862f0036 0x200c00f887a8037 0x12ec0a581af0086 0x7e0028017118a) (w 0x6c01384e91451 0x11843e5860305d6 0x6e291822b05de 0x24740a481731005))))) (q (q (q (q (w 0x114c43d818d05aa 0x30dc09f80150b4a 0x6c1e283ff0a62 0x24d43258649003e) (w 0x235c4678c430a46 0x12ec45585650ad6 0x157411582ef05d6 0x195c46280f10fd6)) (q (w 0x1f2c00c8005002e 0x5c32b86051316 0xcca00ac0050f96 0x5c46284bb0376) (w 0x337401d88e48037 0x108400d83db04be 0x22ac04484d5083e 0x11e424584850f4e))) (q (q (w 0x231400c855d002a 0x8ac17787cb002e 0x41421e4015800a 0x11840414015802a) (w 0x15ac46b88cf0a46 0x662ae88ab0aca 0x3cc07f83790fd5 0xd141288217087a)) (q (w 0x54012855d075e 0x333200dc8db000a 0xb2c2e087a71642 0x157425d825d04ce) (w 0x5446d80250cae 0x7e00b88c5000a 0x47408981e906ed 0xc2c3f5402786f2)))) (q (q (q (w 0x31c401801f004e 0x1f2c32b84bb1066 0x236c01280190132 0x1400a83af068a) (w 0x7e1588017118a 0x21ec1948a47194d 0x1f2c2ae801b003e 0x236c01280190132)) (q (w 0x141d783450cae 0x2b8a00dc017002a 0x1a041238a45128e 0xb244d7890306be) (w 0x23421487a705c6 0x6c02d808700f6 0x6404c87cb0976 0xebc1a288db004a))) (q (q (w 0x5c4628005002a 0x17fc21d88ce8037 0xd1400c85c70036 0x541d788db004a) (w 0x32c3f5401b800a 0x20cc3b68b0f06d2 0xa7400b88c50976 0x7c41a28253049e)) (q (w 0x6c46b855f119e 0x54012855d075e 0x130a00fc8db000a 0x1fac18384f106be) (w 0x44c3e587a705c6 0x23c04684290cb2 0x7c400f808700f6 0x6c46b855f119e)))))) (q (q (q (q (q (w 0x231446d80250032 0x541d78345002e 0x5645c8005800a 0x2a7a00cc655115d) (w 0x121c1e580690ade 0x22c411887bf134e 0x2d0c15a401b8972 0x28740578350803f)) (q (w 0x8ec687820103b2 0x960358a071436 0x1d7a013c1af04bd 0x310c2d68c93004a) (w 0x962b882c5090a 0x28fa01bc1eb1125 0xa201dc26f14c2 0x11340514029810e))) (q (q (w 0xe1c3c1896e809f 0x94409a841e80a3 0x150c3b4820107c6 0x161402887490ec2) (w 0xe1c2908843011e 0x14628f855f0b5e 0xec416a838717cd 0x342a029c387058a)) (q (w 0x400240638692 0x1960e98014800b 0x1b645780011189 0xeca03ac31d10f5) (w 0x34cc0b5407b844a 0x1334012407d8522 0x21e06e80428103 0x18a404ac49d0a49)))) (q (q (q (w 0x7ec0758cd28137 0xd442d289b70076 0x26c00e83d5186e 0x15cc29180f9020e) (w 0x1f8200ec2e70012 0x3343fc83650362 0xa8c1578bf500f6 0x22ec18d84790936)) (q (w 0x1944210841d1336 0x16b42828009075e 0x148c00a8a2b0066 0xee2b98c370b32) (w 0x122c3478b6b0bad 0x7c3fc409b858a 0x1b7434481b10762 0xd941b187670fc2))) (q (q (w 0xb14441807b0bae 0x414264809b0f3a 0x17e441805e803f 0x2a9c02f87150955) (w 0x7c241847f0896 0x104400984d9059e 0x841fe8505139e 0x26c3ce86031106)) (q (w 0x4e2d681050992 0x189c1cd835f05d9 0x123c13785c500f6 0x155c20d821f08f2) (w 0xec04d879d0026 0x74c16281050992 0x7dc017859903f2 0xf5c0ca8c37107a))))) (q (q (q (q (w 0xcc2d685270c0e 0x15cc51580010946 0x241d78523002a 0x6c413287e08027) (w 0x7e06880d300b6 0x9f400f88eb0f39 0x9bc56681d9107a 0x264c23a847702f6)) (q (w 0x1fe409682a50b8a 0xb1408284c917ea 0x148c0fc81d31176 0xebc00084a30b5a) (w 0x10a400e82e70012 0x5425180330026 0x4e291857309fe 0xcfc5d68651008d))) (q (q (w 0x4e00a85730026 0x27aa00ec523010d 0x20444f401f899a 0x4c00e81f903a6) (w 0x445a80150002 0x9b2009c075002a 0x10fc56685c503ee 0x2fd43fc8129017a)) (q (w 0x7e400088bb058a 0xd0462d8651003a 0xcc2d680090026 0x1d400a85730a46) (w 0x22bc00086568013 0x7632a80168027 0x62009c6ff0026 0x5c462402f8002)))) (q (q (q (w 0xce00088ae802f 0x117a004c0090025 0x11c42098aa10b2e 0x181c404855308b2) (w 0x86c19f857b0946 0xddc09681d68077 0x86c01b827d13f6 0xe9201bc5f91aaa)) (q (w 0xe641688a2507c2 0x171421384a3006e 0x17e438b8d550c96 0x128c00181fe806f) (w 0x4b406f89fb0007 0x331c12689cd03ae 0x86c38b864b006e 0x10c56d80990c0e))) (q (q (w 0x271c01d85f91aaa 0xa01bc33f0af6 0x37c13e829f0082 0x4cc0aa845f04a2) (w 0xdc4d883f50826 0x10c01d85f91aaa 0x128c4e3809915b6 0xe10d833f0af6)) (q (w 0xde19685f9010d 0x86c19f86070c96 0xcfc30380368077 0x7426b40378436) (w 0x15ec0048003138e 0x83401a89de8083 0x53c095825102aa 0x11940f381290296)))))))) (q (q (q (q (q (q (q (w 0x20242fc83b50082 0x16844cd899308ee 0xcfc251803b055a 0xdc2bd89c70436) (w 0x83201dc0090006 0x2acc1288035019e 0x79c094814b029e 0xd610d84a308ca)) (q (w 0x43df85a715e9 0x12e4020c01d0cae 0xac401b837b138e 0x314073857b0006) (w 0x21fc0ff845f0192 0x4c410689fb01be 0xdc251810d144a 0x62c02040438006))) (q (q (w 0x2acc016802b157e 0x6840ce815f0732 0xac40868043025a 0xd41bd84b90946) (w 0x1541fc846908e6 0xcfc00189c7006e 0x195a015c6070af6 0xcfc5ff844100e2)) (q (w 0x110432b404185d6 0x7fc02085170386 0x2441df812d13f6 0xd40158cc7049a) (w 0x86c19f84a30c0e 0x11cc2348427006e 0xc2bd89c707f2 0x79c26b402b80aa)))) (q (q (q (w 0x15ec4e384a3077e 0x7ac23240358006 0x194c1d18035144a 0x1542f9802b079a) (w 0x154c22e890517f6 0xc01b803b1362 0x24303833f0436 0x21ec001c57b0946)) (q (w 0x12140d1850c8057 0xc18e802a806b 0x14d458984288007 0xae16f81190222) (w 0x5201bc0010fc1 0x4426403b8ca2 0x10e00180419086 0x11e19d8105075d))) (q (q (w 0x1564588001119d 0x17e4418001112d 0x14041d882d902ed 0x267420786db02a2) (w 0xb1434086850d0e 0x17403089d70ada 0x15b445a84f30276 0x2f0c45884c900e3)) (q (w 0x2402f8047000a 0x1d419d83af0006 0x1d41a080650086 0x2ae4022823c8087) (w 0x1b543508b650762 0x116162856d03c2 0x152023c231075d 0x17e14180930012))))) (q (q (q (q (w 0xb5c1b083810469 0x28e41af806680f7 0x56429a80450672 0x3cc08487e10376) (w 0x16c0348a3d0f3a 0x22d416280a90116 0xf2c00a800103a6 0x14fc263805503c2)) (q (w 0x17c14181690c0e 0x11600480750086 0x1c202fc4c70bd1 0x18643df84b9020a) (w 0x7842bc86070132 0x114441800900aa 0xc02080050086 0x131c19287f8808b))) (q (q (w 0x227c1af8129090a 0xac04c830901de 0x22ec11882c50f7e 0x10400282df0c0e) (w 0x10c022803b075e 0x1b403a80030012 0x7540a84003803a 0x2636d86bd00fa)) (q (w 0x1e3df89a7000d 0xaa40268993083d 0xc1888a1d0a56 0x1445d402b8a46) (w 0x2a8462181fe8087 0x1cc13b824f07ee 0x8a2022c21d00b2 0x40e988af09a6)))) (q (q (q (w 0xf7c03b4017802e 0x13c401b404d83a2 0x16c03b8a9f0882 0x20d452540598002) (w 0x85c276890480b7 0xdc1b980391446 0x121402c805b09e2 0x13445883cb0ad6)) (q (w 0x9ac01b40398002 0x17a02cc4e909e2 0x402688b1090a 0x401c879d00b2) (w 0x180c0848a008073 0xec45c28a4c809b 0x143c39a86dd0d96 0x2ac3ce8089070e))) (q (q (w 0x269c01c83af090a 0xe1c2bd82290972 0xd2432880030086 0x16600a80170002) (w 0x2240ac80111235 0x52402287068023 0x18c0448011022a 0x6bc1a486510af6)) (q (w 0x26543ce40118ff2 0xb5402680370022 0x12e44d38039075e 0x10c1c3857b0452) (w 0x41a486510006 0x5c02c84e9002a 0xd841b181ca8023 0x13ac008818504b2)))))) (q (q (q (q (q (w 0xe41d7805909de 0x22d44d38043090a 0x12e400a80010ca2 0xc4443483490452) (w 0x19400b857b0006 0x1d6c48c85928023 0x5e63e85d10bc6 0x181c02b899b0055)) (q (w 0x15cc29180030622 0xe1c1628b1c8057 0x1161dc8d088073 0x7e42d680390085) (w 0x4401d80150006 0xee00980551886 0x176c296848310f1 0xd5413485dd0bc6))) (q (q (w 0x1cec3b089c912b6 0x162c2db85b51232 0x2c7436986d50db2 0xb1418888690762) (w 0xc3288043070e 0x149c00881f902d2 0xee00980150076 0x210a02ac6510085)) (q (w 0x44001800100a6 0x4600a86510086 0x441d7863303a5 0x252008c03b002a) (w 0xee4214862505c6 0xac51582210b86 0xc8c2918c43171e 0x195401985790ca2)))) (q (q (q (w 0xac00082308057 0x4432a81f90066 0xae1d780150646 0x22bc01dc2311085) (w 0x210c0fc803c80a7 0x227a01ec0030a7e 0x94029405799ce 0x15c00f80010022)) (q (w 0x5401986510086 0xf40018011026e 0x741d783230056 0x7c4ec8010803f) (w 0x961fe80130a0a 0x4c1d7803b0021 0x17341c789828057 0x168c1dd82c10572))) (q (q (w 0xe1c5bd8ac70a1e 0x1cac36a831110d2 0x15cc01540338efe 0xf1c253403b8af6) (w 0x2e645d18ac70bba 0x2bbc3988b790b26 0x1b5c36d88ff1232 0xb142d685a30da6)) (q (w 0xac42185271886 0x22d40198947070e 0x4c01280150002 0xc008801f0972) (w 0x14e10b84da807b 0x14c50a81a905c1 0x2340e888b10bfe 0x251c055879d007a))))) (q (q (q (q (w 0x19440218033070e 0x22d425184b90c2e 0xebc01d8003113e 0x7c01280150002) (w 0x16b401c40258026 0x401588431886 0x20a015c0130006 0x7446a48031082a)) (q (w 0x2a842b186368063 0x7a42ab85550be6 0x8741bb89cd07ea 0xdcc22088ef0852) (w 0x13c42748607006e 0xd1401880250026 0x135c1d7801f0af6 0x141400f8011026e))) (q (q (w 0x15401586390026 0x1a1c1bf4013802a 0x13e427d8044803f 0x19444808042804b) (w 0x4426480130006 0xeba001c015005e 0x140c63f4011868a 0x4e1c385af0392)) (q (w 0xb042ce81e50b35 0xeec216854e802b 0x271448c87610057 0x147c2d786b70d76) (w 0x1a4452640318abe 0xe61a480508067 0x74c0828b790641 0xb54019820f0072)))) (q (q (q (w 0x42af85af10d2 0xce4bd831d070e 0x94440585771a25 0xd7c046896519b6) (w 0x5141d682b10f3a 0xd1430c83870762 0xc01983af0073 0xc7400085270b0a)) (q (w 0xce36586dd12f6 0x149c2c280030071 0xeba01cc97b063a 0x1b74019803901b2) (w 0xaa019c001116a 0xcc3a687670f0e 0xc7445a83870062 0x195c4bd88690002))) (q (q (w 0x147c2d78639003a 0x4a461a402b8abe 0x1cd422d40318362 0x16bc33f8689138a) (w 0xe654a83ae8067 0xeba01dca33075d 0xd1c1d7403d83d2 0x11618483ae8087)) (q (w 0xeba028c119075d 0xb7c1d7405383de 0x15e17e83ae80ab 0xeba02cc2ff075d) (w 0x7d41d7406383e2 0x19e1b983ae80cb 0xeba036c371075d 0x2b2c1d740719512))))))) (q (q (q (q (q (q (w 0x1d654e83ae80e7 0xeba03bc54b075d 0x1c6c1d74081942a 0x21e58883ae8107) (w 0xeba045c287075d 0x21fc1d74091931a 0x2566a883ae8127 0xeba04cc28f075d)) (q (w 0x6c1d7409b81de 0x27e1e183ae8037 0x562050c533075d 0x282051c33d0a6a) (w 0x2960ae816100f2 0x58408780790e0d 0xfba03cc74302ba 0x1c1a053c51f0b5e))) (q (q (w 0x4a054c12f025a 0x414250816506c2 0x31fa009cb730c06 0x12141c385af099a) (w 0x2b600087f88157 0x11b4058802502f1 0x25c273807f019a 0xdd429740258362)) (q (w 0x1c1c054817113fe 0x960d8881f004a 0x132409d890f0cfd 0xd943f0407f81e6) (w 0x163c3a486f4815f 0xe1c52685af0d8e 0x2ce1c385588163 0x2cc05ac6511175)))) (q (q (q (w 0x22c205bc0031166 0x2dc4d3405f80be 0x2ee59788af0972 0xc45984c70165) (w 0x22ec59788af0167 0x26445840bd8ca2 0x22ec05e889f0056 0xc45980bb0ca2)) (q (w 0x9a04ccb2f115e 0x1032013c7f91236 0x2fd43c382b10d96 0x1f842c18027170e) (w 0x16bc015804d1162 0x262c04782fb070e 0x22cc44f89a70b0a 0x2cbc45783490006))) (q (q (w 0x22bc04c80b305aa 0x9e45c80b5165e 0x21bc304898b113d 0x27cc29a402b804e) (w 0x1e72026c6730376 0x13c43f0804d0722 0x1f840848ab4811f 0x23c02d879d009a)) (q (w 0x12142d784c70796 0x180445c86511176 0x22cc5b088b10ac2 0xd2459788af0006) (w 0x136015802710de 0x86419881870495 0x14d4051810f0e0e 0x16e0dd8089103e))))) (q (q (q (q (w 0x45469583c50959 0x12b202dc08900b6 0x23e0f988b10796 0x290c1d0858100bd) (w 0x1c1c10c833105ca 0x23c29a80a3021e 0x6ec301881f00b6 0x12e404481530fc2)) (q (w 0x9c4378609009a 0x2cbc45784850692 0x308405a405b8056 0x1fe428787291232) (w 0x16c07980a30062 0x2240a987e10376 0x9c437804d0972 0x2cbc45784850692))) (q (q (w 0x22e400188b30056 0x10ac24c80b880b7 0xc404b890b0862 0x6ec007800d022a) (w 0x290c30983a0801b 0x1c1c10c833105ca 0x3429a80a3021e 0x1f840dd805b09d2)) (q (w 0x22bc40f808902a6 0x21bc3048349165e 0x12e401583fd004e 0x16bc05a400d809a) (w 0x22ec2d78390801f 0x22cc45c85650ca2 0x1e7402684b90006 0x2cbc457802b001a)))) (q (q (q (w 0x28429a8984801b 0x26a015c05500a2 0x34015809f0a6a 0xd24013886f0c12) (w 0x167c01186d2801b 0x22cc00688430412 0x151c42140238006 0xc45985af001a)) (q (w 0xae45c80b5004f 0xd9416a89d50169 0xc600188b30412 0x1f841a0804310de) (w 0x1fe40068843035e 0x6a026c8b90056 0x161c03b401b89e2 0x182443740518006))) (q (q (w 0x194445d8051086e 0x1f8459788af0036 0xff445c82c3035e 0x1a400188b30ad2) (w 0xac3fc81b50f3a 0x13f200dc00d1086 0x6c1b281cd13ea 0xb0c0d787e11162)) (q (w 0x1fe40da879d00d2 0x6e00688430056 0x16bc437823f1175 0x39464982010412) (w 0x1b5c36c8a1b0ec2 0x6bc3f0836509fa 0x1a400188b30ad2 0x1e74243800d1086)))))) (q (q (q (q (q (w 0x22bc01587f9036a 0x324a028c04d165e 0x22cc36c8761001e 0x21ba007c8430006) (w 0x3940ec820900e2 0xa9a02dc843047a 0x2fc2ed8445052e 0x1aa433c87670182)) (q (w 0xd2c1af805b0d4e 0x3c63c83b30626 0x210c16180031166 0x131c2ac400f9172) (w 0x144007405b86f6 0x1a4243801b0a4e 0x22bc00188b30ad2 0x1f840068843165e))) (q (q (w 0x1fe40da879d035e 0x622007c04d0056 0x1574458848b0b5e 0x1540038c5b0662) (w 0x22bc09b86090252 0x1e740068843165e 0x227c01587f9036a 0x13400786511176)) (q (w 0x6e00188b31172 0x6c43783870045 0xac3fc81b50f3a 0x6e45c86511176) (w 0x157424585af1925 0x21bc36c80070ec2 0x6c1b280310766 0x22e400786511176)))) (q (q (q (w 0x6d43f0879d0586 0x4dc01587f9035e 0x2cbc45780031166 0x84a003c00d1086) (w 0x1fe40948079015e 0x269c62d8bc3004e 0x340038843113e 0x24644ac400f8682)) (q (w 0x324c094875b138a 0x9c24285af0ff2 0x22bc00188b3001e 0xd040068843165e) (w 0x2d40068843058a 0x82405880b4801f 0xc459800f10de 0x159c45c800d1086))) (q (q (w 0x3442180031166 0xe14104862c801f 0x24429a891b10de 0x22cc44f89a7014a) (w 0x3c02180070006 0x1e0068843058a 0x9c3fc805b1241 0x22cc32880551176)) (q (w 0x3c59788af0006 0x22e2006c8b9000e 0x131c006886f016e 0x1e0038b2f115e) (w 0x3626381050069 0x1f2000c0011175 0xcb2005c2b30016 0xe64197400f84fe))))) (q (q (q (q (w 0x1945fa80ad0152 0x16bc02a80710076 0x182440f86510002 0x60018335010a) (w 0x3fc34184c9005d 0x41af8067006e 0x17845734001858a 0xc541c380b48037)) (q (w 0x4ec33f88ff0036 0xdc27884c901fe 0x6e00381d300ce 0xe1c001822d1165) (w 0x404030825a8047 0x16e459183d2804f 0x8bc37284ef137e 0x2ec41c082bb0466))) (q (q (w 0xecc03e8b7b05b2 0x174013800b075a 0x1adc4e2825b00d6 0x267436a8731137a) (w 0x180c17986bd0d0e 0x3d400f80088017 0xcac0548021141e 0x8041058b1d06f6)) (q (w 0x1ec00a84950ff2 0x220c45a85af17ea 0x11c05a8601058a 0x10400188b31162) (w 0x2dba004c0070f7e 0x1334242806b16da 0x2740ed800a802b 0x11fc3568b1d0b2a)))) (q (q (q (w 0x159c27784eb09c6 0x2e08285af058a 0x4301810515da 0x5444f8a770972) (w 0x22d400486511176 0x10400188b31106 0x600387bf0c12 0x2c00386670f7d)) (q (w 0x1efc0208883116a 0x132400188b3000e 0x21405a80070f7e 0x2d2000c0190002) (w 0xc45982090046 0x6000886f0082 0x1fe401c803b0151 0xdec1c3838d10de))) (q (q (w 0x10a409684568013 0x29a005c08b0072 0x19ec37684dd13ee 0x118c10886990d3a) (w 0x10b40cc819b0526 0x1a5c3a387610e62 0x1e043c187850092 0x30841ee8c290f0e)) (q (w 0x157c00583990ff2 0xec04988b1007a 0x22d4437809500e6 0x16bc115881f1106) (w 0x1c3df80031166 0x20fa00ac8bb0012 0x16bc03f804505a6 0x2400880031166))))))))) (q (q (q (q (q (w 0x195445780151176 0x1c3df80010ca2 0x1d7421689828013 0x67c2cd873b0582) (w 0x2ee41dd85dd04d2 0x147c2d7863d1392 0xb041ad40158abe 0x9a42428249002e)) (q (w 0xeb44dc8014802f 0x13c0664015870e 0x4c43ce804b01aa 0xdec08682ab163e) (w 0x17f419681c301d6 0x182410a80830152 0x22c421c801510de 0x22d40ec806300ae))) (q (q (w 0xc459881f1106 0x22bc00380111176 0x14da00ac28d06be 0x5c2a7401f8b02) (w 0x7c458855f085a 0x271448c87610776 0x187430f86d30db2 0xc7c1d685dd0bc6)) (q (w 0x1d4043886f070e 0x22cc2d78883116a 0x5200bc0110006 0x12c22b401580a6) (w 0x2c041800f0732 0x1640088609042a 0x22bc00d80088017 0xb4007401b8caa)))) (q (q (q (w 0x21bc30482150016 0x5400b80590036 0x1b40408067051a 0x241af86350c62) (w 0x207c0088655115e 0x194445d8001000e 0x12e43018bf68013 0x1c3df80fd12f6)) (q (w 0xb541c380128017 0x744578883116a 0xc45980070f7e 0x1efc00e88af0992) (w 0x194445d8009000e 0x157c019837e801f 0x38c19740118a3e 0x33ac0548429004a))) (q (q (w 0x1fe43f0879d0052 0x2c27a837b0562 0x16141d683b3030a 0x44458833f0c12) (w 0x227c437897b0972 0x2400e88af001e 0x1efc00086511176 0x220c00188b3000e)) (q (w 0x2e04037400b916a 0x18242c28305042a 0x2344bd84b9067e 0x7b416682528027) (w 0x541cc8012802b 0x4e2c2833f011a 0x2dcc15c8d0116b5 0x1fe41c68bf518fe))))) (q (q (q (w 0x5645d8883116a 0x1d4c57682bf0a19 0xb243e9838b1a02 0x54009879d0916) (w 0x2c1b283630fc2 0x41430185af103e 0x25ec25c80111162 0x22bc007889f10de)) (q (w 0x194445d8009003a 0x22cc00387bf0002 0xfc45a88830006 0x1efc004801d115e) (w 0x2d84458400b800e 0x14141fe800d09ae 0x1c3df80ab10de 0x22ec00080031166))) (w 0x6400580090ca2 0x51172 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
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
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2566788 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3976,(R u1 Z3 1),(R u1 Z3 1)⟩,Z936,Z1825,(R u57 Z2955 57)⟩,⟨⟨Z180,Z4080,Z180,Z180⟩,(R u85 Z1106 85),(R u56 Z2023 56),Z3433⟩,⟨Z473,Z1325,Z2417,Z3666⟩,⟨(R Z670 u69 69),(R u32 Z1557 32),(R u124 Z2688 124),Z3883⟩⟩,⟨⟨⟨Z35,Z3999,Z35,Z35⟩,Z981,Z1870,(R Z3129 u62 62)⟩,⟨⟨(R Z296 u69 69),Z4105,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1158 85),(R u42 Z2130 42),Z3509⟩,⟨(R Z510 u106 106),Z1373,Z2511,Z3724⟩,⟨Z762,Z1597,Z2796,Z3910⟩⟩,⟨⟨⟨Z88,Z4022,Z88,Z88⟩,Z1019,(R u37 Z1911 37),(R (R (R Z3236 u47 47) u59 59) u64 64)⟩,⟨⟨(R Z379 u16 16),Z4135,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u56 (R u32 Z1197 32) 56),Z2228,Z3572⟩,⟨(R (R Z591 u16 16) u28 28),(R u124 Z1430 124),(R Z2615 u59 59),Z3783⟩,⟨Z821,(R u101 (R u65 Z1703 65) 101),Z2850,Z3931⟩⟩,⟨⟨⟨Z155,Z4044,Z155,Z155⟩,(R u85 Z1062 85),(R u37 Z1970 37),Z3325⟩,⟨⟨(R u65 Z437 65),Z4161,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u121 Z1268 121),(R u101 Z2313 101),Z3632⟩,⟨Z616,(R u32 Z1501 32),Z2650,Z3829⟩,⟨Z898,(R Z1763 u106 106),(R u57 Z2918 57),(R Z3951 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3982,(R u1 Z15 1),(R u1 Z15 1)⟩,Z945,Z1843,(R u124 (R u121 Z3029 121) 124)⟩,⟨⟨Z184,Z4086,Z184,Z184⟩,(R u85 Z1111 85),(R u56 Z2030 56),Z3439⟩,⟨(R u42 Z478 42),(R Z1337 u122 122),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3684⟩,⟨Z708,(R u32 Z1561 32),(R u37 (R u21 Z2710 21) 37),Z3895⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4003,(R u1 Z45 1),(R u1 Z45 1)⟩,Z988,(R u101 Z1890 101),(R u121 Z3143 121)⟩,⟨⟨Z309,Z4109,Z309,Z309⟩,(R u85 Z1168 85),(R u42 (R Z2140 u41 41) 42),Z3515⟩,⟨Z544,Z1384,Z2560,Z3758⟩,⟨Z774,(R Z1603 u96 96),(R Z2802 u120 120),Z3917⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4027,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1031,(R u101 Z1933 101),(R u128 Z3245 128)⟩,⟨⟨Z396,Z4141,Z396,Z396⟩,(R u56 (R u32 Z1202 32) 56),(R u42 Z2236 42),Z3578⟩,⟨Z595,(R u124 Z1440 124),(R Z2620 u59 59),Z3789⟩,⟨(R u21 (R u1 Z836 1) 21),Z1724,(R u56 Z2863 56),Z3935⟩⟩,⟨⟨⟨Z160,Z4051,Z160,Z160⟩,(R u85 Z1068 85),(R u101 Z1985 101),Z3333⟩,⟨(R u65 Z446 65),Z1282,Z2329,Z3644⟩,⟨Z622,Z1532,Z2657,Z3833⟩,⟨Z920,Z1774,(R (R u57 (R Z2929 u41 41) 57) u59 59),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3986,(R u65 Z22 65),(R u65 Z22 65)⟩,Z957,Z1849,(R u128 (R u124 Z3085 124) 128)⟩,⟨⟨Z189,Z4090,Z189,Z189⟩,(R u21 Z1140 21),Z2046,Z3449⟩,⟨Z488,Z1341,(R u128 Z2464 128),Z3712⟩,⟨Z721,Z1569,(R u101 (R u85 Z2736 85) 101),Z3899⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4013 u62 62),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1001,(R u101 Z1895 101),(R u128 Z3188 128)⟩,⟨⟨Z334,(R Z4125 u107 107),Z334,Z334⟩,Z1182,(R (R (R Z2192 u11 11) u41 41) u47 47),Z3524⟩,⟨(R Z560 u107 107),Z1391,Z2567,Z3762⟩,⟨Z805,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R u56 Z2812 56),Z3921⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4034,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1040,(R u101 Z1938 101),(R u128 (R u124 Z3291 124) 128)⟩,⟨⟨Z402,Z4147,Z402,Z402⟩,(R (R Z1232 u96 96) u120 120),Z2267,Z3613⟩,⟨Z601,(R u85 Z1481 85),Z2641,Z3816⟩,⟨(R u85 (R u65 Z862 65) 85),(R u42 Z1732 42),(R (R u56 Z2880 56) u64 64),Z3941⟩⟩,⟨⟨⟨Z172,Z4056,Z172,Z172⟩,Z1076,(R u101 Z1996 101),Z3341⟩,⟨Z455,Z1305,(R u42 Z2342 42),Z3652⟩,⟨Z645,Z1544,(R u56 Z2666 56),Z3866⟩,⟨Z924,Z1788,(R u121 Z2938 121),Z3963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3993,(R u65 Z27 65),(R u65 Z27 65)⟩,Z970,Z1866,(R u124 (R Z3102 u122 122) 124)⟩,⟨⟨Z285,(R Z4100 u62 62),Z285,Z285⟩,(R u21 Z1144 21),(R Z2058 u120 120),Z3500⟩,⟨Z499,(R (R (R Z1366 u11 11) u28 28) u59 59),(R u128 Z2481 128),Z3718⟩,⟨(R (R (R Z747 u11 11) u16 16) u47 47),Z1591,Z2753,Z3905⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4017,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1013 u28 28),(R u101 (R Z1904 u69 69) 101),Z3211⟩,⟨⟨(R Z352 u69 69),(R (R Z4131 u62 62) u107 107),(R Z352 u69 69),(R Z352 u69 69)⟩,(R u56 (R u32 Z1191 32) 56),Z2223,Z3564⟩,⟨(R (R Z587 u11 11) u16 16),Z1423,(R Z2591 u122 122),Z3775⟩,⟨Z812,(R u37 (R u1 Z1672 1) 37),Z2823,Z3926⟩⟩,⟨⟨⟨Z139,(R Z4040 u107 107),Z139,Z139⟩,(R u21 Z1053 21),Z1958,Z3317⟩,⟨⟨Z406,Z4153,Z406,Z406⟩,(R u57 Z1245 57),Z2276,Z3617⟩,⟨Z612,(R u85 Z1490 85),Z2645,Z3825⟩,⟨Z883,Z1757,(R (R u56 Z2884 56) u64 64),Z3945⟩⟩,⟨⟨⟨Z176,Z4060,Z176,Z176⟩,(R u21 Z1085 21),Z2011,Z3397⟩,⟨(R u42 Z466 42),(R Z1312 u28 28),Z2365,Z3658⟩,⟨Z651,(R Z1550 u96 96),(R u124 Z2681 124),Z3875⟩,⟨Z929,(R Z1813 u107 107),(R u121 Z2943 121),(R Z3971 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3979 u62 62),(R u1 Z5 1),(R u1 Z5 1)⟩,Z941,Z1831,(R u57 (R u42 Z2956 42) 57)⟩,⟨⟨Z181,(R Z4083 u107 107),Z181,Z181⟩,(R u85 Z1107 85),(R u56 Z2025 56),Z3434⟩,⟨(R u42 Z474 42),Z1328,(R Z2429 u107 107),Z3668⟩,⟨Z671,(R u32 Z1558 32),Z2689,Z3884⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4000,(R u1 Z37 1),(R u1 Z37 1)⟩,Z982,(R u37 Z1875 37),(R u121 Z3132 121)⟩,⟨⟨(R Z298 u69 69),Z4106,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1159 85),(R u42 Z2132 42),Z3510⟩,⟨Z539,Z1375,(R u121 Z2516 121),Z3737⟩,⟨Z771,Z1598,Z2797,Z3911⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4024 u107 107),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1022,(R u37 Z1913 37),(R u128 Z3239 128)⟩,⟨⟨Z386,Z4136,Z386,Z386⟩,(R u32 Z1199 32),Z2230,Z3574⟩,⟨Z592,Z1434,(R Z2616 u59 59),Z3784⟩,⟨(R Z826 u96 96),(R u101 (R u65 Z1704 65) 101),Z2851,Z3932⟩⟩,⟨⟨⟨Z157,Z4045,Z157,Z157⟩,(R u85 Z1064 85),(R u37 Z1971 37),Z3327⟩,⟨⟨(R u65 Z440 65),(R Z4167 u62 62),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u121 Z1271 121),(R u101 Z2317 101),Z3635⟩,⟨Z617,(R u32 Z1511 32),Z2651,Z3830⟩,⟨Z899,Z1765,(R u57 Z2923 57),Z3952⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3983,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z946,Z1844,(R u121 Z3036 121)⟩,⟨⟨Z185,Z4087,Z185,Z185⟩,(R u85 Z1112 85),(R u56 Z2031 56),Z3441⟩,⟨(R u42 Z479 42),(R Z1338 u122 122),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3707⟩,⟨Z718,(R u32 Z1562 32),(R u37 (R u21 Z2716 21) 37),Z3896⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4004,(R u65 Z62 65),(R u65 Z62 65)⟩,Z989,(R u101 Z1891 101),(R u121 Z3144 121)⟩,⟨⟨(R Z323 u5 5),(R Z4112 u62 62),(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1169 85),(R u42 (R Z2141 u41 41) 42),Z3517⟩,⟨Z546,Z1388,Z2562,Z3759⟩,⟨Z775,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R Z2803 u120 120),Z3918⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4029,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1036,(R u101 Z1934 101),(R u128 Z3246 128)⟩,⟨⟨Z399,Z4142,Z399,Z399⟩,Z1214,(R u42 Z2238 42),Z3579⟩,⟨Z598,(R u21 Z1449 21),Z2630,Z3791⟩,⟨(R u21 (R u1 Z842 1) 21),(R u42 Z1726 42),(R u56 Z2865 56),(R Z3938 u62 62)⟩⟩,⟨⟨⟨Z161,Z4052,Z161,Z161⟩,(R u85 Z1069 85),(R u101 Z1987 101),Z3335⟩,⟨(R u65 Z447 65),Z1288,(R u42 Z2330 42),Z3645⟩,⟨(R Z639 u5 5),Z1533,(R u56 Z2659 56),Z3835⟩,⟨Z921,Z1782,(R u121 Z2935 121),(R Z3959 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3989,(R u65 Z23 65),(R u65 Z23 65)⟩,Z962,Z1853,(R u128 (R u124 Z3095 124) 128)⟩,⟨⟨Z190,Z4092,Z190,Z190⟩,(R u21 Z1141 21),Z2048,Z3460⟩,⟨Z491,(R (R Z1363 u28 28) u59 59),(R u128 Z2469 128),Z3713⟩,⟨Z722,Z1571,(R u101 (R u85 Z2742 85) 101),Z3900⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4014 u62 62),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1008,(R u101 Z1896 101),(R u128 Z3198 128)⟩,⟨⟨Z335,(R Z4126 u107 107),Z335,Z335⟩,(R u32 Z1187 32),(R (R (R (R Z2193 u11 11) u41 41) u47 47) u59 59),Z3525⟩,⟨(R Z562 u107 107),Z1392,Z2583,Z3763⟩,⟨Z807,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R u56 Z2813 56),Z3922⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4036,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1041,(R u101 Z1939 101),(R u128 (R u124 Z3296 124) 128)⟩,⟨⟨Z403,Z4148,Z403,Z403⟩,Z1235,(R u124 Z2268 124),Z3614⟩,⟨Z604,(R u85 Z1482 85),Z2642,Z3817⟩,⟨(R u85 (R u65 Z868 65) 85),Z1735,(R (R u56 Z2881 56) u64 64),Z3942⟩⟩,⟨⟨⟨Z173,Z4057,Z173,Z173⟩,(R u21 Z1077 21),(R u101 Z1997 101),Z3351⟩,⟨Z459,(R Z1309 u28 28),(R u42 Z2347 42),Z3653⟩,⟨Z647,Z1545,(R u124 Z2675 124),Z3868⟩,⟨Z925,Z1797,(R u121 Z2939 121),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3994,(R u65 Z31 65),(R u65 Z31 65)⟩,Z971,Z1867,Z3105⟩,⟨⟨Z287,Z4101,Z287,Z287⟩,(R u21 Z1145 21),(R Z2061 u120 120),Z3501⟩,⟨Z502,(R (R Z1367 u11 11) u59 59),Z2483,Z3719⟩,⟨(R (R (R Z749 u11 11) u16 16) u47 47),Z1592,(R u56 Z2765 56),Z3906⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4018,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1014 u28 28),(R u37 Z1907 37),(R (R (R Z3232 u47 47) u59 59) u64 64)⟩,⟨⟨Z360,(R Z4132 u107 107),Z360,Z360⟩,(R u32 Z1193 32),(R u42 Z2224 42),Z3568⟩,⟨(R (R (R Z588 u11 11) u16 16) u28 28),(R u124 Z1424 124),(R Z2592 u122 122),Z3776⟩,⟨Z814,(R u37 (R u1 Z1678 1) 37),Z2824,Z3927⟩⟩,⟨⟨⟨Z141,Z4041,Z141,Z141⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1959 37),Z3318⟩,⟨⟨(R u1 Z411 1),(R Z4158 u62 62),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u57 Z1248 57),(R u37 Z2284 37),Z3618⟩,⟨Z613,(R u85 Z1493 85),Z2646,Z3826⟩,⟨Z894,(R Z1759 u106 106),(R (R u56 Z2885 56) u64 64),Z3947⟩⟩,⟨⟨⟨Z177,(R Z4063 u62 62),Z177,Z177⟩,Z1102,Z2016,Z3403⟩,⟨(R u42 Z469 42),(R Z1314 u28 28),Z2375,Z3660⟩,⟨Z656,Z1553,(R u124 Z2682 124),Z3880⟩,⟨Z930,(R Z1817 u107 107),(R u121 Z2944 121),Z3972⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3980,(R u1 Z6 1),(R u1 Z6 1)⟩,Z943,Z1839,(R u124 (R u121 Z3026 121) 124)⟩,⟨⟨Z182,(R Z4084 u107 107),Z182,Z182⟩,(R u85 Z1108 85),(R u56 Z2028 56),Z3436⟩,⟨(R u42 Z475 42),Z1331,Z2435,Z3670⟩,⟨Z678,(R u32 Z1559 32),(R u124 Z2693 124),Z3885⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4001,(R u1 Z39 1),(R u1 Z39 1)⟩,Z983,(R u37 (R Z1888 u5 5) 37),(R u121 Z3137 121)⟩,⟨⟨Z305,Z4107,Z305,Z305⟩,(R u85 Z1166 85),(R u42 Z2135 42),Z3512⟩,⟨Z541,Z1378,Z2537,Z3746⟩,⟨Z772,Z1599,Z2798,Z3912⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4025,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1028,(R u37 Z1915 37),(R u128 Z3241 128)⟩,⟨⟨Z391,(R Z4139 u62 62),Z391,Z391⟩,(R u56 (R u32 Z1200 32) 56),Z2232,Z3575⟩,⟨Z593,(R u124 Z1435 124),(R Z2618 u59 59),Z3786⟩,⟨(R Z827 u96 96),Z1712,(R Z2856 u120 120),Z3933⟩⟩,⟨⟨⟨Z158,(R Z4048 u62 62),Z158,Z158⟩,(R u85 Z1065 85),(R u37 Z1974 37),Z3328⟩,⟨(R u65 Z441 65),(R u121 Z1274 121),(R u101 Z2320 101),Z3639⟩,⟨Z619,(R u32 Z1512 32),(R u56 Z2653 56),Z3831⟩,⟨Z901,Z1770,(R u57 Z2925 57),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3984,(R u65 Z19 65),(R u65 Z19 65)⟩,Z954,Z1845,(R u121 Z3038 121)⟩,⟨⟨Z186,Z4088,Z186,Z186⟩,Z1129,Z2042,Z3445⟩,⟨Z480,(R Z1339 u122 122),(R (R (R Z2460 u16 16) u47 47) u64 64),Z3708⟩,⟨Z719,(R u32 Z1563 32),(R u37 (R u21 Z2719 21) 37),Z3897⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4005,(R u65 Z63 65),(R u65 Z63 65)⟩,Z992,(R u101 Z1892 101),(R u128 Z3186 128)⟩,⟨⟨Z331,Z4113,Z331,Z331⟩,(R u85 Z1170 85),(R u42 Z2143 42),Z3519⟩,⟨Z550,Z1389,Z2563,Z3760⟩,⟨Z776,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z2806,Z3919⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4032 u62 62),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1037,(R u101 Z1935 101),Z3252⟩,⟨⟨Z400,Z4143,Z400,Z400⟩,Z1220,Z2241,Z3608⟩,⟨Z599,(R u21 Z1456 21),Z2636,Z3792⟩,⟨(R u21 (R u1 Z847 1) 21),(R u42 Z1727 42),(R u56 Z2869 56),Z3939⟩⟩,⟨⟨⟨Z163,Z4053,Z163,Z163⟩,(R u85 Z1073 85),(R u101 Z1988 101),Z3337⟩,⟨(R u65 Z449 65),Z1294,(R u42 Z2336 42),Z3649⟩,⟨(R Z642 u5 5),Z1536,(R u56 Z2660 56),Z3854⟩,⟨Z922,Z1785,(R u121 Z2936 121),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3990,(R u65 Z25 65),(R u65 Z25 65)⟩,Z967,Z1859,(R u128 (R u124 Z3096 124) 128)⟩,⟨⟨Z261,Z4094,Z261,Z261⟩,(R u21 Z1142 21),Z2050,Z3463⟩,⟨Z496,(R (R (R Z1364 u11 11) u28 28) u59 59),(R u128 Z2475 128),Z3715⟩,⟨Z723,Z1572,(R u101 (R u85 Z2745 85) 101),Z3901⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4015,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1010 u28 28),(R u101 Z1898 101),(R u128 Z3199 128)⟩,⟨⟨Z343,(R Z4127 u107 107),Z343,Z343⟩,Z1188,(R (R (R Z2194 u11 11) u41 41) u59 59),Z3531⟩,⟨(R Z564 u107 107),Z1393,(R Z2588 u122 122),Z3764⟩,⟨Z808,Z1659,(R u56 Z2814 56),Z3923⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4037,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1044 21),(R u101 Z1941 101),(R u128 (R u124 Z3302 124) 128)⟩,⟨⟨Z404,Z4149,Z404,Z404⟩,(R u57 Z1239 57),(R u124 Z2269 124),Z3615⟩,⟨Z606,(R u85 Z1487 85),Z2643,Z3823⟩,⟨(R u85 (R u65 Z873 65) 85),Z1750,(R u56 Z2882 56),Z3943⟩⟩,⟨⟨⟨Z174,Z4058,Z174,Z174⟩,(R u21 Z1080 21),(R u101 Z1998 101),Z3359⟩,⟨Z462,(R Z1310 u28 28),(R Z2353 u62 62),Z3654⟩,⟨Z648,Z1546,Z2676,Z3869⟩,⟨Z927,Z1801,(R u121 Z2940 121),Z3965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3997 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,Z972,Z1868,(R u57 Z3117 57)⟩,⟨⟨Z288,Z4102,Z288,Z288⟩,(R u85 Z1156 85),(R u121 Z2109 121),Z3505⟩,⟨(R Z507 u106 106),Z1369,Z2488,Z3721⟩,⟨Z756,Z1595,(R u56 Z2766 56),(R Z3908 u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4020,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1015 u28 28),(R u37 Z1908 37),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z363,Z4133,Z363,Z363⟩,Z1194,(R u42 Z2225 42),Z3569⟩,⟨(R (R Z589 u11 11) u28 28),Z1428,(R Z2593 u122 122),Z3780⟩,⟨Z816,(R u101 (R u65 Z1692 65) 101),Z2832,Z3928⟩⟩,⟨⟨⟨Z149,Z4042,Z149,Z149⟩,(R u85 Z1060 85),(R u37 Z1961 37),Z3321⟩,⟨⟨(R (R Z429 u11 11) u41 41),(R Z4159 u62 62),(R (R Z429 u11 11) u41 41),(R (R Z429 u11 11) u41 41)⟩,(R u57 Z1251 57),(R u37 Z2285 37),Z3619⟩,⟨Z614,Z1496,Z2647,Z3827⟩,⟨Z896,(R Z1760 u106 106),(R u57 Z2915 57),Z3948⟩⟩,⟨⟨⟨Z178,Z4064,Z178,Z178⟩,(R u85 Z1103 85),(R u56 Z2017 56),Z3412⟩,⟨Z471,Z1319,(R Z2376 u106 106),Z3663⟩,⟨Z657,(R u32 Z1554 32),Z2683,Z3881⟩,⟨Z932,Z1818,(R (R u121 Z2945 121) u122 122),Z3973⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3981,(R u1 Z10 1),(R u1 Z10 1)⟩,Z944,Z1842,(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨Z183,Z4085,Z183,Z183⟩,(R u85 Z1109 85),Z2029,Z3437⟩,⟨(R u42 Z477 42),(R Z1336 u122 122),(R (R Z2456 u47 47) u64 64),Z3680⟩,⟨Z681,(R u32 Z1560 32),(R Z2696 u120 120),Z3886⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4002,(R u1 Z43 1),(R u1 Z43 1)⟩,Z985,(R u101 Z1889 101),(R u121 Z3138 121)⟩,⟨⟨Z308,Z4108,Z308,Z308⟩,(R u85 Z1167 85),(R u42 (R Z2138 u41 41) 42),Z3514⟩,⟨Z543,Z1381,Z2541,Z3756⟩,⟨Z773,(R Z1601 u96 96),Z2799,(R Z3916 u62 62)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4026,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1029,(R u101 Z1932 101),(R u128 Z3242 128)⟩,⟨⟨Z395,Z4140,Z395,Z395⟩,(R u56 Z1201 56),(R u42 Z2234 42),Z3577⟩,⟨Z594,(R u124 Z1436 124),(R Z2619 u59 59),Z3787⟩,⟨Z830,(R u42 Z1723 42),(R u56 Z2862 56),Z3934⟩⟩,⟨⟨⟨Z159,Z4049,Z159,Z159⟩,(R u85 Z1066 85),(R Z1983 u47 47),Z3331⟩,⟨(R u65 Z443 65),(R u121 Z1277 121),Z2325,Z3641⟩,⟨Z621,(R u32 Z1514 32),(R u56 Z2654 56),Z3832⟩,⟨Z903,Z1773,(R u57 Z2927 57),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3985,(R u65 Z21 65),(R u65 Z21 65)⟩,Z956,Z1846,(R u121 Z3040 121)⟩,⟨⟨Z187,Z4089,Z187,Z187⟩,(R u21 Z1130 21),Z2044,Z3446⟩,⟨Z486,(R Z1340 u122 122),(R (R Z2461 u16 16) u64 64),Z3710⟩,⟨Z720,Z1566,(R u37 (R u21 Z2720 21) 37),Z3898⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4006,(R u65 Z64 65),(R u65 Z64 65)⟩,Z995,(R u101 Z1894 101),(R u128 Z3187 128)⟩,⟨⟨Z333,(R Z4124 u107 107),Z333,Z333⟩,(R u85 Z1171 85),(R (R (R Z2191 u41 41) u47 47) u59 59),Z3521⟩,⟨Z555,Z1390,Z2565,Z3761⟩,⟨Z804,(R (R u32 (R Z1630 u16 16) 32) u64 64),(R u56 Z2811 56),Z3920⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4033,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1039,(R u101 Z1937 101),Z3263⟩,⟨⟨Z401,(R Z4146 u62 62),Z401,Z401⟩,(R (R Z1230 u96 96) u120 120),(R u124 Z2266 124),Z3611⟩,⟨Z600,(R u85 Z1475 85),Z2639,Z3810⟩,⟨(R u21 (R u1 Z849 1) 21),(R u42 Z1729 42),(R u56 Z2878 56),Z3940⟩⟩,⟨⟨⟨Z164,(R Z4055 u107 107),Z164,Z164⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1995 101),Z3339⟩,⟨(R u65 Z450 65),Z1296,(R u42 Z2340 42),Z3651⟩,⟨(R Z643 u5 5),Z1543,Z2663,Z3861⟩,⟨Z923,Z1787,(R u121 Z2937 121),Z3961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3991,(R u65 Z26 65),(R u65 Z26 65)⟩,Z969,Z1865,(R u128 (R u124 Z3097 124) 128)⟩,⟨⟨Z284,(R Z4099 u62 62),Z284,Z284⟩,(R u21 Z1143 21),Z2055,Z3467⟩,⟨Z497,(R (R (R Z1365 u11 11) u28 28) u59 59),(R u128 Z2480 128),Z3716⟩,⟨Z724,Z1579,(R u101 (R u85 Z2746 85) 101),Z3902⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4016,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1011 u28 28),(R u101 Z1901 101),(R Z3209 u122 122)⟩,⟨⟨(R Z349 u69 69),(R Z4128 u107 107),(R Z349 u69 69),(R Z349 u69 69)⟩,(R u56 Z1189 56),(R (R (R (R Z2196 u11 11) u41 41) u47 47) u59 59),Z3563⟩,⟨Z565,Z1422,(R Z2589 u122 122),Z3774⟩,⟨Z810,(R u37 (R u1 Z1666 1) 37),(R u56 Z2815 56),Z3924⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4038,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1049 21),Z1957,(R u128 (R (R Z3314 u96 96) u120 120) 128)⟩,⟨⟨Z405,(R Z4152 u62 62),Z405,Z405⟩,(R u57 Z1242 57),(R (R Z2271 u106 106) u107 107),Z3616⟩,⟨Z609,(R u85 Z1488 85),Z2644,Z3824⟩,⟨(R u85 (R u65 Z875 65) 85),Z1754,(R (R u56 Z2883 56) u64 64),Z3944⟩⟩,⟨⟨⟨Z175,Z4059,Z175,Z175⟩,(R u21 Z1081 21),(R u101 Z2000 101),Z3390⟩,⟨(R u42 Z463 42),(R Z1311 u28 28),Z2359,Z3656⟩,⟨Z650,(R Z1548 u96 96),Z2677,Z3872⟩,⟨Z928,Z1810,(R u121 Z2941 121),Z3969⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3998 u107 107),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z980,Z1869,(R u57 Z3118 57)⟩,⟨⟨Z290,(R Z4104 u107 107),Z290,Z290⟩,(R u85 Z1157 85),(R (R Z2112 u106 106) u107 107),Z3508⟩,⟨(R Z509 u106 106),Z1372,(R u57 Z2490 57),Z3722⟩,⟨Z761,Z1596,(R Z2778 u62 62),Z3909⟩⟩,⟨⟨⟨Z87,Z4021,Z87,Z87⟩,Z1016,(R u37 Z1910 37),(R (R (R Z3234 u47 47) u59 59) u64 64)⟩,⟨⟨(R Z378 u16 16),Z4134,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u56 Z1195 56),(R u42 Z2227 42),Z3570⟩,⟨(R (R (R Z590 u11 11) u16 16) u28 28),(R u124 Z1429 124),Z2594,Z3782⟩,⟨Z818,(R u101 (R u65 Z1698 65) 101),Z2849,(R Z3930 u107 107)⟩⟩,⟨⟨⟨Z151,Z4043,Z151,Z151⟩,(R u85 Z1061 85),(R u37 Z1962 37),Z3322⟩,⟨⟨(R u65 Z434 65),Z4160,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u121 Z1265 121),(R (R Z2299 u41 41) u47 47),Z3620⟩,⟨Z615,Z1500,(R u56 Z2648 56),Z3828⟩,⟨Z897,(R Z1762 u106 106),(R u57 Z2916 57),Z3949⟩⟩,⟨⟨⟨Z179,Z4079,Z179,Z179⟩,(R u85 Z1104 85),(R u56 Z2019 56),Z3432⟩,⟨(R u42 Z472 42),Z1320,Z2412,Z3665⟩,⟨(R Z669 u69 69),(R u32 Z1556 32),(R u124 Z2687 124),Z3882⟩,⟨Z934,Z1821,(R u57 (R u42 Z2954 42) 57),Z3974⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
